import PToken.TransferSuccess
import PToken.ProofErrorTail

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields

/-! ### Clean state or a fault sentinel

A run that starts with `vmError = none` either keeps `vmError = none` or halts with a
nonzero fault sentinel in `exitCode`. Thus a final `exitCode = some 0` rules out every
faulting branch (bad fetch, access violation, division by zero, unsupported syscall, ...).
-/

def CleanOrFault (s : State) : Prop :=
  s.vmError = none ∨ ∃ e, s.vmError = some e ∧ s.exitCode = some e.toSentinel

theorem cleanOrFault_accessFault (s : State) : CleanOrFault s.accessFault := by
  right; exact ⟨.accessViolation, rfl, rfl⟩

theorem cleanOrFault_guardRead (s : State) (addr len : Nat) (k : State → State)
    (hk : CleanOrFault (k s)) : CleanOrFault (s.guardRead addr len k) := by
  simp only [State.guardRead]
  split
  · exact hk
  · exact cleanOrFault_accessFault s

theorem cleanOrFault_guardWrite (s : State) (addr len : Nat) (k : State → State)
    (hk : CleanOrFault (k s)) : CleanOrFault (s.guardWrite addr len k) := by
  simp only [State.guardWrite]
  split
  · exact hk
  · exact cleanOrFault_accessFault s

theorem cleanOrFault_guardSlices (s : State) (descsAddr count : Nat) (k : State → State)
    (hk : CleanOrFault (k s)) : CleanOrFault (s.guardSlices descsAddr count k) := by
  rcases s.guardSlices_eq descsAddr count k with h | h
  · rw [h]; exact cleanOrFault_accessFault s
  · rw [h]; exact hk

theorem State.hashWrite_cleanOrFault (s : State) (outPtr outLen inPtr inN : Nat)
    (digest : ByteArray) (hv : s.vmError = none) :
    CleanOrFault (s.hashWrite outPtr outLen inPtr inN digest) := by
  simp only [State.hashWrite]
  apply cleanOrFault_guardWrite
  apply cleanOrFault_guardRead
  apply cleanOrFault_guardSlices
  left; exact hv

theorem State.guardedCommit_cleanOrFault (s : State) (outPtr outLen inPtr inN : Nat)
    (result : Option ByteArray) (hv : s.vmError = none) :
    CleanOrFault (s.guardedCommit outPtr outLen inPtr inN result) := by
  simp only [State.guardedCommit]
  apply cleanOrFault_guardWrite
  apply cleanOrFault_guardRead
  apply cleanOrFault_guardSlices
  cases result <;> (left; exact hv)

theorem Logging.execLogData_cleanOrFault (s : State) (hv : s.vmError = none) :
    CleanOrFault (Logging.execLogData s) := by
  simp only [Logging.execLogData]
  apply cleanOrFault_guardRead
  apply cleanOrFault_guardSlices
  left; exact hv

theorem Pda.execTryFind_cleanOrFault (s : State) (hv : s.vmError = none) :
    CleanOrFault (Pda.execTryFind s) := by
  simp only [Pda.execTryFind]
  apply cleanOrFault_guardRead
  apply cleanOrFault_guardRead
  apply cleanOrFault_guardSlices
  split
  · apply cleanOrFault_guardWrite
    apply cleanOrFault_guardWrite
    left; exact hv
  · left; exact hv

theorem Pda.execCreate_cleanOrFault (s : State) (hv : s.vmError = none) :
    CleanOrFault (Pda.execCreate s) := by
  simp only [Pda.execCreate]
  apply cleanOrFault_guardRead
  exact State.guardedCommit_cleanOrFault _ _ _ _ _ _ hv

set_option maxHeartbeats 2000000 in
theorem execSyscall_cleanOrFault (sc : Syscall) (s : State) (hv : s.vmError = none) :
    CleanOrFault (execSyscall sc s) := by
  cases sc <;> simp only [execSyscall]
  all_goals try exact Logging.execLogData_cleanOrFault s hv
  all_goals try exact State.hashWrite_cleanOrFault s _ _ _ _ _ hv
  all_goals try exact State.guardedCommit_cleanOrFault s _ _ _ _ _ hv
  all_goals try exact Pda.execCreate_cleanOrFault s hv
  all_goals try exact Pda.execTryFind_cleanOrFault s hv
  all_goals try simp [commitOptional]
  all_goals repeat' split
  all_goals try (left; exact hv)
  all_goals try (right; refine ⟨_, rfl, ?_⟩; simp [VmError.toSentinel])
  all_goals simp_all

set_option maxHeartbeats 2000000 in
theorem step_cleanOrFault (insn : Insn) (s : State) (hv : s.vmError = none) :
    CleanOrFault (step insn s) := by
  cases insn <;> simp only [step]
  case call sc => exact execSyscall_cleanOrFault sc s hv
  all_goals try unfold execCallx
  all_goals repeat' split
  all_goals try (left; exact hv)
  all_goals try (right; refine ⟨_, rfl, ?_⟩; simp [VmError.toSentinel])
  all_goals simp_all

theorem executeFn_cleanOrFault (fetch : Nat → Option Insn) :
    ∀ (n : Nat) (s : State), s.vmError = none → CleanOrFault (executeFn fetch s n) := by
  intro n
  induction n with
  | zero => intro s hv; left; exact hv
  | succ n ih =>
    intro s hv
    by_cases hx : s.exitCode = none
    · by_cases hb : s.cuConsumed ≥ s.cuBudget
      · rw [executeFn_overBudget fetch s (n + 1) hx hb]; left; exact hv
      · cases hf : fetch s.pc with
        | none =>
          have hres : executeFn fetch s (n + 1) =
              { s with exitCode := some ERR_INVALID_PC, vmError := some .invalidPc } := by
            simp [executeFn, hx, hb, hf]
          rw [hres]; right; exact ⟨.invalidPc, rfl, rfl⟩
        | some insn =>
          have hbudget : s.cuConsumed < s.cuBudget := Nat.lt_of_not_le hb
          by_cases hch : chargeExceeds insn s = true
          · rw [executeFn_chargeExceeds fetch s n insn hx hbudget hf hch]
            left
            cases insn <;> simp_all [chargeOnly]
          · have hch' : chargeExceeds insn s = false := by simpa using hch
            rw [executeFn_step fetch s n insn hx hbudget hf hch']
            rcases step_cleanOrFault insn s hv with h | ⟨e, hvm, hcode⟩
            · exact ih (chargeCu (step insn s)) h
            · rw [executeFn_halted fetch (chargeCu (step insn s)) n e.toSentinel hcode]
              right; exact ⟨e, hvm, hcode⟩
    · have hsome : ∃ c, s.exitCode = some c := by
        cases hc : s.exitCode with
        | none => exact absurd hc hx
        | some c => exact ⟨c, rfl⟩
      obtain ⟨c, hc⟩ := hsome
      rw [executeFn_halted fetch s (n + 1) c hc]; left; exact hv

theorem toSentinel_ne_zero (e : VmError) : e.toSentinel ≠ 0 := by
  cases e <;> decide

theorem cleanOrFault_vmError_none {s : State} (hc : CleanOrFault s)
    (he : s.exitCode = some 0) : s.vmError = none := by
  rcases hc with h | ⟨e, hvm, hs⟩
  · exact h
  · have hzero : e.toSentinel = 0 := Option.some.inj (hs.symm.trans he)
    exact absurd hzero (toSentinel_ne_zero e)

theorem executeFn_vmError_none (fetch : Nat → Option Insn) (s : State) (n : Nat)
    (hv : s.vmError = none) (he : (executeFn fetch s n).exitCode = some 0) :
    (executeFn fetch s n).vmError = none :=
  cleanOrFault_vmError_none (executeFn_cleanOrFault fetch n s hv) he
