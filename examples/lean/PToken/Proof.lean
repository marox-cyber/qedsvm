/-
  DRAFT for bounty b-037 (not open yet; statement unpublished).

  Candidate statement:
  "p-token Transfer succeeds only if the owner, or a delegate within its
   allowance, signed."

  Scope from the bounty registry:
  * deployed p-token bytes (`ptokenInsns`, pinned `p_token.so` sha256)
  * qedsvm sBPF semantics, top-level run from entrypoint PC 198
  * arbitrary initial memory and CU budget
  * Transfer instruction, 3 distinct accounts, authority has no data

  What is proved now:
  * `Examples.PTokenTransferSuccess.requirement_of_reachesEdge` starts from a
    runtime reaching any of PCs 4825, 4832, 5250 and yields the full
    owner-or-delegate-within-allowance requirement. The owner/delegate-signed
    part and the delegate allowance extraction are proved; the remaining
    `sorry` is only in `exitZero_reachesTransferEdge` below.
  What is a skeleton only:
  * `exitZero_reachesTransferEdge` below: connect a clean exit 0 to reaching
    one of the three Transfer success edges. This is the gap named in the
    bounty description ("no theorem starts from program exited 0").
-/
import PToken.TransferSuccess
import PToken.ProofErrorTail
import PToken.ProofCut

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

/-- **Bridge obligation (skeleton).** Under the Transfer, three distinct
    accounts, no-data-authority scope, every top-level run from the
    entrypoint that halts with exit code 0 reaches PC 4825, 4832 or 5250
    before it halts.

    The live-state hypotheses (`exitCode = none`, `vmError = none`) rule out an
    already-halted initial state. Suggested proof route:
    1. Show the successful terminal is the shared exit PC 3542 with `r0 = 0`.
    2. Exclude every other Transfer-path outcome with the existing
       `ErrorTail` fail-closed facts (`error_tail_fails_closed`) and the
       per-guard enforcement lifts (owner/delegate signer, owner mismatch,
       delegate allowance, frozen/source-dest state, mint mismatch, balance).
    3. Use `PathCond.visits_one_of` (or an extended `visitsCheck`) with a
       stop set containing {4825, 4832, 5250, 3542} to cut all top-level
       paths from 198, then show reaching 3542 with `r0 = 0` must pass one of
       the three edges. -/
theorem exitZero_reachesTransferEdge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h_live_exit : s0.exitCode = none) (h_live_vm : s0.vmError = none)
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_exit : (executeFn (Runner.fetchFromArray insns) s0 n).exitCode = some 0)
    (h_account_count : inByte s0 field_account_count = 3)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_discriminator : inByte s0 field_instruction_discriminator = 3) :
    ReachesTransferEdge (Runner.fetchFromArray insns) s0 n := by
  sorry

/-- **Main candidate theorem.** A clean exit-0 run of deployed p-token from
    the entrypoint, on a Transfer with three distinct accounts and a
    no-data authority, started from a state where the signed source owner or
    a signed delegate within its allowance authorized it.

    The preamble pins the statement shape that the unpublished official
    statement is expected to use. Adjust hypothesis names/fields when the
    official statement appears. -/
theorem transfer_succeeds_requires
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h_live_exit : s0.exitCode = none) (h_live_vm : s0.vmError = none)
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_exit : (executeFn (Runner.fetchFromArray insns) s0 n).exitCode = some 0)
    (h_account_count : inByte s0 field_account_count = 3)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_discriminator : inByte s0 field_instruction_discriminator = 3) :
    TransferSuccessRequires s0 := by
  have h_edge := exitZero_reachesTransferEdge insns hp s0 hpc hcs h_live_exit h_live_vm
    h1 h10 n h_exit h_account_count h_source_len h_destination_dup h_destination_len
    h_authority_dup h_authority_nodata h_discriminator
  exact requirement_of_reachesEdge insns hp s0 hpc hcs h1 h10 n h_edge
    h_authority_nodata

end Examples.PTokenTransferProof
