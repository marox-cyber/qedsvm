import PToken.ProofClean

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields

/-- A non-`exit` instruction run from a running state never produces a clean halt. -/
theorem step_noCleanHalt_of_ne_exit (insn : Insn) (s : State) (h0 : s.exitCode = none)
    (hne : insn ≠ .exit) : NoCleanHalt (step insn s) := by
  cases insn with
  | call sc =>
    rcases execSyscall_failsClosed sc s h0 with h | h
    · exact Or.inl (by simpa [step] using h)
    · exact Or.inr (by simpa [step] using h)
  | callx reg => simpa [step] using execCallx_noCleanHalt reg s h0
  | exit => exact absurd rfl hne
  | call_local target =>
    unfold NoCleanHalt; simp only [step]; split
    · exact Or.inr rfl
    · exact Or.inl h0
  | _ =>
    unfold NoCleanHalt
    simp only [step]
    first
    | exact Or.inl h0
    | ((repeat' split) <;> first | exact Or.inl h0 | exact Or.inr rfl)

/-- A clean exit-0 run from a live state halted at an `.exit` with an empty call stack. -/
theorem exists_exit_of_clean_exit_zero (fetch : Nat → Option Insn) :
    ∀ (n : Nat) (s : State), s.vmError = none → s.exitCode = none →
      (executeFn fetch s n).exitCode = some 0 →
      ∃ insn, fetch (executeFn fetch s n).pc = some insn ∧ insn = .exit ∧
        (executeFn fetch s n).callStack = [] := by
  intro n
  induction n with
  | zero =>
    intro s hv he hfin
    simp [executeFn] at hfin
    rw [he] at hfin
    cases hfin
  | succ n ih =>
    intro s hv he hfin
    have hfin_orig := hfin
    by_cases hb : s.cuConsumed ≥ s.cuBudget
    · rw [executeFn_overBudget fetch s (n + 1) he hb] at hfin
      rw [he] at hfin
      cases hfin
    have hbudget : s.cuConsumed < s.cuBudget := Nat.lt_of_not_le hb
    cases hf : fetch s.pc with
    | none =>
      have hres : executeFn fetch s (n + 1) =
          { s with exitCode := some ERR_INVALID_PC, vmError := some .invalidPc } := by
        simp [executeFn, he, hb, hf]
      rw [hres] at hfin
      have hzero : ERR_INVALID_PC = 0 := Option.some.inj hfin
      exact absurd hzero (by decide)
    | some insn =>
      by_cases hch : chargeExceeds insn s = true
      · rw [executeFn_chargeExceeds fetch s n insn he hbudget hf hch] at hfin
        have hco_exit : (chargeOnly insn s).exitCode = none := by
          obtain ⟨c, hc⟩ := chargeOnly_eq insn s
          rw [hc]; exact he
        rw [hco_exit] at hfin
        cases hfin
      · have hch' : chargeExceeds insn s = false := by simpa using hch
        rw [executeFn_step fetch s n insn he hbudget hf hch'] at hfin
        cases hu : (chargeCu (step insn s)).exitCode with
        | none =>
          have hu_vm : (chargeCu (step insn s)).vmError = none := by
            rcases step_cleanOrFault insn s hv with h | ⟨e, hvm, hcode⟩
            · simpa [chargeCu] using h
            · have hc : (chargeCu (step insn s)).exitCode = some e.toSentinel := by
                simpa [chargeCu] using hcode
              rw [hc] at hu
              cases hu
          rw [executeFn_step fetch s n insn he hbudget hf hch']
          exact ih (chargeCu (step insn s)) hu_vm hu hfin
        | some c =>
          have hfin_step : executeFn fetch s (n + 1) = chargeCu (step insn s) := by
            rw [executeFn_step fetch s n insn he hbudget hf hch']
            rw [executeFn_halted fetch (chargeCu (step insn s)) n c hu]
          have hvm_step : (executeFn fetch s (n + 1)).vmError = none :=
            executeFn_vmError_none fetch s (n + 1) hv hfin_orig
          have hu_vm : (chargeCu (step insn s)).vmError = none := by
            rw [hfin_step] at hvm_step
            exact hvm_step
          have hstep_exit : (step insn s).exitCode = some c := by
            simpa [chargeCu] using hu
          have hstep_vm : (step insn s).vmError = none := by
            simpa [chargeCu] using hu_vm
          have hi_exit : insn = .exit := by
            by_cases hix : insn = .exit
            · exact hix
            · exfalso
              have hnc := step_noCleanHalt_of_ne_exit insn s he hix
              unfold NoCleanHalt at hnc
              rcases hnc with hnone | hsome
              · rw [hstep_exit] at hnone
                cases hnone
              · rw [hstep_vm] at hsome
                simp at hsome
          subst insn
          cases hcs0 : s.callStack with
          | cons frame rest =>
            exfalso
            have hstep_none : (step .exit s).exitCode = none := by
              simp [step, hcs0, he]
            rw [hstep_none] at hstep_exit
            cases hstep_exit
          | nil =>
            refine ⟨.exit, ?_, rfl, ?_⟩
            · rw [hfin_step]
              simp [chargeCu, step, hcs0, hf]
            · rw [hfin_step]
              simp [chargeCu, step, hcs0]

