import PToken.ProofCut312

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

/-! ### Every statically reachable `exit` is the shared exit at PC 3542 -/

private def exitReachCheckOn (insns : Array Insn) : Bool :=
  let f := Runner.fetchFromArray insns
  let R := reachAvoid f ptNoret insns.size 198 (fun _ => false)
  closedCheck f ptNoret R (fun _ => false) && R.getD 198 false &&
    (List.range insns.size).all fun p =>
      !(R.getD p false) ||
      match f p with
      | some .exit => decide (p = 3542)
      | _ => true

private theorem exitReachCheck_ok :
    ptokenInsns.all exitReachCheckOn = true := by native_decide

/-- A top-level run from the entrypoint whose current PC fetches `.exit` is at the
    program's single top-level exit PC 3542. Static reachability from 198 contains no
    other `.exit` instruction. -/
theorem top_level_exit_pc_3542 (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (hpc : s0.pc = 198) (hcs : s0.callStack = []) (n : Nat)
    (hcs_n : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [])
    (hexit : ∃ insn, Runner.fetchFromArray insns (executeFn (Runner.fetchFromArray insns) s0 n).pc =
      some insn ∧ insn = .exit) :
    (executeFn (Runner.fetchFromArray insns) s0 n).pc = 3542 := by
  let f := Runner.fetchFromArray insns
  let R := reachAvoid f ptNoret insns.size 198 (fun _ => false)
  have h := exitReachCheck_ok
  rw [hp, Option.all_some] at h
  simp only [exitReachCheckOn, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hclosed, h198⟩, hall⟩ := h
  have hcc : ClosedExcept f ptNoret (fun pc => R.getD pc false) (fun _ => false) :=
    closedExcept_of_check f ptNoret R (fun _ => false) hclosed
  have hR0 : R.getD s0.pc false = true := by rw [hpc]; simpa using h198
  have hRn : R.getD (executeFn f s0 n).pc false = true :=
    never_leaves f ptNoret (ptNoret_sound insns hp) (fun pc => R.getD pc false) hcc
      s0 hR0 hcs n hcs_n
  obtain ⟨insn, hf, hi⟩ := hexit
  have hp_lt : (executeFn f s0 n).pc < insns.size := by
    by_cases hlt : (executeFn f s0 n).pc < insns.size
    · exact hlt
    · exfalso
      have hnone : f (executeFn f s0 n).pc = none := by
        change (if h : (executeFn f s0 n).pc < insns.size then
          some (insns[(executeFn f s0 n).pc]'h) else none) = none
        rw [dif_neg hlt]
      have hf' : f (executeFn f s0 n).pc = some insn := hf
      rw [hnone] at hf'
      cases hf'
  have hRget : (reachAvoid (Runner.fetchFromArray insns) ptNoret insns.size 198 (fun _ => false)).getD
      (executeFn f s0 n).pc false = true := by
    simpa [R, f] using hRn
  have hcond := hall (executeFn f s0 n).pc (List.mem_range.mpr hp_lt)
  rw [hf, hi] at hcond
  simp only [hRget, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcond
  exact hcond

/-! ### Static cut to the shared success exit and the remaining stops -/

def cutStops : List Nat := [4825, 4832, 5250, 200, 312, 4725]

private theorem cutStops_check :
    ptokenInsns.all (fun insns =>
      visitsCheck (Runner.fetchFromArray insns) ptNoret insns.size 198 3542 cutStops) = true := by
  native_decide

/-- Every top-level run from the entrypoint that reaches PC 3542 first visits, running at
    top level, one of {4825, 4832, 5250, 200, 312, 4725}. -/
theorem reaches3542_visits_cut (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (hpc : s0.pc = 198) (hcs : s0.callStack = []) (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 3542) :
    ∃ j, j ≤ n ∧ (executeFn (Runner.fetchFromArray insns) s0 j).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 j).pc ∈ cutStops ∧
      (executeFn (Runner.fetchFromArray insns) s0 j).exitCode = none ∧
      executeFn (Runner.fetchFromArray insns) s0 n =
        executeFn (Runner.fetchFromArray insns) (executeFn (Runner.fetchFromArray insns) s0 j) (n - j) := by
  have hcheck : visitsCheck (Runner.fetchFromArray insns) ptNoret insns.size 198 3542 cutStops = true := by
    have h := cutStops_check
    rw [hp, Option.all_some] at h
    exact h
  exact visits_one_of _ ptNoret (ptNoret_sound insns hp) insns.size 198 3542 cutStops
    hcheck s0 hpc hcs n hend

end Examples.PTokenTransferProof
