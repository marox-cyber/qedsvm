import PToken.ProofCutChecks

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

/-- A run that stands at target `e` after `m` steps from `w`, with `w.pc ≠ e`, peels one
    running instruction step. -/
private theorem peel_of_reach (f : Nat → Option Insn) (w : State) (m e : Nat)
    (hpcne : w.pc ≠ e)
    (hend : (executeFn f w m).callStack = [] ∧ (executeFn f w m).pc = e) :
    ∃ (m' : Nat) (insn : Insn), m = m' + 1 ∧ w.exitCode = none ∧
      w.cuConsumed < w.cuBudget ∧ f w.pc = some insn ∧
      chargeExceeds insn w = false ∧
      executeFn f w (m' + 1) = executeFn f (chargeCu (step insn w)) m' := by
  cases m with
  | zero =>
    rw [executeFn_zero] at hend
    exact absurd hend.2 hpcne
  | succ m' =>
    cases hec : w.exitCode with
    | some c =>
      rw [executeFn_halted f w (m' + 1) c hec] at hend
      exact absurd hend.2 hpcne
    | none =>
      by_cases hover : w.cuConsumed ≥ w.cuBudget
      · rw [executeFn_overBudget f w (m' + 1) hec hover] at hend
        exact absurd hend.2 hpcne
      have hbudget : w.cuConsumed < w.cuBudget := Nat.lt_of_not_le hover
      cases hf : f w.pc with
      | none =>
        have hbad : executeFn f w (m' + 1) =
            { w with exitCode := some ERR_INVALID_PC, vmError := some .invalidPc } := by
          simp [executeFn, hec, hf, Nat.not_le.mpr hbudget]
        rw [hbad] at hend
        exact absurd hend.2 hpcne
      | some insn =>
        by_cases hch : chargeExceeds insn w = true
        · rw [executeFn_chargeExceeds f w m' insn hec hbudget hf hch] at hend
          obtain ⟨c, hc⟩ := chargeOnly_eq insn w
          rw [hc] at hend
          exact absurd hend.2 hpcne
        have hch' : chargeExceeds insn w = false := by simpa using hch
        refine ⟨m', insn, rfl, rfl, hbudget, rfl, hch', ?_⟩
        rw [executeFn_step f w m' insn hec hbudget hf hch']

theorem guard_step_continue
    (f : Nat → Option Insn) (s0 : State) (J : Nat) (w : State)
    (hw : w = executeFn f s0 J) (m p q : Nat) (insn : Insn)
    (hnep : p ≠ 312) (hpc : w.pc = p) (hcs : w.callStack = [])
    (hcont : (executeFn f w m).callStack = [] ∧ (executeFn f w m).pc = 312)
    (hfetch : f p = some insn)
    (hsteppc : (step insn w).pc = q)
    (hstepexit : (step insn w).exitCode = none)
    (hstepcs : (step insn w).callStack = []) :
    ∃ (m' : Nat) (v : State), m = m' + 1 ∧
      v = executeFn f s0 (J + 1) ∧ v.callStack = [] ∧ v.exitCode = none ∧ v.pc = q ∧
      (executeFn f v m').callStack = [] ∧ (executeFn f v m').pc = 312 ∧
      executeFn f w m = executeFn f v m' := by
  have hpcne : w.pc ≠ 312 := by
    intro h; rw [hpc] at h; exact hnep h
  obtain ⟨m', insn', hm, h0, hbudget, hfetchw, hcharge, hrew⟩ :=
    peel_of_reach f w m 312 hpcne hcont
  have hfw : f w.pc = some insn := by rw [hpc]; exact hfetch
  have hinsn : insn' = insn := by
    rw [hfw] at hfetchw
    exact (Option.some.inj hfetchw).symm
  subst insn'
  let v := chargeCu (step insn w)
  have hvJ : v = executeFn f s0 (J + 1) := by
    have hcomp : executeFn f s0 (J + 1) = executeFn f (executeFn f s0 J) 1 := by
      simpa using executeFn_compose f s0 J 1
    rw [hcomp, ← hw]
    have hst := executeFn_step f w 0 insn h0 hbudget hfw hcharge
    rw [hst, executeFn_zero]
  have hvcs : v.callStack = [] := by simpa [v] using hstepcs
  have hvex : v.exitCode = none := by simpa [v] using hstepexit
  have hvpc : v.pc = q := by simpa [v] using hsteppc
  have hcontv : (executeFn f v m').callStack = [] ∧ (executeFn f v m').pc = 312 := by
    have h := hcont
    rw [hm, hrew] at h
    exact h
  refine ⟨m', v, hm, hvJ, hvcs, hvex, hvpc, hcontv.1, hcontv.2, ?_⟩
  rw [hm]
  exact hrew

theorem reg_value_of_pin (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (hnd : authorityNoData s0) (f : Nat → Option Insn)
    (hf : f = Runner.fetchFromArray insns) (J : Nat) (w : State)
    (hw : w = executeFn f s0 J) (p : Nat) (hpcw : w.pc = p) (hcsw : w.callStack = [])
    (r : Reg) (wd : Width) (off : Nat)
    (hpin : ((allowanceAbsMap insns).getD p none).map (fun a => a.get r) =
      some (.inLoad wd off)) :
    w.regs.get r = Memory.readByWidth s0.mem (Memory.INPUT_START + off) wd := by
  have hcs_exe : (executeFn f s0 J).callStack = [] := by simpa [hw] using hcsw
  have hcs_fetch : (executeFn (Runner.fetchFromArray insns) s0 J).callStack = [] := by
    simpa [hf] using hcs_exe
  obtain ⟨a, ha, hcon⟩ := allowance_sound insns hp s0 hpc hcs h1 h10 hnd J hcs_fetch
  have hpc_exe : (executeFn f s0 J).pc = p := by simpa [hw] using hpcw
  have hpc_fetch : (executeFn (Runner.fetchFromArray insns) s0 J).pc = p := by
    simpa [hf] using hpc_exe
  have hmap : (allowanceAbsMap insns).getD p none = some a := by simpa [hpc_fetch] using ha
  rw [hmap] at hpin
  have har : a.get r = .inLoad wd off := by simpa using hpin
  have hd := hcon.1 r
  simp only [har, AVal.denote] at hd
  rw [hw]
  simpa [hf] using hd

theorem visit_next
    (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (f : Nat → Option Insn)
    (hf : f = Runner.fetchFromArray insns)
    (J : Nat) (w : State) (m p q next : Nat) (insn : Insn)
    (hnep : p ≠ 312)
    (hw : w = executeFn f s0 J) (hpcw : w.pc = p) (hcsw : w.callStack = [])
    (hcont : (executeFn f w m).callStack = [] ∧ (executeFn f w m).pc = 312)
    (hfetch : f p = some insn)
    (hsteppc : (step insn w).pc = q)
    (hstepexit : (step insn w).exitCode = none)
    (hstepcs : (step insn w).callStack = [])
    (hcut : visitsCheck f ptNoret insns.size q 312 [next] = true) :
    ∃ (J' : Nat) (w' : State) (m' : Nat),
      w' = executeFn f s0 J' ∧ w'.pc = next ∧ w'.callStack = [] ∧
      w'.exitCode = none ∧
      (executeFn f w' m').callStack = [] ∧ (executeFn f w' m').pc = 312 := by
  have hcut' : visitsCheck f ptNoret insns.size q 312 [next] = true := by
    simpa [hf] using hcut
  have hpt : ∀ t, ptNoret t = true → NoReturn f t := by
    intro t ht
    simpa [hf] using ptNoret_sound insns hp t ht
  obtain ⟨m1, v, hm, hvJ, hcsv, h0v, hpv, hcontv1, hcontv2, hrew⟩ :=
    guard_step_continue f s0 J w hw m p q insn hnep hpcw hcsw hcont hfetch
      hsteppc hstepexit hstepcs
  obtain ⟨j1, -, hcs1, hmem1, h01, hcont1⟩ :=
    visits_one_of f ptNoret hpt insns.size q 312 [next] hcut'
      v hpv hcsv m1 ⟨hcontv1, hcontv2⟩
  have hpnext : (executeFn f v j1).pc = next := by simpa using hmem1
  let w' := executeFn f v j1
  let J' := (J + 1) + j1
  have hw' : w' = executeFn f s0 J' := by
    calc w' = executeFn f v j1 := rfl
      _ = executeFn f (executeFn f s0 (J + 1)) j1 := by rw [hvJ]
      _ = executeFn f s0 ((J + 1) + j1) := (executeFn_compose f s0 (J + 1) j1).symm
  have hcontw : (executeFn f w' (m1 - j1)).callStack = [] ∧
      (executeFn f w' (m1 - j1)).pc = 312 := by
    have h : (executeFn f v m1).callStack = [] ∧ (executeFn f v m1).pc = 312 :=
      ⟨hcontv1, hcontv2⟩
    rw [hcont1] at h
    exact h
  refine ⟨J', w', m1 - j1, hw', hpnext, hcs1, h01, hcontw.1, hcontw.2⟩

