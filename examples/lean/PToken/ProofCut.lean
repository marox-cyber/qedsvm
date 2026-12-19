import PToken.TransferSuccessBalance

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccessBalance
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

/-- Input offset of the instruction data length field (u64). -/
abbrev field_instruction_length : Nat := 31352

theorem inByte_eq_inU64_mod (s0 : State) (off : Nat) :
    inByte s0 off = inU64 s0 off % 256 := by
  simp only [inByte, inU64, Memory.readByWidth, Memory.readU8, Memory.readU64]
  omega

/-! ### Stop 200: excluded by the account-count guard -/

private def guard199to200 : Guard :=
  ⟨199, .jeq .r2 (.imm 3) 304, 200⟩

private theorem guard199to200_check :
    ptokenInsns.all (fun insns =>
      guardsCheck (Runner.fetchFromArray insns) ptNoret insns.size 198 200
        [guard199to200]) = true := by
  native_decide

private theorem abs199_r2_check :
    ptokenInsns.all (fun insns =>
      decide ((((ptAbsMap insns).getD 199 none).map (fun a => a.r2)) =
        some (.inLoad .byte 0))) = true := by
  native_decide

/-- No top-level run from the entrypoint reaches PC 200: the only static predecessor
    is `jeq r2, 3, 304` at 199 (falling through only when `r2 != 3`), while the checked
    abstract map pins `r2` at 199 to the account-count byte (3). -/
theorem no_reach_200 (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = []) (h1 : s0.regs.r1 = Memory.INPUT_START)
    (h10 : s0.regs.r10 = STACK_TOP) (h_account_count : inU64 s0 field_account_count = 3)
    (n : Nat) (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 200) : False := by
  let f := Runner.fetchFromArray insns
  have hcheck : guardsCheck f ptNoret insns.size 198 200 [guard199to200] = true := by
    have h := guard199to200_check
    rw [hp, Option.all_some] at h
    exact h
  have hpass := path_condition f ptNoret (ptNoret_sound insns hp) insns.size 198 200
    [guard199to200] hcheck s0 hpc hcs n hend
  obtain ⟨j, hj, hcsj, hpcj, h0j, hstep⟩ := hpass guard199to200 (by simp)
  have hstep' : (step (.jeq .r2 (.imm 3) 304) (executeFn f s0 j)).pc = 200 := by
    simpa [guard199to200] using hstep
  have hr2ne : (executeFn f s0 j).regs.get .r2 ≠ 3 := by
    intro h3
    have h304 : (step (.jeq .r2 (.imm 3) 304) (executeFn f s0 j)).pc = 304 := by
      simp only [step]
      rw [if_pos (by simpa using h3)]
    rw [hstep'] at h304
    cases h304
  have hinit : Concrete s0 ptInit s0 := ptInit_concrete s0 h1 h10
  have habs : absCheck f ptNoret (ptAbsMap insns) 198 ptInit = true := by
    have h := absOk
    rw [hp, Option.all_some] at h
    exact h
  obtain ⟨a, ha, hcon⟩ := abs_sound f ptNoret (ptNoret_sound insns hp) (ptAbsMap insns)
    198 ptInit habs s0 hpc hcs hinit j hcsj
  have ha199 : (ptAbsMap insns).getD 199 none = some a := by
    simpa [f, hpcj] using ha
  have h199 := abs199_r2_check
  rw [hp, Option.all_some] at h199
  simp only [decide_eq_true_eq] at h199
  rw [ha199] at h199
  have ha_r2 : a.r2 = .inLoad .byte 0 := by simpa using h199
  have hden := hcon.1 .r2
  simp only [AState.get, ha_r2, AVal.denote] at hden
  have hval : (executeFn f s0 j).regs.get .r2 = 3 := by
    rw [hden]
    change inByte s0 field_account_count = 3
    rw [inByte_eq_inU64_mod s0 field_account_count, h_account_count]
  exact hr2ne hval

/-! ### Stop 312: the instruction-length, discriminator and duplicate checks pull away -/

private theorem abs305_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 305 none).map (fun a => a.r2)) =
        some (.inLoad .dword 88))) = true := by native_decide

private theorem abs307_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 307 none).map (fun a => a.r2)) =
        some (.inLoad .byte 10512))) = true := by native_decide

private theorem abs309_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 309 none).map (fun a => a.r2)) =
        some (.inLoad .dword 10592))) = true := by native_decide

private theorem abs311_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 311 none).map (fun a => a.r2)) =
        some (.inLoad .byte 21016))) = true := by native_decide

private theorem abs3998_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 3998 none).map (fun a => a.r3)) =
        some (.inLoad .dword 31352))) = true := by native_decide

private theorem abs4000_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 4000 none).map (fun a => a.r3)) =
        some (.inLoad .byte 31360))) = true := by native_decide

private theorem stop312_cuts_check :
    ptokenInsns.all (fun insns =>
      let f := Runner.fetchFromArray insns
      visitsCheck f ptNoret insns.size 198 312 [200, 305] &&
      visitsCheck f ptNoret insns.size 306 312 [307] &&
      visitsCheck f ptNoret insns.size 308 312 [309] &&
      visitsCheck f ptNoret insns.size 310 312 [311] &&
      visitsCheck f ptNoret insns.size 3991 312 [3998] &&
      visitsCheck f ptNoret insns.size 3999 312 [4000] &&
      visitsCheck f ptNoret insns.size 4001 312 []) = true := by native_decide

private theorem fetch305_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 305 = some (.jne .r2 (.imm 165) 312))) = true := by
  native_decide

private theorem fetch307_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 307 = some (.jne .r2 (.imm 255) 312))) = true := by
  native_decide

private theorem fetch309_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 309 = some (.jne .r2 (.imm 165) 312))) = true := by
  native_decide

private theorem fetch311_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 311 = some (.jeq .r2 (.imm 255) 3991))) = true := by
  native_decide

private theorem fetch3998_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 3998 = some (.jlt .r3 (.imm 9) 312))) = true := by
  native_decide

private theorem fetch4000_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 4000 = some (.jne .r3 (.imm 3) 312))) = true := by
  native_decide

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

private theorem guard_step_continue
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

private theorem reg_value_of_pin (insns : Array Insn) (hp : ptokenInsns = some insns)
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

private theorem visit_next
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

theorem no_reach_312 (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (h_account_count : inU64 s0 field_account_count = 3)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_instruction_length : inU64 s0 field_instruction_length = 9)
    (h_discriminator : inByte s0 field_instruction_discriminator = 3)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 312) : False := by
  let f := Runner.fetchFromArray insns
  have hcuts := stop312_cuts_check
  rw [hp, Option.all_some] at hcuts
  simp only [Bool.and_eq_true] at hcuts
  rcases hcuts with ⟨⟨⟨⟨⟨⟨hchk198, hchk306⟩, hchk308⟩, hchk310⟩, hchk3991⟩, hchk3999⟩, hchk4001⟩
  obtain ⟨j, -, hcsj, hmemj, h0j, hcontj⟩ :=
    visits_one_of f ptNoret (ptNoret_sound insns hp) insns.size 198 312 [200, 305]
      hchk198 s0 hpc hcs n hend
  let w := executeFn f s0 j
  have hpcw_mem : w.pc = 200 ∨ w.pc = 305 := by simpa using hmemj
  have hcontw : (executeFn f w (n - j)).callStack = [] ∧
      (executeFn f w (n - j)).pc = 312 := by
    have h := hend; rw [hcontj] at h; exact h
  rcases hpcw_mem with h200 | h305
  · exact no_reach_200 insns hp s0 hpc hcs h1 h10 h_account_count j
      ⟨by simpa [w] using hcsj, by simpa [w] using h200⟩
  -- 305 -> 306 -> visit 307
  have hpin305 : ((allowanceAbsMap insns).getD 305 none).map (fun a => a.r2) =
      some (.inLoad .dword 88) := by
    have h := abs305_check; rw [hp, Option.all_some] at h
    simpa using h
  have hval305 : w.regs.get .r2 = Memory.readByWidth s0.mem (Memory.INPUT_START + 88) .dword :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl j w rfl 305
      (by simpa [w] using h305) (by simpa [w] using hcsj) .r2 .dword 88 (by simpa [AState.get] using hpin305)
  have hval305' : w.regs.r2 = 165 := by
    have h := hval305
    simp only [RegFile.get] at h
    rw [h]
    exact h_source_len
  have hsteppc305 : (step (.jne .r2 (.imm 165) 312) w).pc = 306 := by
    simp only [step]
    have hcond : ¬ (w.regs.get .r2 ≠ resolveSrc w.regs (.imm 165)) := by
      simp [hval305']
    rw [if_neg hcond]
    simp [h305]
  have hfetch305 : f 305 = some (.jne .r2 (.imm 165) 312) := by
    have h := fetch305_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨J1, w1, m1, hw1, hpw1, hcs1, h01, hcont1⟩ :=
    visit_next insns hp s0 f rfl j w (n - j) 305 306 307 (.jne .r2 (.imm 165) 312)
      (by decide) rfl (by simpa [w] using h305) (by simpa [w] using hcsj) hcontw hfetch305
      hsteppc305 (by simpa [step, w] using h0j) (by simpa [step, w] using hcsj) hchk306
  -- 307 -> 308 -> visit 309
  have hpin307 : ((allowanceAbsMap insns).getD 307 none).map (fun a => a.r2) =
      some (.inLoad .byte 10512) := by
   have h := abs307_check; rw [hp, Option.all_some] at h; simpa using h
  have hval307 : w1.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 10512) .byte :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl J1 w1 hw1 307
      hpw1 hcs1 .r2 .byte 10512 (by simpa [AState.get] using hpin307)
  have hval307' : w1.regs.r2 = 255 := by
    have h := hval307
    simp only [RegFile.get] at h
    rw [h]
    exact h_destination_dup
  have hsteppc307 : (step (.jne .r2 (.imm 255) 312) w1).pc = 308 := by
    simp only [step]
    have hcond : ¬ (w1.regs.get .r2 ≠ resolveSrc w1.regs (.imm 255)) := by
      simp [hval307']
    rw [if_neg hcond]
    simp [hpw1]
  have hfetch307 : f 307 = some (.jne .r2 (.imm 255) 312) := by
    have h := fetch307_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨J2, w2, m2, hw2, hpw2, hcs2, h02, hcont2⟩ :=
    visit_next insns hp s0 f rfl J1 w1 m1 307 308 309 (.jne .r2 (.imm 255) 312)
      (by decide) hw1 hpw1 hcs1 hcont1 hfetch307 hsteppc307
      (by simp [step, h01]) (by simp [step, hcs1]) hchk308
  -- 309 -> 310 -> visit 311
  have hpin309 : ((allowanceAbsMap insns).getD 309 none).map (fun a => a.r2) =
      some (.inLoad .dword 10592) := by
    have h := abs309_check; rw [hp, Option.all_some] at h; simpa using h
  have hval309 : w2.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 10592) .dword :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl J2 w2 hw2 309
      hpw2 hcs2 .r2 .dword 10592 (by simpa [AState.get] using hpin309)
  have hval309' : w2.regs.r2 = 165 := by
    have h := hval309
    simp only [RegFile.get] at h
    rw [h]
    exact h_destination_len
  have hsteppc309 : (step (.jne .r2 (.imm 165) 312) w2).pc = 310 := by
    simp only [step]
    have hcond : ¬ (w2.regs.get .r2 ≠ resolveSrc w2.regs (.imm 165)) := by
      simp [hval309']
    rw [if_neg hcond]
    simp [hpw2]
  have hfetch309 : f 309 = some (.jne .r2 (.imm 165) 312) := by
    have h := fetch309_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨J3, w3, m3, hw3, hpw3, hcs3, h03, hcont3⟩ :=
    visit_next insns hp s0 f rfl J2 w2 m2 309 310 311 (.jne .r2 (.imm 165) 312)
      (by decide) hw2 hpw2 hcs2 hcont2 hfetch309 hsteppc309
      (by simp [step, h02]) (by simp [step, hcs2]) hchk310
  -- 311 -> 3991 -> visit 3998
  have hpin311 : ((allowanceAbsMap insns).getD 311 none).map (fun a => a.r2) =
      some (.inLoad .byte 21016) := by
    have h := abs311_check; rw [hp, Option.all_some] at h; simpa using h
  have hval311 : w3.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 21016) .byte :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl J3 w3 hw3 311
      hpw3 hcs3 .r2 .byte 21016 (by simpa [AState.get] using hpin311)
  have hval311' : w3.regs.r2 = 255 := by
    have h := hval311
    simp only [RegFile.get] at h
    rw [h]
    exact h_authority_dup
  have hsteppc311 : (step (.jeq .r2 (.imm 255) 3991) w3).pc = 3991 := by
    simp only [step]
    have hcond : w3.regs.get .r2 = resolveSrc w3.regs (.imm 255) := by
      simp [hval311']
    rw [if_pos hcond]
  have hfetch311 : f 311 = some (.jeq .r2 (.imm 255) 3991) := by
    have h := fetch311_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨J4, w4, m4, hw4, hpw4, hcs4, h04, hcont4⟩ :=
    visit_next insns hp s0 f rfl J3 w3 m3 311 3991 3998 (.jeq .r2 (.imm 255) 3991)
      (by decide) hw3 hpw3 hcs3 hcont3 hfetch311 hsteppc311
      (by simp [step, h03]) (by simp [step, hcs3]) hchk3991
  -- 3998 -> 3999 -> visit 4000
  have hpin3998 : ((allowanceAbsMap insns).getD 3998 none).map (fun a => a.r3) =
      some (.inLoad .dword 31352) := by
    have h := abs3998_check; rw [hp, Option.all_some] at h; simpa using h
  have hval3998 : w4.regs.get .r3 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 31352) .dword :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl J4 w4 hw4 3998
      hpw4 hcs4 .r3 .dword 31352 (by simpa [AState.get] using hpin3998)
  have hval3998' : w4.regs.r3 = 9 := by
    have h := hval3998
    simp only [RegFile.get] at h
    have hlen : Memory.readByWidth s0.mem (Memory.INPUT_START + 31352) .dword = 9 := by
      simpa [inU64, field_instruction_length] using h_instruction_length
    rw [h]
    exact hlen
  have hsteppc3998 : (step (.jlt .r3 (.imm 9) 312) w4).pc = 3999 := by
    simp only [step]
    have hcond : ¬ (w4.regs.get .r3 < resolveSrc w4.regs (.imm 9)) := by
      simp [hval3998']
    rw [if_neg hcond]
    simp [hpw4]
  have hfetch3998 : f 3998 = some (.jlt .r3 (.imm 9) 312) := by
    have h := fetch3998_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨J5, w5, m5, hw5, hpw5, hcs5, h05, hcont5⟩ :=
    visit_next insns hp s0 f rfl J4 w4 m4 3998 3999 4000 (.jlt .r3 (.imm 9) 312)
      (by decide) hw4 hpw4 hcs4 hcont4 hfetch3998 hsteppc3998
      (by simp [step, h04]) (by simp [step, hcs4]) hchk3999
  -- 4000 -> 4001, which cannot statically reach 312
  have hpin4000 : ((allowanceAbsMap insns).getD 4000 none).map (fun a => a.r3) =
      some (.inLoad .byte 31360) := by
    have h := abs4000_check; rw [hp, Option.all_some] at h; simpa using h
  have hval4000 : w5.regs.get .r3 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 31360) .byte :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f rfl J5 w5 hw5 4000
     hpw5 hcs5 .r3 .byte 31360 (by simpa [AState.get] using hpin4000)
  have hval4000' : w5.regs.r3 = 3 := by
    have h := hval4000
    simp only [RegFile.get] at h
    rw [h]
    exact h_discriminator
  have hsteppc4000 : (step (.jne .r3 (.imm 3) 312) w5).pc = 4001 := by
    simp only [step]
    have hcond : ¬ (w5.regs.get .r3 ≠ resolveSrc w5.regs (.imm 3)) := by
      simp [hval4000']
    rw [if_neg hcond]
    simp [hpw5]
  have hfetch4000 : f 4000 = some (.jne .r3 (.imm 3) 312) := by
    have h := fetch4000_check; rw [hp, Option.all_some] at h
    simpa [f, decide_eq_true_eq] using h
  obtain ⟨m6, v6, hm6, -, hcsv6, h0v6, hpv6, hcontv61, hcontv62, hrew6⟩ :=
    guard_step_continue f s0 J5 w5 hw5 m5 4000 4001 (.jne .r3 (.imm 3) 312)
      (by decide) hpw5 hcs5 hcont5 hfetch4000 hsteppc4000
      (by simp [step, h05]) (by simp [step, hcs5])
  obtain ⟨j6, -, -, hmem6, -, -⟩ :=
    visits_one_of f ptNoret (ptNoret_sound insns hp) insns.size 4001 312 [] hchk4001
      v6 hpv6 hcsv6 m6 ⟨hcontv61, hcontv62⟩
  simp at hmem6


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


/-! ### Stop 4725: the "not authorized / insufficient allowance" path never halts cleanly -/

/-- Static check: from PC 4725, no `.exit` instruction is reachable. -/
private theorem pc4725_no_exit_check :
    ptokenInsns.all (fun insns =>
      let f := Runner.fetchFromArray insns
      let R := reachAvoid f ptNoret insns.size 4725 (fun _ => false)
      closedCheck f ptNoret R (fun _ => false) &&
      R.getD 4725 false &&
      (List.range insns.size).all fun p =>
        !(R.getD p false) || match f p with | some .exit => false | _ => true) = true := by
  native_decide

/-- From PC 4725, no top-level run produces a clean exit 0. -/
theorem ptoken_4725_no_clean_exit_zero (insns : Array Insn) (hp : ptokenInsns = some insns) (sj : State)
    (h4725 : sj.pc = 4725) (hcsj : sj.callStack = []) (h0j : sj.exitCode = none)
    (n : Nat) (hexit_j : (executeFn (Runner.fetchFromArray insns) sj n).exitCode = some 0)
    (hvm_j : (executeFn (Runner.fetchFromArray insns) sj n).vmError = none) : False := by
  let f := Runner.fetchFromArray insns
  have hvm_sj : sj.vmError = none := by
    by_contra hne
    have hsome : Exists fun e => sj.vmError = some e := by
      cases hv : sj.vmError with
      | none => exact absurd hv hne
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hsome
    have hmono : (executeFn f sj n).vmError ≠ none := by
      induction n generalizing sj with
      | zero => simp [executeFn]; rw [he]; exact Option.some_ne_none _
      | succ n ih =>
        cases hec : sj.exitCode with
        | some c =>
          simp [executeFn, hec]
          rw [he]; exact Option.some_ne_none _
        | none =>
          by_cases hb : sj.cuConsumed ≥ sj.cuBudget
          · simp [executeFn, hec, hb]
            rw [he]; exact Option.some_ne_none _
          · cases hf : f sj.pc with
            | none =>
              simp [executeFn, hec, hb, hf]
              exact Option.some_ne_none _
            | some insn =>
              by_cases hch : chargeExceeds insn sj = true
              · simp [executeFn, hec, hb, hf, hch]
                exact Option.some_ne_none _
              · have hch' : chargeExceeds insn sj = false := by simpa using hch
                simp [executeFn, hec, hb, hf, hch']
                exact ih (chargeCu (step insn sj))
    exact absurd hvm_j (by rw [hmono]; exact Option.ne_none_iff_isSome.mpr (by simp))
  have hexit_insn := exists_exit_of_clean_exit_zero f n sj hvm_sj h0j hexit_j
  obtain ⟨insn, hf_exit, hi_exit, hcs_final⟩ := hexit_insn
  let R := reachAvoid f ptNoret insns.size 4725 (fun _ => false)
  have hR0 : R.getD sj.pc false = true := by
    rw [h4725]
    have h := pc4725_no_exit_check
    rw [hp, Option.all_some] at h
    simp only [Bool.and_eq_true] at h
    exact h.2.1
  have hcc : closedCheck f ptNoret R (fun _ => false) = true := by
    have h := pc4725_no_exit_check
    rw [hp, Option.all_some] at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hRn : R.getD (executeFn f sj n).pc false = true := by
    apply never_leaves f ptNoret (ptNoret_sound insns hp) (fun pc => R.getD pc false) hcc
      sj hR0 hcsj n hcs_final
  have hp_lt : (executeFn f sj n).pc < insns.size := by
    by_cases hlt : (executeFn f sj n).pc < insns.size
    · exact hlt
    · exfalso
      have hnone : f (executeFn f sj n).pc = none := by
        change (if h : (executeFn f sj n).pc < insns.size then
          some (insns[(executeFn f sj n).pc]'h) else none) = none
        rw [dif_neg hlt]
      rw [hnone] at hf_exit
      cases hf_exit
  have hcheck := pc4725_no_exit_check
  rw [hp, Option.all_some] at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have hmem := List.mem_range.mpr hp_lt
  have hcond := List.all_eq_true.mp hcheck.2.2 (executeFn f sj n).pc hmem
  simp only [hRn, Bool.not_true, Bool.false_or] at hcond
  rw [hf_exit, hi_exit] at hcond
  cases hcond


end Examples.PTokenTransferProof
