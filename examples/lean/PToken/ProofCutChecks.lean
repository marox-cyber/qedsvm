import PToken.TransferSuccess

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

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

theorem abs305_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 305 none).map (fun a => a.r2)) =
        some (.inLoad .dword 88))) = true := by native_decide

theorem abs307_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 307 none).map (fun a => a.r2)) =
        some (.inLoad .byte 10512))) = true := by native_decide

theorem abs309_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 309 none).map (fun a => a.r2)) =
        some (.inLoad .dword 10592))) = true := by native_decide

theorem abs311_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 311 none).map (fun a => a.r2)) =
        some (.inLoad .byte 21016))) = true := by native_decide

theorem abs3998_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 3998 none).map (fun a => a.r3)) =
        some (.inLoad .dword 31352))) = true := by native_decide

theorem abs4000_check :
    ptokenInsns.all (fun insns =>
      decide ((((allowanceAbsMap insns).getD 4000 none).map (fun a => a.r3)) =
        some (.inLoad .byte 31360))) = true := by native_decide

theorem stop312_cuts_check :
    ptokenInsns.all (fun insns =>
      let f := Runner.fetchFromArray insns
      visitsCheck f ptNoret insns.size 198 312 [200, 305] &&
      visitsCheck f ptNoret insns.size 306 312 [307] &&
      visitsCheck f ptNoret insns.size 308 312 [309] &&
      visitsCheck f ptNoret insns.size 310 312 [311] &&
      visitsCheck f ptNoret insns.size 3991 312 [3998] &&
      visitsCheck f ptNoret insns.size 3999 312 [4000] &&
      visitsCheck f ptNoret insns.size 4001 312 []) = true := by native_decide

theorem fetch305_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 305 = some (.jne .r2 (.imm 165) 312))) = true := by
  native_decide

theorem fetch307_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 307 = some (.jne .r2 (.imm 255) 312))) = true := by
  native_decide

theorem fetch309_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 309 = some (.jne .r2 (.imm 165) 312))) = true := by
  native_decide

theorem fetch311_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 311 = some (.jeq .r2 (.imm 255) 3991))) = true := by
  native_decide

theorem fetch3998_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 3998 = some (.jlt .r3 (.imm 9) 312))) = true := by
  native_decide

theorem fetch4000_check :
    ptokenInsns.all (fun insns =>
      decide (Runner.fetchFromArray insns 4000 = some (.jne .r3 (.imm 3) 312))) = true := by
  native_decide

