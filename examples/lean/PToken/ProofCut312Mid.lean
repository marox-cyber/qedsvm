import PToken.ProofCutChecks
import PToken.ProofCutHelpers

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

theorem stop312_to_4000 (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_instruction_length : inU64 s0 field_instruction_length = 9)
    (f : Nat → Option Insn) (hf : f = Runner.fetchFromArray insns)
    (J1 : Nat) (w1 : State) (m1 : Nat)
    (hw1 : w1 = executeFn f s0 J1) (hpw1 : w1.pc = 307) (hcs1 : w1.callStack = [])
    (h01 : w1.exitCode = none)
    (hcont1 : (executeFn f w1 m1).callStack = [] ∧ (executeFn f w1 m1).pc = 312) :
    ∃ (J5 : Nat) (w5 : State) (m5 : Nat),
      w5 = executeFn f s0 J5 ∧ w5.pc = 4000 ∧ w5.callStack = [] ∧
      w5.exitCode = none ∧
      (executeFn f w5 m5).callStack = [] ∧ (executeFn f w5 m5).pc = 312 := by
  have hcuts := stop312_cuts_check
  rw [hp, Option.all_some] at hcuts
  simp only [Bool.and_eq_true] at hcuts
  rcases hcuts with ⟨⟨⟨⟨⟨⟨_, _⟩, hchk308⟩, hchk310⟩, hchk3991⟩, hchk3999⟩, _⟩
  -- 307 -> 308 -> visit 309
  have hpin307 : ((allowanceAbsMap insns).getD 307 none).map (fun a => a.r2) =
      some (.inLoad .byte 10512) := by
    have h := abs307_check; rw [hp, Option.all_some] at h; simpa using h
  have hval307 : w1.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 10512) .byte :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f hf J1 w1 hw1 307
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
    simpa [hf, decide_eq_true_eq] using h
  obtain ⟨J2, w2, m2, hw2, hpw2, hcs2, h02, hcont2⟩ :=
    visit_next insns hp s0 f hf J1 w1 m1 307 308 309 (.jne .r2 (.imm 255) 312)
      (by decide) hw1 hpw1 hcs1 hcont1 hfetch307 hsteppc307
      (by simp [step, h01]) (by simp [step, hcs1]) (by simpa [hf] using hchk308)
  -- 309 -> 310 -> visit 311
  have hpin309 : ((allowanceAbsMap insns).getD 309 none).map (fun a => a.r2) =
      some (.inLoad .dword 10592) := by
    have h := abs309_check; rw [hp, Option.all_some] at h; simpa using h
  have hval309 : w2.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 10592) .dword :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f hf J2 w2 hw2 309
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
    simpa [hf, decide_eq_true_eq] using h
  obtain ⟨J3, w3, m3, hw3, hpw3, hcs3, h03, hcont3⟩ :=
    visit_next insns hp s0 f hf J2 w2 m2 309 310 311 (.jne .r2 (.imm 165) 312)
      (by decide) hw2 hpw2 hcs2 hcont2 hfetch309 hsteppc309
      (by simp [step, h02]) (by simp [step, hcs2]) (by simpa [hf] using hchk310)
  -- 311 -> 3991 -> visit 3998
  have hpin311 : ((allowanceAbsMap insns).getD 311 none).map (fun a => a.r2) =
      some (.inLoad .byte 21016) := by
    have h := abs311_check; rw [hp, Option.all_some] at h; simpa using h
  have hval311 : w3.regs.get .r2 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 21016) .byte :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f hf J3 w3 hw3 311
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
    simpa [hf, decide_eq_true_eq] using h
  obtain ⟨J4, w4, m4, hw4, hpw4, hcs4, h04, hcont4⟩ :=
    visit_next insns hp s0 f hf J3 w3 m3 311 3991 3998 (.jeq .r2 (.imm 255) 3991)
      (by decide) hw3 hpw3 hcs3 hcont3 hfetch311 hsteppc311
      (by simp [step, h03]) (by simp [step, hcs3]) (by simpa [hf] using hchk3991)
  -- 3998 -> 3999 -> visit 4000
  have hpin3998 : ((allowanceAbsMap insns).getD 3998 none).map (fun a => a.r3) =
      some (.inLoad .dword 31352) := by
    have h := abs3998_check; rw [hp, Option.all_some] at h; simpa using h
  have hval3998 : w4.regs.get .r3 =
      Memory.readByWidth s0.mem (Memory.INPUT_START + 31352) .dword :=
    reg_value_of_pin insns hp s0 hpc hcs h1 h10 h_authority_nodata f hf J4 w4 hw4 3998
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
    simpa [hf, decide_eq_true_eq] using h
  obtain ⟨J5, w5, m5, hw5, hpw5, hcs5, h05, hcont5⟩ :=
    visit_next insns hp s0 f hf J4 w4 m4 3998 3999 4000 (.jlt .r3 (.imm 9) 312)
      (by decide) hw4 hpw4 hcs4 hcont4 hfetch3998 hsteppc3998
      (by simp [step, h04]) (by simp [step, hcs4]) (by simpa [hf] using hchk3999)
  exact ⟨J5, w5, m5, hw5, hpw5, hcs5, h05, hcont5⟩

end Examples.PTokenTransferProof
