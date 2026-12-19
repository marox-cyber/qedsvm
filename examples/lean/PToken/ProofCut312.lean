import PToken.ProofCut312First
import PToken.ProofCut312Mid

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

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
  obtain ⟨J1, w1, m1, hw1, hpw1, hcs1, h01, hcont1⟩ :=
    stop312_to_307 insns hp s0 hpc hcs h1 h10 h_account_count h_source_len
      h_authority_nodata n hend
  obtain ⟨J5, w5, m5, hw5, hpw5, hcs5, h05, hcont5⟩ :=
    stop312_to_4000 insns hp s0 hpc hcs h1 h10 h_destination_dup h_destination_len
      h_authority_dup h_authority_nodata h_instruction_length f rfl J1 w1 m1
      hw1 hpw1 hcs1 h01 hcont1
  have hcuts := stop312_cuts_check
  rw [hp, Option.all_some] at hcuts
  simp only [Bool.and_eq_true] at hcuts
  rcases hcuts with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hchk4001⟩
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

end Examples.PTokenTransferProof
