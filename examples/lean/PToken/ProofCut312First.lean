import PToken.ProofCutChecks
import PToken.ProofCutHelpers

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

theorem stop312_to_307 (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (h_account_count : inU64 s0 field_account_count = 3)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 312) :
    ∃ (J : Nat) (w : State) (m : Nat),
      w = executeFn (Runner.fetchFromArray insns) s0 J ∧ w.pc = 307 ∧
      w.callStack = [] ∧ w.exitCode = none ∧
      (executeFn (Runner.fetchFromArray insns) w m).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) w m).pc = 312 := by
  let f := Runner.fetchFromArray insns
  have hcuts := stop312_cuts_check
  rw [hp, Option.all_some] at hcuts
  simp only [Bool.and_eq_true] at hcuts
  rcases hcuts with ⟨⟨⟨⟨⟨⟨hchk198, hchk306⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨j, -, hcsj, hmemj, h0j, hcontj⟩ :=
    visits_one_of f ptNoret (ptNoret_sound insns hp) insns.size 198 312 [200, 305]
      hchk198 s0 hpc hcs n hend
  let w := executeFn f s0 j
  have hpcw_mem : w.pc = 200 ∨ w.pc = 305 := by simpa using hmemj
  have hcontw : (executeFn f w (n - j)).callStack = [] ∧
      (executeFn f w (n - j)).pc = 312 := by
    have h := hend; rw [hcontj] at h; exact h
  rcases hpcw_mem with h200 | h305
  · exfalso
    exact no_reach_200 insns hp s0 hpc hcs h1 h10 h_account_count j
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
  exact ⟨J1, w1, m1, hw1, hpw1, hcs1, h01, hcont1⟩

end Examples.PTokenTransferProof
