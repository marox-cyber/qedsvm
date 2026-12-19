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
    owner-or-delegate-within-allowance requirement.
  * `exitZero_reachesTransferEdge` below connects a clean exit 0 to reaching
    one of the three Transfer success edges, using the pinned decoded input
    bytes and the checked static cuts (stops 200, 312 and 4725 are impossible).
  * `transfer_succeeds_requires` is the main candidate theorem; it has no
    `sorry`.
-/
import PToken.ProofHalt
import PToken.ProofCut

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields

/-- **Clean exit 0 reaches a Transfer success edge.** Every top-level run from
    entrypoint PC 198 that halts cleanly with exit code 0 passes through PC
    4825, 4832 or 5250.

    The live-state hypotheses (`exitCode = none`, `vmError = none`) rule out an
    already-halted initial state. The decoded-input-byte hypotheses pin the
    full 64-bit account count (`inU64 field_account_count = 3`), source state
    (`204 = 1`), source data length (`88 = 165`), destination duplicate marker
    (`10512 = 255`), destination state (`10708 = 1`), destination data length
    (`10592 = 165`), authority duplicate marker (`21016 = 255`), authority data
    length (`21096 = 0`), instruction length (`31352 = 9`) and discriminator
    (`31360 = 3`).

    Proof: a clean exit-0 run ends at an empty-stack `.exit`
    (`exists_exit_of_clean_exit_zero`), and static reachability from 198
    identifies that exit as PC 3542 (`top_level_exit_pc_3542`). The checked
    cut `reaches3542_visits_cut` then visits `{4825, 4832, 5250, 200, 312,
    4725}`. The first three give the edge, `no_reach_200` and `no_reach_312`
    exclude stops 200 and 312, and `ptoken_4725_no_clean_exit_zero` excludes
    stop 4725. -/
theorem exitZero_reachesTransferEdge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h_live_exit : s0.exitCode = none) (h_live_vm : s0.vmError = none)
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_exit : (executeFn (Runner.fetchFromArray insns) s0 n).exitCode = some 0)
    (h_account_count : inU64 s0 field_account_count = 3)
    (h_source_state : inByte s0 field_source_state = 1)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_state : inByte s0 field_destination_state = 1)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_instruction_length : inU64 s0 field_instruction_length = 9)
    (h_discriminator : inByte s0 field_instruction_discriminator = 3) :
    ReachesTransferEdge (Runner.fetchFromArray insns) s0 n := by
  have _ := h_source_state
  have _ := h_destination_state
  let f := Runner.fetchFromArray insns
  have hvm_final : (executeFn f s0 n).vmError = none :=
    executeFn_vmError_none f s0 n h_live_vm h_exit
  obtain ⟨insn_exit, hf_exit, hi_exit, hcs_final⟩ :=
    exists_exit_of_clean_exit_zero f n s0 h_live_vm h_live_exit h_exit
  have hpc_final : (executeFn f s0 n).pc = 3542 :=
    top_level_exit_pc_3542 insns hp s0 hpc hcs n hcs_final
      ⟨insn_exit, hf_exit, hi_exit⟩
  obtain ⟨j, hj, hcsj, hpcj, h0j, hcont⟩ :=
    reaches3542_visits_cut insns hp s0 hpc hcs n ⟨hcs_final, hpc_final⟩
  let sj := executeFn f s0 j
  have hmem : sj.pc = 4825 ∨ sj.pc = 4832 ∨ sj.pc = 5250 ∨
      sj.pc = 200 ∨ sj.pc = 312 ∨ sj.pc = 4725 := by
    simpa [sj, cutStops] using hpcj
  have hcont' : executeFn (Runner.fetchFromArray insns) s0 n =
      executeFn (Runner.fetchFromArray insns) sj (n - j) := by
    simpa [sj, f] using hcont
  rcases hmem with h4825 | h4832 | h5250 | h200 | h312 | h4725
  · exact ⟨j, hj, hcsj, Or.inl h4825⟩
  · exact ⟨j, hj, hcsj, Or.inr (Or.inl h4832)⟩
  · exact ⟨j, hj, hcsj, Or.inr (Or.inr h5250)⟩
  · exfalso
    exact no_reach_200 insns hp s0 hpc hcs h1 h10 h_account_count j ⟨hcsj, h200⟩
  · exfalso
    exact no_reach_312 insns hp s0 hpc hcs h1 h10 h_account_count h_source_len
      h_destination_dup h_destination_len h_authority_dup h_authority_nodata
      h_instruction_length h_discriminator j ⟨hcsj, h312⟩
  · exfalso
    have hexit_j : (executeFn (Runner.fetchFromArray insns) sj (n - j)).exitCode = some 0 := by
      rw [← hcont']; exact h_exit
    have hvm_j : (executeFn (Runner.fetchFromArray insns) sj (n - j)).vmError = none := by
      rw [← hcont']; exact hvm_final
    exact ptoken_4725_no_clean_exit_zero insns hp sj h4725 hcsj h0j (n - j) hexit_j hvm_j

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
    (h_account_count : inU64 s0 field_account_count = 3)
    (h_source_state : inByte s0 field_source_state = 1)
    (h_source_len : inU64 s0 field_source_data_length = 165)
    (h_destination_dup : inByte s0 field_destination_duplicate_marker = 255)
    (h_destination_state : inByte s0 field_destination_state = 1)
    (h_destination_len : inU64 s0 field_destination_data_length = 165)
    (h_authority_dup : inByte s0 field_authority_duplicate_marker = 255)
    (h_authority_nodata : inU64 s0 field_authority_data_length = 0)
    (h_instruction_length : inU64 s0 field_instruction_length = 9)
    (h_discriminator : inByte s0 field_instruction_discriminator = 3) :
    TransferSuccessRequires s0 := by
  have h_edge := exitZero_reachesTransferEdge insns hp s0 hpc hcs h_live_exit h_live_vm
    h1 h10 n h_exit h_account_count h_source_state h_source_len h_destination_dup
    h_destination_state h_destination_len h_authority_dup h_authority_nodata
    h_instruction_length h_discriminator
  exact requirement_of_reachesEdge insns hp s0 hpc hcs h1 h10 n h_edge
    h_authority_nodata

end Examples.PTokenTransferProof
