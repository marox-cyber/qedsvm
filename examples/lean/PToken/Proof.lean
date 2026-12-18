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

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields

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
