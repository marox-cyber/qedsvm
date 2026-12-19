/-
  DRAFT for bounty b-038 (not open yet; statement unpublished).

  Candidate statement:
  "p-token Transfer debits exactly the amount and credits it to the
   destination mod 2^64."

  Scope from the bounty registry:
  * deployed p-token bytes (`ptokenInsns`, pinned `p_token.so` sha256)
  * qedsvm sBPF semantics, top-level run from entrypoint PC 198
  * arbitrary initial memory and CU budget
  * Transfer instruction, 3 distinct accounts, authority has no data

  What is proved now:
  * Reuses `PToken.TransferSpec` for the Transfer success-edge input facts.
  * States the candidate balance-shift theorem below (source debited by the
    instruction amount, destination credited modulo 2^64) over a clean
    exit-0 run.
  What is a skeleton only:
  * `exitZero_transferBalanceShift` below: connect a clean exit 0 to the
    memory writes at the source balance (input offset 160) and destination
    balance (input offset 10664). The gap is the same bridge as b-037
    (`exitZero_reachesTransferEdge`), plus showing the H4b balance-mutation
    arm is the one taken on every successful Transfer path.
-/
import PToken.TransferSpec
import PToken.ProofCut

namespace Examples.PTokenTransferBalanceProof

open SVM.SBPF Examples.PTokenTransferSpec Examples.PTokenErrorTail Examples.PTokenErrorConvert
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths
open Examples.PTokenTransferProof
open Examples.PTokenTransferSuccessBalance

/-- Input offset of the Transfer instruction's `amount` u64 when the
    authority account has no data (reused from b-037). -/
abbrev field_instruction_amount : Nat := 31361

/-- Input offset of the source token account's `amount` field. -/
abbrev field_source_balance : Nat := 160

/-- Input offset of the destination token account's `amount` field. -/
abbrev field_destination_balance : Nat := 10664

/-- Arithmetic core of the H4b balance mutation: once the mutation runs with
    enough source funds and no destination overflow, the source loses
    `txAmount` and the destination gains it modulo 2^64. -/
theorem balance_shift_core (srcBalance txAmount dstBalance : Nat)
    (h_funds : txAmount ≤ srcBalance)
    (h_noOverflow : dstBalance + txAmount < 2 ^ 64) :
    srcBalance - txAmount + txAmount = srcBalance ∧
      (dstBalance + txAmount) % 2 ^ 64 = dstBalance + txAmount := by
  constructor
  · omega
  · exact Nat.mod_eq_of_lt h_noOverflow

/-- Bridge from the H4b arm's wrapped writes to the clean balance form. Once the
    H4b balance-mutation arm runs, the source holds `wrapSub srcBalance txAmount`
    and the destination holds `wrapAdd dstBalance txAmount`. Under the same
    guards as `balance_shift_core`, those wrapped values are the plain
    subtraction and addition. -/
theorem h4b_wraps_to_clean (srcBalance txAmount dstBalance : Nat)
    (h_funds : txAmount ≤ srcBalance)
    (h_src_lt : srcBalance < 2 ^ 64)
    (h_noOverflow : dstBalance + txAmount < 2 ^ 64) :
    wrapSub srcBalance txAmount = srcBalance - txAmount ∧
      wrapAdd dstBalance txAmount = dstBalance + txAmount := by
  constructor
  · exact wrapSub_of_le h_funds h_src_lt
  · exact wrapAdd_of_lt h_noOverflow

/-- Combined arithmetic fact for the H4b success path: the wrapped post-state
    balances equal the clean arithmetic balances, and the clean balances satisfy
    the b-038 conclusion's two equalities. -/
theorem h4b_balance_update (srcBalance txAmount dstBalance : Nat)
    (h_funds : txAmount ≤ srcBalance)
    (h_src_lt : srcBalance < 2 ^ 64)
    (h_noOverflow : dstBalance + txAmount < 2 ^ 64) :
    (srcBalance - txAmount) + txAmount = srcBalance ∧
      dstBalance + txAmount = (dstBalance + txAmount) % 2 ^ 64 ∧
      wrapSub srcBalance txAmount = srcBalance - txAmount ∧
      wrapAdd dstBalance txAmount = dstBalance + txAmount := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · symm; exact Nat.mod_eq_of_lt h_noOverflow
  · exact wrapSub_of_le h_funds h_src_lt
  · exact wrapAdd_of_lt h_noOverflow


/-- Arithmetic fact for the amount-0 Transfer path (PC 5250): a zero amount
    leaves both balances unchanged, so the b-038 conclusion holds trivially. -/
theorem balance_shift_zero (srcBalance txAmount dstBalance : Nat)
    (h_zero : txAmount = 0) (h_dst_lt : dstBalance < 2 ^ 64) :
    srcBalance - txAmount = srcBalance ∧
      (dstBalance + txAmount) % 2 ^ 64 = dstBalance := by
  subst h_zero
  constructor
  · omega
  · simp [Nat.mod_eq_of_lt h_dst_lt]

/-- Arithmetic fact for the native-SOL Transfer path (PC 4832): the same
    wrapped-to-clean conclusion as `h4b_wraps_to_clean`, since the H4b arm
    is still the balance-mutation step on that path. -/
theorem balance_shift_native (srcBalance txAmount dstBalance : Nat)
    (h_funds : txAmount ≤ srcBalance)
    (h_src_lt : srcBalance < 2 ^ 64)
    (h_noOverflow : dstBalance + txAmount < 2 ^ 64) :
    wrapSub srcBalance txAmount = srcBalance - txAmount ∧
      wrapAdd dstBalance txAmount = dstBalance + txAmount := by
  exact h4b_wraps_to_clean srcBalance txAmount dstBalance h_funds h_src_lt h_noOverflow

/-- Reaching one of Transfer's three success edges at top level (ported from
    b-037's `ReachesTransferEdge`). -/
def ReachesTransferEdge (fetch : Nat → Option Insn) (s0 : State) (n : Nat) : Prop :=
  ∃ k, k ≤ n ∧ (executeFn fetch s0 k).callStack = [] ∧
    ((executeFn fetch s0 k).pc = 4825 ∨
      (executeFn fetch s0 k).pc = 4832 ∨
      (executeFn fetch s0 k).pc = 5250)

/-- CFG bridge prerequisite (ported from b-037): a clean exit-0 run from the
    entrypoint reaches one of PCs 4825 / 4832 / 5250 at top level. Still open;
    the intended route is the PathCond cut described in NOTES_b037.md with
    stops {4825, 4832, 5250, 200, 312, 4725}. -/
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

/-- **Bridge obligation (skeleton).** Under the Transfer, three distinct
    accounts, no-data-authority scope, every top-level run from the
    entrypoint that halts with exit code 0 writes the instruction amount
    (input offset 31361) to the source balance (input offset 160) and to
    the destination balance (input offset 10664, modulo 2^64).

    The live-state hypotheses (`exitCode = none`, `vmError = none`) rule out
    an already-halted initial state. Suggested proof route:
    1. Reuse `exitZero_reachesTransferEdge` (b-037) to reach PC 4825, 4832
       or 5250.
    2. Show each success edge's path executes the H4b balance-mutation arm
       (or the amount-0 / native-SOL variants) so that the source balance
       loses `transferAmount` and the destination balance gains it.
    3. Exclude every other outcome with the existing ErrorTail fail-closed
       facts and per-guard enforcement lifts. -/
theorem exitZero_transferBalanceShift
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
    let sn := executeFn (Runner.fetchFromArray insns) s0 n
    inU64 sn field_source_balance + inU64 s0 field_instruction_amount =
      inU64 s0 field_source_balance ∧
    inU64 sn field_destination_balance =
      (inU64 s0 field_destination_balance + inU64 s0 field_instruction_amount) %
        2 ^ 64 := by
  -- Reach a Transfer success edge via the b-037 cut bridge.
  have h_edge := exitZero_reachesTransferEdge insns hp s0 hpc hcs h_live_exit h_live_vm
    h1 h10 n h_exit h_account_count h_source_state h_source_len h_destination_dup
    h_destination_state h_destination_len h_authority_dup h_authority_nodata
    h_instruction_length h_discriminator
  obtain ⟨k, hk, hcsk, hmemk⟩ := h_edge
  let sk := executeFn (Runner.fetchFromArray insns) s0 k
  -- Case-split on which success edge was reached.
  rcases hmemk with h4825 | h4832 | h5250
  · -- PC 4825: Transfer with amount moved.
    -- The edge theorem gives the input layout and authority facts.
    have _ := transfer_requires insns hp s0 hpc hcs h1 h10 k ⟨hcsk, h4825⟩
    -- Remaining: show the H4b balance-mutation arm (authByte ≠ 0, amount ≠ 0,
    -- closeFlag ≠ 1) is the one taken on this path, so the source at offset 160
    -- becomes wrapSub and the destination at offset 10664 becomes wrapAdd;
    -- then lift via h4b_balance_update. This requires VM-level refinement
    -- from the edge path to the H4b memory writes (H4b spec +
    -- RefinesTransfer/FullHappyPath), which is not available in the current
    -- files. The arithmetic is isolated in balance_shift_core /
    -- h4b_wraps_to_clean / h4b_balance_update.
    sorry
  · -- PC 4832: native-SOL Transfer (also moves lamports).
    have _ := transfer_native_requires insns hp s0 hpc hcs h1 h10 k ⟨hcsk, h4832⟩
    -- Same gap as PC 4825: need to show the H4b arm runs and apply
    -- balance_shift_native. Arithmetic in balance_shift_native.
    sorry
  · -- PC 5250: Transfer of amount 0.
    have _ := transfer_zero_requires insns hp s0 hpc hcs h1 h10 k ⟨hcsk, h5250⟩
    -- Amount is 0, so balances are unchanged (balance_shift_zero).
    -- Same VM-level gap: need to show the zero-amount path does not mutate
    -- balances. Arithmetic in balance_shift_zero.
    sorry

/-- **Main candidate theorem.** A clean exit-0 run of deployed p-token from
    the entrypoint, on a Transfer with three distinct accounts and a
    no-data authority, debits exactly the instruction amount from the source
    balance and credits it to the destination balance modulo 2^64. -/
theorem transfer_debits_and_credits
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
    let sn := executeFn (Runner.fetchFromArray insns) s0 n
    inU64 sn field_source_balance + inU64 s0 field_instruction_amount =
      inU64 s0 field_source_balance ∧
    inU64 sn field_destination_balance =
      (inU64 s0 field_destination_balance + inU64 s0 field_instruction_amount) %
        2 ^ 64 := by
  have h_shift := exitZero_transferBalanceShift insns hp s0 hpc hcs h_live_exit h_live_vm
    h1 h10 n h_exit h_account_count h_source_state h_source_len h_destination_dup
    h_destination_state h_destination_len h_authority_dup h_authority_nodata
    h_instruction_length h_discriminator
  exact h_shift

end Examples.PTokenTransferBalanceProof
