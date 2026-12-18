/-
  Supporting lemmas for bounty b-037:
  "p-token Transfer succeeds only if the owner, or a delegate within its
   allowance, signed".

  The existing edge theorems in `PToken.TransferSpec` start from a run that
  already reaches one of the three Transfer success edges (PC 4825, 4832,
  5250). This module combines them into one statement over "any Transfer
  success edge", and eliminates the `m = 0` multisig disjunct when the
  authority account has no data.

  Still open in this draft (see `PToken.Proof`):
  * `exitZero_reachesTransferEdge`: a clean exit 0 from PC 198 must reach a
    Transfer success edge under the bounty scope.
  * `allowance_of_delegate_edge`: the delegate route's PC 5218 check gives
    `amount <= delegated_amount` for the input fields. (The no-allowance
    authority fact is complete.)
-/
import PToken.TransferSpec

namespace Examples.PTokenTransferSuccess

open SVM.SBPF Examples.PTokenTransferSpec Examples.PTokenErrorTail
open Examples.PTokenSuccessPaths Examples.PTokenReadableFields

/-- Input offset of the source account's `delegated_amount` field
    (`source` data starts at 96; token-account offset 121). -/
abbrev field_source_delegated_amount : Nat := 217

/-- Input offset of the instruction discriminator when the authority account
    has no data. -/
abbrev field_instruction_discriminator : Nat := 31360

/-- Input offset of the `amount` u64 when the authority account has no data. -/
abbrev field_instruction_amount : Nat := 31361

/-- The authority account carries no data, so in particular it is not a
    355-byte multisig. -/
def authorityNoData (s0 : State) : Prop :=
  inU64 s0 field_authority_data_length = 0

/-- The source account's `delegated_amount` field. -/
abbrev delegatedAmount (s0 : State) : Nat :=
  inU64 s0 field_source_delegated_amount

/-- The Transfer instruction's `amount` field (valid when the authority has no
    data, so instruction data starts at input offset 31360). -/
abbrev transferAmount (s0 : State) : Nat :=
  inU64 s0 field_instruction_amount

/-- The authority requirement without a multisig alternative: the authority is
    the source's owner and signed, or the source's delegate and signed within
    the delegated allowance. -/
def TransferSuccessRequires (s0 : State) : Prop :=
  (keyEq s0 field_source_owner field_authority_key ∧
      inByte s0 field_authority_is_signer ≠ 0) ∨
    (inByte s0 field_source_delegate_tag = 1 ∧
      keyEq s0 field_source_delegate field_authority_key ∧
      inByte s0 field_authority_is_signer ≠ 0 ∧
      transferAmount s0 ≤ delegatedAmount s0)

/-- The authority requirement without the allowance conjunct. This is the
    complete part derivable from `TransferSpec`. -/
def SignedAuthority (s0 : State) : Prop :=
  (keyEq s0 field_source_owner field_authority_key ∧
      inByte s0 field_authority_is_signer ≠ 0) ∨
    (inByte s0 field_source_delegate_tag = 1 ∧
      keyEq s0 field_source_delegate field_authority_key ∧
      inByte s0 field_authority_is_signer ≠ 0)

/-- The run reaches one of Transfer's three success edges at top level. -/
def ReachesTransferEdge (fetch : Nat → Option Insn) (s0 : State) (n : Nat) : Prop :=
  ∃ k, k ≤ n ∧ (executeFn fetch s0 k).callStack = [] ∧
    ((executeFn fetch s0 k).pc = 4825 ∨
      (executeFn fetch s0 k).pc = 4832 ∨
      (executeFn fetch s0 k).pc = 5250)

/-- With a no-data authority, the multisig alternatives of `TransferAuthority`
    cannot hold. -/
theorem signedAuthority_of_TransferAuthority
    (s0 : State) (ha : TransferAuthority s0) (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  rcases ha with h | h | h | h
  · exact Or.inl h
  · exfalso
    have hm := h.2
    simp only [multisigNoSigners] at hm
    have hl : inU64 s0 field_authority_data_length = 355 := hm.1
    simp only [authorityNoData] at hnd
    omega
  · exact Or.inr ⟨h.1, h.2.1, h.2.2⟩
  · exfalso
    have hm := h.2.2
    simp only [multisigNoSigners] at hm
    have hl : inU64 s0 field_authority_data_length = 355 := hm.1
    simp only [authorityNoData] at hnd
    omega

/-- Edge 4825 (Transfer, amount moved): signed owner or signed delegate. -/
theorem signedAuthority_of_edge_4825
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 4825)
    (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  have h := transfer_requires insns hp s0 hpc hcs h1 h10 n hend
  obtain ⟨-, -, -, -, -, -, -, -, ha⟩ := h
  exact signedAuthority_of_TransferAuthority s0 ha hnd

/-- Edge 4832 (Transfer, native SOL): signed owner or signed delegate. -/
theorem signedAuthority_of_edge_4832
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 4832)
    (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  have h := transfer_native_requires insns hp s0 hpc hcs h1 h10 n hend
  exact signedAuthority_of_TransferAuthority s0 h.2.1 hnd

/-- Edge 5250 (Transfer of 0): signed owner or signed delegate. -/
theorem signedAuthority_of_edge_5250
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).callStack = [] ∧
      (executeFn (Runner.fetchFromArray insns) s0 n).pc = 5250)
    (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  have h := transfer_zero_requires insns hp s0 hpc hcs h1 h10 n hend
  exact signedAuthority_of_TransferAuthority s0 h.2.1 hnd

/-- Any run that reaches one of the three Transfer success edges started from
    a state whose authority is the signed owner or the signed delegate. -/
theorem signedAuthority_of_reachesEdge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_edge : ReachesTransferEdge (Runner.fetchFromArray insns) s0 n)
    (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  obtain ⟨k, hk, hcsk, hpck⟩ := h_edge
  rcases hpck with hpc_k | hpc_k | hpc_k
  · exact signedAuthority_of_edge_4825 insns hp s0 hpc hcs h1 h10 k ⟨hcsk, hpc_k⟩ hnd
  · exact signedAuthority_of_edge_4832 insns hp s0 hpc hcs h1 h10 k ⟨hcsk, hpc_k⟩ hnd
  · exact signedAuthority_of_edge_5250 insns hp s0 hpc hcs h1 h10 k ⟨hcsk, hpc_k⟩ hnd

/-- Open obligation: the delegate success route checks the delegated allowance
    at PC 5218 (`jlt r4, r2`), so the input `amount` is at most the source's
    `delegated_amount`. Needs the route/register-value proof from the
    generated lift or an extended `PathCond` argument. -/
theorem allowance_of_delegate_edge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_edge : ReachesTransferEdge (Runner.fetchFromArray insns) s0 n)
    (hnd : authorityNoData s0)
    (h_not_owner : ¬ keyEq s0 field_source_owner field_authority_key)
    (h_delegate : inByte s0 field_source_delegate_tag = 1 ∧
      keyEq s0 field_source_delegate field_authority_key) :
    transferAmount s0 ≤ delegatedAmount s0 := by
  sorry

/-- From a reached Transfer success edge and a no-data authority, the full
    owner-or-delegate-within-allowance requirement holds. -/
theorem requirement_of_reachesEdge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (h_edge : ReachesTransferEdge (Runner.fetchFromArray insns) s0 n)
    (hnd : authorityNoData s0) :
    TransferSuccessRequires s0 := by
  have hs := signedAuthority_of_reachesEdge insns hp s0 hpc hcs h1 h10 n h_edge hnd
  by_cases hown : keyEq s0 field_source_owner field_authority_key
  · rcases hs with h | h
    · exact Or.inl ⟨hown, h.2⟩
    · exact Or.inl ⟨hown, h.2.2⟩
  · rcases hs with h | h
    · exact absurd h.1 hown
    · exact Or.inr ⟨h.1, h.2.1, h.2.2,
        allowance_of_delegate_edge insns hp s0 hpc hcs h1 h10 n h_edge hnd hown
          ⟨h.1, h.2.1⟩⟩

end Examples.PTokenTransferSuccess
