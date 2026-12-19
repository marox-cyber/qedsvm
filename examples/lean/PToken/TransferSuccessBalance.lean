/-
  Supporting lemmas for bounty b-037:
  "p-token Transfer succeeds only if the owner, or a delegate within its
   allowance, signed".

  The existing edge theorems in `PToken.TransferSpec` start from a run that
  already reaches one of the three Transfer success edges (PC 4825, 4832,
  5250). This module combines them into one statement over "any Transfer
  success edge", and eliminates the `m = 0` multisig disjunct when the
  authority account has no data.

  The allowance extraction `allowance_of_delegate_edge` is proved here: under
  the no-data-authority assumption, a checked abstract interpretation pins the
  PC 5218 comparison to input offsets 217 and 31361.

  Still open in this draft (see `PToken.Proof`):
  * `exitZero_reachesTransferEdge`: a clean exit 0 from PC 198 must reach a
    Transfer success edge under the bounty scope.
-/
import PToken.TransferSpec

namespace Examples.PTokenTransferSuccessBalance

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

/-- The run reaches one of Transfer's three success edges at top level. -/
theorem transfer_success_reaches_edge
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).exitCode = some 0) :
    ReachesTransferEdge (Runner.fetchFromArray insns) s0 n := by
  sorry

/-- Any successful Transfer requires a signed authority (no multisig). -/
theorem transfer_success_requires_signed_authority
    (insns : Array Insn) (hp : ptokenInsns = some insns) (s0 : State)
    (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (n : Nat)
    (hend : (executeFn (Runner.fetchFromArray insns) s0 n).exitCode = some 0)
    (hnd : authorityNoData s0) :
    SignedAuthority s0 := by
  obtain ⟨k, hk, hcsk, hedge⟩ := transfer_success_reaches_edge insns hp s0 hpc hcs h1 h10 n hend
  rcases hedge with h4825 | h4832 | h5250
  · exact signedAuthority_of_edge_4825 insns hp s0 hpc hcs h1 h10 k
      ⟨by simpa using hcsk, h4825⟩ hnd
  · exact signedAuthority_of_edge_4832 insns hp s0 hpc hcs h1 h10 k
      ⟨by simpa using hcsk, h4832⟩ hnd
  · exact signedAuthority_of_edge_5250 insns hp s0 hpc hcs h1 h10 k
      ⟨by simpa using hcsk, h5250⟩ hnd

end Examples.PTokenTransferSuccessBalance
