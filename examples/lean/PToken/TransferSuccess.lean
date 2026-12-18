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

/-! ### Allowance extraction from the PC 5218 check

    The generated input map does not fold the variable `address + offset` that
    reads the instruction amount. Under the no-data-authority assumption, the
    authority data length at offset 21096 is `0`. We extend the checked
    abstract interpretation with that one assumed input word; then the loaded
    amount at PC 4013 is pinned to input offset 31361 and the delegate check at
    PC 5218 compares it with the source's delegated amount at offset 217. -/

/-- The single assumed input word: the authority account data length is 0. -/
def authorityNoDataAssumed : Assumed :=
  [(field_authority_data_length, .dword, 0)]

theorem assumedHolds_of_authorityNoData (s0 : State) (hnd : authorityNoData s0) :
    AssumedHolds s0 authorityNoDataAssumed := by
  intro x hx
  simp only [authorityNoDataAssumed, List.mem_singleton] at hx
  subst hx
  exact hnd

/-- Abstract map refined with the no-data-authority assumption. -/
def allowanceAbsMap (insns : Array Insn) : Array (Option AState) :=
  absMapWith (absStepA authorityNoDataAssumed)
    (Runner.fetchFromArray insns) ptNoret insns.size 198 ptInit

theorem allowanceAbsOk :
    ptokenInsns.all (fun insns =>
      absCheckWith (absStepA authorityNoDataAssumed)
        (Runner.fetchFromArray insns) ptNoret (allowanceAbsMap insns) 198 ptInit) = true := by
  native_decide

/-- Guard at PC 5218: `jlt r4, r2, 4725`, with `r4` pinned to the source's
    delegated amount and `r2` pinned to the instruction amount. -/
def g5218 : Guard :=
  { pc := 5218, insn := .jlt .r4 (.reg .r2) 4725, onSucc := 5219 }

def ig5218 : IGuard :=
  ⟨g5218, .inLoad .dword field_source_delegated_amount,
    .inLoad .dword field_instruction_amount⟩

/-- The four owner-key comparison guards passed on the two owner routes. -/
def ig4459 : IGuard :=
  ⟨{ pc := 4459, insn := .jne .r0 (.reg .r5) 4725, onSucc := 4460 },
    .inLoad .dword field_source_owner, .inLoad .dword field_authority_key⟩

def ig4462 : IGuard :=
  ⟨{ pc := 4462, insn := .jne .r0 (.reg .r5) 4725, onSucc := 4463 },
    .inLoad .dword (field_source_owner + 8), .inLoad .dword (field_authority_key + 8)⟩

def ig4465 : IGuard :=
  ⟨{ pc := 4465, insn := .jne .r0 (.reg .r5) 4725, onSucc := 4466 },
    .inLoad .dword (field_source_owner + 16), .inLoad .dword (field_authority_key + 16)⟩

def ig4468 : IGuard :=
  ⟨{ pc := 4468, insn := .jne .r0 (.reg .r5) 4725, onSucc := 4469 },
    .inLoad .dword (field_source_owner + 24), .inLoad .dword (field_authority_key + 24)⟩

def ownerWordIGuards : List IGuard := [ig4459, ig4462, ig4465, ig4468]

theorem allowance5218Ok :
    ptokenInsns.all (fun insns => iguardCheck (allowanceAbsMap insns) ig5218) = true := by
  native_decide

theorem allowanceOwnerOk :
    ptokenInsns.all (fun insns =>
      ownerWordIGuards.all (iguardCheck (allowanceAbsMap insns))) = true := by
  native_decide

/-- Concrete-state soundness of the refined map. -/
theorem allowance_sound (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s0 : State) (hpc : s0.pc = 198) (hcs : s0.callStack = [])
    (h1 : s0.regs.r1 = Memory.INPUT_START) (h10 : s0.regs.r10 = STACK_TOP)
    (hnd : authorityNoData s0) :
    ∀ j, (executeFn (Runner.fetchFromArray insns) s0 j).callStack = [] →
      ∃ a, (allowanceAbsMap insns).getD (executeFn (Runner.fetchFromArray insns) s0 j).pc none =
          some a ∧
        Concrete s0 a (executeFn (Runner.fetchFromArray insns) s0 j) := by
  have habs := allowanceAbsOk
  rw [hp, Option.all_some] at habs
  exact abs_soundWith (absStepA authorityNoDataAssumed) (Runner.fetchFromArray insns)
    ptNoret (ptNoret_sound insns hp) (allowanceAbsMap insns) 198 ptInit habs s0
    (absStepA_stepSound s0 authorityNoDataAssumed (assumedHolds_of_authorityNoData s0 hnd))
    hpc hcs (ptInit_concrete s0 h1 h10)

/-- A run that passed the PC 5218 guard (on its fall-through branch) satisfies
    the allowance fact about the input. -/
theorem allowance_of_passed_5218
    (fetch : Nat → Option Insn) (m : Array (Option AState)) (s0 : State)
    (hsound : ∀ j, (executeFn fetch s0 j).callStack = [] →
      ∃ a, m.getD (executeFn fetch s0 j).pc none = some a ∧
        Concrete s0 a (executeFn fetch s0 j))
    (hchk : iguardCheck m ig5218 = true)
    (N : Nat) (hpass : PassedGuards fetch s0 N [g5218]) :
    transferAmount s0 ≤ delegatedAmount s0 := by
  have hholds := input_guards_of fetch m s0 hsound N [ig5218]
    (by simpa [ig5218] using hpass) (by simpa using hchk)
  have hh := hholds ig5218 (by simp [ig5218])
  unfold IGuard.holds at hh
  simp [ig5218, g5218, Insn.jumpOps?, jumpCond, AVal.val] at hh
  exact hh

/-- A run that passed the four owner-key guards on an owner route satisfies
    owner key equality for the input. -/
theorem ownerKey_of_passed_owner
    (fetch : Nat → Option Insn) (m : Array (Option AState)) (s0 : State)
    (hsound : ∀ j, (executeFn fetch s0 j).callStack = [] →
      ∃ a, m.getD (executeFn fetch s0 j).pc none = some a ∧
        Concrete s0 a (executeFn fetch s0 j))
    (hchk : ownerWordIGuards.all (iguardCheck m) = true)
    (N : Nat) (hpass : PassedGuards fetch s0 N (ownerWordIGuards.map (·.g))) :
    keyEq s0 field_source_owner field_authority_key := by
  have hholds := input_guards_of fetch m s0 hsound N ownerWordIGuards hpass hchk
  have h1 := hholds ig4459 (by simp [ownerWordIGuards])
  have h2 := hholds ig4462 (by simp [ownerWordIGuards])
  have h3 := hholds ig4465 (by simp [ownerWordIGuards])
  have h4 := hholds ig4468 (by simp [ownerWordIGuards])
  unfold IGuard.holds at h1 h2 h3 h4
  simp [ig4459, ig4462, ig4465, ig4468, Insn.jumpOps?, jumpCond, AVal.val,
    field_source_owner, field_authority_key] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- From a delegate-route post guard list containing PC 5218, get the
    non-strict allowance inequality. -/
theorem allowance_of_passed_post_5218
    (fetch : Nat → Option Insn) (m : Array (Option AState)) (s0 : State)
    (hsound : ∀ j, (executeFn fetch s0 j).callStack = [] →
      ∃ a, m.getD (executeFn fetch s0 j).pc none = some a ∧
        Concrete s0 a (executeFn fetch s0 j))
    (hchk : iguardCheck m ig5218 = true)
    (j n : Nat) (post : List Guard)
    (hpost : PassedGuards fetch (executeFn fetch s0 j) (n - j) post)
    (hmem : g5218 ∈ post) :
    transferAmount s0 ≤ delegatedAmount s0 := by
  have hp : PassedGuards fetch (executeFn fetch s0 j) (n - j) [g5218] :=
    hpost.sub (by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact hmem)
  exact allowance_of_passed_5218 fetch m s0 hsound hchk (j + (n - j))
    (PassedGuards.shift hp)

/-- From an owner-route pre guard list, get a contradiction with the
    non-owner hypothesis. -/
theorem false_of_passed_pre_owner
    (fetch : Nat → Option Insn) (m : Array (Option AState)) (s0 : State)
    (hsound : ∀ j, (executeFn fetch s0 j).callStack = [] →
      ∃ a, m.getD (executeFn fetch s0 j).pc none = some a ∧
        Concrete s0 a (executeFn fetch s0 j))
    (hchk : ownerWordIGuards.all (iguardCheck m) = true)
    (h_not_owner : ¬ keyEq s0 field_source_owner field_authority_key)
    (j : Nat) (pre : List Guard) (hpre : PassedGuards fetch s0 j pre)
    (hsub : (ownerWordIGuards.map (·.g)).all (pre.contains ·) = true) :
    False :=
  h_not_owner (ownerKey_of_passed_owner fetch m s0 hsound hchk j
    (hpre.sub (sub_of_all_contains hsub)))

/-- **Allowance extraction.** On the delegate success route the PC 5218 check
    (`jlt r4, r2, 4725`) takes its fall-through branch, so the input amount is
    at most the source's delegated amount. The owner routes are excluded by
    `h_not_owner`. -/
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
  have _ := h_delegate
  let m := allowanceAbsMap insns
  have hsound := allowance_sound insns hp s0 hpc hcs h1 h10 hnd
  have hchk5218 := allowance5218Ok
  rw [hp, Option.all_some] at hchk5218
  have hchkOwner := allowanceOwnerOk
  rw [hp, Option.all_some] at hchkOwner
  obtain ⟨k, hk, hcsk, hpk⟩ := h_edge
  have hle : transferAmount s0 ≤ delegatedAmount s0 := by
    rcases hpk with h4825 | h4832 | h5250
    · obtain ⟨-, c, pre, post, hmem, j, hj, hcsj, h0j, hpcj, hpre, hpost⟩ :=
        path4825 insns hp s0 hpc hcs k ⟨hcsk, h4825⟩
      simp only [routes4825] at hmem
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre4825_4816 hpre (by decide))
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post4825_5216 hpost
          (by decide)
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre4825_5715 hpre (by decide))
      · simp only [List.mem_singleton] at hmem
        obtain ⟨rfl, rfl, rfl⟩ := hmem
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post4825_6233 hpost
          (by decide)
    · obtain ⟨-, c, pre, post, hmem, j, hj, hcsj, h0j, hpcj, hpre, hpost⟩ :=
        path4832 insns hp s0 hpc hcs k ⟨hcsk, h4832⟩
      simp only [routes4832] at hmem
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre4832_4816 hpre (by decide))
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post4832_5216 hpost
          (by decide)
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre4832_5715 hpre (by decide))
      · simp only [List.mem_singleton] at hmem
        obtain ⟨rfl, rfl, rfl⟩ := hmem
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post4832_6233 hpost
          (by decide)
    · obtain ⟨-, c, pre, post, hmem, j, hj, hcsj, h0j, hpcj, hpre, hpost⟩ :=
        path5250 insns hp s0 hpc hcs k ⟨hcsk, h5250⟩
      simp only [routes5250] at hmem
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre5250_4816 hpre (by decide))
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post5250_5216 hpost
          (by decide)
      rcases List.mem_cons.mp hmem with h | hmem
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact False.elim (false_of_passed_pre_owner _ m s0 hsound hchkOwner h_not_owner j
          pre5250_5715 hpre (by decide))
      · simp only [List.mem_singleton] at hmem
        obtain ⟨rfl, rfl, rfl⟩ := hmem
        exact allowance_of_passed_post_5218 _ m s0 hsound hchk5218 j k post5250_6233 hpost
          (by decide)
  exact hle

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
