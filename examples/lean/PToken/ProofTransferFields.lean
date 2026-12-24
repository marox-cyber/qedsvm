/-
  DRAFT for bounty b-043 (not open yet; statement unpublished).

  Candidate statement:
  "Every successful p-token Transfer changes memory only in the source
   balance, the destination balance, the source allowance
   (`delegated_amount`), the source delegate tag and lamports; every other
   memory byte is unchanged."

  Scope of the draft statement:
  * deployed p-token bytes (`ptokenInsns`, pinned `p_token.so` sha256)
  * qedsvm sBPF semantics, top-level run from entrypoint PC 198
  * Transfer instruction, 3 distinct accounts, authority has no data
  * clean exit 0

  The allowed input offsets are the fields p-token's successful Transfer
  paths write:
  * source lamports        offset 80,     8 bytes
  * source balance         offset 160,    8 bytes
  * source delegate tag    offset 168,    1 byte
  * source allowance       offset 217,    8 bytes
  * destination lamports   offset 10584,  8 bytes
  * destination balance    offset 10664,  8 bytes

  The frame predicate below is stated over all of `State.mem` (not just the
  input buffer): on every successful Transfer path the program performs no
  stack or heap stores, so bytes outside these input fields are unchanged
  everywhere in memory.
-/
import PToken.ProofCut
import PToken.ProofErrorTail

namespace Examples.PTokenTransferFields

open SVM.SBPF Memory
open Examples.PTokenTransferSpec Examples.PTokenTransferSuccessBalance
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths
open Examples.PTokenTransferProof

/-! ## Allowed fields and memory frame -/

/-- Input offset of the source account's lamports u64. -/
abbrev off_source_lamports : Nat := 80

/-- Input offset of the source token account's `amount` (balance) u64. -/
abbrev off_source_balance : Nat := 160

/-- Input offset of the source token account's delegate tag byte. -/
abbrev off_source_delegate_tag : Nat := 168

/-- Input offset of the source token account's `delegated_amount` (allowance) u64. -/
abbrev off_source_allowance : Nat := 217

/-- Input offset of the destination account's lamports u64. -/
abbrev off_destination_lamports : Nat := 10584

/-- Input offset of the destination token account's `amount` (balance) u64. -/
abbrev off_destination_balance : Nat := 10664

/-- A byte offset into the serialized input that Transfer is allowed to change. -/
def AllowedTransferByte (off : Nat) : Prop :=
  (off_source_lamports ≤ off ∧ off < off_source_lamports + 8) ∨
  (off_source_balance ≤ off ∧ off < off_source_balance + 8) ∨
  (off = off_source_delegate_tag) ∨
  (off_source_allowance ≤ off ∧ off < off_source_allowance + 8) ∨
  (off_destination_lamports ≤ off ∧ off < off_destination_lamports + 8) ∨
  (off_destination_balance ≤ off ∧ off < off_destination_balance + 8)

/-- An absolute memory address lies in one of the allowed input fields. -/
def AllowedTransferAddress (a : Nat) : Prop :=
  ∃ off, AllowedTransferByte off ∧ a = INPUT_START + off

/-- `m1` agrees with `m0` at every memory address outside the allowed input fields. -/
def PreservesOutsideFields (m0 m1 : Mem) : Prop :=
  ∀ a, ¬ AllowedTransferAddress a → m1.read a = m0.read a

theorem preservesOutsideFields_refl (m : Mem) : PreservesOutsideFields m m := by
  intro a _
  rfl

theorem preservesOutsideFields_trans {m0 m1 m2 : Mem}
    (h01 : PreservesOutsideFields m0 m1) (h12 : PreservesOutsideFields m1 m2) :
    PreservesOutsideFields m0 m2 := by
  intro a ha
  rw [h12 a ha, h01 a ha]

/-! ## Generic memory-store frame lemmas -/

/-- A write whose every byte lies in an allowed address preserves the frame. -/
theorem writeByWidth_preservesOutsideFields {m0 m : Mem}
    (hframe : PreservesOutsideFields m0 m)
    (w : Width) (addr val : Nat)
    (hgood : ∀ i, i < w.bytes → AllowedTransferAddress (addr + i)) :
    PreservesOutsideFields m0 (writeByWidth m addr val w) := by
  intro a ha
  have hne : ∀ i, i < w.bytes → a ≠ addr + i := by
    intro i hi heq
    apply ha
    rw [heq]
    exact hgood i hi
  cases w with
  | byte =>
      simp only [writeByWidth]
      rw [Memory.writeU8_read_other m addr val a (hne 0 (by decide))]
      exact hframe a ha
  | half =>
      simp only [writeByWidth]
      rw [Memory.writeU16_read_other m addr val a
        (hne 0 (by decide)) (hne 1 (by decide))]
      exact hframe a ha
  | word =>
      simp only [writeByWidth]
      rw [Memory.writeU32_read_other m addr val a
        (hne 0 (by decide)) (hne 1 (by decide))
        (hne 2 (by decide)) (hne 3 (by decide))]
      exact hframe a ha
  | dword =>
      simp only [writeByWidth]
      rw [Memory.writeU64_read_other m addr val a
        (hne 0 (by decide)) (hne 1 (by decide))
        (hne 2 (by decide)) (hne 3 (by decide))
        (hne 4 (by decide)) (hne 5 (by decide))
        (hne 6 (by decide)) (hne 7 (by decide))]
      exact hframe a ha

/-- `effectiveAddr INPUT_START off` for a non-negative offset. -/
theorem effectiveAddr_input (off : Nat) :
    effectiveAddr INPUT_START (Int.ofNat off) = INPUT_START + off := by
  rw [Memory.effectiveAddr_of_nonneg]
  · have h : (↑INPUT_START : Int) + Int.ofNat off = (↑(INPUT_START + off) : Int) := by
      norm_cast
    rw [h, Int.toNat_natCast]
  · have h0 : (0 : Int) ≤ Int.ofNat off := by
      rw [Int.ofNat_eq_natCast]
      exact Int.natCast_nonneg off
    have hi : (0 : Int) ≤ (INPUT_START : Int) := Int.natCast_nonneg _
    omega

/-- A `stxdw [r1 + off], rs` with `r1 = INPUT_START` and `off` in an allowed
    field preserves the frame. -/
theorem step_stx_dword_r1_preserves (m0 : Mem) (s : State) (off : Nat) (src : Reg)
    (hframe : PreservesOutsideFields m0 s.mem)
    (hr1 : s.regs.r1 = INPUT_START)
    (hbound : INPUT_START + off < 2 ^ 64)
    (hgood : ∀ i, i < 8 → AllowedTransferByte (off + i)) :
    PreservesOutsideFields m0 (step (.stx .dword .r1 (Int.ofNat off) src) s).mem := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]
    rw [hr1]
    exact effectiveAddr_input off
  have hgoodAddr : ∀ i, i < 8 → AllowedTransferAddress (INPUT_START + off + i) := by
    intro i hi
    exact ⟨off + i, hgood i hi, by omega⟩
  simp only [step, haddr, Width.bytes]
  split
  · exact writeByWidth_preservesOutsideFields hframe .dword (INPUT_START + off) _ hgoodAddr
  · split
    · rename_i hcond
      exfalso
      unfold INPUT_START at hcond hbound
      omega
    · exact hframe

/-- An `stb [r1 + off], imm` with `r1 = INPUT_START` and `off` in an allowed
    field preserves the frame. -/
theorem step_st_byte_r1_preserves (m0 : Mem) (s : State) (off : Nat) (imm : Int)
    (hframe : PreservesOutsideFields m0 s.mem)
    (hr1 : s.regs.r1 = INPUT_START)
    (hbound : INPUT_START + off < 2 ^ 64)
    (hgood : AllowedTransferByte off) :
    PreservesOutsideFields m0 (step (.st .byte .r1 (Int.ofNat off) imm) s).mem := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]
    rw [hr1]
    exact effectiveAddr_input off
  have hgoodAddr : ∀ i, i < 1 → AllowedTransferAddress (INPUT_START + off + i) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨off, hgood, by omega⟩
  simp only [step, haddr, Width.bytes]
  split
  · exact writeByWidth_preservesOutsideFields hframe .byte (INPUT_START + off) _ hgoodAddr
  · split
    · rename_i hcond
      exfalso
      unfold INPUT_START at hcond hbound
      omega
    · exact hframe

structure BalanceWritesCode (fetch : Nat → Option Insn) : Prop where
  i4818 : fetch 4818 = some (.sub64 .r3 (.reg .r2))
  i4819 : fetch 4819 = some (.stx .dword .r1 (Int.ofNat 160) .r3)
  i4820 : fetch 4820 = some (.ldx .dword .r3 .r1 (Int.ofNat 10664))
  i4821 : fetch 4821 = some (.add64 .r3 (.reg .r2))
  i4822 : fetch 4822 = some (.stx .dword .r1 (Int.ofNat 10664) .r3)

theorem chargeCu_pc (s : State) : (chargeCu s).pc = s.pc := rfl
theorem chargeCu_exitCode (s : State) : (chargeCu s).exitCode = s.exitCode := rfl
theorem chargeCu_cuConsumed (s : State) : (chargeCu s).cuConsumed = s.cuConsumed + 1 := rfl
theorem chargeCu_regions (s : State) : (chargeCu s).regions = s.regions := rfl
theorem chargeCu_regs (s : State) : (chargeCu s).regs = s.regs := rfl
theorem chargeCu_mem (s : State) : (chargeCu s).mem = s.mem := rfl
theorem chargeCu_cuBudget (s : State) : (chargeCu s).cuBudget = s.cuBudget := rfl
theorem RegFile.set_r3_r1 (rf : RegFile) (v : Nat) : (rf.set .r3 v).r1 = rf.r1 := by cases rf; rfl

theorem step_pc_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).pc = s.pc + 1 := by cases s; unfold step; rfl
theorem step_exit_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).exitCode = s.exitCode := by cases s; unfold step; rfl
theorem step_regions_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).regions = s.regions := by cases s; unfold step; rfl
theorem step_cu_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).cuConsumed = s.cuConsumed := by cases s; unfold step; rfl
theorem step_r1_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).regs.r1 = s.regs.r1 := by cases s; unfold step; exact RegFile.set_r3_r1 _ _
theorem step_mem_sub (s : State) : (step (.sub64 .r3 (.reg .r2)) s).mem = s.mem := by cases s; unfold step; rfl

theorem step_pc_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).pc = s.pc + 1 := by cases s; unfold step; rfl
theorem step_exit_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).exitCode = s.exitCode := by cases s; unfold step; rfl
theorem step_regions_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).regions = s.regions := by cases s; unfold step; rfl
theorem step_cu_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).cuConsumed = s.cuConsumed := by cases s; unfold step; rfl
theorem step_r1_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).regs.r1 = s.regs.r1 := by cases s; unfold step; rfl
theorem step_mem_add (s : State) : (step (.add64 .r3 (.reg .r2)) s).mem = s.mem := by cases s; unfold step; rfl

theorem step_pc_stx (s : State) (off : Nat) (src : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hW : s.regions.containsWritable (INPUT_START + off) 8 = true) :
    (step (.stx .dword .r1 (Int.ofNat off) src) s).pc = s.pc + 1 := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hW]
theorem step_exit_stx (s : State) (off : Nat) (src : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hW : s.regions.containsWritable (INPUT_START + off) 8 = true) :
    (step (.stx .dword .r1 (Int.ofNat off) src) s).exitCode = s.exitCode := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hW]
theorem step_regions_stx (s : State) (off : Nat) (src : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hW : s.regions.containsWritable (INPUT_START + off) 8 = true) :
    (step (.stx .dword .r1 (Int.ofNat off) src) s).regions = s.regions := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hW]
theorem step_cu_stx (s : State) (off : Nat) (src : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hW : s.regions.containsWritable (INPUT_START + off) 8 = true) :
    (step (.stx .dword .r1 (Int.ofNat off) src) s).cuConsumed = s.cuConsumed := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hW]
theorem step_r1_stx (s : State) (off : Nat) (src : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hW : s.regions.containsWritable (INPUT_START + off) 8 = true) :
    (step (.stx .dword .r1 (Int.ofNat off) src) s).regs.r1 = s.regs.r1 := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hW]

theorem step_pc_ldx (s : State) (off : Nat) (dst : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hR : s.regions.containsRange (INPUT_START + off) 8 = true) :
    (step (.ldx .dword dst .r1 (Int.ofNat off)) s).pc = s.pc + 1 := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hR]
theorem step_exit_ldx (s : State) (off : Nat) (dst : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hR : s.regions.containsRange (INPUT_START + off) 8 = true) :
    (step (.ldx .dword dst .r1 (Int.ofNat off)) s).exitCode = s.exitCode := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hR]
theorem step_regions_ldx (s : State) (off : Nat) (dst : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hR : s.regions.containsRange (INPUT_START + off) 8 = true) :
    (step (.ldx .dword dst .r1 (Int.ofNat off)) s).regions = s.regions := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hR]
theorem step_cu_ldx (s : State) (off : Nat) (dst : Reg) (hr1 : s.regs.r1 = INPUT_START)
    (hR : s.regions.containsRange (INPUT_START + off) 8 = true) :
    (step (.ldx .dword dst .r1 (Int.ofNat off)) s).cuConsumed = s.cuConsumed := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hR]
theorem step_r1_ldx (s : State) (off : Nat) (hr1 : s.regs.r1 = INPUT_START)
    (hR : s.regions.containsRange (INPUT_START + off) 8 = true) :
    (step (.ldx .dword .r3 .r1 (Int.ofNat off)) s).regs.r1 = s.regs.r1 := by
  have haddr : effectiveAddr (s.regs.get .r1) (Int.ofNat off) = INPUT_START + off := by
    simp only [RegFile.get]; rw [hr1]; exact effectiveAddr_input off
  simp only [step, haddr, Width.bytes]; rw [if_pos hR]
  exact RegFile.set_r3_r1 s.regs _
theorem step_mem_ldx (s : State) (off : Int) :
    (step (.ldx .dword .r3 .r1 off) s).mem = s.mem := by
  unfold step; dsimp only; split
  · rfl
  · split <;> rfl

theorem allowed_src_balance {x : Nat} (h1 : 160 ≤ x) (h2 : x < 168) : AllowedTransferByte x := by
  right; left; simp only [off_source_balance]; exact ⟨h1, h2⟩
theorem allowed_dst_balance {x : Nat} (h1 : 10664 ≤ x) (h2 : x < 10672) : AllowedTransferByte x := by
  right; right; right; right; right; simp only [off_destination_balance]; exact ⟨h1, h2⟩

theorem balance_write_cluster_preserves
    (fetch : Nat → Option Insn) (hc : BalanceWritesCode fetch)
    (m0 : Mem) (s : State)
    (hframe : PreservesOutsideFields m0 s.mem)
    (hpc : s.pc = 4818) (hexit : s.exitCode = none)
    (hr1 : s.regs.r1 = INPUT_START)
    (hbudget : s.cuConsumed + 5 ≤ s.cuBudget)
    (hread : s.regions.containsRange (INPUT_START + 10664) 8 = true)
    (hwriteS : s.regions.containsWritable (INPUT_START + 160) 8 = true)
    (hwriteD : s.regions.containsWritable (INPUT_START + 10664) 8 = true) :
    PreservesOutsideFields m0 (executeFn fetch s 5).mem := by
  let i1 := Insn.sub64 .r3 (.reg .r2)
  let i2 := Insn.stx .dword .r1 (Int.ofNat 160) .r3
  let i3 := Insn.ldx .dword .r3 .r1 (Int.ofNat 10664)
  let i4 := Insn.add64 .r3 (.reg .r2)
  let i5 := Insn.stx .dword .r1 (Int.ofNat 10664) .r3
  let s1 := chargeCu (step i1 s)
  let s2 := chargeCu (step i2 s1)
  let s3 := chargeCu (step i3 s2)
  let s4 := chargeCu (step i4 s3)
  let s5 := chargeCu (step i5 s4)
  have h1r1 : s1.regs.r1 = INPUT_START := by
    show (chargeCu (step i1 s)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_sub, hr1]
  have h1reg : s1.regions = s.regions := by
    show (chargeCu (step i1 s)).regions = s.regions
    rw [chargeCu_regions, step_regions_sub]
  have h1pc : s1.pc = 4819 := by
    show (chargeCu (step i1 s)).pc = 4819
    rw [chargeCu_pc, step_pc_sub, hpc]
  have h1exit : s1.exitCode = none := by
    show (chargeCu (step i1 s)).exitCode = none
    rw [chargeCu_exitCode, step_exit_sub, hexit]
  have h1cu : s1.cuConsumed = s.cuConsumed + 1 := by
    show (chargeCu (step i1 s)).cuConsumed = s.cuConsumed + 1
    rw [chargeCu_cuConsumed, step_cu_sub]
  have hw1 : s1.regions.containsWritable (INPUT_START + 160) 8 = true := by
    rw [h1reg]; exact hwriteS
  have h2r1 : s2.regs.r1 = INPUT_START := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_stx s1 160 .r3 h1r1 hw1, h1r1]
  have h2reg : s2.regions = s.regions := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).regions = s.regions
    rw [chargeCu_regions, step_regions_stx s1 160 .r3 h1r1 hw1, h1reg]
  have h2pc : s2.pc = 4820 := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).pc = 4820
    rw [chargeCu_pc, step_pc_stx s1 160 .r3 h1r1 hw1, h1pc]
  have h2exit : s2.exitCode = none := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).exitCode = none
    rw [chargeCu_exitCode, step_exit_stx s1 160 .r3 h1r1 hw1, h1exit]
  have h2cu : s2.cuConsumed = s.cuConsumed + 2 := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).cuConsumed = s.cuConsumed + 2
    rw [chargeCu_cuConsumed, step_cu_stx s1 160 .r3 h1r1 hw1, h1cu]
  have hr2 : s2.regions.containsRange (INPUT_START + 10664) 8 = true := by
    rw [h2reg]; exact hread
  have h3r1 : s3.regs.r1 = INPUT_START := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_ldx s2 10664 h2r1 hr2, h2r1]
  have h3reg : s3.regions = s.regions := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).regions = s.regions
    rw [chargeCu_regions, step_regions_ldx s2 10664 .r3 h2r1 hr2, h2reg]
  have h3pc : s3.pc = 4821 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).pc = 4821
    rw [chargeCu_pc, step_pc_ldx s2 10664 .r3 h2r1 hr2, h2pc]
  have h3exit : s3.exitCode = none := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).exitCode = none
    rw [chargeCu_exitCode, step_exit_ldx s2 10664 .r3 h2r1 hr2, h2exit]
  have h3cu : s3.cuConsumed = s.cuConsumed + 3 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).cuConsumed = s.cuConsumed + 3
    rw [chargeCu_cuConsumed, step_cu_ldx s2 10664 .r3 h2r1 hr2, h2cu]
  have h4r1 : s4.regs.r1 = INPUT_START := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_add s3, h3r1]
  have h4reg : s4.regions = s.regions := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).regions = s.regions
    rw [chargeCu_regions, step_regions_add s3, h3reg]
  have h4pc : s4.pc = 4822 := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).pc = 4822
    rw [chargeCu_pc, step_pc_add s3, h3pc]
  have h4exit : s4.exitCode = none := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).exitCode = none
    rw [chargeCu_exitCode, step_exit_add s3, h3exit]
  have h4cu : s4.cuConsumed = s.cuConsumed + 4 := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).cuConsumed = s.cuConsumed + 4
    rw [chargeCu_cuConsumed, step_cu_add s3, h3cu]
  have hw4 : s4.regions.containsWritable (INPUT_START + 10664) 8 = true := by
    rw [h4reg]; exact hwriteD
  have h1b : s1.cuBudget = s.cuBudget := by
    show (chargeCu (step i1 s)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget]
  have h2b : s2.cuBudget = s.cuBudget := by
    show (chargeCu (step i2 s1)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h1b]
  have h3b : s3.cuBudget = s.cuBudget := by
    show (chargeCu (step i3 s2)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h2b]
  have h4b : s4.cuBudget = s.cuBudget := by
    show (chargeCu (step i4 s3)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h3b]
  have hb0 : s.cuConsumed < s.cuBudget := by omega
  have hb1 : s1.cuConsumed < s1.cuBudget := by rw [h1cu, h1b]; omega
  have hb2 : s2.cuConsumed < s2.cuBudget := by rw [h2cu, h2b]; omega
  have hb3 : s3.cuConsumed < s3.cuBudget := by rw [h3cu, h3b]; omega
  have hb4 : s4.cuConsumed < s4.cuBudget := by rw [h4cu, h4b]; omega
  have f1 : PreservesOutsideFields m0 s1.mem := by
    show PreservesOutsideFields m0 (chargeCu (step i1 s)).mem
    rw [chargeCu_mem, step_mem_sub]; exact hframe
  have f2 : PreservesOutsideFields m0 s2.mem := by
    have hgood : ∀ i, i < 8 → AllowedTransferByte (160 + i) := by
      intro i hi; exact allowed_src_balance (by omega) (by omega)
    show PreservesOutsideFields m0 (chargeCu (step (.stx .dword .r1 (Int.ofNat 160) .r3) s1)).mem
    rw [chargeCu_mem]
    exact step_stx_dword_r1_preserves m0 s1 160 .r3 f1 h1r1 (by unfold INPUT_START; omega) hgood
  have f3 : PreservesOutsideFields m0 s3.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10664)) s2)).mem
    rw [chargeCu_mem, step_mem_ldx s2 (Int.ofNat 10664)]
    exact f2
  have f4 : PreservesOutsideFields m0 s4.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.add64 .r3 (.reg .r2)) s3)).mem
    rw [chargeCu_mem, step_mem_add]; exact f3
  have f5 : PreservesOutsideFields m0 s5.mem := by
    have hgood : ∀ i, i < 8 → AllowedTransferByte (10664 + i) := by
      intro i hi; exact allowed_dst_balance (by omega) (by omega)
    show PreservesOutsideFields m0 (chargeCu (step (.stx .dword .r1 (Int.ofNat 10664) .r3) s4)).mem
    rw [chargeCu_mem]
    exact step_stx_dword_r1_preserves m0 s4 10664 .r3 f4 h4r1 (by unfold INPUT_START; omega) hgood
  have hf1 : fetch s.pc = some i1 := by rw [hpc]; exact hc.i4818
  have hf2 : fetch s1.pc = some i2 := by rw [h1pc]; exact hc.i4819
  have hf3 : fetch s2.pc = some i3 := by rw [h2pc]; exact hc.i4820
  have hf4 : fetch s3.pc = some i4 := by rw [h3pc]; exact hc.i4821
  have hf5 : fetch s4.pc = some i5 := by rw [h4pc]; exact hc.i4822
  have e1 : executeFn fetch s 2 = executeFn fetch s1 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, executeFn_step fetch s 1 i1 hexit hb0 hf1]
  have e2 : executeFn fetch s1 1 = s2 := by
    rw [show (1 : Nat) = 0 + 1 from rfl,
      executeFn_step fetch s1 0 i2 h1exit hb1 hf2, executeFn_zero]
  have hleft : executeFn fetch s 2 = s2 := e1.trans e2
  have e3 : executeFn fetch s2 3 = executeFn fetch s3 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl,
      executeFn_step fetch s2 2 i3 h2exit hb2 hf3]
  have e4 : executeFn fetch s3 2 = executeFn fetch s4 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl,
      executeFn_step fetch s3 1 i4 h3exit hb3 hf4]
  have e5 : executeFn fetch s4 1 = s5 := by
    rw [show (1 : Nat) = 0 + 1 from rfl,
      executeFn_step fetch s4 0 i5 h4exit hb4 hf5, executeFn_zero]
  have hright : executeFn fetch s2 3 = s5 := (e3.trans e4).trans e5
  have hcomp : executeFn fetch s 5 = executeFn fetch s2 3 := by
    rw [show (5 : Nat) = 2 + 3 by omega, executeFn_compose, hleft]
  rw [hcomp, hright]
  exact f5

structure LamportsWritesCode (fetch : Nat → Option Insn) : Prop where
  i4826 : fetch 4826 = some (.ldx .dword .r3 .r1 80)
  i4827 : fetch 4827 = some (.sub64 .r3 (.reg .r2))
  i4828 : fetch 4828 = some (.stx .dword .r1 80 .r3)
  i4829 : fetch 4829 = some (.ldx .dword .r3 .r1 10584)
  i4830 : fetch 4830 = some (.add64 .r3 (.reg .r2))
  i4831 : fetch 4831 = some (.stx .dword .r1 10584 .r3)

theorem allowed_src_lamports {x : Nat} (h1 : 80 ≤ x) (h2 : x < 88) : AllowedTransferByte x := by
  left; simp only [off_source_lamports]; exact ⟨h1, h2⟩
theorem allowed_dst_lamports {x : Nat} (h1 : 10584 ≤ x) (h2 : x < 10592) : AllowedTransferByte x := by
  right; right; right; right; left; simp only [off_destination_lamports]; exact ⟨h1, h2⟩

theorem lamports_write_cluster_preserves
    (fetch : Nat → Option Insn) (hc : LamportsWritesCode fetch)
    (m0 : Mem) (s : State)
    (hframe : PreservesOutsideFields m0 s.mem)
    (hpc : s.pc = 4826) (hexit : s.exitCode = none)
    (hr1 : s.regs.r1 = INPUT_START)
    (hbudget : s.cuConsumed + 6 ≤ s.cuBudget)
    (hreadS : s.regions.containsRange (INPUT_START + 80) 8 = true)
    (hwriteS : s.regions.containsWritable (INPUT_START + 80) 8 = true)
    (hreadD : s.regions.containsRange (INPUT_START + 10584) 8 = true)
    (hwriteD : s.regions.containsWritable (INPUT_START + 10584) 8 = true) :
    PreservesOutsideFields m0 (executeFn fetch s 6).mem := by
  let i1 := Insn.ldx .dword .r3 .r1 (Int.ofNat 80)
  let i2 := Insn.sub64 .r3 (.reg .r2)
  let i3 := Insn.stx .dword .r1 (Int.ofNat 80) .r3
  let i4 := Insn.ldx .dword .r3 .r1 (Int.ofNat 10584)
  let i5 := Insn.add64 .r3 (.reg .r2)
  let i6 := Insn.stx .dword .r1 (Int.ofNat 10584) .r3
  let s1 := chargeCu (step i1 s)
  let s2 := chargeCu (step i2 s1)
  let s3 := chargeCu (step i3 s2)
  let s4 := chargeCu (step i4 s3)
  let s5 := chargeCu (step i5 s4)
  let s6 := chargeCu (step i6 s5)
  have h1r1 : s1.regs.r1 = INPUT_START := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_ldx s 80 hr1 hreadS, hr1]
  have h1reg : s1.regions = s.regions := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).regions = s.regions
    rw [chargeCu_regions, step_regions_ldx s 80 .r3 hr1 hreadS]
  have h1pc : s1.pc = 4827 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).pc = 4827
    rw [chargeCu_pc, step_pc_ldx s 80 .r3 hr1 hreadS, hpc]
  have h1exit : s1.exitCode = none := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).exitCode = none
    rw [chargeCu_exitCode, step_exit_ldx s 80 .r3 hr1 hreadS, hexit]
  have h1cu : s1.cuConsumed = s.cuConsumed + 1 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).cuConsumed = s.cuConsumed + 1
    rw [chargeCu_cuConsumed, step_cu_ldx s 80 .r3 hr1 hreadS]
  have h1b : s1.cuBudget = s.cuBudget := by
    show (chargeCu (step i1 s)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget]
  have h2r1 : s2.regs.r1 = INPUT_START := by
    show (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_sub s1, h1r1]
  have h2reg : s2.regions = s.regions := by
    show (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).regions = s.regions
    rw [chargeCu_regions, step_regions_sub s1, h1reg]
  have h2pc : s2.pc = 4828 := by
    show (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).pc = 4828
    rw [chargeCu_pc, step_pc_sub s1, h1pc]
  have h2exit : s2.exitCode = none := by
    show (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).exitCode = none
    rw [chargeCu_exitCode, step_exit_sub s1, h1exit]
  have h2cu : s2.cuConsumed = s.cuConsumed + 2 := by
    show (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).cuConsumed = s.cuConsumed + 2
    rw [chargeCu_cuConsumed, step_cu_sub s1, h1cu]
  have h2b : s2.cuBudget = s.cuBudget := by
    show (chargeCu (step i2 s1)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h1b]
  have hw2 : s2.regions.containsWritable (INPUT_START + 80) 8 = true := by
    rw [h2reg]; exact hwriteS
  have h3r1 : s3.regs.r1 = INPUT_START := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_stx s2 80 .r3 h2r1 hw2, h2r1]
  have h3reg : s3.regions = s.regions := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).regions = s.regions
    rw [chargeCu_regions, step_regions_stx s2 80 .r3 h2r1 hw2, h2reg]
  have h3pc : s3.pc = 4829 := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).pc = 4829
    rw [chargeCu_pc, step_pc_stx s2 80 .r3 h2r1 hw2, h2pc]
  have h3exit : s3.exitCode = none := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).exitCode = none
    rw [chargeCu_exitCode, step_exit_stx s2 80 .r3 h2r1 hw2, h2exit]
  have h3cu : s3.cuConsumed = s.cuConsumed + 3 := by
    show (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).cuConsumed = s.cuConsumed + 3
    rw [chargeCu_cuConsumed, step_cu_stx s2 80 .r3 h2r1 hw2, h2cu]
  have h3b : s3.cuBudget = s.cuBudget := by
    show (chargeCu (step i3 s2)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h2b]
  have hr3 : s3.regions.containsRange (INPUT_START + 10584) 8 = true := by
    rw [h3reg]; exact hreadD
  have h4r1 : s4.regs.r1 = INPUT_START := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_ldx s3 10584 h3r1 hr3, h3r1]
  have h4reg : s4.regions = s.regions := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).regions = s.regions
    rw [chargeCu_regions, step_regions_ldx s3 10584 .r3 h3r1 hr3, h3reg]
  have h4pc : s4.pc = 4830 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).pc = 4830
    rw [chargeCu_pc, step_pc_ldx s3 10584 .r3 h3r1 hr3, h3pc]
  have h4exit : s4.exitCode = none := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).exitCode = none
    rw [chargeCu_exitCode, step_exit_ldx s3 10584 .r3 h3r1 hr3, h3exit]
  have h4cu : s4.cuConsumed = s.cuConsumed + 4 := by
    show (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).cuConsumed = s.cuConsumed + 4
    rw [chargeCu_cuConsumed, step_cu_ldx s3 10584 .r3 h3r1 hr3, h3cu]
  have h4b : s4.cuBudget = s.cuBudget := by
    show (chargeCu (step i4 s3)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h3b]
  have h5r1 : s5.regs.r1 = INPUT_START := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).regs.r1 = INPUT_START
    rw [chargeCu_regs, step_r1_add s4, h4r1]
  have h5reg : s5.regions = s.regions := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).regions = s.regions
    rw [chargeCu_regions, step_regions_add s4, h4reg]
  have h5pc : s5.pc = 4831 := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).pc = 4831
    rw [chargeCu_pc, step_pc_add s4, h4pc]
  have h5exit : s5.exitCode = none := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).exitCode = none
    rw [chargeCu_exitCode, step_exit_add s4, h4exit]
  have h5cu : s5.cuConsumed = s.cuConsumed + 5 := by
    show (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).cuConsumed = s.cuConsumed + 5
    rw [chargeCu_cuConsumed, step_cu_add s4, h4cu]
  have h5b : s5.cuBudget = s.cuBudget := by
    show (chargeCu (step i5 s4)).cuBudget = s.cuBudget
    rw [chargeCu_cuBudget, step_preserves_cuBudget, h4b]
  have hw5 : s5.regions.containsWritable (INPUT_START + 10584) 8 = true := by
    rw [h5reg]; exact hwriteD
  have f1 : PreservesOutsideFields m0 s1.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 80)) s)).mem
    rw [chargeCu_mem, step_mem_ldx s (Int.ofNat 80)]
    exact hframe
  have f2 : PreservesOutsideFields m0 s2.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.sub64 .r3 (.reg .r2)) s1)).mem
    rw [chargeCu_mem, step_mem_sub]
    exact f1
  have f3 : PreservesOutsideFields m0 s3.mem := by
    have hgood : ∀ i, i < 8 → AllowedTransferByte (80 + i) := by
      intro i hi; exact allowed_src_lamports (by omega) (by omega)
    show PreservesOutsideFields m0 (chargeCu (step (.stx .dword .r1 (Int.ofNat 80) .r3) s2)).mem
    rw [chargeCu_mem]
    exact step_stx_dword_r1_preserves m0 s2 80 .r3 f2 h2r1 (by unfold INPUT_START; omega) hgood
  have f4 : PreservesOutsideFields m0 s4.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.ldx .dword .r3 .r1 (Int.ofNat 10584)) s3)).mem
    rw [chargeCu_mem, step_mem_ldx s3 (Int.ofNat 10584)]
    exact f3
  have f5 : PreservesOutsideFields m0 s5.mem := by
    show PreservesOutsideFields m0 (chargeCu (step (.add64 .r3 (.reg .r2)) s4)).mem
    rw [chargeCu_mem, step_mem_add]
    exact f4
  have f6 : PreservesOutsideFields m0 s6.mem := by
    have hgood : ∀ i, i < 8 → AllowedTransferByte (10584 + i) := by
      intro i hi; exact allowed_dst_lamports (by omega) (by omega)
    show PreservesOutsideFields m0 (chargeCu (step (.stx .dword .r1 (Int.ofNat 10584) .r3) s5)).mem
    rw [chargeCu_mem]
    exact step_stx_dword_r1_preserves m0 s5 10584 .r3 f5 h5r1 (by unfold INPUT_START; omega) hgood
  have hb0 : s.cuConsumed < s.cuBudget := by omega
  have hb1 : s1.cuConsumed < s1.cuBudget := by rw [h1cu, h1b]; omega
  have hb2 : s2.cuConsumed < s2.cuBudget := by rw [h2cu, h2b]; omega
  have hb3 : s3.cuConsumed < s3.cuBudget := by rw [h3cu, h3b]; omega
  have hb4 : s4.cuConsumed < s4.cuBudget := by rw [h4cu, h4b]; omega
  have hb5 : s5.cuConsumed < s5.cuBudget := by rw [h5cu, h5b]; omega
  have hf1 : fetch s.pc = some i1 := by rw [hpc]; exact hc.i4826
  have hf2 : fetch s1.pc = some i2 := by rw [h1pc]; exact hc.i4827
  have hf3 : fetch s2.pc = some i3 := by rw [h2pc]; exact hc.i4828
  have hf4 : fetch s3.pc = some i4 := by rw [h3pc]; exact hc.i4829
  have hf5 : fetch s4.pc = some i5 := by rw [h4pc]; exact hc.i4830
  have hf6 : fetch s5.pc = some i6 := by rw [h5pc]; exact hc.i4831
  have e1 : executeFn fetch s 3 = executeFn fetch s1 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, executeFn_step fetch s 2 i1 hexit hb0 hf1]
  have e2 : executeFn fetch s1 2 = executeFn fetch s2 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, executeFn_step fetch s1 1 i2 h1exit hb1 hf2]
  have e3 : executeFn fetch s2 1 = s3 := by
    rw [show (1 : Nat) = 0 + 1 from rfl,
      executeFn_step fetch s2 0 i3 h2exit hb2 hf3, executeFn_zero]
  have hleft : executeFn fetch s 3 = s3 := (e1.trans e2).trans e3
  have e4 : executeFn fetch s3 3 = executeFn fetch s4 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, executeFn_step fetch s3 2 i4 h3exit hb3 hf4]
  have e5 : executeFn fetch s4 2 = executeFn fetch s5 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, executeFn_step fetch s4 1 i5 h4exit hb4 hf5]
  have e6 : executeFn fetch s5 1 = s6 := by
    rw [show (1 : Nat) = 0 + 1 from rfl,
      executeFn_step fetch s5 0 i6 h5exit hb5 hf6, executeFn_zero]
  have hright : executeFn fetch s3 3 = s6 := (e4.trans e5).trans e6
  have hcomp : executeFn fetch s 6 = executeFn fetch s3 3 := by
    rw [show (6 : Nat) = 3 + 3 by omega, executeFn_compose, hleft]
  rw [hcomp, hright]
  exact f6

/-! ## Draft proof status

Proved in this module:
* generic frame lemmas for allowed writes (`writeByWidth_preservesOutsideFields`,
  `step_stx_dword_r1_preserves`, `step_st_byte_r1_preserves`);
* the source/destination balance write cluster at PCs 4818--4822
  (`balance_write_cluster_preserves`) with `executeFn_step` /
  `executeFn_compose`;
* the source/destination lamports write cluster at PCs 4826--4831
  (`lamports_write_cluster_preserves`);
* delegate allowance/tag writes are covered by the step frame lemmas
  (offsets 217 and 168).

Remaining `sorry`: the main theorem below still needs the whole-run connection
from entrypoint PC 198 through the successful Transfer path, the environment
region/read-write side conditions, and the fetch pins for the cluster code
predicates.  Those pins are left explicit as hypotheses so this draft does not
add `native_decide` static checks.
-/

/-! ## Main draft theorem -/

/-- **Draft statement (b-043).** A clean exit-0 run of deployed p-token from the
    entrypoint, on a Transfer with three distinct accounts and a no-data
    authority, leaves every memory byte outside the source/destination
    balances, source allowance, source delegate tag and lamports unchanged. -/
theorem transfer_preserves_unmentioned_fields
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
    PreservesOutsideFields s0.mem (executeFn (Runner.fetchFromArray insns) s0 n).mem := by
  sorry

end Examples.PTokenTransferFields
