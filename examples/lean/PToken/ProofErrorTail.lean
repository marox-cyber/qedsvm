import PToken.TransferSuccess

namespace Examples.PTokenTransferProof

open SVM.SBPF Examples.PTokenErrorTail Examples.PTokenErrorConvert Examples.PTokenTransferSpec Examples.PTokenTransferSuccess
open Examples.PTokenReadableFields
open Examples.PTokenSuccessPaths

/-! ### Error tail entry at PC 4725 -/

private def flow4725CheckOn (insns : Array Insn) : Bool :=
  let f := Runner.fetchFromArray insns
  decide (f 4725 = some (.mov64 .r1 (.reg .r6))) &&
  decide (f 4726 = some (.mov64 .r2 (.reg .r7))) &&
  decide (f 4727 = some (.call_local 6864)) &&
  decide (f 4728 = some (.mov64 .r1 (.reg .r6))) &&
  decide (f 4729 = some (.mov64 .r2 (.reg .r7))) &&
  decide (f 4730 = some (.ja 3541))

private def flow4725Check : Bool := ptokenInsns.all flow4725CheckOn

private theorem flow4725Check_ok : flow4725Check = true := by native_decide

structure Flow4725Code (fetch : Nat → Option Insn) : Prop where
  i4725 : fetch 4725 = some (.mov64 .r1 (.reg .r6))
  i4726 : fetch 4726 = some (.mov64 .r2 (.reg .r7))
  i4727 : fetch 4727 = some (.call_local 6864)
  i4728 : fetch 4728 = some (.mov64 .r1 (.reg .r6))
  i4729 : fetch 4729 = some (.mov64 .r2 (.reg .r7))
  i4730 : fetch 4730 = some (.ja 3541)

private theorem flow4725Code_pinned :
    ∀ insns, ptokenInsns = some insns → Flow4725Code (Runner.fetchFromArray insns) := by
  have h := flow4725Check_ok
  unfold flow4725Check at h
  intro insns hp
  rw [hp, Option.all_some] at h
  simp only [flow4725CheckOn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

set_option maxHeartbeats 1000000 in
theorem tail3541_fails_closed (fetch : Nat → Option Insn) (hc : TailCode fetch)
    (hob : BudgetOblivious fetch) (u : State) (hpc : u.pc = 3541) (hcs : u.callStack = [])
    (h0 : u.exitCode = none) : FailsClosed fetch u := by
  let B := u.cuConsumed + u.cuBudget + 20
  let u' : State := { u with cuBudget := B }
  let w := chargeCu (step (.call_local 116) u')
  have hw : w.pc = 116 ∧ w.exitCode = none ∧ w.cuConsumed = u.cuConsumed + 1 ∧
      w.cuBudget = B ∧ ∃ F : CallFrame, w.callStack = [F] ∧ F.retPc = 3542 := by
    simp [w, u', step, hpc, h0, hcs, MAX_CALL_DEPTH]
  obtain ⟨hwpc, hw0, hwcu, hwB, F, hwcs, hFret⟩ := hw
  have hpre1 : ∀ m, executeFn fetch u' (m + 1) = executeFn fetch w m := by
    intro m
    rw [executeFn_step fetch u' m _ h0 (by simp [u', B]; omega)
      (by show fetch u.pc = _; rw [hpc]; exact hc.i3541)]
  obtain ⟨k1, hk1, hzpc, hz0, hzcu, hzQ⟩ :=
    error_convert_spec (w.regs.get .r0) (w.regs.get .r1) (w.regs.get .r2)
      (callStackIs w.callStack) (pcFree_callStackIs _) fetch hc.conv w (holdsFor_conv_pre w)
      hwpc hw0 (by rw [hwcu, hwB]; omega)
  generalize hz : executeFn fetch w k1 = z at hzpc hz0 hzcu hzQ
  have hzr0 : z.regs.get .r0 = convVal (w.regs.get .r2) (variant32 (w.regs.get .r1)) := by
    have := conv_post hzQ
    exact this.1
  have hzcs : z.callStack = [F] := by
    have := conv_post hzQ
    rw [← hwcs]
    exact this.2
  let z1 := chargeCu (step .exit z)
  have hz1 : z1.pc = 3542 ∧ z1.exitCode = none ∧ z1.callStack = [] ∧
      z1.regs.get .r0 = z.regs.get .r0 ∧ z1.cuConsumed = z.cuConsumed + 1 ∧
      z1.cuBudget = B := by
    have hzB : z.cuBudget = B := by rw [← hz, executeFn_preserves_cuBudget, hwB]
    simp only [z1, step, hzcs, chargeCu]
    refine ⟨hFret, hz0, ?_, ?_, ?_, hzB⟩ <;> first | trivial | rfl | (cases F; rfl)
  have hzB : z.cuBudget = B := by rw [← hz, executeFn_preserves_cuBudget, hwB]
  have hrun : executeFn fetch u' (k1 + 2 + 1) = executeFn fetch z1 1 := by
    rw [show k1 + 2 + 1 = (k1 + 2) + 1 from by omega, hpre1 (k1 + 2),
      executeFn_compose, hz, show (2 : Nat) = 1 + 1 from rfl,
      executeFn_step fetch z 1 _ hz0 (by rw [hzB]; omega) (by rw [hzpc]; exact hc.i197)]
  refine failsClosed_of_raised fetch hob u B (by simp only [B]; omega) (k1 + 2 + 1)
    (convVal (w.regs.get .r2) (variant32 (w.regs.get .r1))) ?_ (convVal_ne_zero _ _)
  show (executeFn fetch u' (k1 + 2 + 1)).exitCode = _
  rw [hrun, show (1 : Nat) = 0 + 1 from rfl,
    executeFn_step fetch z1 0 _ hz1.2.1 (by rw [hz1.2.2.2.2.1, hz1.2.2.2.2.2]; omega)
      (by rw [hz1.1]; exact hc.i3542), executeFn_zero]
  simp only [chargeCu, step, hz1.2.2.1]
  rw [hz1.2.2.2.1, hzr0]

set_option maxHeartbeats 1000000 in
theorem tail4728_fails_closed (fetch : Nat → Option Insn) (hc : TailCode fetch)
    (hob : BudgetOblivious fetch) (hc4 : Flow4725Code fetch) (u : State)
    (hpc : u.pc = 4728) (hcs : u.callStack = []) (h0 : u.exitCode = none) :
    FailsClosed fetch u := by
  have h1 : (chargeCu (step (.mov64 .r1 (.reg .r6)) u)).pc = 4729 := by simp [step, hpc]
  have h2 : (chargeCu (step (.mov64 .r2 (.reg .r7))
      (chargeCu (step (.mov64 .r1 (.reg .r6)) u)))).pc = 4730 := by simp [step, hpc]
  have h3 : (chargeCu (step (.ja 3541)
      (chargeCu (step (.mov64 .r2 (.reg .r7))
        (chargeCu (step (.mov64 .r1 (.reg .r6)) u)))))).pc = 3541 := by simp [step, hpc]
  apply failsClosed_step fetch u _ h0 (by rw [hpc]; exact hc4.i4728)
  apply failsClosed_step fetch _ _ (by simp [step, h0]) (by rw [h1]; exact hc4.i4729)
  apply failsClosed_step fetch _ _ (by simp [step, h0]) (by rw [h2]; exact hc4.i4730)
  exact tail3541_fails_closed fetch hc hob _ h3 (by simp [step, hcs]) (by simp [step, h0])

theorem tail4725_fails_closed (fetch : Nat → Option Insn) (hc : TailCode fetch)
    (hob : BudgetOblivious fetch) (hc4 : Flow4725Code fetch) (u : State)
    (hpc : u.pc = 4725) (hcs : u.callStack = []) (h0 : u.exitCode = none) :
    FailsClosed fetch u := by
  have h1 : (chargeCu (step (.mov64 .r1 (.reg .r6)) u)).pc = 4726 := by simp [step, hpc]
  let s2 := chargeCu (step (.mov64 .r2 (.reg .r7))
    (chargeCu (step (.mov64 .r1 (.reg .r6)) u)))
  have h2pc : s2.pc = 4727 := by simp [s2, step, hpc]
  have h2cs : s2.callStack = [] := by simp [s2, step, hcs]
  have h2exit : s2.exitCode = none := by simp [s2, step, h0]
  apply failsClosed_step fetch u _ h0 (by rw [hpc]; exact hc4.i4725)
  apply failsClosed_step fetch _ _ (by simp [step, h0]) (by rw [h1]; exact hc4.i4726)
  apply failsClosed_call fetch s2 6864 h2exit (by rw [h2pc]; exact hc4.i4727)
  intro v hvcs hvpc hv0
  exact tail4728_fails_closed fetch hc hob hc4 v (by rw [hvpc, h2pc])
    (by rw [hvcs, h2cs]) hv0

/-- On the real decoded program, every top-level state at PC 4725 fails closed. -/
theorem ptoken_4725_fails_closed (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s : State) (hpc : s.pc = 4725) (hcs : s.callStack = []) (h0 : s.exitCode = none) :
    FailsClosed (Runner.fetchFromArray insns) s := by
  have h := tailCheck_ok.2
  rw [tailCheck, hp, Option.all_some] at h
  obtain ⟨hc, hob⟩ := tailCheckOn_sound insns h
  exact tail4725_fails_closed _ hc hob (flow4725Code_pinned insns hp) s hpc hcs h0

/-- A top-level state at PC 4725 cannot later halt cleanly with exit code 0. -/
theorem ptoken_4725_no_clean_exit_zero (insns : Array Insn) (hp : ptokenInsns = some insns)
    (s : State) (hpc : s.pc = 4725) (hcs : s.callStack = []) (h0 : s.exitCode = none)
    (n : Nat) (hexit : (executeFn (Runner.fetchFromArray insns) s n).exitCode = some 0)
    (hvm : (executeFn (Runner.fetchFromArray insns) s n).vmError = none) : False := by
  have hfc := ptoken_4725_fails_closed insns hp s hpc hcs h0
  have hsome := hfc n hexit
  simp [hvm] at hsome



end Examples.PTokenTransferProof
