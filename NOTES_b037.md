# b-037 preparation notes

## Location and environment

- Work folder: `~/b037` (sandbox path
  `/workspace/chats/48ecc39eceac600584599414/b037`).
- Fork/remote: `marox-cyber/qedsvm`, branch `draft-b037`, based on commit
  `4763734`. No pull request opened.
- Toolchain: Lean `4.30.0` via elan (`$HOME/.elan/bin`).
- `$HOME/.local/bin/boxd` and host `lean-b031` are not available in this
  sandbox; checks below ran locally with Lean 4.30.0.

## Files prepared

- `examples/lean/PToken/TransferSuccess.lean` — supporting Lean proofs.
- `examples/lean/PToken/Proof.lean` — entry point and main theorems.
- `examples/lean/PToken/ProofClean.lean` — CleanOrFault bridge.
- `examples/lean/PToken/ProofHalt.lean` — clean exit-0 ends at empty-stack `.exit`.
- `examples/lean/PToken/ProofErrorTail.lean` — stop 4725 fail-closed proofs.
- `examples/lean/PToken/ProofCut.lean` — static cut to PC 3542 and stops.
- `examples/lean/PToken/ProofCutChecks.lean` — stop 200 and checked stop-312 pins.
- `examples/lean/PToken/ProofCutHelpers.lean` — stop-312 stepping helpers.
- `examples/lean/PToken/ProofCut312First.lean` — stop-312 prefix to PC 307.
- `examples/lean/PToken/ProofCut312Mid.lean` — stop-312 middle to PC 4000.
- `examples/lean/PToken/ProofCut312.lean` — stop 312 contradiction.
- `Proof.lean` (repo root) — imports `PToken.Proof`.

## What is ready

- `requirement_of_reachesEdge` / `transfer_succeeds_requires` bookkeeping and
  `allowance_of_delegate_edge` (no `sorry`): reaching a Transfer success edge
  gives owner-signed or delegate-signed-within-allowance.
- `CleanOrFault`, `executeFn_cleanOrFault`, `executeFn_vmError_none`: a clean
  exit 0 never comes from a fault sentinel.
- Stop 4725: checked fail-closed pins (`ptoken_4725_fails_closed`,
  `ptoken_4725_no_clean_exit_zero`).
- Stop 200: `no_reach_200` from the PC 199 guard and checked byte pin.
- Stop 312: `no_reach_312` walks the guards from 305 through
  `307 -> 309 -> 311 -> 3998 -> 4000 -> 4001` using the pinned source length,
  destination duplicate/length, authority duplicate, instruction length and
  discriminator; `4001 -> 312 []` is statically unreachable.
- `top_level_exit_pc_3542`: every statically reachable `.exit` is PC 3542.
- `reaches3542_visits_cut`: every top-level run reaching 3542 first visits
  `cutStops = [4825, 4832, 5250, 200, 312, 4725]`.
- `exitZero_reachesTransferEdge` connects clean exit 0 to a success edge using
  the cuts, `no_reach_200`, `no_reach_312` and stop-4725 fail-closed proof.
- Decoded-input metadata: `success-proof-inputs.json` and `ReadableFields.lean`
  give `account_count` width 8 and `instruction.length` at offset 31352.
  The program reads byte 0 for the layout path and the full u64 count at PC 314
  everywhere the count is used.

## Strengthened hypotheses

`exitZero_reachesTransferEdge` and `transfer_succeeds_requires` keep the
live-state hypotheses (`s0.exitCode = none`, `s0.vmError = none`, entry
registers `r1 = INPUT_START`, `r10 = STACK_TOP`) and pin the full decoded
input bytes for a well-formed SPL Transfer:

- full u64 account count at 0 = 3 (`inU64 field_account_count = 3`)
- source data length at 88 = 165
- source state at 204 = 1
- destination duplicate marker at 10512 = 255
- destination data length at 10592 = 165
- destination state at 10708 = 1
- authority duplicate marker at 21016 = 255
- authority data length at 21096 = 0
- instruction length at 31352 = 9
- instruction discriminator at 31360 = 3

This excludes the earlier counterexample (u64 account count 259 and
instruction length 0). `TransferSpec.transfer_requires` remains stated at the
low-byte level because the direct success-edge guards read byte 0; the bridge
theorem carries the stronger full-width decoder pins.

## Local Lean check result

- `lake env lean examples/lean/PToken/Proof.lean` passes with Lean `4.30.0`
  (exit 0, no warnings/errors).
- `ProofCutHelpers.lean` has only the pre-existing unused `hcs` warning at
  line 52; stop-312, terminal-exit and bridge proofs compile without `sorry`.
- Axiom check: no `sorryAx`; standard axioms plus existing/checked
  `native_decide` pins.

## When the official statement opens

- Adapt names/namespace and the meaning of "succeeded"; match the official
  hypothesis/field names for account count, distinct accounts, authority data
  length and source/destination lengths.
- Register the new modules in `lakefile.lean` roots and `AxiomAudit.lean` as
  required, then run `lake build PToken.Proof` and the no-sorry/axiom gates.
- Confirm on `lean-b031` with `boxd` before opening a bounty PR.
