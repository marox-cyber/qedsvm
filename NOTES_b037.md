# b-037 preparation notes

## Location and environment

- Work folder: `~/b037` (real path in this sandbox:
  `/workspace/chats/48ecc39eceac600584599414/b037`).
- Repo clone: `QEDGen/qedsvm` at pinned commit
  `898859599c83c436365c10ae1b0802ede014ca5b` (verified).
- **Blocked environment item:** `$HOME/.local/bin/boxd` does not exist in this
  sandbox and host `lean-b031` does not resolve. The work below was done on
  this sandbox's Lean 4.30.0 install, not on `lean-b031`. No PR was opened.
  The draft files were pushed to branch `draft-b037` of the fork (see the
  Draft branch section below).
- Toolchain installed locally: `leanprover/lean4:v4.30.0` via elan
  (`$HOME/.elan/bin`).

## Files prepared

- `examples/lean/PToken/TransferSuccess.lean` — supporting Lean proofs.
- `examples/lean/PToken/Proof.lean` — main `Proof.lean` draft/skeleton.
- `Proof.lean` (repo root) — imports `PToken.Proof`.

## What is ready (proved, subject to local build check)

- Inspected `PToken.TransferSpec` (`transfer_requires`,
  `transfer_native_requires`, `transfer_zero_requires`), `SuccessPaths`,
  `SuccessInputs`, `ReadableFields`, `ErrorTail`, `FailClosed`, `PathCond`,
  generated lifts, and `success-proof-inputs.json`.
- `signedAuthority_of_TransferAuthority`: with authority data length `0`, the
  two multisig disjuncts of `TransferAuthority` are impossible. Proved.
- `signedAuthority_of_edge_4825`, `_4832`, `_5250`: derive signed owner or
  signed delegate from each existing edge theorem using authority-no-data.
  Proved.
- `signedAuthority_of_reachesEdge`: combines the three edges into one
  `ReachesTransferEdge` predicate (some step `k <= n` at top level has PC
  4825, 4832, or 5250). Proved from existing theorems.
- `allowance_of_delegate_edge`: **now proved (no `sorry`)**. Under
  `authorityNoData` (`authority data length = 0`), `allowanceAbsMap` extends
  the checked abstract map with the assumed input word at offset 21096 = 0
  (`absStepA authorityNoDataAssumed`). `native_decide` verifies the refined
  `absCheck` and the `iguardCheck` pins: at PC 5218, `r4 = inLoad dword 217`
  and `r2 = inLoad dword 31361`. The edge path conditions then give either the
  PC 5218 fall-through guard fact (allowance) or, on an owner route, the four
  owner-key guards (contradicting `h_not_owner`). Hence
  `transferAmount s0 <= delegatedAmount s0`.
- `requirement_of_reachesEdge`: yields the full candidate requirement
  (owner signed, or delegate signed with `amount <= delegated_amount`) with
  both open lemmas now discharged except `exitZero_reachesTransferEdge`.
- Draft predicates: `authorityNoData`, `TransferSuccessRequires`,
  `SignedAuthority`, `ReachesTransferEdge`; input offsets `217`
  (`delegated_amount`), `31360` (instruction discriminator), `31361` (amount,
  valid with no-data authority).

## Open lemmas / what depends on the unpublished statement

1. `exitZero_reachesTransferEdge`
   (`examples/lean/PToken/Proof.lean`): still `sorry`. **Blocker found in
   the draft statement itself:** the draft has no hypothesis that `s0` is
   live (`s0.exitCode = none`, and likely `s0.vmError = none`). With `n = 0`,
   any `s0` with `s0.pc = 198`, `s0.exitCode = some 0`, and the required
   memory fields already satisfies `h_exit`, but the run never reaches a
   Transfer edge at `k = 0`, so the statement as written is false. Once the
   official statement (or a live-run hypothesis) rules this out, the
   remaining bridge is still open: show that a top-level run to the single
   program exit PC 3542 with `exitCode = some 0` avoids the error tail
   (3536/3541) and cannot leave through any of the other success-edge
   predecessors, using `ErrorTail`/`PanicChain` fail-closed facts, the
   existing `PathCond`/`StaticReach` cuts, and input-pinned guards (the new
   `absStepA` map with `authorityNoDataAssumed` is a useful starting point).

Exact theorem statement is unpublished, so adapt when it opens:
- likely name/namespace and exact hypothesis names;
- whether "succeeded" means `exitCode = some 0`, or `Outcome = .ok 0` /
  also `vmError = none`;
- whether state is given directly (`s0` with `pc = 198`) or through
  `Runner.runElf` / `runElfForExit`;
- how "3 distinct accounts" and "authority with no data" are represented
  (duplicate markers `255`, data length `0`);
- whether the official conclusion includes `amount <= delegated_amount` and
  which input offset it uses for `amount`;
- whether source/destination data length 165 belongs in hypotheses or
  conclusion.

## Immediate tasks when the bounty opens

1. Paste official theorem statement into `examples/lean/PToken/Proof.lean`
   and adjust predicate/offset names. Add the live initial-state hypotheses
   (`exitCode = none`, etc.) if the official statement does not supply them.
2. Finish `exitZero_reachesTransferEdge`; remove the last `sorry`.
3. Register new modules in `lakefile.lean` (`Examples` roots) and
   `AxiomAudit.lean` if required, then run:
   `lake build PToken.Proof` (with real cargo/leanbridge available) and the
   repo's no-sorry/axiom gates.
4. Confirm on `lean-b031` with the official `boxd` tooling before pushing.

## Local Lean check result

- `PToken.TransferSpec` and its dependencies built successfully with Lean
  `4.30.0` (384 jobs, `EXIT:0`). Local check used a temporary stub for the
  missing `cargo`/leanbridge and temporarily skipped the unrelated heavy
  `SVM/Native/BpfLoaderUpgradeable` module; tracked files were restored,
  `git status` shows only the four new files.
- `lake env lean examples/lean/PToken/TransferSuccess.lean` passes with no
  `sorry` and no warnings after the allowance proof.
- `lake env lean examples/lean/PToken/Proof.lean` and root `Proof.lean` pass;
  the only warning is the expected `sorry` in `exitZero_reachesTransferEdge`.
- Axioms: `signedAuthority_of_TransferAuthority` uses only standard
  (`propext`, `Quot.sound`); `signedAuthority_of_reachesEdge` adds the
  existing `native_decide` axioms from `SuccessPaths`/`PanicChain`, no
  `sorryAx`. After the allowance proof, `allowance_of_delegate_edge` uses the
  standard axioms plus the new `native_decide` pins (`allowanceAbsOk`,
  `allowance5218Ok`, `allowanceOwnerOk`) and the existing SuccessPaths
  axioms, with no `sorryAx`. Only `exitZero_reachesTransferEdge` (and
  theorems depending on it, including `requirement_of_reachesEdge` and
  `transfer_succeeds_requires`) still include `sorryAx`.

## Draft branch

- Pushed to fork `https://github.com/marox-cyber/qedsvm`, branch
  `draft-b037`, based on pinned commit
  `898859599c83c436365c10ae1b0802ede014ca5b`. This update closes
  `allowance_of_delegate_edge` and leaves only
  `exitZero_reachesTransferEdge` as `sorry`. No pull request opened.
