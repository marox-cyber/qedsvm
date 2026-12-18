# b-037 preparation notes

## Location and environment

- Work folder: `~/b037` (real path in this sandbox:
  `/workspace/chats/48ecc39eceac600584599414/b037`).
- Repo clone: `QEDGen/qedsvm` at pinned commit
  `898859599c83c436365c10ae1b0802ede014ca5b` (verified).
- **Blocked environment item:** `$HOME/.local/bin/boxd` does not exist in this
  sandbox and host `lean-b031` does not resolve. The work below was done on
  this sandbox's Lean 4.30.0 install, not on `lean-b031`. No PR was opened and
  nothing was pushed.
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
- `requirement_of_reachesEdge`: yields the full candidate requirement
  (owner signed, or delegate signed with `amount <= delegated_amount`), using
  one open lemma for the allowance part.
- Draft predicates: `authorityNoData`, `TransferSuccessRequires`,
  `SignedAuthority`, `ReachesTransferEdge`; input offsets `217`
  (`delegated_amount`), `31360` (instruction discriminator), `31361` (amount,
  valid with no-data authority).

## Open lemmas / what depends on the unpublished statement

1. `exitZero_reachesTransferEdge`
   (`examples/lean/PToken/Proof.lean`): the main gap named in the bounty.
   A clean exit 0 from PC 198 under Transfer / 3 distinct accounts / no-data
   authority must visit PC 4825, 4832, or 5250. Currently `sorry`. Suggested
   route is in the docstring (shared exit PC 3542 + ErrorTail fail-closed +
   per-guard enforcement lifts + `PathCond.visits_one_of`/extension).
2. `allowance_of_delegate_edge`
   (`examples/lean/PToken/TransferSuccess.lean`): the delegate route's PC
   5218 check (`jlt r4, r2`) must give
   `transferAmount <= delegatedAmount` for the input fields. Currently
   `sorry`; needs register/input pinning from the delegate lift or an
   extended path-condition argument.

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
   and adjust predicate/offset names.
2. Finish `exitZero_reachesTransferEdge` and `allowance_of_delegate_edge`;
   remove both `sorry`s.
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
- `lake env lean examples/lean/PToken/TransferSuccess.lean` passes; only
  warning is the expected `sorry` in `allowance_of_delegate_edge`.
- `lake env lean examples/lean/PToken/Proof.lean` and root `Proof.lean` pass;
  only warning is the expected `sorry` in `exitZero_reachesTransferEdge`.
- Axioms: `signedAuthority_of_TransferAuthority` uses only standard
  (`propext`, `Quot.sound`); `signedAuthority_of_reachesEdge` adds the
  existing `native_decide` axioms from `SuccessPaths`/`PanicChain`, no
  `sorryAx`. `requirement_of_reachesEdge` and `transfer_succeeds_requires`
  currently include `sorryAx` from the two open lemmas above.
