# b-038 preparation notes

## Location and environment

- Work folder: `/tmp/qedsvm` (clone of `marox-cyber/qedsvm`).
- Repo clone: `QEDGen/qedsvm` at pinned commit
  `898859599c83c436365c10ae1b0802ede014ca5b` (verified, branch `draft-b038`).
- Checked environment: Lean 4.30.0 is not installed in this sandbox, so
  the draft was checked on lean-b031; examples and root Proof.lean pass with only the expected sorry. Build on the `lean-b031` machine
  with the prepared qedsvm cache.
- No PR was opened.

## Files prepared

- `examples/lean/PToken/Proof.lean` — main `Proof.lean` draft skeleton for
  b-038 (balance shift).
- `Proof.lean` (repo root) — imports `PToken.Proof`.

## What is ready (draft, not yet checked)

- Reuses `PToken.TransferSpec` (`transfer_requires`,
  `transfer_native_requires`, `transfer_zero_requires`) for the Transfer
  success-edge input facts.
- States the candidate theorem `transfer_debits_and_credits` (namespace
  `Examples.PTokenTransferBalanceProof`): a clean exit-0 run on a Transfer
  with three distinct accounts and a no-data authority leaves the source
  balance (input offset 160) reduced by the instruction amount (input
  offset 31361) and the destination balance (input offset 10664) increased
  by that amount modulo 2^64.
- Adds `balance_shift_core`: the arithmetic core of the H4b mutation
  (source `pre - amount + amount = pre`; destination credit is the identity
  when there is no u64 overflow). This is the only part of the proof that
  does not depend on the CFG bridge.
- Source debit is stated as an equality without modular wrap, matching the
  on-chain `amount <= balance` guard; destination credit is stated modulo
  2^64 because the bytes add without a check.

## Open lemmas / what depends on the unpublished statement

1. `exitZero_transferBalanceShift`
   (`examples/lean/PToken/Proof.lean`): `sorry`.
   Exact remaining work: connect a clean exit 0 to the H4b balance-mutation
   arm on every successful Transfer path, including the amount-0 and
   native-SOL variants, and show the source/destination balance writes above.
   The same CFG bridge as b-037 (`exitZero_reachesTransferEdge`) is the
   starting point; the added piece is tying the success-edge path to the
   H4b memory writes. The arithmetic of that mutation is now isolated in
   `balance_shift_core`.

2. The official theorem statement is unpublished, so adapt when it opens:
   - theorem name and namespace;
   - whether the conclusion uses `inU64`/memory reads of the final state or
     a higher-level `tokenAcctBalance`/`State` form;
   - whether source debit is stated as `pre - amount` or as an equality
     `post + amount = pre`;
   - whether the no-overflow condition for the destination is a hypothesis
     or the conclusion is purely modular;
   - whether native-SOL and zero-amount paths are in scope or excluded.

## Build instructions

On `lean-b031` (or any Lean 4.30.0 install with the prepared qedsvm cache):

```
cd qedsvm
lake env lean examples/lean/PToken/Proof.lean
lake env lean Proof.lean
```

Register `PToken.Proof` in `lakefile.lean` (`Examples` roots) if a full
`lake build Examples` is required. Run `#print axioms` on a scratch copy
(never in `Proof.lean`) to confirm only standard axioms.

## Draft branch

- Branch `draft-b038` of `https://github.com/marox-cyber/qedsvm`, based on
  pinned commit `898859599c83c436365c10ae1b0802ede014ca5b`.
  No pull request opened. `draft-b037` was not modified.
