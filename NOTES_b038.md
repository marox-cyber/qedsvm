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
- `examples/lean/PToken/TransferSuccessBalance.lean` — self-contained fork of
  b-037's `PToken.TransferSuccess` with ported allowance facts.
- `examples/lean/PToken/ProofCut.lean` — self-contained port of b-037 cut facts.

## What is ready (draft, not yet checked)

- Reuses `PToken.TransferSpec` (`transfer_requires`,
  `transfer_native_requires`, `transfer_zero_requires`) for the Transfer
  success-edge input facts.
- Ports b-037's `ReachesTransferEdge` predicate and `exitZero_reachesTransferEdge`
  (proved, no sorry) into `examples/lean/PToken/Proof.lean`, so the balance proof can be split into
  (1) reach an edge and (2) show the H4b balance writes on each edge path.
  Note: `exitZero_reachesTransferEdge` depends on `ptoken_4725_no_clean_exit_zero`,
  which is not yet defined; define it on lean-b031 following the `no_reach_200` /
  `no_reach_312` pattern in ProofCut.lean.
  The intended cut is the one recorded in NOTES_b037.md: stops
  {4825, 4832, 5250, 200, 312, 4725}, guard at PC 199 (`jeq r2, 3, 304`),
  with the non-Transfer arms excluded by the input layout gates.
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
- Adds `h4b_wraps_to_clean`, `h4b_balance_update`, `balance_shift_zero`,
  and `balance_shift_native`: arithmetic helpers connecting the H4b arm's
  wrapped writes (`wrapSub`/`wrapAdd`) to the clean subtraction/addition
  used in the theorem conclusion, plus the zero-amount and native-SOL
  variants. They reuse the existing `wrapSub_of_le` and `wrapAdd_of_lt`.
- Source debit is stated as an equality without modular wrap, matching the
  on-chain `amount <= balance` guard; destination credit is stated modulo
  2^64 because the bytes add without a check.
- Self-contained: `TransferSuccessBalance.lean` ports `allowanceAbsMap`,
  `allowanceAbsOk`, `allowance_sound`, `authorityNoDataAssumed`,
  `assumedHolds_of_authorityNoData` and related allowance facts from b-037's
  `TransferSuccess.lean`. `ProofCut.lean` imports only
  `PToken.TransferSuccessBalance`, never `PToken.TransferSuccess`.
- Removed `transfer_success_reaches_edge` / `transfer_success_requires_signed_authority`
  (which carried `sorry`) from the fork; kept `signedAuthority_of_reachesEdge`
  and `requirement_of_reachesEdge`.

## Open lemmas / what depends on the unpublished statement

1. `exitZero_reachesTransferEdge`
   (`examples/lean/PToken/Proof.lean`): proved (no sorry), modulo the undefined
   helper `ptoken_4725_no_clean_exit_zero`. The strengthened input hypotheses
   (full 64-bit account count, source and destination state bytes, instruction
   length) are ported from b-037. The reachability bridge is self-contained:
   it imports only `PToken.TransferSuccessBalance` (never `PToken.TransferSuccess`),
   and the allowance facts (`allowanceAbsMap`, `allowanceAbsOk`, `allowance_sound`,
   `authorityNoDataAssumed`, `assumedHolds_of_authorityNoData`) are ported into
   `TransferSuccessBalance.lean`.
   Remaining: define `ptoken_4725_no_clean_exit_zero` on lean-b031 following the
   `no_reach_200` / `no_reach_312` pattern in ProofCut.lean.
2. `exitZero_transferBalanceShift`
   (`examples/lean/PToken/Proof.lean`): `sorry`.
   Exact remaining work: tie each success-edge path (PC 4825 / 4832 / 5250)
   to the H4b balance-mutation arm and show the source balance loses
   `txAmount` and the destination gains it (mod 2^64), including the
   amount-0 and native-SOL variants. The reachability half is done; the
   remaining piece is a refinement from the VM-level edge path to the H4b
   memory writes (H4b spec + RefinesTransfer/FullHappyPath). The arithmetic
   of that mutation is isolated in `balance_shift_core`, `h4b_wraps_to_clean`,
   `h4b_balance_update`,
   `balance_shift_zero`, and `balance_shift_native`.
   Sub-steps still open:
   - on the PC 4825 and 4832 paths, show the H4b arm (authByte != 0,
     amount != 0, closeFlag != 1) is the one taken, so the source at input
     offset 160 becomes `wrapSub srcBalance txAmount` and the destination at
     offset 10664 becomes `wrapAdd dstBalance txAmount`;
   - on the PC 5250 path, the amount is 0, so balances are unchanged;
   - lift those wrapped writes through `h4b_balance_update` /
     `balance_shift_zero` to the clean equalities in the conclusion.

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
python3 scripts/assemble_b038.py   # assemble TransferSuccessBalance.lean from chunks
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
