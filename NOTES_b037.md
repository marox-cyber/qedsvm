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
- `examples/lean/PToken/ProofErrorTail.lean` — CleanOrFault bridge and stop 4725 fail-closed proofs.
- `examples/lean/PToken/ProofCut.lean` — stop 200 contradiction and static cut to PC 3542.
- `Proof.lean` (repo root) — imports `PToken.Proof`.

## What is ready (proved, locally checked)

- `PToken.TransferSpec` (`transfer_requires`, `transfer_native_requires`,
  `transfer_zero_requires`), `SuccessPaths`, `SuccessInputs`,
  `ReadableFields`, `ErrorTail`, `PathCond`, generated lifts and
  `success-proof-inputs.json` inspected.
- `signedAuthority_of_TransferAuthority`: with authority data length `0`, the
  two multisig disjuncts of `TransferAuthority` are impossible. Proved.
- `signedAuthority_of_edge_4825`, `_4832`, `_5250`: derive signed owner or
  signed delegate from each existing edge theorem using authority-no-data.
  Proved.
- `signedAuthority_of_reachesEdge`: combines the three edges into one
  `ReachesTransferEdge` predicate (some step `k <= n` at top level has PC
  4825, 4832, or 5250). Proved.
- `allowance_of_delegate_edge`: **proved (no `sorry`)**. Under
  `authorityNoData`, `allowanceAbsMap` extends the checked abstract map with
  the assumed input word at offset 21096 = 0. `native_decide` verifies the
  refined `absCheck` and `iguardCheck` pins: at PC 5218, `r4 = inLoad dword 217`
  and `r2 = inLoad dword 31361`. The edge path conditions then give either the
  PC 5218 fall-through guard fact (allowance) or the owner-key guards
  (contradicting `h_not_owner`). Hence
  `transferAmount s0 <= delegatedAmount s0`.
- `requirement_of_reachesEdge`: yields the full candidate requirement
  (owner signed, or delegate signed with `amount <= delegated_amount`); only
  `exitZero_reachesTransferEdge` remains `sorry`.
- Draft predicates: `authorityNoData`, `TransferSuccessRequires`,
  `SignedAuthority`, `ReachesTransferEdge`; input offsets `217`
  (`delegated_amount`), `31360` (instruction discriminator), `31361` (amount,
  valid with no-data authority).
- **New fail-closed and clean/fault bridge lemmas (`ProofErrorTail.lean`, `ProofCut.lean`, imported by `Proof.lean`):**
  - `CleanOrFault s := s.vmError = none ∨ ∃ e, s.vmError = some e ∧
    s.exitCode = some e.toSentinel`; helpers for access/guard/hash/PDA/syscall
    steps, `executeFn_cleanOrFault`, `cleanOrFault_vmError_none`,
    `executeFn_vmError_none`, `toSentinel_ne_zero`.
  - Stop 4725 (error tail entry): checked pins `flow4725Check_ok`,
    `Flow4725Code`, `flow4725Code_pinned`; `tail3541_fails_closed`,
    `tail4728_fails_closed`, `tail4725_fails_closed`; plus real-program
    wrappers `ptoken_4725_fails_closed` and
    `ptoken_4725_no_clean_exit_zero`. Thus a top-level state at PC 4725
    cannot later halt cleanly with exit code 0.
  - Stop 200: `no_reach_200`, proved with a checked path condition at target
    200 (`guard199to200`, `guardsCheck` via `native_decide`) forcing `r2 != 3`
    at PC 199, contradicting the checked abstract map pin at PC 199
    (`abs199_r2_check`: `r2 = inLoad .byte 0`) and `h_account_count` (byte
    0 = 3). No top-level run from the entrypoint can reach PC 200.
  - Static cut: `cutStops = [4825, 4832, 5250, 200, 312, 4725]`;
    `cutStops_check` verifies with `visitsCheck` (`native_decide`) that every
    top-level run from entry 198 that reaches shared exit PC 3542 first visits
    one of those stops running at top level. Packaged as
    `reaches3542_visits_cut`.

## Open lemmas / exact remaining blocker

1. `exitZero_reachesTransferEdge` in `examples/lean/PToken/Proof.lean` is
   still the only `sorry`. Statement carries live-state hypotheses
   `s0.exitCode = none` and `s0.vmError = none`, so the earlier `n = 0`
   counterexample is excluded.

   **Remaining subgoals to close the bridge:**
   - Tie an arbitrary clean exit-0 run to the shared terminal exit PC 3542
     (with `r0 = 0`) and exclude other `.exit` PCs reachable from entry 198.
     Once at 3542 running, `reaches3542_visits_cut` splits the run into the
     stop set `{4825, 4832, 5250, 200, 312, 4725}`; stop 200 is impossible by
     `no_reach_200`, stop 4725 cannot exit cleanly by
     `ptoken_4725_no_clean_exit_zero` (using `executeFn_vmError_none` from the
     clean-exit run), and stops 4825/4832/5250 directly give
     `ReachesTransferEdge`.
   - **Stop 312 is the hard remaining case.** PC 312 is the shared fallback
     dispatcher (also the target of early input-length/duplicate guards).
     With `h_account_count = 3`, the dispatcher's byte/dword checks with
     0/1/2 fail and route toward PC 3361; the remaining reachable code from
     312 still contains thousands of static PCs and many exit/helper PCs.
     No contradiction from the current hypotheses alone is available; the
     needed statement is that any clean exit-0 run from a top-level state at
     312 reaches a Transfer edge or cannot exit 0 (equivalently its clean exit
     must be PC 3542 with `r0 != 0`, or it enters the fail-closed tail). This
     needs a static reachability/abstract-value analysis of the 312 subtree
     (pointer/length overlaps and helper calls), which is not formalized yet.
   - Excluding arbitrary helper `.exit` PCs needs a static closure argument
     that the only clean top-level terminal reachable from 198 is PC 3542
     (other listed `.exit` PCs are in error/helper code, usually entered with
     fail-closed tails). This is not yet proved separately.

   **What was tried for stop 312.** Python/Lean `#eval` CFG cut search over
   `PTokenText` found the cut above and confirmed with early input gates
   `199 -> 304`, `305 -> 306`, `307 -> 308`, `309 -> 310`, `311 -> 3991`,
   `4000 -> 4001` that no non-cut success edge is statically reachable. A
   refined symbolic pass from 312 is still complicated by pointer arithmetic
   and byte/dword overlap at input offset 0; formalizing that pass is the
   main piece left.

Exact official theorem statement is unpublished, so adapt when it opens:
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
2. Finish the remaining terminal/stop-312 part of `exitZero_reachesTransferEdge`;
   remove the last `sorry`.
3. Register new modules in `lakefile.lean` (`Examples` roots) and
   `AxiomAudit.lean` if required, then run:
   `lake build PToken.Proof` (with real cargo/leanbridge available) and the
   repo's no-sorry/axiom gates.
4. Confirm on `lean-b031` with the official `boxd` tooling before pushing.

## Local Lean check result

- `PToken.TransferSpec` and its dependencies built successfully with Lean
  `4.30.0` (384 jobs, `EXIT:0`). Local check used a temporary stub for the
  missing `cargo`/leanbridge and temporarily skipped the unrelated heavy
  `SVM/Native/BpfLoaderUpgradeable` module; tracked files were restored.
- `lake env lean examples/lean/PToken/Proof.lean` and root `Proof.lean` pass
  (exit 0); the only warning is the expected
  `examples/lean/PToken/Proof.lean:202:8: warning: declaration uses sorry` in
  `exitZero_reachesTransferEdge`. All new 200/4725/cut lemmas compile without
  `sorry`.
- Axioms: `signedAuthority_of_TransferAuthority` uses only standard
  (`propext`, `Quot.sound`); `signedAuthority_of_reachesEdge` adds the
  existing `native_decide` axioms from `SuccessPaths`/`PanicChain`, no
  `sorryAx`. `allowance_of_delegate_edge` and the new checked pins use
  standard axioms plus `native_decide` pins, no `sorryAx`. Only
  `exitZero_reachesTransferEdge` (and theorems depending on it, including
  `requirement_of_reachesEdge` and `transfer_succeeds_requires`) still include
  `sorryAx`.

## Draft branch

- Pushed to fork `https://github.com/marox-cyber/qedsvm`, branch
  `draft-b037`, based on pinned commit
  `898859599c83c436365c10ae1b0802ede014ca5b`. This update adds the
  CleanOrFault/vmError bridge, the proved stop-4725 fail-closed chain, the
  proved no-reach-200 guard contradiction, and the checked cut to PC 3542;
  only `exitZero_reachesTransferEdge` (stop 312 / terminal exit identification)
  remains `sorry`. No pull request opened.
