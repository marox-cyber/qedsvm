/-
  DRAFT for bounty b-038 (not open yet; statement unpublished).

  Candidate statement:
  Under the Transfer, three distinct accounts, no-data-authority scope,
  every top-level run from the entrypoint that halts with exit code 0 writes
  the instruction amount (input offset 31361) to the source balance (input
  offset 160) and to the destination balance (input offset 10664, modulo 2^64).

  The live-state hypotheses (`exitCode = none`, `vmError = none`) rule out
  an already-halted initial state. Suggested proof route:
  1. Reuse `exitZero_reachesTransferEdge` (b-037) to reach PC 4825, 4832
     or 5250.
  2. Show each success edge's path executes the H4b balance-mutation arm
     (or the amount-0 / native-SOL variants) so that the source balance
     loses `transferAmount` and the destination balance gains it.
  3. Exclude every other outcome with the existing ErrorTail fail-closed
     facts and per-guard enforcement lifts.
-/
import PToken.TransferSpec
import PToken.ProofCut

namespace Examples.PTokenTransferBalanceProof

end Examples.PTokenTransferBalanceProof
