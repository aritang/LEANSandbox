# QueueCompetitionNote — contents and file map

**Rule.** Every file of this note mirrors one Lean file of the `QueueCompetitionLean` library:
`QueueCompetition/QueueCompetitionNote/Y.tex` ↔ `QueueCompetition/QueueCompetitionLean/Y.lean`. Each formalized entry is followed by
`\leanref{name}{file}` and a `leancode` block (definitions in full, theorems as statements).

**Shared with `CommHyp/CommHypNote/`, in `NoteTools/`.** The style (`NoteTools/preamble.tex`: environments, macros,
`leancode` blocks, red/orange/green flags) and the sync tool (`NoteTools/sync_lean.py`).
The countable probability layer used here (`PMF.E`, bounded payoffs) is
`CommHyp/CommHypLean/Countable/Distribution.lean`, described in the information-economics note.

**Keeping it in sync.**
- Run `python3 NoteTools/sync_lean.py --note QueueCompetition/QueueCompetitionNote` after any Lean change
  or any new note file (`--check` only reports, exit status 1 if anything is out of date).
- Build the PDF with `cd QueueCompetition/QueueCompetitionNote && latexmk` (runs the sync tool first; LuaLaTeX;
  writes `out/main.pdf`).
- Lean: `lake build QueueCompetitionLean`. Drafts: `lake build QueueCompetitionDrafts`, then
  `python3 NoteTools/fill_drafts.py` (`--check` only reports).
- The section "Current state" of `main.tex` is written by hand: update it when drafts are
  approved, moved into the library, or proved, and when a modelling choice is settled.

**Status legend.** ✅ written and formalized · 📝 written, not yet formalized · ✅📝 partly formalized · ⏳ planned (no file yet)

## Tree

```
QueueCompetition/QueueCompetitionNote/
├── CONTENTS.md          this file
├── main.tex             title, current state (drafts, what is proved, open question),
│                         contents, file map, \input of every written file
├── latexmkrc            LuaLaTeX, out/; runs the shared sync tool first
├── generated/           file map and flags (GENERATED, do not edit)
├── Problem.tex      ✅📝 ↔ QueueCompetition/QueueCompetitionLean/Problem.lean   slides 12–13
│                         (reference/ref-queueCompetition): primitives, service rules, FCFS
│                         and ledger; customers (assumptions, states that can arise, joining
│                         equilibrium); chain at event times; best response to FCFS; ledger vs
│                         FCFS (joining equilibrium = slot comparison)
├── Conservation.tex 📝 ↔ QueueCompetition/QueueCompetitionLean/Conservation.lean (planned; draft compiles)
│                         queue lengths are a function of the outcome record; regeneration at
│                         (∅, ∅); FCFS keeps B's slots in a block
├── HistoryPolicy.tex 📝 ↔ QueueCompetition/QueueCompetitionLean/HistoryPolicy.lean (planned; draft compiles)
│                         the general design: history-dependent policies and
│                         joining, history chain, waits, equilibrium, shares; slot rules as
│                         history-dependent policies (replay)
└── Reduction.tex    📝 ↔ QueueCompetition/QueueCompetitionLean/Reduction.lean (planned; statements drafted)
                          ticket rule, ticket-measurable policies; Theorem (reduction to slot
                          rules); what the tickets record; sharpness (π*, π**); key lemmas
```

**Layout of a result section** (user, 2026-12-09): first the definitions (and assumptions)
needed to state the main result, then the main result (note statement + Lean reference), then
the key helper lemmas. Drafted Lean that is not approved yet is shown under "Lean (draft)" in a
blue box (compiles, complete proofs) or a purple box (statement compiles, proof `sorry`); these
blocks are filled by `NoteTools/fill_drafts.py` from the drafts in
`QueueCompetition/QueueCompetitionDrafts/` (library `QueueCompetitionDrafts`), not by `sync_lean.py`.

## Entries

`QueueCompetition/QueueCompetitionLean/Problem.lean` holds the approved part of the model (`Queue`, `Queue.other`,
`QueueProblem`; user, 2026-12-10), shown by `\leanref`. The rest of the model is shown in
"Lean (draft)" blocks and added to the file as it is approved.

| File | Label | Entry | Lean declaration |
|---|---|---|---|
| Problem | `def:QueueCompetition-problem` | Queue competition environment ⟨Q, λ⟩ | `Queue`, `Queue.other`, `QueueProblem` (approved) |
| Problem | `def:QueueCompetition-process` | The random process | — (continuous time; Lean models the chain at event times) |
| Problem | `ass:QueueCompetition-ties` | Tie-breaks (i.i.d. fair coins, independent of the events) | — |
| Problem | `ass:QueueCompetition-idle` | Idle services are lost (service capacity is perishable) | — (in Lean: the empty-queue case of `serve`) |
| Problem | `def:QueueCompetition-history` | Histories; customers present C_q(h) (moved from HistoryPolicy) | draft: `EventRecord`, `History`, `History.numArrivals`, `History.present` |
| Problem | `def:QueueCompetition-general-state` | States: the history as the general state; structured states | — |
| Problem | `def:QueueCompetition-state` | Slots and states | draft: `QueueState` |
| Problem | `def:QueueCompetition-rule` | Service rule (α, σ, ρ) | draft: `ServiceRule` |
| Problem | `def:QueueCompetition-dynamics` | Dynamics | draft: `offer`, `arriveAt`, `serveAt`, `serve` |
| Problem | `def:QueueCompetition-payoff` | Queue payoffs (continuous time) | — (continuous time; Lean models the chain at event times) |
| Problem | `def:QueueCompetition-FCFS` | First come, first served | draft: `ServiceRule.fcfs` |
| Problem | `def:QueueCompetition-ledger` | The ledger rule (four cases) | draft: `ServiceRule.ledger` |
| Problem | `ass:QueueCompetition-model` | Customers and queues (observation, commitment, expected wait, no balking/reneging/jockeying, no idling, free preemption) | — |
| Problem | `def:QueueCompetition-joining` | Joining strategy | draft: `JoiningStrategy` |
| Problem | `def:QueueCompetition-reachable` | States that can arise under R | draft: `CanArise` |
| Problem | `def:QueueCompetition-wait` | Expected waiting time | draft: `serveTagged`, `QueueProblem.taggedStep`, `.taggedLaw`, `.expectedWait` |
| Problem | `def:QueueCompetition-joining-eq` | Joining equilibrium | draft: `Queue.pickLower`, `QueueProblem.IsJoiningEq` |
| Problem | `ass:QueueCompetition-selection` | Selection: A-favorable joining equilibrium | — |
| Problem | `def:QueueCompetition-joinProb` | Joining probability | draft: `joinProb` |
| Problem | `def:QueueCompetition-chain` | Transition kernel and state law | draft: `QueueEvent`, `QueueProblem.eventWeight`, `.eventLaw`, `.step`, `.stateLaw` |
| Problem | `def:QueueCompetition-share` | Arrival share in the chain | draft: `QueueProblem.shareAverage`, `.lowerShare`, `.upperShare` |
| Problem | `prop:QueueCompetition-uniformization` | Uniformization | — (on paper only) |
| Problem | `def:QueueCompetition-best-response` | Best response to FCFS | draft: `vsFCFS`, `QueueProblem.favorableLowerShare`, `.favorableUpperShare`, `.IsBestResponseToFCFS` |
| Problem | `def:QueueCompetition-equilibrium` | Equilibrium of the competition game | draft: `QueueProblem.IsJoiningSelection`, `.IsEquilibrium` |
| Problem | `def:QueueCompetition-slotJoin` | Joining by slot comparison | draft: `slotJoin` |
| Problem | `prop:QueueCompetition-slot-wait` | Ledger against FCFS: the joining equilibrium (unique; slot comparison) | draft statements (sorry): `fcfs_expectedWait_B`, `ledger_pickLower_expectedWait`; `ledger_isJoiningEq_iff` (proved from them) |
| Conservation | `def:QueueCompetition-length` | Queue lengths | draft: `stateLength`, `lengthArrive`, `lengthServe` |
| Conservation | `def:QueueCompetition-outcome-record` | Outcome record, length count, outcome law | draft: `OutcomeRecord`, `outcomeLength`, `QueueProblem.outcomeLaw` |
| Conservation | `def:QueueCompetition-length-chain` | Length joining strategy, length chain | draft: `LengthJoiningStrategy`, `QueueProblem.lengthStep`, `.lengthLaw` |
| Conservation | `prop:QueueCompetition-conservation` | Conservation, pathwise | draft: `stateLength_eq_outcomeLength` |
| Conservation | `prop:QueueCompetition-conservation-law` | Conservation, in law | draft: `map_stateLength_stateLaw` |
| Conservation | `prop:QueueCompetition-regeneration` | Regeneration at (∅, ∅) | draft: `state_eq_empty_of_outcomeLength_eq_zero` |
| Conservation | `prop:QueueCompetition-fcfs-range` | FCFS keeps B's slots in a block | draft: `fcfs_B_eq_range` |
| Conservation | `prop:QueueCompetition-length-arrive`, `-length-serve`, `-map-pure`, `-length-serve-law`, `-length-step`, `-outcome-state` | Key helpers | draft: `stateLength_arriveAt`, `stateLength_serveAt`, `PMF.map_eq_pure_of_support`, `map_stateLength_serve`, `map_stateLength_step`, `map_snd_outcomeLaw` |
| HistoryPolicy | `def:QueueCompetition-policy` | History-dependent policy | draft: `HistoryPolicy` |
| HistoryPolicy | `def:QueueCompetition-history-joining` | History-dependent joining strategy | draft: `HistoryJoiningStrategy` |
| HistoryPolicy | `def:QueueCompetition-history-chain` | History chain and history law | draft: `historyServe`, `QueueProblem.historyStep`, `.historyLawFrom`, `.historyLaw` |
| HistoryPolicy | `def:QueueCompetition-history-arise` | Histories that can arise | draft: `HistoryCanArise` |
| HistoryPolicy | `def:QueueCompetition-history-wait` | Expected waiting time after a history | draft: `QueueProblem.historyExpectedWait` |
| HistoryPolicy | `def:QueueCompetition-history-eq` | Joining equilibrium | draft: `QueueProblem.IsHistoryJoiningEq` |
| HistoryPolicy | `def:QueueCompetition-history-share` | Shares and favorable shares | draft: `historyJoinProb`, `.historyShareAverage`, `.historyLowerShare`, `.historyUpperShare`, `.historyFavorableLowerShare`, `.historyFavorableUpperShare` |
| HistoryPolicy | `def:QueueCompetition-replay` | Replay | draft: `slotReplay` |
| HistoryPolicy | `def:QueueCompetition-induced` | Slot rules as history-dependent policies | draft: `slotCustomer`, `ServiceRule.toHistoryPolicy` |
| Reduction | `ass:QueueCompetition-reduction` | Setting: A history-dependent, B FCFS | draft: `vsFCFSHistory` |
| Reduction | `def:QueueCompetition-ticket` | The ticket rule | draft: `ticketCode`, `ticketPlace`, `ticketReassign`, `lt_ticketPlace`, `ticketReassign_injective`, `ServiceRule.ofTickets` |
| Reduction | `def:QueueCompetition-ticket-state` | Ticket state | draft: `ticketReplay`, `slotReplay_ofTickets` (sorry) |
| Reduction | `def:QueueCompetition-ticket-measurable` | Ticket-measurable policy | draft: `HistoryPolicy.IsTicketMeasurable` |
| Reduction | `def:QueueCompetition-record-share` | Record-observing customers; favorable shares | draft: `QueueProblem.recordFavorableLowerShare`, `.recordFavorableUpperShare` |
| Reduction | `thm:QueueCompetition-reduction` | **Theorem: reduction to slot rules** (a)–(c) | draft statements (sorry): `exists_serviceRule_iff_isTicketMeasurable`, `historyLaw_eq_of_isTicketMeasurable`, `sSup_recordFavorableLowerShare`, `sSup_recordFavorableUpperShare` |
| Reduction | `prop:QueueCompetition-record` | What the tickets record (busy-period record V) | — (not planned) |
| Reduction | `prop:QueueCompetition-sharpness` | Sharpness: π*, π** | — (optional, later) |
| Reduction | `lem:QueueCompetition-bijOn` | Customers and slots correspond | draft: `slotReplay_bijOn`, `History.lt_numArrivals_of_mem_present` (in HistoryPolicy.lean) |
| Reduction | `lem:QueueCompetition-universality` | Universality of tickets | draft statement (sorry): `exists_slot_eq_comp_ticket` |
| Reduction | `lem:QueueCompetition-law-congr` | Same kernels, same laws | draft statement (sorry): `historyLawFrom_eq_of_historyServe_eq` |
| Reduction | `lem:QueueCompetition-lift` | Slot models lifted to histories (1)–(5) | draft statements (sorry): `map_slotReplay_historyLaw`, `historyExpectedWait_lift`, `canArise_iff_exists_history`, `isJoiningEq_iff_isHistoryJoiningEq`, `historyLowerShare_lift` |

## Not in the note

Low-level Lean declarations deliberately left out of the note. Names starting with `_`, and
`private` ones, are skipped automatically.

(none)
