import QueueCompetitionDrafts.Problem
import QueueCompetitionDrafts.Conservation
import QueueCompetitionDrafts.HistoryPolicy
import QueueCompetitionDrafts.Reduction

/-!
# QueueCompetitionDrafts

Drafts of the queue competition model that are not approved yet. They are kept apart from the
library `QueueCompetitionLean` (which holds only approved declarations) and are not built by a
plain `lake build`: build them with `lake build QueueCompetitionDrafts`. Each draft file is the
planned content of the file with the same name in `QueueCompetition/QueueCompetitionLean/`; a
declaration moves there once it is approved. The note `QueueCompetition/QueueCompetitionNote/`
shows them in blue (compiles, complete proofs) or purple (`sorry`, or uses a result with `sorry`).
-/
