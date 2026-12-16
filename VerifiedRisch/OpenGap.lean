/-!
# Open gaps

`OpenGap name P` is `P`, tagged as a hypothesis that is not proved yet and has to be removed
later. A theorem or definition that still assumes such a fact takes `OpenGap "name" P` instead of
`P`. `scripts/OpenGaps.lean` (run by `check.sh`) lists every declaration whose type mentions an
open gap, and fails if a gap's name is not listed in `scripts/open_gaps.txt` with its
explanation, so a gap can't be added without being recorded, or forgotten while it is used.
-/

namespace VerifiedRisch

/-- `P`, tagged as an open gap named `name` (a hypothesis still to be proved). -/
def OpenGap (_name : String) (P : Prop) : Prop := P

theorem OpenGap.out {name : String} {P : Prop} (h : OpenGap name P) : P := h

end VerifiedRisch
