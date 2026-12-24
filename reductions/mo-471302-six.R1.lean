import OMAStatements.S_mo_471302_six

-- Reduction mo-471302-six.R1 of Six-in-a-row on the infinite square grid: draw from the empty board
-- Credit: @SkylerIreland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_471302_six_R1

open OMA.S_mo_471302_six (CanForceWin)

/-- White, the second player (`true`), cannot force a win at six-in-a-row from the empty board
with Black to move. This is the strategy-stealing half of the draw. An extra stone never hurts
in this game, so a winning strategy for White would give Black one: Black places an arbitrary
first stone, then answers as White's strategy would, replacing the spare stone whenever the
strategy asks for its cell. Both players cannot win first in the same play. -/
def H1 : Prop :=
  ¬ CanForceWin 6 (fun _ => ∅) false true

/-- Black, the first player (`false`), cannot force a win at six-in-a-row from the empty board:
against every Black strategy, White has a legal play in which Black never completes six in a
row before White does. This is the open part of the conjecture. -/
def H2 : Prop :=
  ¬ CanForceWin 6 (fun _ => ∅) false false

theorem main : H1 → H2 → type_of% @OMA.S_mo_471302_six.main := by
  intro h1 h2 player
  cases player
  · exact h2
  · exact h1

end OMA.R_mo_471302_six_R1
