import Mathlib

/-!
# Matching pennies with pairwise shared dice: the value for an odd number of players

Source: https://arxiv.org/abs/2601.18303 (Brice, Henzinger, Thejaswini, Dicey Games, v2:
the game of Section 6 and the odd case of Conjecture 32), in the refined form asked on the
problem page https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice

Let `n ≥ 2`. For each pair `{i, j} ⊆ {1, …, n}` let `u_ij` be an independent uniform random
variable on `[0, 1]` (a die), seen only by players `i` and `j`. Player `i` chooses a measurable
function `f_i : [0, 1]^(n-1) → [0, 1]` of the `n - 1` dice they see, and says Heads with
probability `f_i`, otherwise Tails (given the dice, the players randomise independently). The
Devil, who knows the functions but not the dice, names Heads or Tails, and the team wins if all
`n` players say what the Devil named. The value of the game is
`v_n = sup over f_1, …, f_n of min (E ∏_{i=1}^n f_i, E ∏_{i=1}^n (1 - f_i))`.
With `m = (n - 3) / 2`, is it true that
`v_n = max over a, p ∈ [0, 1] of min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)`
for every odd `n ≥ 5`?

The right-hand side is attained by one group of three players and `m` pairs: each player of the
group says Tails if at least one of the two dice shared inside the group is below `a`, and each
pair uses its common die to say Heads together with probability `p`; all other dice are ignored.
The paper solves `n = 3` (Theorem 6: value `β = 3α^2 - 2α^3 ≈ 0.2781`, where `α` is the root of
`X^3 - 3X + 1` in `[0, 1]`) and conjectures `v_n = 2^(-(n-3)/2) β` for odd `n` (Conjecture 32,
the case `a = α`, `p = 1/2` of the construction). For `n = 5` the construction does better:
`a = 44/125`, `p = 555632/1087073` give `295285625712/2123189453125 ≈ 0.1390764`, more than
`β/2 ≈ 0.13903`. The question asks whether the construction is optimal for every odd `n ≥ 5`.

Conventions:
- A yes/no question: `main` states the affirmative, as asked.
- Players are `Fin n` (numbered `0, …, n-1` instead of `1, …, n`). The dice are indexed by the
  unordered pairs of distinct players, `Die n = {s : Finset (Fin n) // s.card = 2}`. Player `i`
  sees exactly the `n - 1` dice `SeenDie n i = {d : Die n // i ∈ d.1}`: a roll
  `u : Die n → unitInterval` shows player `i` its restriction `fun d => u d.1`, so the die of
  `{i, j}` is seen by `i` and `j` only.
- `[0, 1]` is Mathlib's `unitInterval`, whose `volume` is Lebesgue measure on `[0, 1]`, a
  probability measure. The dice are independent: their joint law `diceLaw n` is
  `Measure.pi fun _ => volume`.
- A strategy of player `i` is `f i : (SeenDie n i → unitInterval) → unitInterval`, measurable for
  the product (Borel) σ-algebra: `f i r` is the probability that `i` says Heads when its dice
  show `r`. This follows the problem page, which lets players also randomise privately; the
  paper's Definition 3 uses deterministic strategies, the special case of `{0, 1}`-valued `f i`.
- Given the dice, the players randomise independently, so the probabilities that all say Heads,
  or all say Tails, are `E ∏ f_i` and `E ∏ (1 - f_i)` (`probAllHeads`, `probAllTails`: integrals
  of bounded measurable functions against `diceLaw n`). The Devil names the less likely of the
  two, so a profile is worth their minimum.
- `value n` is `v_n`: the `sSup` of these minima over all measurable profiles. The set is
  nonempty (constant strategies) and bounded above by `1`, so this is a genuine supremum.
- The maximum over `a, p ∈ [0, 1]` (a continuous function on a compact set, so attained) is
  stated with `IsGreatest`: `v_n` is one of the values `groupPairsValues m` and none exceeds it.
- `m = (n - 3) / 2` is natural-number division, exact for odd `n ≥ 5` (`m ≥ 1`); `p ^ m` and the
  other powers are natural-number powers of reals.

Not stated here: the even case of Conjecture 32 (`v_n = 2^(-n/2)` for even `n`), and `n = 3`,
which the paper settles.

Credit: @cenyejinxi
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice

open MeasureTheory

/-- The dice: one for each unordered pair `{i, j}` of distinct players `i j : Fin n`. -/
abbrev Die (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

/-- The dice seen by player `i`: those of the pairs containing `i` (there are `n - 1`). -/
abbrev SeenDie (n : ℕ) (i : Fin n) : Type := {d : Die n // i ∈ d.1}

/-- The joint law of the dice: independent, each uniform on `[0, 1]`. -/
noncomputable def diceLaw (n : ℕ) : Measure (Die n → unitInterval) :=
  Measure.pi fun _ => volume

/-- A strategy profile: player `i` says Heads with probability `f i r` when the dice it sees
show `r`, and Tails otherwise. -/
abbrev Profile (n : ℕ) : Type := (i : Fin n) → (SeenDie n i → unitInterval) → unitInterval

/-- The probability that every player says Heads: `E ∏ i, f_i`. -/
noncomputable def probAllHeads {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, ((f i fun d => u d.1 : unitInterval) : ℝ) ∂diceLaw n

/-- The probability that every player says Tails: `E ∏ i, (1 - f_i)`. -/
noncomputable def probAllTails {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, (1 - ((f i fun d => u d.1 : unitInterval) : ℝ)) ∂diceLaw n

/-- The value `v_n` of the game: the supremum, over all profiles of measurable strategies, of the
winning probability `min (E ∏ f_i) (E ∏ (1 - f_i))` against a Devil who knows the profile. -/
noncomputable def value (n : ℕ) : ℝ :=
  sSup {w | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ w = min (probAllHeads f) (probAllTails f)}

/-- The values `min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)` for `a, p ∈ [0, 1]`: the winning
probabilities of one group of three and `m` pairs. -/
def groupPairsValues (m : ℕ) : Set ℝ :=
  {w | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
    w = min ((1 - a) ^ 3 * p ^ m) ((3 * a ^ 2 - 2 * a ^ 3) * (1 - p) ^ m)}

theorem main : ∀ n : ℕ, Odd n → 5 ≤ n → IsGreatest (groupPairsValues ((n - 3) / 2)) (value n) := by
  sorry

end OMA.S_matching_pennies_pairwise_shared_dice
