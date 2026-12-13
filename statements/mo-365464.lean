import Mathlib

/-!
# Graph chromatic numbers defined by interactive proof

Source: https://mathoverflow.net/questions/365464 (Gro-Tsen, CC BY-SA 4.0).

Let `G` be a finite undirected graph without self-loops (`SimpleGraph V` with `[Fintype V]`),
`n : ℕ` a number of colors, and `0 ≤ p ≤ 1` a real number. Under local realism, `G` is
*interactively `n`-colorable with threshold `p`* if there exists a probability distribution `μ` on
all maps `c : V → Fin n` such that for every edge `x ~ y` of `G`, the probability that
`c x ≠ c y` is at least `p`.

The *interactive chromatic number with threshold `p`* (`interactiveChromaticNumber G p`) is the
smallest `n : ℕ` for which `G` is interactively `n`-colorable with threshold `p`. Equivalently,
for a fixed `n`, the *maximum threshold* (`maxThreshold G n`) is the supremum of all `p ∈ [0, 1]`
for which `G` is interactively `n`-colorable with threshold `p`.

The post asks whether this chromatic number (or equivalently the supremum threshold for given `n`)
has a standard name in the literature, and states its defining properties and examples.
Not stated here: the open-ended literature/terminology request and the informally sketched quantum
and Popescu-Rohrlich box variants.

`theorem main` formalizes the mathematical theory and exact characterizations of this invariant:
1. At `p = 1`: interactive `n`-colorability with threshold `1` is equivalent to ordinary
   `n`-colorability `G.Colorable n`, and `interactiveChromaticNumber G 1 = G.chromaticNumber`.
2. At `p = 0`: every nonempty finite graph has `interactiveChromaticNumber G 0 = 1`.
3. Attainment and duality between the two parameters: for every `n ≥ 1`, `maxThreshold G n` is
   attained (`IsInteractivelyColorable G n (maxThreshold G n)`), and for every `p ∈ [0, 1]`,
   `IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n` and
   `interactiveChromaticNumber G p ≤ n ↔ p ≤ maxThreshold G n`.
4. Minimax (zero-sum game) characterization: for every finite graph `G` with at least one edge and
   every `n ≥ 1`, `maxThreshold G n` equals the minimum over all probability distributions `w` on
   the edges of `G` (the verifier Vera's mixed strategy) of the maximum `w`-weighted `n`-cut value
   over all colorings `c : V → Fin n`, and this minimum is attained.
5. Universal random-coloring lower bound and exact Turan formula on complete graphs:
   for every finite graph `G` and `n ≥ 1`, `1 - 1 / n ≤ maxThreshold G n`; and for the complete
   graph `K_m` (`m ≥ 2`, `n ≥ 1`),
   `maxThreshold K_m n = (m^2 - (m * (m / n) + (m % n) * (m / n + 1))) / (m * (m - 1))`.
6. Odd cycles: for every odd `k ≥ 3`, `maxThreshold (cycleGraph k) 2 = 1 - 1 / k`.
   In particular, for the triangle `C_3 = K_3`, the exact classical threshold for `2` colors is
   `2 / 3` (correcting the remark in the post that wrote `1 / 2` for the triangle).
-/

namespace OMA.S_mo_365464

universe u

/-- A finite simple graph `G` is interactively `n`-colorable with threshold `p` if there exists
a probability distribution `μ` on all maps `c : V → Fin n` such that for every edge `x ~ y` of `G`,
the probability that `c x ≠ c y` is at least `p`. -/
def IsInteractivelyColorable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (p : ℝ) : Prop :=
  ∃ μ ∈ stdSimplex ℝ (V → Fin n),
    ∀ x y : V, G.Adj x y → p ≤ ∑ c : V → Fin n, if c x ≠ c y then μ c else 0

/-- The interactive chromatic number of `G` with threshold `p`: the smallest `n : ℕ` for which
`G` is interactively `n`-colorable with threshold `p`. -/
noncomputable def interactiveChromaticNumber {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : ℝ) : ℕ :=
  sInf {n : ℕ | IsInteractivelyColorable G n p}

/-- The supremum of all thresholds `p ∈ [0, 1]` for which `G` is interactively `n`-colorable. -/
noncomputable def maxThreshold {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p}

/-- A probability distribution on the edges of `G`, represented as nonnegative weights on ordered
adjacent pairs summing to `1`. -/
def IsEdgeDist {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  (∀ x y : V, 0 ≤ w x y) ∧
  (∀ x y : V, ¬ G.Adj x y → w x y = 0) ∧
  (∑ x : V, ∑ y : V, w x y = 1)

/-- The `w`-weighted fraction of edges cut by a coloring `c : V → Fin n`. -/
def cutWeight {V : Type u} [Fintype V] {n : ℕ} (w : V → V → ℝ) (c : V → Fin n) : ℝ :=
  ∑ x : V, ∑ y : V, if c x ≠ c y then w x y else 0

/-- The maximum `w`-weighted `n`-cut value over all maps `c : V → Fin n`. -/
noncomputable def maxCutWeight {V : Type u} [Fintype V] (w : V → V → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (cutWeight (n := n) w))

theorem main :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ n : ℕ, IsInteractivelyColorable G n 1 ↔ G.Colorable n) ∧
      (interactiveChromaticNumber G 1 : ℕ∞) = G.chromaticNumber) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      interactiveChromaticNumber G 0 = 1) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ), 1 ≤ n →
      IsInteractivelyColorable G n (maxThreshold G n) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (interactiveChromaticNumber G p ≤ n ↔ p ≤ maxThreshold G n))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
      (∃ x y : V, G.Adj x y) → 1 ≤ n →
      IsLeast {t : ℝ | ∃ w : V → V → ℝ, IsEdgeDist G w ∧ t = maxCutWeight w n}
        (maxThreshold G n)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ), 1 ≤ n →
      1 - 1 / (n : ℝ) ≤ maxThreshold G n) ∧
    (∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
      maxThreshold (⊤ : SimpleGraph (Fin m)) n =
        ((m ^ 2 - (m * (m / n) + (m % n) * (m / n + 1)) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → Odd k →
      maxThreshold (SimpleGraph.cycleGraph k) 2 = 1 - 1 / (k : ℝ)) := by
  sorry

end OMA.S_mo_365464
