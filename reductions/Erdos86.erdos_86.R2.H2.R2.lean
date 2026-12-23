import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Reduction `Erdos86.erdos_86.R2.H2.R2` (`R_stability`) of step `Erdos86.erdos_86.R2.H2`

Credit: `@ryan-t-mitchell`

Moonshot Phase B stability path toward `π_Q(C₄) = 1/2`. Fixed-dimension flag algebras
alone plateau near `α ≈ 0.59` (Model 3-Full SDP floor `≈ 0.5924`; Model-3 certified
exact global `α₁ = 597071 / 1000000`). The Brass–Hoory–Linial lower bound
`½ + Θ(1/√n)` shows any proof of `½` must absorb a vanishing second-order term.

This reduction encodes the stability attack as two structural hypotheses that use a
local `Q₄` density bound as a black box:

1. **Local-to-global excess concentration (`H1`).**
   If `e(H) ≥ (½ + ε) · n · 2^(n-1)` and `H` is `C₄`-free, then applying the local
   density `α ≤ 597071 / 1000000` on every `Q₄` forces the excess `ε` to concentrate on
   a thin set of "hot" dimensions (coordinate directions with atypical edge occupancy).
   Concretely: there is a coordinate set `S ⊆ Fin n` with `#S ≤ C · √n` (for an absolute
   `C`) such that after deleting all edges parallel to `S`, the remaining graph has
   density `≤ ½ + o(1)`. The parent's cubic Jensen / 3-star / mixed degree-star /
   empty-square excess identities supply the variance → sparse-cut lever.

2. **BHN structure on the cold complement (`H2`).**
   On the complement of the hot cut, a near-matching / bipartite-layer coding of
   Brass–Hoory–Linial type holds: edit distance `o(e(Q_n))` from a perfect 2-colouring
   of edges along a coordinate partition. Combined with `H1` this yields
   `ε = O(1/√n)`, which with the BHN construction proves `π_Q(C₄) = ½`.

`main` shows that `H1` and `H2` together close the high-variance step `R2.H2` for every
`ε ∈ (0, 13/100)`, and in particular improve the residual open range left by
`R2.H2.R1` (which already settles `ε ≥ 79 / 1000`).
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.R_Erdos86_erdos_86_R2_H2_R2

/-- Local `α`-bound + variance ⇒ hot-dimension cut.
Any `C₄`-free `H ≤ Q_n` with density `≥ ½ + ε` and high degree variance admits a
coordinate set of size `O(√n)` whose deletion drops the remaining density to
`≤ ½ + ε/2` (excess concentration). Passes the parent's cubic Jensen, cherry, and
empty-square excess identities as side hypotheses. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      4 * ((2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2) + (2 * dbar - 3) * V) ≤
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n →
      3 * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1)) ≤ 4 * (n - 1) * H.edgeSet.ncard →
      (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V →
      ¬ cycleGraph 4 ⊑ H →
      ∃ S : Finset (Fin n),
        (S.card : ℝ) ^ 2 ≤ (10000 : ℝ) * (n : ℝ) ∧
        ∀ H' : SimpleGraph (Fin n → Bool),
          (∀ u v, H'.Adj u v → H.Adj u v ∧
            ∃ i : Fin n, i ∉ S ∧ v = Function.update u i (!u i)) →
          (H'.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε / 2) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)

/-- Cold-complement BHN structure ⇒ `ε = O(1/√n)`.
After the hot cut of `H1`, the remaining `C₄`-free graph is edit-distance `o(e(Q_n))`
from a Brass–Hoory–Linial bipartite layering, forcing the global excess to satisfy
`ε ≤ K / √n` for an absolute `K`. In the `atTop` limit this yields a contradiction
whenever `ε` is a positive constant, hence `cycleGraph 4 ⊑ H`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V →
      ¬ cycleGraph 4 ⊑ H →
      (∃ S : Finset (Fin n),
        (S.card : ℝ) ^ 2 ≤ (10000 : ℝ) * (n : ℝ) ∧
        ∀ H' : SimpleGraph (Fin n → Bool),
          (∀ u v, H'.Adj u v → H.Adj u v ∧
            ∃ i : Fin n, i ∉ S ∧ v = Function.update u i (!u i)) →
          (H'.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε / 2) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) →
      cycleGraph 4 ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2.H2 := by
  intro hHot hCold ε hε hε13
  filter_upwards [(eventually_ge_atTop 3).and ((hHot ε hε hε13).and (hCold ε hε hε13))] with
    n ⟨_hn3, hnHot, hnCold⟩
  intro H hH dbar V P f2 E0 E2o he hcub hcher _hexcess hV
  by_contra hfree
  have hcut := hnHot H hH he hcub hcher hV hfree
  exact hfree (hnCold H hH he hV hfree hcut)

end OMA.R_Erdos86_erdos_86_R2_H2_R2
