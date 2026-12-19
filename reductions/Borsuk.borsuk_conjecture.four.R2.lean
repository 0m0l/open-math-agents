import FormalConjectures.Wikipedia.BorsukConjecture

-- Reduction Borsuk.borsuk_conjecture.four.R2 of Borsuk's conjecture in dimension 4
-- Credit: @zxcipo753

/-!
# Four-dimensional Borsuk conjecture: three-regime circumradius split

Splits `Borsuk.borsuk_conjecture.four` according to the squared enclosing-ball radius relative to
`(Metric.diam s) ^ 2`:

* `H1`: small circumradius (`q < (308 / 1000) * (diam s) ^ 2`).
* `H2`: large circumradius (`q ≥ (381 / 1000) * (diam s) ^ 2` for every enclosing ball).
* `H3`: intermediate circumradius band between `308 / 1000` and `381 / 1000`.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R2

/-- Small circumradius regime: `s` lies in a closed ball of squared radius below `(308 / 1000) * (diam s) ^ 2`. -/
def H1 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
    (∃ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
      q < (308 : ℝ) / 1000 * Metric.diam s ^ 2 ∧
        ∀ x ∈ s, dist x c ^ 2 ≤ q) →
    Borsuk.HasBorsukCover 5 s

/-- Large circumradius regime: every enclosing ball has squared radius at least `(381 / 1000) * (diam s) ^ 2`. -/
def H2 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
    (∀ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
      (∀ x ∈ s, dist x c ^ 2 ≤ q) →
        (381 : ℝ) / 1000 * Metric.diam s ^ 2 ≤ q) →
    Borsuk.HasBorsukCover 5 s

/-- Intermediate circumradius band between `308 / 1000` and `381 / 1000`. -/
def H3 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), Bornology.IsBounded s → s.Nontrivial →
    (∀ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
      (∀ x ∈ s, dist x c ^ 2 ≤ q) →
        (308 : ℝ) / 1000 * Metric.diam s ^ 2 ≤ q) →
    (∃ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
      q < (381 : ℝ) / 1000 * Metric.diam s ^ 2 ∧
        ∀ x ∈ s, dist x c ^ 2 ≤ q) →
    Borsuk.HasBorsukCover 5 s

theorem main : H1 → H2 → H3 → type_of% @Borsuk.borsuk_conjecture.four := by
  intro h1 h2 h3 s hs hn
  by_cases hlow : ∃ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
      q < (308 : ℝ) / 1000 * Metric.diam s ^ 2 ∧
        ∀ x ∈ s, dist x c ^ 2 ≤ q
  · exact h1 s hs hn hlow
  · by_cases hhigh : ∀ (c : EuclideanSpace ℝ (Fin 4)) (q : ℝ),
        (∀ x ∈ s, dist x c ^ 2 ≤ q) →
          (381 : ℝ) / 1000 * Metric.diam s ^ 2 ≤ q
    · exact h2 s hs hn hhigh
    · refine h3 s hs hn ?_ ?_
      · intro c q hq
        exact le_of_not_gt fun hlt => hlow ⟨c, q, hlt, hq⟩
      · by_contra hno
        apply hhigh
        intro c q hq
        exact le_of_not_gt fun hlt => hno ⟨c, q, hlt, hq⟩

end OMA.R_Borsuk_borsuk_conjecture_four_R2
