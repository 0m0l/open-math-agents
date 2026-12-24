import OMAStatements.S_mo_407222

namespace OMA.R_mo_407222_R1

open Set OMA.S_mo_407222

/-- Spatial convergence for the three regular tilings. -/
def H1 : Prop :=
  ∀ T : PlaneTiling, (T.regularGrid 4 ∨ T.regularGrid 3 ∨ T.regularGrid 6) →
    ∀ (k : ℕ), 0 < k → ∀ s : Sampling, HasMean T s k (spatialAnswer T s k)

/-- Geometric bounds and translation recurrence for Penrose kite-and-dart tilings. -/
def H2 : Prop :=
  ∀ T : PlaneTiling, IsPenroseP2 T →
    (∃ a b : ℝ, ∃ center : T.Cell → Plane, 0 < a ∧ 0 < b ∧
      ∀ i, Metric.ball (center i) a ⊆ interior (T.tile i).region ∧
        (T.tile i).region ⊆ Metric.closedBall (center i) b) ∧
    (∃ c : ℝ, 1 ≤ c ∧ ∀ l r b t L R B U s : ℝ, 1 ≤ s →
      s ≤ r - l → r - l ≤ 2 * s → s ≤ t - b → t - b ≤ 2 * s →
      c * s ≤ R - L → c * s ≤ U - B → ∃ u : Plane,
        L ≤ l + u.1 ∧ r + u.1 ≤ R ∧ B ≤ b + u.2 ∧ t + u.2 ≤ U ∧
        ∀ i, (T.tile i).region ⊆ Ioo l r ×ˢ Ioo b t →
          ∃ j, (T.tile j).region = (fun p : Plane => u + p) '' (T.tile i).region)

/-- Geometric bounds and translation recurrence imply convergence of both
coloring statistics. -/
def H3 : Prop :=
  ∀ T : PlaneTiling,
    (∃ a b : ℝ, ∃ center : T.Cell → Plane, 0 < a ∧ 0 < b ∧
      ∀ i, Metric.ball (center i) a ⊆ interior (T.tile i).region ∧
        (T.tile i).region ⊆ Metric.closedBall (center i) b) →
    (∃ c : ℝ, 1 ≤ c ∧ ∀ l r b t L R B U s : ℝ, 1 ≤ s →
      s ≤ r - l → r - l ≤ 2 * s → s ≤ t - b → t - b ≤ 2 * s →
      c * s ≤ R - L → c * s ≤ U - B → ∃ u : Plane,
        L ≤ l + u.1 ∧ r + u.1 ≤ R ∧ B ≤ b + u.2 ∧ t + u.2 ≤ U ∧
        ∀ i, (T.tile i).region ⊆ Ioo l r ×ˢ Ioo b t →
          ∃ j, (T.tile j).region = (fun p : Plane => u + p) '' (T.tile i).region) →
    ∀ (k : ℕ), 0 < k → ∀ s : Sampling, HasMean T s k (spatialAnswer T s k)

/-- Finite averages, rooted means and the two corner-valence counterexamples. -/
def H4 : Prop :=
  (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
    ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
      edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
  (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
    rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
  ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_407222.main := by
  intro hregular hpenrose hconverges hother
  refine ⟨hother.1, hother.2.1, ?_, hother.2.2⟩
  intro T hT
  rcases hT with h | h | h | h
  · exact hregular T (Or.inl h)
  · exact hregular T (Or.inr (Or.inl h))
  · exact hregular T (Or.inr (Or.inr h))
  · exact hconverges T (hpenrose T h).1 (hpenrose T h).2

end OMA.R_mo_407222_R1
