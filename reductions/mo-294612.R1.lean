import OMAStatements.S_mo_294612

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_294612_R1

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_294612 (Euclidean Semianalytic Subanalytic)

/-- Product domains with a one-dimensional base and globally analytic separated factors.
The two possible singularities and the piecewise formula are explicit. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (Euclidean n)) (H : Euclidean n → ℝ) (G : Euclidean 1 → ℝ),
    IsCompact K → AnalyticOnNhd ℝ H univ → AnalyticOnNhd ℝ G univ →
    let I : Set (Euclidean 1) := {y | y 0 ∈ Icc (-1 : ℝ) 1}
    let B : Set (Euclidean 1) := {y | y 0 ∈ ({-1, 1} : Set ℝ)}
    let f : Euclidean 1 → ℝ := fun y =>
      ∫ x in {x | (x, y) ∈ K ×ˢ I}, H x * G y
    (∀ y, f y = I.indicator (fun z => (∫ x in K, H x) * G z) y) ∧
      Subanalytic B ∧ dimH B < 1 ∧ AnalyticOnNhd ℝ f Bᶜ

/-- The complementary cases: the base dimension is not one, or the domain and
integrand do not have the stated product and separable form. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (A : Set (Euclidean n × Euclidean m))
      (F : Euclidean n × Euclidean m → ℝ),
    IsCompact A → Subanalytic A → AnalyticOnNhd ℝ F A →
    (¬ ∃ (hm : m = 1) (K : Set (Euclidean n)) (H : Euclidean n → ℝ)
        (G : Euclidean m → ℝ),
        IsCompact K ∧ AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ G univ ∧
          A = K ×ˢ {y | y (⟨0, by omega⟩ : Fin m) ∈ Icc (-1 : ℝ) 1} ∧
          F = (fun z => H z.1 * G z.2)) →
    ∃ B : Set (Euclidean m), Subanalytic B ∧ (B = ∅ ∨ dimH B < (m : ℝ≥0∞)) ∧
      AnalyticOnNhd ℝ (fun y => ∫ x in {x | (x, y) ∈ A}, F (x, y)) Bᶜ

theorem main : H1 → H2 → type_of% @OMA.S_mo_294612.main := by
  classical
  intro h1 h2 n m A F hAc hAs hFa
  by_cases hs : ∃ (hm : m = 1) (K : Set (Euclidean n)) (H : Euclidean n → ℝ)
      (G : Euclidean m → ℝ),
      IsCompact K ∧ AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ G univ ∧
        A = K ×ˢ {y | y (⟨0, by omega⟩ : Fin m) ∈ Icc (-1 : ℝ) 1} ∧
        F = (fun z => H z.1 * G z.2)
  · rcases hs with ⟨rfl, K, H, G, hK, hH, hG, rfl, rfl⟩
    obtain ⟨_, hB, hdim, han⟩ := h1 n K H G hK hH hG
    exact ⟨_, hB, Or.inr (by simpa using hdim), han⟩
  · exact h2 n m A F hAc hAs hFa hs

end OMA.R_mo_294612_R1
