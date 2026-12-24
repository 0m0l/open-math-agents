import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Tightening `L2coreFullSmooth` to a macroscopic linear excess

- `H1`: a 1-separated `n`-point set of diameter `< sqrt(2 * sqrt 3 / pi * n) - 43 / 1250` exists for
  all large `n` (two-for-three exchanges on a translated triangular lattice, twelve sectors).
- `H2`: `L2coreFullSmooth` with the window `D < sqrt(2 * sqrt 3 / pi * n) - 43 / 1250`
  in place of `- 1 / 500000`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 43 / 1250

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2*Real.sqrt 3/Real.pi*n)-43/1250 →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
   (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 ↔ dist p q = 1) ∧
   (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
   (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
   (∀ v ∈ V, ∃ q ∈ A, lam v q ≠ 0) ∧
   (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧ (∑ p ∈ A, ∑ q ∈ A, ω p q = D^2) ∧
   ∀ p ∈ A, ∑ q ∈ A, ω p q • (p-q) = ∑ q ∈ A, lam p q • (p-q)) →
  (¬ ∃ S ⊂ V, S.Nonempty ∧ ∃ T : Finset ℝ², T.card = (A \ V).card+S.card ∧
   (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧ (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
   ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D) →
  2 ≤ D → Real.pi*D-1 < V.card → (V.card : ℝ) < Real.pi*D →
  1/(2*Real.sin (Real.pi/(2*V.card))) ≤ D → D ≤ 1/Real.sin (Real.pi/V.card) →
  (V : Set ℝ²) = (convexHull ℝ (A : Set ℝ²)).extremePoints ℝ →
  (∃ c : ℕ → ℝ², (∀ i, c (i+V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
   (∀ i, dist (c i) (c (i+1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i+1) →
    0 < (c (i+1) 0-c i 0)*(r 1-c i 1)-(c (i+1) 1-c i 1)*(r 0-c i 0)) ∧
   (∀ i, inner ℝ (c (i+1)-c i) (c (i+2)-c (i+1)) ≤ 1-1/(2*D^2)) ∧
   (∀ i, (1-inner ℝ (c (i+1)-c i) (c (i+2)-c (i+1)))^2*D ≤ 5*10^7) ∧
   (∀ i j k l, i < j → j ≤ k → k ≤ l → l < i+V.card → dist (c i) (c j) = D →
    dist (c i) (c l) = D → dist (c i) (c k) = D) ∧
   ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
    ∃ i, (p = c i ∧ q = c (i+1)) ∨ (q = c i ∧ p = c (i+1))) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep _hD
  by_cases ht : diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 43 / 1250
  · exact hn2 A hcard hsep ht
  · intros
    obtain ⟨B, hBc, hBsep, hBd⟩ := hn1
    exact ⟨B, hBc, hBsep, hBd.trans_le (not_lt.mp ht)⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
