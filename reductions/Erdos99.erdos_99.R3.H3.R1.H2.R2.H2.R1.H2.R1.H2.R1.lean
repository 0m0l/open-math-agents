import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1` of the pinned-rigid core

Credit: `@Stratkoss`

Pinned rigidity gives a non-collinear contact at any unpinned vertex incident
to a unit edge. The two remaining cases concern configurations whose unit
contacts all join pinned vertices and configurations with an unpinned contact.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A : Finset ℝ², let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) →
  ∀ p ∈ A, p ∉ V → ∀ q ∈ A, dist p q = 1 →
    ∃ r ∈ A, dist p r = 1 ∧ (p - q) 0 * (p - r) 1 - (p - q) 1 * (p - r) 0 ≠ 0

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let s3 := Real.sqrt 3; let D0 := Real.sqrt (2 * s3 / Real.pi * n)
  let K := (Real.pi / s3 * D0 + Real.pi / 3) / (Real.pi / 18 - s3 / 12)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D0 - 2 / s3 ≤ D → D < D0 →
  (n - K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / s3)).card)).card : ℝ)) →
  ((V.card : ℝ) ≤ K) →
  (∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (∃ C : Finset ℝ², C ⊆ A ∧ let B := C.filter (fun p => p ∈ V)
    4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card ∧
    ((Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ)) ∧
    ∃ (a b0 c : ℝ²) (m : ℕ) (k : Fin (m + 1)) (w : Fin (m + 1) → ℝ²),
      a ∈ B ∧ b0 ∈ B ∧ c ∈ B ∧ 2 ≤ m ∧ m ≤ 8 ∧ 0 < k.1 ∧ k.1 < m ∧
      (∀ i, w i ∈ C) ∧ (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w k = b0 ∧ w ⟨m, Nat.lt_succ_self m⟩ = c ∧
      let u := b0 - a; let v := c - b0
      0 < |u 0 * v 1 - u 1 * v 0| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |u 0 * v 1 - u 1 * v 0| ≤ (14 * Real.pi / (B.card + 8)) * ‖u‖ * ‖v‖) →
  (∃ p ∈ A, p ∉ V ∧ ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist p r = 1 ∧
    (p - q) 0 * (p - r) 1 - (p - q) 1 * (p - r) 0 ≠ 0) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 → H3 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  filter_upwards [h2, h3] with n hn2 hn3
  intro s3 D0 K A hcard D V hsep hlb hub hnear hVK _hHP _hdeg hrig hstress hC htri
  obtain ⟨ω, lam, hω, hωs, hl, hls, hl1, _hvir, heq⟩ := hstress
  have hstress' : ∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = diam (A : Set ℝ²)) ∧
      (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
      (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) :=
    ⟨ω, lam, hω, hωs, hl, fun p hp q hq h => (hls p hp q hq h).1, hl1, heq⟩
  by_cases hoop : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V
  · exact hn2 A hcard hsep hub hoop hstress' htri
  · push Not at hoop
    obtain ⟨p, hp, q, hq, hpq, hpV⟩ := hoop
    obtain ⟨r, hr, hpr, hcross⟩ := h1 A hrig p hp hpV q hq hpq
    exact hn3 A hcard hsep hlb hub hnear hVK hrig hstress' hC
      ⟨p, hp, hpV, q, hq, r, hr, hpq, hpr, hcross⟩ htri

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1
