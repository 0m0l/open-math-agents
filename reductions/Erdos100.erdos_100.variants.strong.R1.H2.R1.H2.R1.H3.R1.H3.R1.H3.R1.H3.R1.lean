import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! A reduction using local cardinality and wide strip bounds. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

/-- Counting triples with a common circle center bounds small-diameter subsets. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
    ∀ B : Finset ℝ², B ⊆ A → ∀ R : ℝ, (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
      27 * (Nat.floor R + 1) ^ 2 < A.card → B.card < 3 * (Nat.floor R + 1)

/-- Local density bounds the cardinality of a strip by its diameter plus a quadratic error. -/
def H2 : Prop :=
  ∀ A S : Finset ℝ², S ⊆ A → Erdos100.DistancesSeparated S →
    (∀ B : Finset ℝ², B ⊆ A → ∀ R : ℝ, (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
      27 * (Nat.floor R + 1) ^ 2 < A.card → B.card < 3 * (Nat.floor R + 1)) →
    ∀ (e : ℝ²) (w : ℝ), 0 ≤ w →
      (e 0 ^ 2 + e 1 ^ 2 = 1 ∧ ∀ p ∈ S, ∀ q ∈ S,
        |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ w) →
      27 * (Nat.floor (6 * w + 1) + 1) ^ 2 < A.card →
      (S.card : ℝ) ≤ Metric.diam (S : Set ℝ²) + 1 + 18 * (16 * w ^ 2 + 4 * w + 2)

/-- The remaining case with small-diameter sparsity and wide projections. -/
def H3 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    let D := Metric.diam (A : Set ℝ²)
    let k := {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard
    let t := Real.sqrt (ε * n)
    A.card = n → Erdos100.DistancesSeparated A → ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) → k < n - 1 →
    (k : ℝ) < (1 - ε) * n → (1 - 2 * ε) * n < D → (1 / 20 : ℝ) * Real.sqrt n < k →
    (∀ L ⊆ A, L.Nonempty → Collinear ℝ (L : Set ℝ²) → (L.card : ℝ) < (1 - ε) * n + 1) →
    (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 3) * n + 1 ≤ (S.card : ℝ) →
      ∃ p ∈ S, ∃ q ∈ S, Real.sqrt (ε / 3) < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q) → (k : ℝ) < D →
    (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = D ∧
      let y := fun z : ℝ² =>
        ((z 0 - u 0) * -(v 1 - u 1) + (z 1 - u 1) * (v 0 - u 0)) / dist u v
      let ball := fun (p : ℝ²) (R : ℝ) => (A.filter fun z => dist p z ≤ R).card
      (∀ r ≥ (0 : ℝ), (A.filter fun z => dist u z = r).card ≤ 2 * (Nat.floor r + 1)) ∧
      (∀ R ≥ 0, ball u R ≤ 2 * (Nat.floor R + 1) ^ 2) ∧
      (∀ R ≥ 0, ball v R ≤ 2 * (Nat.floor R + 1) ^ 2) ∧
      (∀ p ∈ A, ∀ R ≥ 0, ball p R ≤ 4 * (Nat.floor R + 1) ^ 2) ∧
      (ε / 8) * (n : ℝ) ≤
        ((A.filter fun z => (1 / 2) * Real.sqrt (ε / 3) < |y z| ∧
          (1 / 6) * t < dist u z ∧ (1 / 6) * t < dist v z).card : ℝ)) →
    (∀ B ⊆ A, ∀ R : ℝ, (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R) →
      27 * (Nat.floor R + 1) ^ 2 < A.card → B.card < 3 * (Nat.floor R + 1)) →
    (∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
      ∃ p ∈ S, ∃ q ∈ S, t / 32 < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1|) →
    (1 - ε) * n ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hlocal hstripBound hcore ε hε hε4
  filter_upwards [hcore ε hε hε4, Filter.eventually_ge_atTop (Nat.ceil (10000 / ε))]
    with n hn hnLarge A hcard hsep hcol hunit hk1 hk2 hL hband hkmin hthin hdist hkdiam hdiamData
  by_cases hge : (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)
  · exact hge
  have hlt := lt_of_not_ge hge
  have hlarge : (10000 : ℝ) ≤ ε * (n : ℝ) := by
    have hc : 10000 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnLarge)
    linarith only [(div_le_iff₀ hε).mp hc]
  have hnpos : (0 : ℝ) < n := by
    by_contra! h
    linarith only [hlarge, mul_nonpos_of_nonneg_of_nonpos hε.le h]
  have hεn : ε * (n : ℝ) < (n : ℝ) / 4 := by
    linarith only [mul_lt_mul_of_pos_right hε4 hnpos]
  set t := Real.sqrt (ε * (n : ℝ))
  have ht : 100 ≤ t := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
    exact Real.sqrt_le_sqrt hlarge
  have ht2 : t ^ 2 = ε * (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht_bound : 100 * t ≤ ε * (n : ℝ) := by
    have hp := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t from Real.sqrt_nonneg _)
    nlinarith only [hp, ht2]
  set w := t / 32
  have hw : 0 ≤ w := by dsimp [w]; linarith only [ht]
  have hsize : 27 * (Nat.floor (6 * w + 1) + 1) ^ 2 < A.card := by
    have hle : ((Nat.floor (6 * w + 1) : ℝ) + 1) ^ 2 ≤ (6 * w + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 6 * w + 1 by positivity)]) _
    have hnB : 27 * (6 * w + 2) ^ 2 < (n : ℝ) := by
      dsimp [w]
      nlinarith only [hlarge, hεn, ht2, ht_bound]
    have hcast : ((27 * (Nat.floor (6 * w + 1) + 1) ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith only [hle, hnB]
    rw [hcard]
    exact_mod_cast hcast
  have herr : 1 + 18 * (16 * w ^ 2 + 4 * w + 2) ≤ ε * (n : ℝ) / 2 := by
    dsimp [w]
    nlinarith only [hlarge, ht2, ht_bound]
  have hstrips :
      ∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S : Finset ℝ², S ⊆ A →
        (1 - ε / 2) * n ≤ (S.card : ℝ) →
        ∃ p ∈ S, ∃ q ∈ S, w < |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| := by
    intro e he S hSA hS
    by_contra hnone
    have hfit : ∀ p ∈ S, ∀ q ∈ S,
        |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ w :=
      fun p hp q hq => le_of_not_gt (fun hgt => hnone ⟨p, hp, q, hq, hgt⟩)
    have hSsep : Erdos100.DistancesSeparated S := by
      intro a b c d ha hb hc hd hne
      exact hsep a b c d (hSA ha) (hSA hb) (hSA hc) (hSA hd) hne
    have hc := hstripBound A S hSA hSsep (hlocal A hsep) e w hw ⟨he, hfit⟩ hsize
    have hm := Metric.diam_mono (show (S : Set ℝ²) ⊆ (A : Set ℝ²) from hSA)
      A.finite_toSet.isBounded
    linarith only [hc, hm, hlt, herr, hS]
  exact hn A hcard hsep hcol hunit hk1 hk2 hband hkmin hL hthin hdist hkdiam hdiamData
    (hlocal A hsep) hstrips

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
