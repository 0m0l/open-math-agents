import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3:

* H1: the Guth-Katz distinct-distance bound, for every finite planar set with at least two points.
  It is a known theorem (Guth and Katz, Ann. of Math. 181, 2015).
* H2: the remaining core, which may now use the Guth-Katz bound for every subset B of A, both for
  the number of distances of B and for its diameter: B.card <= C * diam B * log B.card. This replaces
  quadratic ball counts by nearly linear ones at every scale.

H2 is still the asymptotic form (1 - ε) * n <= diam A of Erdos Problem 100, which is open.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

/-- Separated positive reals: at most L of them fit in [1, L]. -/
private theorem card_le_of_gaps : ∀ S : Finset ℝ, ∀ L : ℝ, 0 ≤ L →
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ L) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (S.card : ℝ) ≤ L := by
  intro S
  refine Finset.induction_on_max S ?_ ?_
  · intro L hL _ _
    simpa using hL
  · intro a s hlt ih L hL hS hsep
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have ha1 := hS a (Finset.mem_insert_self a s)
    have h := ih (a - 1) (by linarith [ha1.1])
      (fun x hx => by
        have h1 := hsep a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
          (ne_of_gt (hlt x hx))
        rw [abs_of_pos (by linarith [hlt x hx])] at h1
        exact ⟨(hS x (Finset.mem_insert_of_mem hx)).1, by linarith⟩)
      (fun x hx y hy hxy =>
        hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    linarith [ha1.2]

/-- A separated set has at most diam B distinct positive distances. -/
private theorem ncard_le_diam (B : Finset ℝ²) (hsep : Erdos100.DistancesSeparated B) :
    ({d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.ncard : ℝ) ≤
      Metric.diam (B : Set ℝ²) := by
  classical
  have hfin : {d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.Finite := by
    refine ((B ×ˢ B).image (fun z : ℝ² × ℝ² => dist z.1 z.2)).finite_toSet.subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine card_le_of_gaps _ _ Metric.diam_nonneg ?_ ?_
  · intro x hx
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hfin.mem_toFinset.mp hx
    refine ⟨?_, Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hp hq⟩
    have h := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
    rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
  · intro x hx y hy hxy
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hfin.mem_toFinset.mp hx
    obtain ⟨r, hr, s, hs, _, rfl⟩ := hfin.mem_toFinset.mp hy
    exact hsep p q r s hp hq hr hs hxy

/-- Guth-Katz: every planar set B with at least two points satisfies
B.card <= C * k * log B.card, where k is the number of distinct positive distances of B. -/
def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ B : Finset ℝ², 2 ≤ B.card → (B.card : ℝ) ≤
    C * ({d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.ncard : ℝ) * Real.log B.card

/-- The remaining core with nearly linear density of every subset. -/
def H2 : Prop :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 4 → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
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
    (∀ B ⊆ A, 2 ≤ B.card → (B.card : ℝ) ≤
      C * ({d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q}.ncard : ℝ) * Real.log B.card) →
    (∀ B ⊆ A, 2 ≤ B.card →
      (B.card : ℝ) ≤ C * Metric.diam (B : Set ℝ²) * Real.log B.card) →
    (1 - ε) * n ≤ D

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro ⟨C, hC, hgk⟩ h2 ε hε hε4
  filter_upwards [h2 C hC ε hε hε4] with n hn A
  intro D k t hcard hsep a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine hn A hcard hsep a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    (fun B _ hB => hgk B hB) (fun B hBA hB => ?_)
  have hsepB : Erdos100.DistancesSeparated B := fun p q r s hp hq hr hs hne =>
    hsep p q r s (hBA hp) (hBA hq) (hBA hr) (hBA hs) hne
  refine (hgk B hB).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ncard_le_diam B hsepB) hC.le)
    (Real.log_natCast_nonneg _))

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
