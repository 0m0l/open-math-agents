import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

/-!
For each distance u, d(u,x) counts the other vertices at distance u from x.
The sum of d(d-1) counts isosceles triangles with a marked apex and ordered
base vertices. When this count exceeds that of a regular polygon, the
squared differences between the vertex degrees must absorb the excess.
-/

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R2
open Finset Filter EuclideanGeometry
open scoped Classical

/-- Odd polygons with more ordered isosceles triangles than the regular polygon. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) → n % 2 = 1 →
    let d := fun (u : ℝ) (x : ℝ²) =>
      (((P.offDiag.filter fun e => dist e.1 e.2 = u).filter fun e => e.1 = x).card : ℝ)
    let W := ∑ u ∈ distanceSet P, ∑ x ∈ P, d u x * (d u x - 1)
    let V := ∑ u ∈ distanceSet P, ∑ x ∈ P, ∑ y ∈ P, (d u x - d u y)^2
    (n : ℝ) * (n - 1) < W → 2 * n * (W - n * (n - 1)) ≤ V

/-- Even polygons with more ordered isosceles triangles than the regular polygon. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) → n % 2 = 0 →
    let d := fun (u : ℝ) (x : ℝ²) =>
      (((P.offDiag.filter fun e => dist e.1 e.2 = u).filter fun e => e.1 = x).card : ℝ)
    let W := ∑ u ∈ distanceSet P, ∑ x ∈ P, d u x * (d u x - 1)
    let V := ∑ u ∈ distanceSet P, ∑ x ∈ P, ∑ y ∈ P, (d u x - d u y)^2
    (n : ℝ) * (n - 2) < W → 2 * n * (W - n * (n - 2)) ≤ V

theorem spread {α : Type*} (P : Finset α) (d : α → ℝ) :
    (∑ x ∈ P, ∑ y ∈ P, (d x - d y)^2) =
      2 * P.card * (∑ x ∈ P, (d x)^2) - 2 * (∑ x ∈ P, d x)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

/-- Count the oriented edges in a distance class by their first vertex. -/
private theorem handshake (P : Finset ℝ²) (u : ℝ) :
    (∑ x ∈ P, (((P.offDiag.filter fun e => dist e.1 e.2 = u).filter fun e => e.1 = x).card : ℝ))
      = 2 * distanceMultiplicity P u := by
  let edges := P.offDiag.filter fun e => dist e.1 e.2 = u
  have maps : (edges : Set (ℝ² × ℝ²)).MapsTo Prod.fst P :=
    fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1
  have hc := (card_eq_sum_card_fiberwise maps).symm
  obtain ⟨k, hk⟩ := even_card_offDiag_filter_dist_eq P u
  have ht : edges.card = 2 * distanceMultiplicity P u := by
    change edges.card = 2 * (edges.card / 2)
    change edges.card = k+k at hk
    omega
  exact_mod_cast hc.trans ht

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H3 := by
  classical
  intro odd even
  filter_upwards [odd, even] with n ho he
  intro P card convex heavy
  let d := fun (u : ℝ) (x : ℝ²) =>
    (((P.offDiag.filter fun e => dist e.1 e.2 = u).filter fun e => e.1 = x).card : ℝ)
  let W := ∑ u ∈ distanceSet P, ∑ x ∈ P, d u x * (d u x - 1)
  let V := ∑ u ∈ distanceSet P, ∑ x ∈ P, ∑ y ∈ P, (d u x - d u y)^2
  let E := ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2
  have vn : 0 ≤ V := by dsimp only [V]; positivity
  have nn : (0 : ℝ) ≤ n := by positivity
  have line (u : ℝ) :
      (∑ x ∈ P, ∑ y ∈ P, (d u x - d u y)^2) =
        2 * n * (∑ x ∈ P, d u x * (d u x - 1)) +
        4 * n * distanceMultiplicity P u - 8 * (distanceMultiplicity P u : ℝ)^2 := by
    have hh : ∑ x ∈ P, d u x = 2 * distanceMultiplicity P u := handshake P u
    rw [spread, card, hh]
    simp_rw [mul_sub, ← sq, mul_one]
    rw [sum_sub_distrib, hh]
    ring
  have sumf : (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)) =
      (n : ℝ) * (n-1) / 2 := by
    rw [← Nat.cast_sum, sum_distanceMultiplicity, card, Nat.cast_choose_two]
  have identity : V = 2 * n * W + 2 * n^2 * (n-1) - 8 * E := by
    dsimp only [V, W, E]
    simp_rw [line, sum_sub_distrib, sum_add_distrib, ← mul_sum, sumf]
    ring
  by_cases parity : n % 2 = 1
  · rw [if_pos parity]
    change E ≤ _
    by_cases h : (n : ℝ)*(n-1) < W
    · have h' : 2 * n * (W - n*(n-1)) ≤ V := ho P card convex heavy parity h
      linarith only [identity, h']
    · nlinarith only [identity, vn, mul_nonneg nn (sub_nonneg.mpr (le_of_not_gt h))]
  · rw [if_neg parity]
    change E ≤ _
    by_cases h : (n : ℝ)*(n-2) < W
    · have h' : 2 * n * (W - n*(n-2)) ≤ V := he P card convex heavy (by omega) h
      linarith only [identity, h']
    · nlinarith only [identity, vn, mul_nonneg nn (sub_nonneg.mpr (le_of_not_gt h))]

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R2
