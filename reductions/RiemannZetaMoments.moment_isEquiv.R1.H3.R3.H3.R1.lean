import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3
import Mathlib

/-
# The moment diagonal via restricted divisor multiplicities

At an integral endpoint the interpolated diagonal only uses complete
unit intervals. Group equal products before summation: the two copies
of each fiber are independent, so its contribution is the square of
the multiplicity divided by the product. H1 is a leading-term estimate
for this arithmetical average. H2 is independent of divisor estimates:
logarithmic increments telescope on every complete block of two or
three consecutive indices with common quotient.
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H3_R1
open Finset Real Filter Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let A (j : ℕ) :=
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (4*j)
      let P := fun u : Fin k → ℕ => ∏ i, u i
      ∑ m ∈ S.image P, ((S.filter fun u => P u = m).card : ℝ)^2 / (m : ℝ)
    ∃ c : ℝ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.Ico 2 n, A j) /
      ((n:ℝ)*log n^(k^2))) atTop (𝓝 c)

def H2 : Prop :=
  ∀ (Q : ℕ → ℝ) (c : ℝ), Tendsto Q atTop (𝓝 c) →
    ∀ d : ℕ, 2 ≤ d → ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1) - log j) * (Q j - Q (j/d))) atTop (𝓝 L)

theorem collision {α : Type} (S : Finset α) (P : α → ℕ) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => P z.1 = P z.2), ((P z.1 : ℝ))⁻¹) =
      ∑ m ∈ S.image P, ((S.filter fun u => P u = m).card : ℝ)^2 / (m : ℝ) := by
  classical
  let E := (S ×ˢ S).filter (fun z => P z.1 = P z.2)
  have h (z : α × α) (hz : z ∈ E) : P z.1 ∈ S.image P :=
    mem_image_of_mem P (mem_product.mp (mem_filter.mp hz).1).1
  rw [← sum_fiberwise_of_maps_to' (g := fun z : α × α => P z.1) h (fun m => (m : ℝ)⁻¹)]
  refine sum_congr rfl fun m _ => ?_
  let F := S.filter fun u => P u = m
  have he : E.filter (fun z => P z.1 = m) = F ×ˢ F := by
    ext z
    simp only [E, F, mem_filter, mem_product]
    grind
  rw [he, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, sq, div_eq_mul_inv]

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3.H3 := by
  intro diag scale k hk D Q
  let A (j : ℕ) :=
    let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (4*j)
    let P := fun u : Fin k → ℕ => ∏ i, u i
    ∑ m ∈ S.image P, ((S.filter fun u => P u = m).card : ℝ)^2 / (m : ℝ)
  have dint (n : ℕ) : D n = ∑ j ∈ Ico 2 n, A j := by
    unfold D
    rw [Nat.floor_natCast]
    refine (sum_subset (show Ico 2 n ⊆ Ico 2 (n+1) from
      fun j hj => mem_Ico.mpr ⟨(mem_Ico.mp hj).1, by have := (mem_Ico.mp hj).2; omega⟩) ?_).symm.trans ?_
    · intro j hj hnot
      have hsame : j = n := by simp only [mem_Ico] at hj hnot; omega
      subst j
      simp
    · refine sum_congr rfl fun j hj => ?_
      have hle : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (mem_Ico.mp hj).2
      have hceil : ⌈4 * (j:ℝ)⌉₊ = 4*j := by
        rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, Nat.ceil_natCast]
      simp only [min_eq_left hle, hceil, add_sub_cancel_left, mul_one]
      exact collision _ (fun u : Fin k → ℕ => ∏ i, u i)
  obtain ⟨c,hc⟩ := diag k hk
  have ht : Tendsto Q atTop (𝓝 c) := by
    unfold Q
    simp_rw [dint]
    exact hc
  obtain ⟨x,hx⟩ := scale Q c ht 2 (by decide)
  obtain ⟨y,hy⟩ := scale Q c ht 3 (by decide)
  refine ⟨x+y, (hx.add hy).congr' (Eventually.of_forall fun n => ?_)⟩
  dsimp only
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H3_R1
