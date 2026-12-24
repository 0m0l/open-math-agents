import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H1 := by
  intro p hp C hC m x b
  let S := (range m).image (fun j : ℕ => (j:ℤ))
  let a : ℤ →₀ ℝ := Finsupp.onFinset S (fun j => if j ∈ S then x j.toNat else 0)
    (by intro j hj; by_contra h; simp [h] at hj)
  have ss : a.support ⊆ S := Finsupp.support_onFinset_subset
  have ha (j : ℕ) (hj : j ∈ range m) : a j = x j := by
    have mem : (j:ℤ) ∈ S := mem_image.mpr ⟨j,hj,rfl⟩
    simp [a,mem]
  have sum (g : ℤ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
      a.sum g = ∑ j ∈ range m, g j (x j) := by
    rw [Finsupp.sum_of_support_subset a ss g (fun i _ => hg i)]
    unfold S
    rw [sum_image (Nat.cast_injective (R := ℤ)).injOn]
    exact sum_congr rfl fun j hj => by rw [ha j hj]
  obtain ⟨hs,hu⟩ := hC.2 a
  have r := (hs.sum_le_tsum ((range m).image (fun i : ℕ => (i:ℤ) + b))
    (fun i _ => by positivity)).trans hu
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega),
    sum (fun _ x => |x| ^ p) (by intro; simp [Real.zero_rpow (by linarith : p ≠ 0)])] at r
  refine le_trans (le_of_eq ?_) r
  apply sum_congr rfl
  intro i _
  rw [R,sum _ (by intro; simp)]
  push_cast <;> rfl
