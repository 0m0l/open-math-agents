import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1

-- Problem: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @yxchen-leo

/-!
# Augmented tangents for the odd superdiagonal three-slice formats

We use the spanning and combination lemmas in the parent reduction by
@mattdorman (PR 184372), and the bounded witness theorem from R1.
The key point is to get a local block with 2*k+2 middle coordinates and
3*k-1 passive slots from one with 2*k+3 coordinates and 3*k passive slots.
Project along a passive middle vector. Then the corresponding passive term
disappears for every target and the other terms retain their prescribed form.
-/

namespace AugmentedColumnProjection

/-- The projection taking a vector to its nonpivot entries minus suitable
multiples of the pivot entry kills s. Inserting zero is a section, even if s = 0. -/
theorem pivot {c : ℕ} (s : Fin (c+1) → ℂ) :
    ∃ p : Fin (c+1), ∃ r : Fin c → ℂ, ∀ j, s (p.succAbove j) = r j * s p := by
  by_cases h : ∃ i, s i ≠ 0
  · obtain ⟨p,hp⟩ := h
    exact ⟨p,fun j => s (p.succAbove j) / s p,fun j => (div_mul_cancel₀ _ hp).symm⟩
  · push Not at h
    exact ⟨0,fun _ => 0,fun j => by simp [h]⟩

/-- A spanning augmented tangent remains spanning after quotienting one
middle coordinate and dropping one passive slot. The projection is fixed
before the target tensor is chosen. -/
theorem drop_passive {a c d m q : ℕ}
    (h : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin (c+1) → ℂ,
      ∃ z : Fin m → Fin d → ℂ, ∃ x' : Fin (q+1) → Fin a → ℂ,
      ∃ y' : Fin (q+1) → Fin (c+1) → ℂ,
      ∀ T : Fin a → Fin (c+1) → Fin d → ℂ, ∃ u : Fin m → Fin a → ℂ,
        ∃ v : Fin m → Fin (c+1) → ℂ, ∃ w : Fin m → Fin d → ℂ,
        ∃ w' : Fin (q+1) → Fin d → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l)) :
    ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin c → ℂ,
      ∃ z : Fin m → Fin d → ℂ, ∃ x' : Fin q → Fin a → ℂ,
      ∃ y' : Fin q → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin d → ℂ, ∃ u : Fin m → Fin a → ℂ,
        ∃ v : Fin m → Fin c → ℂ, ∃ w : Fin m → Fin d → ℂ,
        ∃ w' : Fin q → Fin d → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l) := by
  obtain ⟨x,y,z,x',y',span⟩ := h
  obtain ⟨p,r,kill⟩ := pivot (y' 0)
  let P (f : Fin (c+1) → ℂ) (j : Fin c) := f (p.succAbove j) - r j * f p
  refine ⟨x,fun t => P (y t),z,fun t => x' t.succ,fun t => P (y' t.succ),?_⟩
  intro T
  let S (i : Fin a) (j : Fin (c+1)) (l : Fin d) :=
    Fin.insertNth (α := fun _ => ℂ) p 0 (fun k => T i k l) j
  obtain ⟨u,v,w,w',he⟩ := span S
  refine ⟨u,fun t => P (v t),w,fun t => w' t.succ,?_⟩
  intro i j l
  have sec : T i j l = S i (p.succAbove j) l - r j * S i p l := by simp [S]
  have zero : x' 0 i * (y' 0 (p.succAbove j) * w' 0 l) -
      r j * (x' 0 i * (y' 0 p * w' 0 l)) = 0 := by rw [kill]; ring
  rw [sec, he, he, mul_add, add_sub_add_comm, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Fin.sum_univ_succ, zero, zero_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    dsimp only [P]
    ring
  · apply Finset.sum_congr rfl
    intro t _
    dsimp only [P]
    ring

end AugmentedColumnProjection

open ThreeSliceOddEvenEngine

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k hk
  dsimp only
  have hr : 3 * (2*k+1) * (2*k+2) ⌈/⌉ (3+(2*k+1)+(2*k+2)-2) = 3*k+2 := by
    have hden : 3+(2*k+1)+(2*k+2)-2 = 4*k+4 := by omega
    rw [hden]
    have hlo : (4*k+4)*(3*k+1) < 3*(2*k+1)*(2*k+2) := by nlinarith
    have hhi : 3*(2*k+1)*(2*k+2) ≤ (4*k+4)*(3*k+1+1) := by nlinarith
    exact ceiling_between (by omega) hlo hhi
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  apply mixed_two_one_second 3 (2*k+2) k 3 2 (3*k+2) (by omega)
  · apply AugmentedColumnProjection.drop_passive
    have hc : 2*k+2+1 = 3+2*k := by omega
    rw [hc]
    exact local_three_even_cols k (3*k+2-3+1) (by omega)
  · apply local_one_slice_corner 2 (2*k+2) (3*k+2) (by omega) (by omega) (by omega)
    omega
