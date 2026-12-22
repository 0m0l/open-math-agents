import OMAStatements.S_arxiv_2610_25780
import Mathlib

namespace OMA.S_arxiv_2610_25780
open scoped InnerProductSpace

lemma aux {d N : ℕ} (A : Velocity d → Velocity d →L[ℝ] Velocity d)
    (even : ∀ x, A (-x) = A x)
    (symm : ∀ x u v, ⟪u, A x v⟫_ℝ = ⟪A x u, v⟫_ℝ)
    (radial : ∀ x, A x x = 0) (ss : Velocity d → Velocity d) (zz : Fin N → Velocity d) :
    ∑ i, force A ss zz i = 0 ∧ ∑ i, ⟪zz i, force A ss zz i⟫_ℝ = 0 := by
  set g : Fin N → Fin N → Velocity d := fun i j => A (zz i - zz j) (ss (zz i) - ss (zz j)) with hg
  have anti : ∀ i j, g j i = - g i j := by
    intro i j
    simp only [hg]
    rw [← neg_sub (zz i) (zz j), even, ← neg_sub (ss (zz i)) (ss (zz j)), map_neg]
  have hf : ∀ i, force A ss zz i = (-(N : ℝ)⁻¹) • ∑ j, g i j := fun i => rfl
  constructor
  · simp only [hf]
    rw [← Finset.smul_sum]
    have : ∑ i, ∑ j, g i j = 0 := by
      have h1 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, g j i := Finset.sum_comm
      have h2 : ∑ i, ∑ j, g j i = - ∑ i, ∑ j, g i j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => anti i j
      rw [h2] at h1
      have := h1
      rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at this
      simpa using this
    rw [this, smul_zero]
  · simp only [hf, inner_smul_right, ← inner_sum]
    rw [← Finset.mul_sum]
    have h0 : ∀ i j, ⟪zz i - zz j, g i j⟫_ℝ = 0 := by
      intro i j
      simp only [hg]
      rw [symm, radial, inner_zero_left]
    have : ∑ i, ∑ j, ⟪zz i, g i j⟫_ℝ = 0 := by
      have h1 : ∑ i, ∑ j, ⟪zz i, g i j⟫_ℝ = ∑ i, ∑ j, ⟪zz j, g j i⟫_ℝ := Finset.sum_comm
      have h3 : ∀ i j, ⟪zz i, g i j⟫_ℝ + ⟪zz j, g j i⟫_ℝ = 0 := by
        intro i j
        rw [anti i j, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        exact h0 i j
      have h4 : ∑ i, ∑ j, ⟪zz i, g i j⟫_ℝ + ∑ i, ∑ j, ⟪zz j, g j i⟫_ℝ = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => h3 i j
      rw [← h1] at h4
      linarith
    have e : ∑ i, ⟪zz i, ∑ j, g i j⟫_ℝ = ∑ i, ∑ j, ⟪zz i, g i j⟫_ℝ := by
      simp only [inner_sum]
    rw [e, this, mul_zero]

end OMA.S_arxiv_2610_25780

open scoped InnerProductSpace
open OMA.S_arxiv_2610_25780 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N hN T hT A _ _ even symm radial s _ _ z ode t ht
  have hU := uniqueDiffOn_Icc hT
  have P : ∀ x ∈ Set.Icc 0 T, ∑ i, z x i = ∑ i, z 0 i := by
    have hd : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt (fun u => ∑ i, z u i) (∑ i, force A (s x) (z x) i) (Set.Icc 0 T) x :=
      fun x hx => by
        have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => ode x hx i)
        exact this
    have := constant_of_derivWithin_zero (f := fun u => ∑ i, z u i) (a := 0) (b := T)
      (fun x hx => (hd x hx).differentiableWithinAt)
      (fun x hx => by
        rw [(hd x (Set.Ico_subset_Icc_self hx)).derivWithin (hU x (Set.Ico_subset_Icc_self hx))]
        exact (aux A even symm radial (s x) (z x)).1)
    exact this
  have Q : ∀ x ∈ Set.Icc 0 T, ∑ i, ‖z x i‖^2 = ∑ i, ‖z 0 i‖^2 := by
    have hd : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt (fun u => ∑ i, ‖z u i‖^2)
        (∑ i, 2 * ⟪z x i, force A (s x) (z x) i⟫_ℝ) (Set.Icc 0 T) x :=
      fun x hx => by
        have := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (ode x hx i).norm_sq)
        exact this
    have := constant_of_derivWithin_zero (f := fun u => ∑ i, ‖z u i‖^2) (a := 0) (b := T)
      (fun x hx => (hd x hx).differentiableWithinAt)
      (fun x hx => by
        rw [(hd x (Set.Ico_subset_Icc_self hx)).derivWithin (hU x (Set.Ico_subset_Icc_self hx))]
        rw [← Finset.mul_sum]
        rw [(aux A even symm radial (s x) (z x)).2, mul_zero])
    exact this
  exact ⟨by rw [P t ht], by rw [Q t ht]⟩
