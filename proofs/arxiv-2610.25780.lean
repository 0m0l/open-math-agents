import OMAStatements.S_arxiv_2610_25780
import Mathlib.Tactic

open OMA.S_arxiv_2610_25780 (Velocity force)
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _hN T _hT A _hAb _hAl even symm radial s _hs _hsb z ode t ht
  have hanti : ∀ (u : ℝ) (i j : Fin N),
      A (z u j - z u i) (s u (z u j) - s u (z u i)) =
        -A (z u i - z u j) (s u (z u i) - s u (z u j)) := by
    intro u i j
    rw [← neg_sub (z u i) (z u j), ← neg_sub (s u (z u i)) (s u (z u j)), even, map_neg]
  have hmom_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun v => ∑ i, z v i) 0 (Set.Icc 0 T) u := by
    intro u hu
    have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) => ode u hu i
    have hzero : ∑ i, force A (s u) (z u) i = 0 := by
      simp only [force, ← Finset.smul_sum]
      set S : Velocity d := ∑ i, ∑ j, A (z u i - z u j) (s u (z u i) - s u (z u j))
      have hS2 : S + S = 0 := by
        calc
          S + S = (∑ i, ∑ j, A (z u i - z u j) (s u (z u i) - s u (z u j))) +
              (∑ i, ∑ j, A (z u j - z u i) (s u (z u j) - s u (z u i))) := by
            congr 1
            rw [Finset.sum_comm]
          _ = ∑ i, ∑ j, (A (z u i - z u j) (s u (z u i) - s u (z u j)) +
              A (z u j - z u i) (s u (z u j) - s u (z u i))) := by
            simp only [← Finset.sum_add_distrib]
          _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            rw [hanti u i j, add_neg_cancel]
      have hS : S = 0 := by
        have h2 : (2 : ℝ) • S = 0 := by rw [two_smul, hS2]
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hS, smul_zero]
    rwa [hzero] at hsum
  have hmom : ∑ i, z t i = ∑ i, z 0 i := by
    have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : Velocity d)) (C := (0 : ℝ)) hmom_deriv (fun _ _ => by simp)
      ⟨le_rfl, _hT.le⟩ ht
    simpa [sub_eq_zero] using hle
  have hene_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun v => ∑ i, ‖z v i‖ ^ 2) 0 (Set.Icc 0 T) u := by
    intro u hu
    have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ode u hu i).norm_sq
    have hzero : ∑ i, 2 * ⟪z u i, force A (s u) (z u) i⟫_ℝ = 0 := by
      simp only [force, real_inner_smul_right, inner_sum]
      simp only [← Finset.mul_sum]
      set E : ℝ := ∑ i, ∑ j, ⟪z u i, A (z u i - z u j) (s u (z u i) - s u (z u j))⟫_ℝ
      have hE2 : E + E = 0 := by
        calc
          E + E = (∑ i, ∑ j, ⟪z u i, A (z u i - z u j) (s u (z u i) - s u (z u j))⟫_ℝ) +
              (∑ i, ∑ j, ⟪z u j, A (z u j - z u i) (s u (z u j) - s u (z u i))⟫_ℝ) := by
            congr 1
            rw [Finset.sum_comm]
          _ = ∑ i, ∑ j, (⟪z u i, A (z u i - z u j) (s u (z u i) - s u (z u j))⟫_ℝ +
              ⟪z u j, A (z u j - z u i) (s u (z u j) - s u (z u i))⟫_ℝ) := by
            simp only [← Finset.sum_add_distrib]
          _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            rw [hanti u i j, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
              symm, radial, inner_zero_left]
      have hE : E = 0 := by linarith
      simp only [hE, mul_zero]
    rwa [hzero] at hsum
  have hene : ∑ i, ‖z t i‖ ^ 2 = ∑ i, ‖z 0 i‖ ^ 2 := by
    have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : ℝ)) (C := (0 : ℝ)) hene_deriv (fun _ _ => by simp)
      ⟨le_rfl, _hT.le⟩ ht
    simpa [sub_eq_zero] using hle
  exact ⟨congrArg ((N : ℝ)⁻¹ • ·) hmom, congrArg ((N : ℝ)⁻¹ * ·) hene⟩
