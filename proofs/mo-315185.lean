import OMAStatements.S_mo_315185
import Mathlib

open Real

theorem OMA.mo_div_mem (H : Subgroup (Multiplicative ℚ)) [H.FiniteIndex]
    (g : Multiplicative ℚ) : g ∈ H := by
  have hn : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hnq : (H.index : ℚ) ≠ 0 := by exact_mod_cast hn
  have hg : g = (Multiplicative.ofAdd (Multiplicative.toAdd g / (H.index : ℚ))) ^ H.index := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    field_simp
  rw [hg]
  exact Subgroup.pow_index_mem H _

theorem OMA.mo_notRF : ¬ Group.ResiduallyFinite (Multiplicative ℚ) := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex]
  intro h
  have h1 := h (Multiplicative.ofAdd (1 : ℚ)) (fun H _ => OMA.mo_div_mem H _)
  have h2 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℚ)) =
      Multiplicative.toAdd (1 : Multiplicative ℚ) := by rw [h1]
  simp at h2

theorem OMA.solution : type_of% @OMA.S_mo_315185.main := by
  let ι : Multiplicative ℚ →* Circle :=
    { toFun := fun q => Circle.exp ((Multiplicative.toAdd q : ℚ) : ℝ)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp [Circle.exp_add] }
  refine ⟨Multiplicative ℚ, inferInstance, inferInstanceAs (Countable ℚ), OMA.mo_notRF,
    Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, ?_, ?_⟩
  · intro a b hab
    have hab' : Circle.exp ((Multiplicative.toAdd a : ℚ) : ℝ) =
        Circle.exp ((Multiplicative.toAdd b : ℚ) : ℝ) := hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hab'
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Int.cast_zero, zero_mul, add_zero, Rat.cast_inj] at hm
      exact Multiplicative.toAdd.injective hm
    · exfalso
      apply irrational_pi
      refine ⟨(Multiplicative.toAdd a - Multiplicative.toAdd b) / (2 * m), ?_⟩
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      push_cast
      rw [div_eq_iff (mul_ne_zero two_ne_zero hmR)]
      linear_combination hm
  · have h1 : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    have h2 : DenseRange Circle.exp := Circle.exp_surjective.denseRange
    exact h2.comp h1 Circle.exp.continuous
