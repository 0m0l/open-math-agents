import OMAStatements.S_mo_372216
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  intro n σ φ x dσ J DZ hx hφ hσ hJ hD
  have hd : HasDerivAt (fun t => (J t).det) (trace DZ) (0 : ℝ) := by
    simp only [Matrix.det_apply']
    have hs : (∑ p : Equiv.Perm (Fin n), if p = 1 then trace DZ else 0) = trace DZ := by
      simp
    rw [← hs]
    apply HasDerivAt.fun_sum
    intro p _
    have hp := (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => J t (p i) i) (f' := fun i => DZ (p i) i)
      (fun i _ => hD (p i) i)).const_mul ((Equiv.Perm.sign p : ℤ) : ℝ)
    by_cases h : p = 1
    · subst p
      simpa [hJ, Matrix.trace] using hp
    · rw [if_neg h]
      convert! hp using 1
      symm
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      have hm : ∃ j, j ≠ i ∧ p j ≠ j := by
        by_contra! hf
        apply h
        apply Equiv.ext
        intro j
        change p j = j
        by_cases hj : j = i
        · subst j
          by_contra hi
          exact hi (p.injective (hf (p i) hi))
        exact hf j hj
      obtain ⟨j, hji, hj⟩ := hm
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (by simp [hJ, hj]), zero_smul]
  convert! (hσ.div_const (σ x)).mul hd using 1
  rw [hφ, hJ, Matrix.det_one, mul_one, div_self hx, one_mul, add_div,
    mul_comm (σ x), mul_div_cancel_right₀ _ hx]
