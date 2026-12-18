import OMAStatements.S_mo_358031
import Mathlib

open OMA.S_mo_358031
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => -x
  have hsmooth : ContDiff ℝ ∞ φ := by dsimp [φ]; fun_prop
  have hleft : Function.LeftInverse φ φ := fun x => neg_neg x
  let e : Fin 1 → ℝ := fun _ => 1
  obtain ⟨f, _, ⟨n, a, b, _, hf⟩, happ⟩ :=
    h 1 φ φ hsmooth hsmooth hleft hleft (neg_zero) {e} isCompact_singleton 0 1 zero_lt_one
  let A : Matrix (Fin 1) (Fin 1) ℝ := ∑ i, b i e • a i
  have hA : A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  have hval : f e 0 = Real.exp (A 0 0) := by
    have hx := congrFun (hf e) 0
    change f e 0 = ((NormedSpace.exp A).mulVec e) 0 at hx
    rw [hx, hA, Matrix.exp_diagonal, Matrix.mulVec_diagonal]
    simp [e, Real.exp_eq_exp_ℝ]
  have he := happ e (Set.mem_singleton e) 0 (le_refl 0)
  have hnorm : ‖f e - φ e‖ < 1 := by
    let m : Fin 0 → (Fin 1 → ℝ) := Fin.elim0
    have hop := (iteratedFDeriv ℝ 0 f e - iteratedFDeriv ℝ 0 φ e).le_opNorm m
    exact (by simpa only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hop :
        ‖f e - φ e‖ ≤ ‖iteratedFDeriv ℝ 0 f e - iteratedFDeriv ℝ 0 φ e‖).trans_lt he
  have hcoord : ‖(f e - φ e) 0‖ < 1 :=
    (norm_le_pi_norm (f e - φ e) 0).trans_lt hnorm
  have ht : (f e - φ e) 0 = Real.exp (A 0 0) + 1 := by simp [φ, e, hval, sub_neg_eq_add]
  rw [ht, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcoord
  linarith [Real.exp_pos (A 0 0)]
