import OMAStatements.S_mo_450695
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_450695.Sol
open OMA.S_mo_450695
open scoped Matrix.Norms.Elementwise

theorem geo_ok (z : V × V) : ∃ γ : ℝ → V × V, γ 0 = z ∧ IsIntegralCurve γ geodesic := by
  refine ⟨fun t => (z.1 + t • z.2, z.2), by simp, fun t => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => z.1 + s • z.2) ((1 : ℝ) • z.2) t :=
    ((hasDerivAt_id t).smul_const z.2).const_add z.1
  have h := h1.prodMk (hasDerivAt_const t z.2)
  refine h.congr_deriv ?_
  simp only [geodesic, christoffel, one_smul, Prod.mk.injEq, true_and]
  have : z.2 0 * z.2 1 - z.2 1 * z.2 0 = 0 := by ring
  rw [this]; simp

theorem grow (f f' : ℝ → ℝ) (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) : ∀ t, 0 ≤ t → f 0 ≤ f t := by
  intro t ht
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
    · intro s hs; exact (hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s (le_of_lt hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact hnn s (le_of_lt hs)
  exact hm ((Set.mem_Ici.2 le_rfl)) ht ht

theorem no_global : ¬ ∃ γ : ℝ → V × Mat,
      γ 0 = initialFrame ∧
      IsIntegralCurve γ (cartan exampleA exampleV) ∧
      ∀ t, Matrix.det (γ t).2 ≠ 0 := by
  rintro ⟨γ, h0, hγ, hdet⟩
  set x : ℝ → ℝ := fun s => (γ s).1 0 with hx
  set a : ℝ → ℝ := fun s => (γ s).2 0 0 with ha
  set b : ℝ → ℝ := fun s => (γ s).2 1 0 with hb
  set c : ℝ → ℝ := fun s => (γ s).2 0 1 with hc
  set d : ℝ → ℝ := fun s => (γ s).2 1 1 with hd
  have comp2 : ∀ (i j : Fin 2) t, HasDerivAt (fun s => (γ s).2 i j)
      ((cartan exampleA exampleV t (γ t)).2 i j) t := by
    intro i j t
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hγ t).snd i) j
  have dx : ∀ t, HasDerivAt x (a t) t := by
    intro t
    have := hasDerivAt_pi.1 (hγ t).fst 0
    refine this.congr_deriv ?_
    simp [cartan, exampleV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]
  have da : ∀ t, HasDerivAt a (c t) t := by
    intro t
    refine (comp2 0 0 t).congr_deriv ?_
    simp [cartan, exampleV, exampleA, christoffel, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, c]
    right; ring
  have db : ∀ t, HasDerivAt b (d t) t := by
    intro t
    refine (comp2 1 0 t).congr_deriv ?_
    simp [cartan, exampleV, exampleA, christoffel, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, d]
  have dd : ∀ t, HasDerivAt d 0 t := by
    intro t
    refine (comp2 1 1 t).congr_deriv ?_
    simp [cartan, exampleV, exampleA, christoffel, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply]
  have dc : ∀ t, HasDerivAt c (-(3 * x t * (a t * d t - b t * c t))) t := by
    intro t
    refine (comp2 0 1 t).congr_deriv ?_
    simp [cartan, exampleV, exampleA, christoffel, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, x, a, b, c, d]
  have h0' : γ 0 = (![1, 0], !![1, 2; 1, 0]) := h0
  have x0 : x 0 = 1 := by simp [hx, h0']
  have a0 : a 0 = 1 := by simp [ha, h0']
  have b0 : b 0 = 1 := by simp [hb, h0']
  have c0 : c 0 = 2 := by simp [hc, h0']
  have d0 : d 0 = 0 := by simp [hd, h0']
  have dconst : ∀ t, d t = 0 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (dd s).differentiableAt) (fun s => (dd s).deriv) t 0
    rw [this, d0]
  have bconst : ∀ t, b t = 1 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (db s).differentiableAt)
      (fun s => by rw [(db s).deriv, dconst]) t 0
    rw [this, b0]
  have dc' : ∀ t, HasDerivAt c (3 * x t * c t) t := by
    intro t
    refine (dc t).congr_deriv ?_
    rw [dconst, bconst]; ring
  have cne : ∀ t, c t ≠ 0 := by
    intro t hct
    apply hdet t
    rw [Matrix.det_fin_two]
    have e1 : (γ t).2 0 1 = c t := rfl
    have e2 : (γ t).2 1 1 = d t := rfl
    have e3 : (γ t).2 1 0 = b t := rfl
    rw [e1, e2, e3, hct, dconst]; ring
  have cpos : ∀ t, 0 ≤ t → 0 < c t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn c (Set.Icc 0 t) :=
      fun s _ => (dc' s).continuousAt.continuousWithinAt
    have := intermediate_value_Icc' ht hcont
    have hmem : (0 : ℝ) ∈ Set.Icc (c t) (c 0) := ⟨hneg, by rw [c0]; norm_num⟩
    obtain ⟨s, _, hs⟩ := this hmem
    exact cne s hs
  have age : ∀ t, 0 ≤ t → 1 ≤ a t := by
    intro t ht
    have := grow a c (fun s _ => da s) (fun s hs => (cpos s hs).le) t ht
    rwa [a0] at this
  have xge : ∀ t, 0 ≤ t → 1 ≤ x t := by
    intro t ht
    have := grow x a (fun s _ => dx s) (fun s hs => by linarith [age s hs]) t ht
    rwa [x0] at this
  have cga : ∀ t, 0 ≤ t → a t ≤ c t := by
    intro t ht
    have := grow (fun s => c s - a s) (fun s => 3 * x s * c s - c s)
      (fun s _ => (dc' s).sub (da s))
      (fun s hs => by nlinarith [xge s hs, cpos s hs]) t ht
    simp only [c0, a0] at this
    linarith
  have cgx : ∀ t, 0 ≤ t → 3 / 2 * x t ^ 2 ≤ c t := by
    intro t ht
    have hd2 : ∀ s, HasDerivAt (fun s => c s - 3 / 2 * x s ^ 2)
        (3 * x s * c s - 3 / 2 * (2 * x s * a s)) s := by
      intro s
      have := ((dx s).fun_pow 2).const_mul (3 / 2 : ℝ)
      exact ((dc' s).sub this).congr_deriv (by push_cast; ring)
    have := grow _ _ (fun s _ => hd2 s)
      (fun s hs => by nlinarith [xge s hs, cga s hs]) t ht
    simp only [c0, x0] at this
    linarith
  have agx : ∀ t, 0 ≤ t → x t ^ 3 ≤ a t ^ 2 := by
    intro t ht
    have hd2 : ∀ s, HasDerivAt (fun s => a s ^ 2 - x s ^ 3)
        (2 * a s * c s - 3 * x s ^ 2 * a s) s := by
      intro s
      have h1 := (da s).fun_pow 2
      have h2 := (dx s).fun_pow 3
      exact (h1.sub h2).congr_deriv (by push_cast; ring)
    have := grow _ _ (fun s _ => hd2 s)
      (fun s hs => by nlinarith [age s hs, cgx s hs]) t ht
    simp only [a0, x0] at this
    linarith
  -- K = -(1 / sqrt x) - t/2 is nondecreasing
  have hK : ∀ s, 0 ≤ s → HasDerivAt (fun s => -(Real.sqrt (x s))⁻¹ - s / 2)
      (a s / (2 * Real.sqrt (x s)) / (Real.sqrt (x s)) ^ 2 - 1 / 2) s := by
    intro s hs
    have hxpos : 0 < x s := by linarith [xge s hs]
    have hsq : HasDerivAt (fun s => Real.sqrt (x s)) (a s / (2 * Real.sqrt (x s))) s :=
      (dx s).sqrt hxpos.ne'
    have hinv := hsq.inv (Real.sqrt_pos.2 hxpos).ne'
    have hlin : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    exact (hinv.neg.sub hlin).congr_deriv (by
      have hr : 0 < Real.sqrt (x s) := Real.sqrt_pos.2 hxpos
      field_simp)
  have hKnn : ∀ s, 0 ≤ s → 0 ≤ a s / (2 * Real.sqrt (x s)) / (Real.sqrt (x s)) ^ 2 - 1 / 2 := by
    intro s hs
    have hx1 := xge s hs
    have hxpos : 0 < x s := by linarith
    set r := Real.sqrt (x s) with hr
    have hrpos : 0 < r := Real.sqrt_pos.2 hxpos
    have hr2 : r ^ 2 = x s := Real.sq_sqrt hxpos.le
    have ha3 : r ^ 3 ≤ a s := by
      have h1 : (r ^ 3) ^ 2 ≤ a s ^ 2 := by
        have : (r ^ 3) ^ 2 = x s ^ 3 := by rw [← hr2]; ring
        rw [this]; exact agx s hs
      have ha0 : 0 ≤ a s := by linarith [age s hs]
      by_contra hlt
      push Not at hlt
      nlinarith [pow_pos hrpos 3]
    rw [div_div, sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hrpos 3]
  have := grow _ _ hK hKnn 4 (by norm_num)
  simp only [x0, Real.sqrt_one, inv_one] at this
  have hx4 : 0 < x 4 := by linarith [xge 4 (by norm_num)]
  have : 0 < (Real.sqrt (x 4))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hx4)
  linarith

theorem aux : type_of% @OMA.S_mo_450695.main := by
  refine ⟨geo_ok, ?_, no_global⟩
  simp [initialFrame, Matrix.det_fin_two]

end OMA.S_mo_450695.Sol

theorem OMA.solution : type_of% @OMA.S_mo_450695.main := OMA.S_mo_450695.Sol.aux
