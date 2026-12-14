import OMAStatements.S_mo_109237

open OMA.S_mo_109237
open scoped ContDiff
open ContinuousLinearMap

namespace OMA.P_mo_109237

abbrev V := Fin 3 → ℝ

def r (x : V) : ℝ := x 0 * x 0 + x 1 * x 1

noncomputable def A (x : V) : V :=
  ![-x 1 * ((r x - 1) * (r x - 1)),
    x 0 * ((r x - 1) * (r x - 1)),
    (-1 / 2) * r x]

theorem pd_mul' (f g : V → ℝ) (i : Fin 3) (x : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y * g y) i x = f x * pd g i x + g x * pd f i x := by
  simp [pd, fderiv_fun_mul hf hg, smul_eq_mul, add_comm]

theorem pd_add' (f g : V → ℝ) (i : Fin 3) (x : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y + g y) i x = pd f i x + pd g i x := by
  simp [pd, fderiv_fun_add hf hg]

theorem pd_sub_const' (f : V → ℝ) (c : ℝ) (i : Fin 3) (x : V) :
    pd (fun y => f y - c) i x = pd f i x := by
  simp [pd, fderiv_sub_const]

theorem pd_neg' (f : V → ℝ) (i : Fin 3) (x : V) :
    pd (fun y => -f y) i x = -pd f i x := by
  simp [pd, fderiv_neg]

theorem pd_coord (i j : Fin 3) (x : V) :
    pd (fun y => y j) i x = (Pi.single i (1 : ℝ) : V) j := by
  rw [pd, (hasFDerivAt_apply j x).fderiv]
  rfl

theorem pd_const' (c : ℝ) (i : Fin 3) (x : V) :
    pd (fun _ => c) i x = 0 := by simp [pd]

theorem pd_r (i : Fin 3) (x : V) :
    pd r i x = 2 * x 0 * (Pi.single i (1 : ℝ) : V) 0 +
      2 * x 1 * (Pi.single i (1 : ℝ) : V) 1 := by
  unfold r
  rw [pd_add' _ _ _ _ (by fun_prop) (by fun_prop)]
  rw [pd_mul' _ _ _ _ (by fun_prop) (by fun_prop),
    pd_mul' _ _ _ _ (by fun_prop) (by fun_prop)]
  rw [pd_coord, pd_coord]
  ring

theorem pd_f (i : Fin 3) (x : V) :
    pd (fun y => (r y - 1) * (r y - 1)) i x = 2 * (r x - 1) * pd r i x := by
  have hr : DifferentiableAt ℝ r x := by unfold r; fun_prop
  rw [pd_mul' _ _ _ _ (by fun_prop) (by fun_prop), pd_sub_const']
  ring

theorem curl_A (x : V) :
    curl A x = ![-x 1, x 0, 2 * (r x - 1) * (3 * r x - 1)] := by
  have hr : DifferentiableAt ℝ r x := by unfold r; fun_prop
  have h0 (i : Fin 3) :
      pd (fun y => A y 0) i x =
        -x 1 * (2 * (r x - 1) * pd r i x) -
          (r x - 1) * (r x - 1) * (Pi.single i (1 : ℝ) : V) 1 := by
    change pd (fun y => -y 1 * ((r y - 1) * (r y - 1))) i x = _
    rw [pd_mul' _ _ _ _ (by fun_prop) (by fun_prop), pd_f, pd_neg', pd_coord]
    ring
  have h1 (i : Fin 3) :
      pd (fun y => A y 1) i x =
        x 0 * (2 * (r x - 1) * pd r i x) +
          (r x - 1) * (r x - 1) * (Pi.single i (1 : ℝ) : V) 0 := by
    change pd (fun y => y 0 * ((r y - 1) * (r y - 1))) i x = _
    rw [pd_mul' _ _ _ _ (by fun_prop) (by fun_prop), pd_f, pd_coord]
  have h2 (i : Fin 3) : pd (fun y => A y 2) i x = (-1 / 2) * pd r i x := by
    change pd (fun y => (-1 / 2) * r y) i x = _
    rw [pd_mul' _ _ _ _ (by fun_prop) hr, pd_const']
    ring
  funext i
  fin_cases i <;>
    simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      h0, h1, h2, pd_r, r, Pi.single_apply] <;>
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> ring

noncomputable def L : V →L[ℝ] (V →L[ℝ] ℝ) :=
  ∑ i : Fin 3, (proj i : V →L[ℝ] ℝ).smulRight (proj i : V →L[ℝ] ℝ)

theorem L_eval (v w : V) : L v w = ∑ i, v i * w i := by
  simp [L, smulRight_apply, smul_eq_mul]

theorem basis_sum (u : V) : (∑ i : Fin 3, u i • Pi.single i (1 : ℝ)) = u := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]

theorem symm (s : V → V) (hs : Differentiable ℝ s)
    (hc : ∀ x i j, pd (fun y => s y j) i x = pd (fun y => s y i) j x)
    (a u v : V) :
    L (fderiv ℝ s a u) v = L (fderiv ℝ s a v) u := by
  have h (i j : Fin 3) :
      fderiv ℝ s a (Pi.single i 1) j = fderiv ℝ s a (Pi.single j 1) i := by
    have hp (i j : Fin 3) : pd (fun y => s y j) i a =
        fderiv ℝ s a (Pi.single i 1) j := by
      unfold pd
      change fderiv ℝ ((fun y : V => y j) ∘ s) a (Pi.single i 1) = _
      rw [((hasFDerivAt_apply j (s a)).comp a (hs a).hasFDerivAt).fderiv]
      rfl
    rw [← hp i j, ← hp j i]
    exact hc a i j
  have expand (w : V) (j : Fin 3) :
      fderiv ℝ s a w j = ∑ i, w i * fderiv ℝ s a (Pi.single i 1) j := by
    conv_lhs => rw [← basis_sum w]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  rw [L_eval, L_eval]
  have el : (∑ j, fderiv ℝ s a u j * v j) =
      ∑ j, (∑ i, u i * fderiv ℝ s a (Pi.single i 1) j) * v j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [expand]
  have er : (∑ j, fderiv ℝ s a v j * u j) =
      ∑ j, (∑ i, v i * fderiv ℝ s a (Pi.single i 1) j) * u j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [expand]
  rw [el, er]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h i j]
  ring

noncomputable def circle (t : ℝ) : V := ![Real.cos t, Real.sin t, 0]

noncomputable def tangent (t : ℝ) : V := ![-Real.sin t, Real.cos t, 0]

theorem circle_deriv (t : ℝ) : HasDerivAt circle (tangent t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [circle, tangent] using Real.hasDerivAt_cos t
  · simpa [circle, tangent] using Real.hasDerivAt_sin t
  · simpa [circle, tangent] using hasDerivAt_const t (0 : ℝ)

theorem circle_r (t : ℝ) : r (circle t) = 1 := by
  simp [r, circle]
  nlinarith [Real.sin_sq_add_cos_sq t]

end OMA.P_mo_109237

open OMA.P_mo_109237

theorem OMA.solution : type_of% @OMA.S_mo_109237.main := by
  refine ⟨A, ?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [A, r] <;> fun_prop
  · intro x hx
    rw [curl_A] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp [r] at h0 h1 h2
    norm_num [h0, h1] at h2
  · intro s hs hc
    have hd : Differentiable ℝ s := hs.differentiable (by norm_num)
    have hw (a : V) : HasFDerivAt (fun x => L (s x)) (L.comp (fderiv ℝ s a)) a :=
      L.hasFDerivAt.comp a (hd a).hasFDerivAt
    obtain ⟨f, hf⟩ := (convex_univ (𝕜 := ℝ) (E := V)).exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_univ (fun a _ => (hw a).differentiableAt.differentiableWithinAt)
      (fun a _ u v => by rw [(hw a).fderiv]; exact symm s hd hc a u v)
    have hg (t : ℝ) : HasDerivAt (fun t => f (circle t)) (L (s (circle t)) (tangent t)) t :=
      (hf _ (Set.mem_univ _)).comp_hasDerivAt t (circle_deriv t)
    have he : (fun t => f (circle t)) 0 = (fun t => f (circle t)) (2 * Real.pi) := by
      simp [circle]
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_zero (by linarith [Real.pi_pos])
      (fun t _ => (hg t).continuousAt.continuousWithinAt) he (fun t _ => hg t)
    refine ⟨circle t, ?_⟩
    rw [curl_A, circle_r]
    rw [L_eval] at ht
    simp only [A, circle_r, sub_self, mul_zero, zero_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_add, add_zero]
    simp [tangent, circle, Fin.sum_univ_three] at ht ⊢
    linarith
