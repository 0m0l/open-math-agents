import OMAStatements.S_mo_330359
import Mathlib

open Real OMA.S_mo_330359
private lemma constPos {g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt g 0 x) {x : ℝ} (hx : 0 < x) : g x = g 1 := by
  apply (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) _ hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  intro y hy
  rw [(h y hy).differentiableAt.fderivWithin (uniqueDiffOn_Ioi _ _ hy), (h y hy).hasFDerivAt.fderiv]
  simp

private lemma uniq {u v w : ℝ → ℝ} (d : ∀ x, 0 < x → HasDerivAt u (v x) x ∧ HasDerivAt v (w x) x) (eqn : ∀ x, 0 < x → x*w x-(2*x-1)*v x+(x-1)*u x=0) (a : u 1=0) (b : v 1=0) {x : ℝ} (hx : 0<x) : u x=0 := by
  have de (y : ℝ) : HasDerivAt (fun t => exp (-t)) (-exp (-y)) y := by simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  have hv (y : ℝ) (hy : 0<y) : v y = u y := by
    have H := constPos (g := fun t => t * (v t-u t)*exp (-t)) (fun t ht => by
      convert (((hasDerivAt_id t).mul ((d t ht).2.sub (d t ht).1)).mul (de t)) using 1 <;> first | rfl | (try dsimp); linear_combination -exp (-t) * eqn t ht) hy
    simp [a,b,hy.ne', sub_eq_zero] at H
    tauto
  have H := constPos (g := fun t => u t * exp (-t)) (fun t ht => by
    convert ((d t ht).1.mul (de t)) using 1 <;> first | rfl | (rw [hv t ht]; ring)) hx
  simpa [a] using H

 theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f p q d
  let P := fun x : ℝ => 1 + (exp x * log x + exp x * x⁻¹)
  let Q := fun x : ℝ => (exp x * log x + exp x * x⁻¹) + (exp x * x⁻¹ + exp x * (-1 / x^2))
  have D (x : ℝ) (hx : 0<x) : HasDerivAt L (P x) x ∧ HasDerivAt P (Q x) x := by
    have E := Real.hasDerivAt_exp x
    have A := E.mul (Real.hasDerivAt_log hx.ne')
    constructor
    · exact (hasDerivAt_id x).add A
    · simpa [P,Q] using ((A.add (E.mul ((hasDerivAt_id x).inv hx.ne'))).const_add 1)
  have eqn (x : ℝ) (hx : 0<x) : x*Q x-(2*x-1)*P x+(x-1)*L x=x^2-3*x+1 := by
    dsimp [Q,P,L]; field_simp; ring
  constructor
  · rintro ⟨h,a,b⟩ x hx
    apply sub_eq_zero.mp
    apply uniq (u := fun t => f t-L t) (v := fun t => p t-P t) (w := fun t => q t-Q t) _ _ _ _ hx
    · intro t ht; exact ⟨((d t ht).1.sub (D t ht).1), ((d t ht).2.sub (D t ht).2)⟩
    · intro t ht; linear_combination h t ht - eqn t ht
    · simp [a,L]
    · have H := h 1 (by norm_num); simp [a,b,P] at * <;> linarith
  · intro h
    have trans {g k : ℝ → ℝ} (e : ∀ t, 0<t → g t=k t) {x z : ℝ} (hx : 0<x) (dz : HasDerivAt k z x) : HasDerivAt g z x := by
      apply dz.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.eventually_mem hx] with t ht using e t ht
    have hp (x : ℝ) (hx : 0<x) := (d x hx).1.unique (trans h hx (D x hx).1)
    have hq (x : ℝ) (hx : 0<x) := (d x hx).2.unique (trans hp hx (D x hx).2)
    refine ⟨fun x hx => by rw [hp x hx,hq x hx,h x hx]; exact eqn x hx, ?_, ?_⟩
    · simpa [L] using h 1 (by norm_num)
    · rw [hq 1 (by norm_num)]; simp [Q]
