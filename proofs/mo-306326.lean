import OMAStatements.S_mo_306326

open MvPolynomial Finset Filter Set
open OMA.S_mo_306326

namespace OMA.Sphere306326

private abbrev P := MvPolynomial (Fin 3) ℝ

private noncomputable def planar (p : P) : P :=
  pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

private noncomputable def lap (p : P) : P := pderiv 0 (pderiv 0 p) + planar p

private theorem partial_comm (i j : Fin 3) (p : P) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  by_cases h : i = j
  · subst j
    rfl
  · ext a
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
      Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
    rw [add_right_comm a]
    ring

private theorem partial_planar (i : Fin 3) (p : P) :
    pderiv i (planar p) = planar (pderiv i p) := by
  unfold planar
  rw [map_add, partial_comm i 1, partial_comm i 1, partial_comm i 2, partial_comm i 2]

private theorem partial_iter (i : Fin 3) (j : ℕ) (p : P) :
    pderiv i (planar^[j] p) = planar^[j] (pderiv i p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', partial_planar, ih, Function.iterate_succ_apply']

private theorem planar_homogeneous {p : P} {d : ℕ} (h : p.IsHomogeneous d) :
    (planar p).IsHomogeneous (d - 2) := by
  have hh := ((h.pderiv (i := 1)).pderiv (i := 1)).add
    ((h.pderiv (i := 2)).pderiv (i := 2))
  simpa only [planar, Nat.sub_sub] using hh

private theorem iter_homogeneous {p : P} {d : ℕ} (h : p.IsHomogeneous d) (j : ℕ) :
    (planar^[j] p).IsHomogeneous (d - 2 * j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.sub_sub]
    exact planar_homogeneous ih

private theorem iter_zero (j : ℕ) : planar^[j] (0 : P) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [planar]

private theorem planar_of_degree_zero {p : P} (h : p.IsHomogeneous 0) : planar p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]
  simp [planar]

private noncomputable def taylorCoeff (j : ℕ) : ℝ :=
  (-1 : ℝ)^j / ((2*j).factorial : ℝ)

private theorem taylorCoeff_succ (j : ℕ) :
    taylorCoeff (j+1) * ((2*j+2 : ℕ) : ℝ) * ((2*j+1 : ℕ) : ℝ) = -taylorCoeff j := by
  have hn : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  unfold taylorCoeff
  rw [hn, Nat.factorial_succ, Nat.factorial_succ (2*j), pow_succ]
  push_cast
  have hf : ((2*j).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2*j))
  field_simp <;> ring

private noncomputable def liftTerm (p : P) (j : ℕ) : P :=
  C (taylorCoeff j) * (X 0)^ (2*j) * (planar^[j] p)

private noncomputable def harmonicLift (p : P) (m : ℕ) : P :=
  ∑ j ∈ range (m+1), liftTerm p j

private theorem liftTerm_zero (p : P) : liftTerm p 0 = p := by
  simp [liftTerm, taylorCoeff]

private theorem partial_liftTerm_plane (i : Fin 3) (hi : i ≠ 0) (p : P) (j : ℕ) :
    pderiv i (liftTerm p j) = liftTerm (pderiv i p) j := by
  have hX : pderiv i (X 0 : P) = 0 := pderiv_X_of_ne (Ne.symm hi)
  simp only [liftTerm, pderiv_mul, pderiv_C, pderiv_pow, hX, mul_zero, zero_mul,
    add_zero, zero_add, partial_iter]

private theorem planar_liftTerm (p : P) (j : ℕ) :
    planar (liftTerm p j) = C (taylorCoeff j) * (X 0)^ (2*j) * (planar^[j+1] p) := by
  have h₁ : (1 : Fin 3) ≠ 0 := by decide
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  rw [planar, partial_liftTerm_plane 1 h₁, partial_liftTerm_plane 1 h₁,
    partial_liftTerm_plane 2 h₂, partial_liftTerm_plane 2 h₂,
    Function.iterate_succ_apply, planar]
  simp only [liftTerm]
  have h (q r : P) : planar^[j] (q + r) = planar^[j] q + planar^[j] r := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      unfold planar
      simp only [map_add]
      ring
  rw [h, mul_add]

private theorem partial_liftTerm_zero {p : P} (hp : pderiv 0 p = 0) (j : ℕ) :
    pderiv 0 (liftTerm p j) =
      C (taylorCoeff j) * ((2*j : ℕ) : P) * X 0 ^ (2*j-1) * (planar^[j] p) := by
  simp only [liftTerm, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self, mul_one, mul_zero,
    zero_mul, zero_add, partial_iter, hp, iter_zero, add_zero]
  ring

private theorem liftTerm_cancel {p : P} (hp : pderiv 0 p = 0) (j : ℕ) :
    pderiv 0 (pderiv 0 (liftTerm p (j+1))) = -planar (liftTerm p j) := by
  rw [partial_liftTerm_zero hp, planar_liftTerm]
  have h₁ : 2*(j+1) - 1 = 2*j+1 := by omega
  simp only [pderiv_mul, pderiv_C, Derivation.map_natCast, zero_mul, mul_zero,
    zero_add, add_zero, partial_iter, hp, iter_zero, pderiv_pow, pderiv_X_self, mul_one,
    h₁, Nat.add_sub_cancel]
  have h₂ : 2 * (j+1) = 2*j+2 := by omega
  rw [h₂]
  have hc := congrArg (C : ℝ →+* P) (taylorCoeff_succ j)
  simp only [map_mul, map_natCast, map_neg] at hc
  calc
    _ = (C (taylorCoeff (j+1)) * ((2*j+2 : ℕ) : P) * ((2*j+1 : ℕ) : P)) *
      X 0 ^ (2*j) * planar^[j+1] p := by ring
    _ = _ := by rw [hc]; ring

private theorem liftTerm_homogeneous {p : P} {m : ℕ} (h : p.IsHomogeneous (2*m))
    (j : ℕ) (hj : j ≤ m) : (liftTerm p j).IsHomogeneous (2*m) := by
  have hh := ((isHomogeneous_C (σ := Fin 3) (taylorCoeff j)).mul
    ((isHomogeneous_X (R := ℝ) (0 : Fin 3)).pow (2*j))).mul (iter_homogeneous h j)
  have hn : 0 + 1 * (2*j) + (2*m-2*j) = 2*m := by omega
  rw [hn] at hh
  exact hh

private theorem lift_homogeneous {p : P} {m : ℕ} (h : p.IsHomogeneous (2*m)) :
    (harmonicLift p m).IsHomogeneous (2*m) := by
  apply IsHomogeneous.sum
  intro j hj
  exact liftTerm_homogeneous h j (by simpa using mem_range.mp hj)

private theorem lap_add (p q : P) : lap (p+q) = lap p + lap q := by
  simp only [lap, planar, map_add]
  ring

private theorem lift_lap {p : P} {m : ℕ} (hp : pderiv 0 p = 0)
    (hh : p.IsHomogeneous (2*m)) : lap (harmonicLift p m) = 0 := by
  have hc (j : ℕ) : lap (harmonicLift p j) = planar (liftTerm p j) := by
    induction j with
    | zero =>
      simp only [harmonicLift, sum_range_one, liftTerm_zero, lap, hp, map_zero,
        zero_add]
    | succ j ih =>
      rw [harmonicLift, sum_range_succ, ← harmonicLift, lap_add, ih, lap, liftTerm_cancel hp]
      ring
  rw [hc, planar_liftTerm, Function.iterate_succ_apply']
  have hm : (planar^[m] p).IsHomogeneous 0 := by simpa using iter_homogeneous hh m
  rw [planar_of_degree_zero hm, mul_zero]

private theorem lift_eval {p : P} (m : ℕ) {x : Fin 3 → ℝ} (hx : x 0 = 0) :
    eval x (harmonicLift p m) = eval x p := by
  induction m with
  | zero => simp [harmonicLift, liftTerm_zero]
  | succ m ih =>
    rw [harmonicLift, sum_range_succ, ← harmonicLift, map_add, ih]
    simp only [liftTerm, map_mul, map_pow, eval_C, eval_X, hx]
    rw [zero_pow (by omega : 2 * (m + 1) ≠ 0), mul_zero, zero_mul, add_zero]

private theorem lift_partial_plane (i : Fin 3) (hi : i ≠ 0) (p : P) (m : ℕ) :
    pderiv i (harmonicLift p m) = harmonicLift (pderiv i p) m := by
  simp only [harmonicLift, map_sum, partial_liftTerm_plane i hi]

private theorem lift_partial_zero {p : P} (hp : pderiv 0 p = 0) (m : ℕ)
    {x : Fin 3 → ℝ} (hx : x 0 = 0) :
    eval x (pderiv 0 (harmonicLift p m)) = 0 := by
  simp only [harmonicLift, map_sum, partial_liftTerm_zero hp, map_mul, map_pow, map_natCast,
    eval_C, eval_X, hx]
  apply sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · simp [hj]
  · rw [zero_pow (by omega : 2*j-1 ≠ 0), mul_zero, zero_mul]

private noncomputable def meridian (t : ℝ) : Fin 3 → ℝ := ![0, Real.sin t, Real.cos t]

private noncomputable def tangent (t : ℝ) : Fin 3 → ℝ := ![0, Real.cos t, -Real.sin t]

private def normal : Fin 3 → ℝ := ![1, 0, 0]

private noncomputable def dot (v w : Fin 3 → ℝ) : ℝ := ∑ i, v i * w i

private noncomputable def grad (p : P) (x v : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, eval x (pderiv j p) * v j

private noncomputable def hess (p : P) (x v w : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, eval x (pderiv i (pderiv j p)) * v i * w j

private theorem meridian_deriv (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => meridian s i) (tangent t i) t := by
  fin_cases i
  · simpa [meridian, tangent] using hasDerivAt_const t (0 : ℝ)
  · simpa [meridian, tangent] using Real.hasDerivAt_sin t
  · simpa [meridian, tangent] using Real.hasDerivAt_cos t

private theorem tangent_deriv (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => tangent s i) (-(meridian t i)) t := by
  fin_cases i
  · simpa [meridian, tangent] using hasDerivAt_const t (0 : ℝ)
  · simpa [meridian, tangent] using Real.hasDerivAt_cos t
  · change HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t
    exact (Real.hasDerivAt_sin t).neg

private theorem eval_meridian_deriv (p : P) (t : ℝ) :
    HasDerivAt (fun s => eval (meridian s) p) (grad p (meridian t) (tangent t)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa [grad, pderiv_C] using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [grad, map_add, add_mul, sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have he : grad (p * X i) (meridian t) (tangent t) =
        grad p (meridian t) (tangent t) * meridian t i + eval (meridian t) p * tangent t i := by
      simp only [grad, pderiv_mul, map_add, map_mul, eval_X, add_mul, sum_add_distrib]
      congr 1
      · rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      · simp [pderiv_X, Pi.single_apply, mul_ite, ite_mul]
    rw [he]
    simp only [map_mul, eval_X]
    exact hp.mul (meridian_deriv i t)

private theorem grad_meridian_deriv (p : P) (t : ℝ) :
    HasDerivAt (fun s => grad p (meridian s) (tangent s))
      (hess p (meridian t) (tangent t) (tangent t) - grad p (meridian t) (meridian t)) t := by
  classical
  have h := HasDerivAt.fun_sum (u := (univ : Finset (Fin 3))) fun i _ =>
    (eval_meridian_deriv (pderiv i p) t).mul (tangent_deriv i t)
  have he : hess p (meridian t) (tangent t) (tangent t) =
      ∑ i : Fin 3, grad (pderiv i p) (meridian t) (tangent t) * tangent t i := by
    simp only [grad, hess, sum_mul]
    exact sum_comm
  rw [he, sub_eq_add_neg, grad, ← sum_neg_distrib, ← sum_add_distrib]
  simp only [← mul_neg]
  exact h

private theorem euler_eval {p : P} {d : ℕ} (h : p.IsHomogeneous d) (x : Fin 3 → ℝ) :
    grad p x x = (d : ℝ) * eval x p := by
  have hh := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, nsmul_eq_mul, map_mul, map_natCast, eval_X] at hh
  simpa only [grad, mul_comm] using hh

private theorem euler_second {p : P} {d : ℕ} (h : p.IsHomogeneous d) (x : Fin 3 → ℝ) :
    hess p x x x = (d : ℝ) * ((d : ℝ)-1) * eval x p := by
  have hrow (i : Fin 3) :
      ∑ j : Fin 3, eval x (pderiv i (pderiv j p)) * x j =
        ((d : ℝ) - 1) * eval x (pderiv i p) := by
    have hh := congrArg (fun q => eval x (pderiv i q)) h.sum_X_mul_pderiv
    simp only [map_sum, nsmul_eq_mul, pderiv_mul, map_add, map_mul, eval_X,
      map_natCast, Derivation.map_natCast, map_zero, zero_mul, zero_add, sum_add_distrib] at hh
    have hsingle : (∑ j : Fin 3, eval x (pderiv i (X j : P)) * eval x (pderiv j p)) =
        eval x (pderiv i p) := by
      classical
      simp [pderiv_X, Pi.single_apply, ite_mul]
    rw [hsingle] at hh
    simp only [mul_comm (x _)] at hh
    linarith
  calc
    hess p x x x = ∑ i : Fin 3, (∑ j : Fin 3, eval x (pderiv i (pderiv j p)) * x j) * x i := by
      unfold hess
      simp only [sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = ((d : ℝ)-1) * grad p x x := by simp only [hrow, grad, mul_sum, mul_assoc]
    _ = _ := by rw [euler_eval h]; ring

private noncomputable def linearFactor (a : ℝ) : P :=
  C (Real.cos a) * X 1 - C (Real.sin a) * X 2

private theorem linearFactor_eval (a t : ℝ) :
    eval (meridian t) (linearFactor a) = Real.sin (t-a) := by
  simp [linearFactor, meridian, Real.sin_sub]
  ring

private theorem linearFactor_planar (a : ℝ) : pderiv 0 (linearFactor a) = 0 := by
  have h₁ : (1 : Fin 3) ≠ 0 := by decide
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  simp [linearFactor, pderiv_X_of_ne h₁, pderiv_X_of_ne h₂]

private theorem linearFactor_homogeneous (a : ℝ) : (linearFactor a).IsHomogeneous 1 := by
  apply IsHomogeneous.sub
  · simpa only [zero_add] using (isHomogeneous_C (σ := Fin 3) (Real.cos a)).mul
      (isHomogeneous_X (R := ℝ) (1 : Fin 3))
  · simpa only [zero_add] using (isHomogeneous_C (σ := Fin 3) (Real.sin a)).mul
      (isHomogeneous_X (R := ℝ) (2 : Fin 3))

private noncomputable def seed {ι : Type} (s : Finset ι) (a : ι → ℝ) : P :=
  ∏ i ∈ s, linearFactor (a i)

private theorem seed_planar {ι : Type} (s : Finset ι) (a : ι → ℝ) : pderiv 0 (seed s a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seed]
  | insert i s hi ih =>
    rw [seed, prod_insert hi, pderiv_mul, linearFactor_planar, ← seed, ih]
    simp

private theorem seed_degree {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    (seed s a).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [seed] using isHomogeneous_C (σ := Fin 3) (1 : ℝ)
  | insert i s hi ih =>
    rw [seed, prod_insert hi, ← seed, card_insert_of_notMem hi, add_comm]
    exact (linearFactor_homogeneous (a i)).mul ih

private noncomputable def sineProd {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ j ∈ s, Real.sin (t - a j)

private noncomputable def logSlope {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, Real.cos (t - a j) / Real.sin (t - a j)

private noncomputable def invSinSq {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, (Real.sin (t - a j) ^ 2)⁻¹

private theorem seed_eval {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ) :
    eval (meridian t) (seed s a) = sineProd s a t := by simp [seed, sineProd, linearFactor_eval]

private theorem sineProd_deriv {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (hn : ∀ i ∈ s, Real.sin (t - a i) ≠ 0) :
    HasDerivAt (sineProd s a) (sineProd s a t * logSlope s a t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : sineProd (∅ : Finset ι) a = fun _ => 1 := by funext u; simp [sineProd]
    rw [he]
    simp only [logSlope, sum_empty, mul_zero]
    exact hasDerivAt_const t (1 : ℝ)
  | insert i s hi ih =>
    have hh := (Real.hasDerivAt_sin (t-a i)).comp t ((hasDerivAt_id t).sub_const (a i))
    have hj : Real.sin (t-a i) ≠ 0 := hn i (mem_insert_self i s)
    have hh' : HasDerivAt (fun u => Real.sin (u-a i)) (Real.cos (t-a i)) t := by
      rw [mul_one] at hh
      exact hh
    have h := hh'.mul (ih (fun j hj => hn j (mem_insert_of_mem hj)))
    have he : sineProd (insert i s) a = fun u => Real.sin (u-a i) * sineProd s a u := by
      funext u
      simp [sineProd, prod_insert hi]
    have hd : logSlope (insert i s) a t = Real.cos (t-a i) / Real.sin (t-a i) + logSlope s a t := by
      simp [logSlope, sum_insert hi]
    rw [he, hd]
    have hnum : (Real.sin (t-a i) * sineProd s a t) *
        (Real.cos (t-a i) / Real.sin (t-a i) + logSlope s a t) =
        Real.cos (t-a i) * sineProd s a t +
          Real.sin (t-a i) * (sineProd s a t * logSlope s a t) := by
      field_simp
    rw [hnum]
    exact h

private theorem logSlope_deriv {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (hn : ∀ i ∈ s, Real.sin (t - a i) ≠ 0) :
    HasDerivAt (logSlope s a) (-invSinSq s a t) t := by
  have hc (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun u => Real.cos (u-a i) / Real.sin (u-a i))
        (-(Real.sin (t-a i) ^ 2)⁻¹) t := by
    have h₁ := (Real.hasDerivAt_cos (t-a i)).comp t ((hasDerivAt_id t).sub_const (a i))
    have h₂ := (Real.hasDerivAt_sin (t-a i)).comp t ((hasDerivAt_id t).sub_const (a i))
    rw [mul_one] at h₁ h₂
    have h := h₁.fun_div h₂ (hn i hi)
    have hnum : -Real.sin (t-a i) * Real.sin (t-a i) -
        Real.cos (t-a i) * Real.cos (t-a i) = -1 := by
      nlinarith [Real.sin_sq_add_cos_sq (t-a i)]
    rw [inv_eq_one_div, ← neg_div, ← hnum]
    exact h
  have he : logSlope s a = fun u => ∑ i ∈ s, Real.cos (u-a i) / Real.sin (u-a i) := rfl
  rw [he, invSinSq, ← sum_neg_distrib]
  exact HasDerivAt.fun_sum hc

private theorem sineProd_ne_zero {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (hn : ∀ i ∈ s, Real.sin (t - a i) ≠ 0) : sineProd s a t ≠ 0 :=
  prod_ne_zero_iff.mpr hn

private theorem sine_second {ι : Type} (s : Finset ι) (a : ι → ℝ) (p : P)
    (he : ∀ u, eval (meridian u) p = sineProd s a u) (t : ℝ)
    (hn : ∀ i ∈ s, Real.sin (t - a i) ≠ 0)
    (hcrit : grad p (meridian t) (tangent t) = 0) :
    hess p (meridian t) (tangent t) (tangent t) - grad p (meridian t) (meridian t) =
      -(eval (meridian t) p) * invSinSq s a t := by
  have hn' : ∀ᶠ u in nhds t, ∀ i ∈ s, Real.sin (u-a i) ≠ 0 := by
    apply (eventually_all_finset s).mpr
    intro i hi
    have hc : Continuous (fun u => Real.sin (u-a i)) :=
      Real.continuous_sin.comp (continuous_id.sub continuous_const)
    exact hc.continuousAt.eventually_ne (hn i hi)
  have heq (u : ℝ) (hu : ∀ i ∈ s, Real.sin (u-a i) ≠ 0) :
      grad p (meridian u) (tangent u) = sineProd s a u * logSlope s a u := by
    have h := eval_meridian_deriv p u
    rw [show (fun v => eval (meridian v) p) = sineProd s a by exact funext he] at h
    exact h.deriv.symm.trans (sineProd_deriv s a u hu).deriv
  have hL : logSlope s a t = 0 := by
    have h := (heq t hn).symm.trans hcrit
    exact (mul_eq_zero.mp h).resolve_left (sineProd_ne_zero s a t hn)
  have hder := (sineProd_deriv s a t hn).mul (logSlope_deriv s a t hn)
  have hsecond := hder.congr_of_eventuallyEq (hn'.mono (fun u hu => heq u hu))
  have h := (grad_meridian_deriv p t).deriv.symm.trans hsecond.deriv
  rw [hL, ← he t] at h
  simpa only [mul_zero, zero_add, mul_neg, neg_mul] using h

private theorem unit_meridian (t : ℝ) : OnUnitSphere (meridian t) := by
  simp [OnUnitSphere, meridian, Real.sin_sq_add_cos_sq]

private theorem dot_tangent_meridian (t : ℝ) : dot (tangent t) (meridian t) = 0 := by
  simp [dot, tangent, meridian, Fin.sum_univ_succ]
  ring

private theorem dot_normal_meridian (t : ℝ) : dot normal (meridian t) = 0 := by
  simp [dot, normal, meridian, Fin.sum_univ_succ]

private theorem dot_tangent_self (t : ℝ) : dot (tangent t) (tangent t) = 1 := by
  simp [dot, tangent, Fin.sum_univ_succ]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem dot_normal_self : dot normal normal = 1 := by
  simp [dot, normal, Fin.sum_univ_succ]

private noncomputable def form (p : P) (x v w : Fin 3 → ℝ) : ℝ :=
  hess p x v w - grad p x x * dot v w

private theorem form_linear (p : P) (x v w z : Fin 3 → ℝ) (a b : ℝ) :
    form p x (a • v + b • w) z = a * form p x v z + b * form p x w z := by
  simp [form, hess, grad, dot, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem hess_trace {p : P} (t : ℝ) (h : lap p = 0) :
    hess p (meridian t) (tangent t) (tangent t) +
    hess p (meridian t) normal normal + hess p (meridian t) (meridian t) (meridian t) = 0 := by
  have hp := congrArg (eval (meridian t)) h
  simp only [lap, planar, map_add, map_zero] at hp
  simp [hess, Fin.sum_univ_succ, meridian, tangent, normal]
  simp only [meridian] at hp
  linear_combination hp +
    ((eval ![0, Real.sin t, Real.cos t] (pderiv 1 (pderiv 1 p))) +
      (eval ![0, Real.sin t, Real.cos t] (pderiv 2 (pderiv 2 p)))) * Real.sin_sq_add_cos_sq t

private theorem form_cross {p : P} (t : ℝ)
    (h₁ : eval (meridian t) (pderiv 0 (pderiv 1 p)) = 0)
    (h₂ : eval (meridian t) (pderiv 0 (pderiv 2 p)) = 0) :
    form p (meridian t) (tangent t) normal = 0 ∧ form p (meridian t) normal (tangent t) = 0 := by
  have h₁' : eval (meridian t) (pderiv 1 (pderiv 0 p)) = 0 := by rwa [partial_comm 1 0]
  have h₂' : eval (meridian t) (pderiv 2 (pderiv 0 p)) = 0 := by rwa [partial_comm 2 0]
  simp only [meridian] at h₁ h₂ h₁' h₂'
  constructor
  · simp [form, hess, dot, Fin.sum_univ_succ, meridian, tangent, normal, h₁', h₂']
  · simp [form, hess, dot, Fin.sum_univ_succ, meridian, tangent, normal, h₁, h₂]

private theorem span_tangent (t : ℝ) (v : Fin 3 → ℝ) (hv : dot v (meridian t) = 0) :
    v = (dot v (tangent t)) • tangent t + v 0 • normal := by
  have hh : v 1 * Real.sin t + v 2 * Real.cos t = 0 := by
    simpa [dot, meridian, Fin.sum_univ_succ] using hv
  funext i
  fin_cases i
  · simp [tangent, normal]
  · simp [dot, tangent, normal, Fin.sum_univ_succ]
    linear_combination Real.sin t * hh - v 1 * Real.sin_sq_add_cos_sq t
  · simp [dot, tangent, normal, Fin.sum_univ_succ]
    linear_combination Real.cos t * hh - v 2 * Real.sin_sq_add_cos_sq t

private theorem gradient_parallel {p : P} (t : ℝ)
    (h₀ : eval (meridian t) (pderiv 0 p) = 0)
    (hcrit : grad p (meridian t) (tangent t) = 0) :
    ∀ i : Fin 3, eval (meridian t) (pderiv i p) =
      grad p (meridian t) (meridian t) * meridian t i := by
  have hg : eval (meridian t) (pderiv 1 p) * Real.cos t -
      eval (meridian t) (pderiv 2 p) * Real.sin t = 0 := by
    simpa [grad, tangent, Fin.sum_univ_succ, sub_eq_add_neg] using hcrit
  intro i
  fin_cases i
  · simpa [meridian] using h₀
  · simp [grad, meridian, Fin.sum_univ_succ]
    simp only [meridian] at hg
    linear_combination Real.cos t * hg -
      eval ![0, Real.sin t, Real.cos t] (pderiv 1 p) * Real.sin_sq_add_cos_sq t
  · simp [grad, meridian, Fin.sum_univ_succ]
    simp only [meridian] at hg
    linear_combination -Real.sin t * hg -
      eval ![0, Real.sin t, Real.cos t] (pderiv 2 p) * Real.sin_sq_add_cos_sq t

set_option maxHeartbeats 600000 in
private theorem nondegenerate_of_sine {ι : Type} (s : Finset ι) (a : ι → ℝ) (q : P) (m : ℕ)
    (h₀ : pderiv 0 q = 0) (hd : q.IsHomogeneous (2*m))
    (he : ∀ u, eval (meridian u) q = sineProd s a u)
    (t : ℝ) (hn : ∀ i ∈ s, Real.sin (t-a i) ≠ 0)
    (hcrit : grad (harmonicLift q m) (meridian t) (tangent t) = 0)
    (hlarge : ((2*m : ℕ) : ℝ) * (((2*m : ℕ) : ℝ)+1) < invSinSq s a t) :
    IsNonDegenerateSphereCriticalPoint (harmonicLift q m) (meridian t) := by
  let p := harmonicLift q m
  let x := meridian t
  let v₁ := tangent t
  let b₁ := form p x v₁ v₁
  let b₂ := form p x normal normal
  let d : ℝ := ((2*m : ℕ) : ℝ)
  let C₀ := invSinSq s a t
  have hex (u : ℝ) : eval (meridian u) p = sineProd s a u :=
    (lift_eval m (x := meridian u) rfl).trans (he u)
  have hpx : eval x p ≠ 0 := by rw [show x = meridian t by rfl, hex]; exact sineProd_ne_zero s a t hn
  have hdpos : 0 ≤ d * (d+1) := by dsimp [d]; positivity
  have hpos : 0 < C₀ := hdpos.trans_lt hlarge
  have hh := sine_second s a p hex t hn hcrit
  have hb₁ : b₁ = -(eval x p) * C₀ := by
    simpa only [b₁, form, x, v₁, dot_tangent_self, mul_one, C₀] using hh
  have hbtotal : b₁ + b₂ = -d * (d+1) * eval x p := by
    have ht := hess_trace t (lift_lap h₀ hd)
    have hgrad := euler_eval (lift_homogeneous hd) x
    have hessx := euler_second (lift_homogeneous hd) x
    change hess p x v₁ v₁ + hess p x normal normal + hess p x x x = 0 at ht
    change grad p x x = d * eval x p at hgrad
    change hess p x x x = d * (d-1) * eval x p at hessx
    simp only [b₁, b₂, form, v₁, dot_tangent_self, dot_normal_self, mul_one]
    rw [hgrad]
    linear_combination ht - hessx
  have hb₂ : b₂ = (C₀-d*(d+1))*eval x p := by
    linear_combination hbtotal - hb₁
  have hn₁ : b₁ ≠ 0 := by rw [hb₁]; exact mul_ne_zero (neg_ne_zero.mpr hpx) hpos.ne'
  have hn₂ : b₂ ≠ 0 := by
    rw [hb₂]
    exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hlarge)) hpx
  have hmix (i : Fin 3) (hi : i ≠ 0) : eval x (pderiv 0 (pderiv i p)) = 0 := by
    dsimp only [p]
    rw [lift_partial_plane i hi]
    apply lift_partial_zero _ m (x := x) rfl
    rw [partial_comm 0 i, h₀, map_zero]
  have hcross := form_cross (p := p) t (hmix 1 (by decide)) (hmix 2 (by decide))
  refine ⟨unit_meridian t, ⟨grad p x x, gradient_parallel t (lift_partial_zero h₀ m rfl) hcrit⟩, ?_⟩
  intro v hv h
  change dot v x = 0 at hv
  have hv₁ := h v₁ (dot_tangent_meridian t)
  have hv₂ := h normal (dot_normal_meridian t)
  have hform (w : Fin 3 → ℝ) (hw :
      (∑ i : Fin 3, ∑ j : Fin 3, eval x (pderiv i (pderiv j p)) * v i * w j) -
       (∑ k : Fin 3, x k * eval x (pderiv k p)) * (∑ i : Fin 3, v i * w i) = 0) :
      form p x v w = 0 := by
    simpa only [form, hess, grad, dot, mul_comm (x _)] using hw
  have hvshape := span_tangent t v hv
  have hα := hform v₁ hv₁
  have hβ := hform normal hv₂
  rw [hvshape, form_linear, hcross.2, mul_zero, add_zero] at hα
  rw [hvshape, form_linear, hcross.1, mul_zero, zero_add] at hβ
  have hα₀ : dot v v₁ = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hn₁
    exact hα
  have hβ₀ : v 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hn₂
    exact hβ
  change v = (dot v v₁) • v₁ + v 0 • normal at hvshape
  simpa [hα₀, hβ₀] using hvshape


private theorem sin_ne_small {x : ℝ} (hx : |x| < 1) (hn : x ≠ 0) : Real.sin x ≠ 0 := by
  intro he
  have h₁ : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    have := abs_lt.mp hx
    constructor <;> linarith [Real.pi_gt_three, this.1, this.2]
  have h₂ : (0 : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_pos]
  exact hn (Real.strictMonoOn_sin.injOn h₁ h₂ (he.trans Real.sin_zero.symm))

private noncomputable def rootAngle {d : ℕ} (ε : ℝ) (i : Fin d) : ℝ :=
  (((i : ℕ) : ℝ) + 1) / ((d : ℝ) + 1) * ε

private theorem rootAngle_mem {d : ℕ} {ε : ℝ} (he : 0 < ε) (i : Fin d) :
    rootAngle ε i ∈ Ioo 0 ε := by
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast i.isLt
  constructor
  · unfold rootAngle
    positivity
  · unfold rootAngle
    have hfrac : (((i : ℕ) : ℝ) + 1) / ((d : ℝ) + 1) < 1 := (div_lt_one hd).mpr (by linarith)
    simpa using mul_lt_mul_of_pos_right hfrac he

private theorem rootAngle_strict {d : ℕ} {ε : ℝ} (he : 0 < ε) : StrictMono (@rootAngle d ε) := by
  intro i j hij
  have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  unfold rootAngle
  apply mul_lt_mul_of_pos_right _ he
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem invSinSq_large {d : ℕ} (hd : 1 ≤ d) {ε t : ℝ}
    (ht : t ∈ Ioo 0 ε) (hε : ε = 1 / (4 * (d : ℝ)^2))
    (hn : ∀ i : Fin d, Real.sin (t-rootAngle ε i) ≠ 0) :
    (d : ℝ) * ((d : ℝ)+1) < invSinSq univ (rootAngle (d := d) ε) t := by
  let i : Fin d := ⟨0, by omega⟩
  let S := Real.sin (t-rootAngle ε i)
  have he : 0 < ε := ht.1.trans ht.2
  have hai := rootAngle_mem he i
  have hδ : |t-rootAngle ε i| < ε := by
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2, hai.1, hai.2]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε₁ : ε ≤ 1 := by
    rw [hε, div_le_iff₀ (by positivity)]
    nlinarith
  have hS : |S| < ε := Real.abs_sin_le_abs.trans_lt hδ
  have hp : 0 < S^2 := sq_pos_of_ne_zero (hn i)
  have hSsq : S^2 < ε := by
    rw [← sq_abs]
    have h := abs_nonneg S
    nlinarith [mul_nonneg h (show 0 ≤ 1-|S| by linarith)]
  have hdpos : 0 < (d : ℝ) := by linarith
  have hdprod : (d : ℝ)*((d : ℝ)+1) ≤ 2*(d : ℝ)^2 := by
    nlinarith [mul_nonneg hdpos.le (show 0 ≤ (d : ℝ)-1 by linarith)]
  have hmul := mul_lt_mul_of_pos_left hSsq (show 0 < 2*(d : ℝ)^2 by positivity)
  have hhalf : 2*(d : ℝ)^2 * ε = 1/2 := by
    rw [hε]
    field_simp
    <;> ring
  have hex : (d : ℝ) * ((d : ℝ)+1) < (S^2)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hdprod hp.le).trans_lt (by linarith)
  apply hex.trans_le
  unfold invSinSq
  exact single_le_sum (f := fun j : Fin d => (Real.sin (t-rootAngle ε j)^2)⁻¹)
    (fun j _ => by positivity) (mem_univ i)

end OMA.Sphere306326

open OMA.Sphere306326

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_306326.main := by
  classical
  intro M
  let m := M+1
  let d := 2*m
  have hd : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let ε : ℝ := 1/(4*(d : ℝ)^2)
  have he : 0 < ε := by dsimp [ε]; positivity
  have hε : ε < 1/(d : ℝ)^2 := by
    dsimp [ε]
    have hp : 0 < (d : ℝ)^2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hp]
    linarith
  have hcap : 1/(d : ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsmall : ε < 1 := hε.trans_le hcap
  let a := @rootAngle d ε
  have ha (i : Fin d) : a i ∈ Ioo 0 ε := rootAngle_mem he i
  have hmono : StrictMono a := rootAngle_strict he
  let q := seed univ a
  let p := harmonicLift q m
  have hq₀ : pderiv 0 q = 0 := seed_planar _ _
  have hqdeg : q.IsHomogeneous d := by simpa [q] using seed_degree univ a
  have htrace (t : ℝ) : eval (meridian t) p = sineProd univ a t :=
    (lift_eval m (x := meridian t) rfl).trans (seed_eval univ a t)
  have hpne : p ≠ 0 := by
    intro hp
    have hh := htrace 0
    rw [hp, map_zero] at hh
    apply sineProd_ne_zero univ a 0 _ hh.symm
    intro i _
    have hi := ha i
    apply sin_ne_small
    · rw [zero_sub, abs_neg, abs_of_pos hi.1]
      exact hi.2.trans hsmall
    · linarith [hi.1]
  have hroot (j : Fin d) : eval (meridian (a j)) p = 0 := by
    rw [htrace, sineProd]
    exact prod_eq_zero (mem_univ j) (by simp)
  let left (j : Fin M) : Fin d := ⟨j, by omega⟩
  let right (j : Fin M) : Fin d := ⟨(j : ℕ) + 1, by omega⟩
  have hinter (j : Fin M) : ∃ t, t ∈ Ioo (a (left j)) (a (right j)) ∧
      grad p (meridian t) (tangent t) = 0 := by
    apply exists_hasDerivAt_eq_zero (hmono (by change (j : ℕ) < (j : ℕ) + 1; omega))
    · exact (continuous_iff_continuousAt.mpr fun t => (eval_meridian_deriv p t).continuousAt).continuousOn
    · rw [hroot, hroot]
    · exact fun t _ => eval_meridian_deriv p t
  choose t ht hc using hinter
  have hti (j : Fin M) : t j ∈ Ioo 0 ε :=
    ⟨(ha (left j)).1.trans (ht j).1, (ht j).2.trans (ha (right j)).2⟩
  have hsin (j : Fin M) (i : Fin d) : Real.sin (t j - a i) ≠ 0 := by
    apply sin_ne_small
    · apply abs_lt.mpr
      constructor <;> linarith [(hti j).1, (hti j).2, (ha i).1, (ha i).2]
    · intro hz
      have hh := sub_eq_zero.mp hz
      by_cases hi : i ≤ left j
      · have := hmono.monotone hi
        linarith [(ht j).1]
      · have hi' : right j ≤ i := by
          change (j : ℕ) + 1 ≤ (i : ℕ)
          have hh' : ¬ (i : ℕ) ≤ (j : ℕ) := hi
          omega
        have := hmono.monotone hi'
        linarith [(ht j).2]
  have htmono : StrictMono t := by
    intro j k hjk
    have hk : right j ≤ left k := by exact hjk
    exact (ht j).2.trans_le (hmono.monotone hk) |>.trans (ht k).1
  have hinj : Function.Injective (fun j => meridian (t j)) := by
    intro j k hjk
    apply htmono.injective
    refine Real.strictMonoOn_sin.injOn ?_ ?_ ?_
    · constructor <;> linarith [(hti j).1, (hti j).2, Real.pi_gt_three]
    · constructor <;> linarith [(hti k).1, (hti k).2, Real.pi_gt_three]
    · exact congrFun hjk 1
  let S : Finset (Fin 3 → ℝ) := univ.image (fun j => meridian (t j))
  refine ⟨d, p, S, hd, ⟨hpne, lift_homogeneous hqdeg, ?_⟩, ?_, ?_⟩
  · have hh := lift_lap hq₀ hqdeg
    dsimp only [lap, planar] at hh
    simpa only [add_assoc] using hh
  · change M ≤ ((univ : Finset (Fin M)).image (fun j => meridian (t j))).card
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    refine ⟨⟨unit_meridian _, ?_⟩, ?_⟩
    · change Real.cos (1/(d : ℝ)^2) < Real.cos (t j)
      apply Real.strictAntiOn_cos
      · constructor <;> linarith [(hti j).1, (hti j).2, Real.pi_gt_three]
      · constructor
        · positivity
        · linarith [Real.pi_gt_three]
      · exact (hti j).2.trans hε
    · apply nondegenerate_of_sine univ a q m hq₀ hqdeg (seed_eval univ a) _ (fun i _ => hsin j i) (hc j)
      exact invSinSq_large hd (hti j) rfl (hsin j)
