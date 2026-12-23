import OMAStatements.S_mo_507425
import Mathlib

-- Problem: mo-507425
-- Upstream: https://mathoverflow.net/questions/507425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_507425
open PowerSeries OMA.S_mo_507425
abbrev P := PowerSeries ℤ

lemma fixed (f : P → P)
    (hf : ∀ u v, ∃ t : P, f u - f v = X * (u - v) * t) :
    ∃! u, u = f u := by
  let a (n : ℕ) := f^[n] 0
  have step (n) : a (n+1) = f (a n) := Function.iterate_succ_apply' _ _ _
  have near (n : ℕ) (u v : P) (h : X^n ∣ u-v) : X^(n+1) ∣ f u - f v := by
    obtain ⟨t, ht⟩ := hf u v
    rw [ht, pow_succ']
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h) _
  have stab (n m : ℕ) (h : n ≤ m) : X^n ∣ a m - a n := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [step m, step n]; exact near _ _ _ (ih _ (by omega))
  let u : P := mk fun i => coeff i (a (i+1))
  have lim (n : ℕ) : X^n ∣ u - a n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := X_pow_dvd_iff.mp (stab (i+1) n hi) i (by omega)
    simp only [map_sub, sub_eq_zero] at e
    simpa [u, sub_eq_zero] using e.symm
  have hu : u = f u := by
    ext i
    have e := X_pow_dvd_iff.mp (near i u (a i) (lim i)) i (by omega)
    rw [← step, map_sub, sub_eq_zero] at e
    simpa [u, sub_eq_zero] using e.symm
  refine ⟨u, hu, fun v hv => ?_⟩
  have alln (n : ℕ) : X^n ∣ v-u := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [← hv, ← hu] using near n v u ih
  ext i
  simpa [sub_eq_zero] using X_pow_dvd_iff.mp (alln (i+1)) i (by omega)

lemma diff (a b c d e : ℤ) (x y : P) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hx : constantCoeff x = 1)
    (hy : constantCoeff y = -s) (h : WeierstrassRel a b c d e x y) :
    ∃ F, constantCoeff F = s ∧ PullbackDiffRel a c x y F := by
  let A : P := 2*y + C a*X*x + C c*X^3
  let B : P := 3*x^2 + 2*C b*X^2*x + C d*X^4 - C a*X*y
  let u := X * derivative ℤ x - 2*x
  let v := X * derivative ℤ y - 3*y
  have key : B*u = A*v := by
    unfold WeierstrassRel at h
    have dh := congrArg (derivative ℤ) h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow,
      derivative_C, derivative_X] at dh
    norm_num only at dh
    unfold B A u v
    linear_combination 6*h - X*dh
  have unit : constantCoeff (B + C s*A) = 1 := by
    rcases hs with rfl | rfl <;> norm_num [B,A,hx,hy,map_ofNat]
  obtain ⟨t,ht⟩ := (isUnit_iff_constantCoeff.mpr (unit.symm ▸ isUnit_one : IsUnit
    (constantCoeff (B + C s*A)))).exists_right_inv
  have ct := congrArg constantCoeff ht
  rw [map_mul, unit, one_mul, map_one] at ct
  refine ⟨(v + C s*u)*t, ?_, ?_⟩
  · simp [v,u,hx,hy,ct,map_ofNat]; ring
  · change u = (v + C s*u)*t*A
    linear_combination t*key - u*ht

noncomputable def rhs (a b c d e : ℤ) (z w : P) :=
  z^3 + C a*X*z*w + C b*X^2*z^2*w + C c*X^3*w^2 +
    C d*X^4*z*w^2 + C e*X^6*w^3

lemma build (a b c d e : ℤ) (z : P)
    (hz : constantCoeff z = 1 ∨ constantCoeff z = -1) :
    ∃ w t F : P, constantCoeff w = constantCoeff z ∧
      w = rhs a b c d e z w ∧ (∀ r, r = rhs a b c d e z r → r = w) ∧
      t*w = 1 ∧ constantCoeff (z*t) = 1 ∧ constantCoeff (-t) = -constantCoeff z ∧
      constantCoeff F = constantCoeff z ∧ WeierstrassRel a b c d e (z*t) (-t) ∧
      PullbackDiffRel a c (z*t) (-t) F := by
  obtain ⟨w, hw, uniq⟩ := fixed (rhs a b c d e z) (by
    intro u v
    refine ⟨C a*z + C b*X*z^2 + (C c*X^2 + C d*X^3*z)*(u+v) +
      C e*X^5*(u^2+u*v+v^2), ?_⟩
    unfold rhs
    ring)
  have cw := congrArg constantCoeff hw
  simp [rhs] at cw
  have cw' : constantCoeff w = constantCoeff z := by
    rw [cw]; rcases hz with h|h <;> norm_num [h]
  obtain ⟨t, ht⟩ := (isUnit_iff_constantCoeff.mpr (Int.isUnit_iff.mpr
    (cw'.symm ▸ hz : constantCoeff w = 1 ∨ constantCoeff w = -1))).exists_right_inv
  have cx := congrArg constantCoeff ht
  rw [map_mul, cw', map_one] at cx
  have cy : constantCoeff (-t) = -constantCoeff z := by
    rw [map_neg]; rcases hz with h|h <;> simp [h] at cx ⊢ <;> omega
  have cx' : constantCoeff (z*t) = 1 := by rw [map_mul,cx]
  have rel : WeierstrassRel a b c d e (z*t) (-t) := by
    unfold WeierstrassRel
    unfold rhs at hw
    linear_combination t^3*hw +
      (-t^2 + C a*X*z*t^2 + C b*X^2*z^2*t^2 +
       (C c*X^3 + C d*X^4*z)*t*(w*t+1) + C e*X^6*((w*t)^2+w*t+1))*ht
  obtain ⟨F, cf, hf⟩ := diff a b c d e _ _ _ hz cx' cy rel
  exact ⟨w,t,F,cw',hw,uniq, mul_comm t w |>.trans ht,cx',cy,cf,rel,hf⟩

end OMA.Aux_mo_507425

open PowerSeries OMA.S_mo_507425 OMA.Aux_mo_507425

theorem OMA.solution : type_of% @OMA.S_mo_507425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b c d e
    obtain ⟨w,t,F,cw,hw,uniq,ht,_,_,cf,rel,hf⟩ :=
      build a b c d e 1 (Or.inl (map_one _))
    simp only [rhs, one_pow, mul_one, one_mul, map_one] at cw hw uniq cf rel hf
    exact ⟨w,cw,hw,fun r _ => uniq r,t,-t,F,ht,rfl,cf,rel,hf⟩
  · intro a b c d e z hz
    obtain ⟨_,t,F,_,_,_,_,cx,cy,cf,rel,hf⟩ := build a b c d e z hz
    exact ⟨z*t,-t,F,cx,cy,cf,rel,hf,mul_neg _ _⟩
  · intro a b d e g x y f h k hx hy
    dsimp only
    unfold WeierstrassRel at h
    unfold PullbackDiffRel at k
    have H := congrArg constantCoeff h
    have K := congrArg constantCoeff k
    simp [map_ofNat] at H K
    have E : constantCoeff f * constantCoeff y = -constantCoeff x := by
      linear_combination (-1/2 : ℚ)*K
    have D : constantCoeff f ^ 2 * constantCoeff x = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hx)
      linear_combination -(constantCoeff f)^2*H +
        (constantCoeff f * constantCoeff y - constantCoeff x)*E
    refine ⟨?_, D, ?_, ?_⟩
    · intro hf
      simp [hf] at D
    · linear_combination (constantCoeff f)^2*E - D
    · rintro ⟨u,rfl⟩ ⟨m,hm⟩
      rw [← hm] at D ⊢
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff] at D
      change (m : ℚ)^2 * (constantCoeff u : ℤ) = 1 at D
      have dm : m^2 * constantCoeff u = 1 := by exact_mod_cast D
      have um := IsUnit.of_mul_eq_one (m * constantCoeff u) (a := m)
        (by rw [← mul_assoc, ← sq, dm])
      rcases Int.isUnit_iff.mp um with h|h <;> simp [h]
  · intro a b c d e x y h hx hy
    obtain ⟨F,cf,hf⟩ := diff a b c d e x y 1 (.inl rfl) hx hy h
    obtain ⟨t,ht⟩ := (isUnit_iff_constantCoeff.mpr
      (Int.isUnit_iff.mpr (Or.inr hy))).exists_right_inv
    have ct := congrArg constantCoeff ht
    simp [hy] at ct
    exact ⟨-x*t,F,by simp [hx,ct],cf,by rw [mul_assoc,mul_comm t,ht,mul_one],hf⟩
  · intro x y h k hx hy
    unfold WeierstrassRel at h
    unfold PullbackDiffRel at k
    have H := congrArg (coeff 1) h
    have K := congrArg (coeff 1) k
    norm_num [coeff_one_mul,coeff_one_pow,hx,hy,map_ofNat,coeff_one,
      ← coeff_zero_eq_constantCoeff,coeff_derivative] at H K
    rw [coeff_zero_eq_constantCoeff, map_mul, hy, map_ofNat constantCoeff] at K
    have ex : coeff 1 x = -1 := by linarith
    have ey : coeff 1 y = 3/2 := by linarith
    refine ⟨ex,ey,?_⟩
    rintro ⟨u,rfl⟩
    rw [coeff_map] at ey
    have bad : 2 * coeff 1 u = (3 : ℤ) := by
      exact_mod_cast (show 2 * ((coeff 1 u : ℤ) : ℚ) = 3 by
        change ((coeff 1 u : ℤ) : ℚ) = 3/2 at ey
        linarith)
    omega
