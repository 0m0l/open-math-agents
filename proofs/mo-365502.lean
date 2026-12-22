import OMAStatements.S_mo_365502
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Group.FunctionSeries

open OMA.S_mo_365502
open Real Set
open scoped BigOperators Interval

namespace OMA.P_mo_365502

lemma freq_pos (k : ℕ) : 0 < frequency k := by
  unfold frequency
  positivity

lemma dc (a x : ℝ) : HasDerivAt (fun y : ℝ => cos (a * y)) (-sin (a*x) * a) x := by
  have h := ((hasDerivAt_id x).const_mul a).cos
  exact h.congr_deriv (by simp)

lemma ds (a x : ℝ) : HasDerivAt (fun y : ℝ => sin (a * y)) (cos (a*x) * a) x := by
  have h := ((hasDerivAt_id x).const_mul a).sin
  exact h.congr_deriv (by simp)

lemma complete_eigen (l : ℝ) (hl : 0 < l) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ (deriv f))
    (hp : Function.Periodic f 1) (hn : f ≠ 0)
    (he : ∀ x, -deriv (deriv f) x = l * f x) : ∃ k, l = eigenvalue k := by
  let a := sqrt l
  have ha : 0 < a := sqrt_pos.2 hl
  have ha2 : a*a = l := by simpa [a, pow_two] using sq_sqrt hl.le
  let A := fun x => a*f x*cos (a*x) - deriv f x*sin (a*x)
  let B := fun x => a*f x*sin (a*x) + deriv f x*cos (a*x)
  have hA (x : ℝ) : HasDerivAt A 0 x := by
    have h := (((hf x).hasDerivAt.const_mul a).mul (dc a x)).sub
      (((hg x).hasDerivAt).mul (ds a x))
    apply h.congr_deriv
    rw [show deriv (deriv f) x = -l*f x by linarith [he x], ← ha2]
    ring
  have hB (x : ℝ) : HasDerivAt B 0 x := by
    have h := (((hf x).hasDerivAt.const_mul a).mul (ds a x)).add
      (((hg x).hasDerivAt).mul (dc a x))
    apply h.congr_deriv
    rw [show deriv (deriv f) x = -l*f x by linarith [he x], ← ha2]
    ring
  have hAc (x : ℝ) := is_const_of_deriv_eq_zero (fun x => (hA x).differentiableAt) (fun x => (hA x).deriv) x 0
  have hBc (x : ℝ) := is_const_of_deriv_eq_zero (fun x => (hB x).differentiableAt) (fun x => (hB x).deriv) x 0
  have hper : deriv f 1 = deriv f 0 := by
    have e : (fun x : ℝ => f (x + 1)) = f := funext hp
    have h := deriv_comp_add_const (f := f) (a := 1) (x := 0)
    simpa [e] using h.symm
  have h1 := hp 0
  simp at h1
  have h2 := hAc 1
  have h3 := hBc 1
  simp [A, h1, hper] at h2
  simp [B, h1, hper] at h3
  have hnon : 0 < (a*f 0)^2 + (deriv f 0)^2 := by
    by_contra! h
    have h0 : a*f 0 = 0 := by nlinarith [sq_nonneg (deriv f 0)]
    have h0' : deriv f 0 = 0 := by nlinarith [sq_nonneg (a*f 0)]
    apply hn
    funext x
    have e1 := hAc x
    have e2 := hBc x
    simp [A, h0, h0'] at e1
    simp [B, h0, h0'] at e2
    have e : a * f x = 0 := by
      linear_combination cos (a*x) * e1 + sin (a*x) * e2 -
        (a*f x) * Real.sin_sq_add_cos_sq (a*x)
    exact (mul_eq_zero.mp e).resolve_left ha.ne'
  have hh : ((a*f 0)^2 + (deriv f 0)^2) * (cos a - 1) = 0 := by
    linear_combination (a*f 0)*h2 + (deriv f 0)*h3
  have hc : cos a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hnon.ne')
  obtain ⟨n, hna⟩ := (Real.cos_eq_one_iff a).mp hc
  have hnp : 0 < n := by
    have : 0 < (n : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hnat : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hnp.le
  have hkn : n.toNat - 1 + 1 = n.toNat := by omega
  refine ⟨n.toNat-1, ?_⟩
  unfold eigenvalue frequency
  rw [hkn, hnat]
  nlinarith [congrArg (fun z : ℝ => z*z) hna]

lemma zeta_shift : HasSum (fun k : ℕ => 1 / ((k+1 : ℕ) : ℝ)^2) (π^2/6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

lemma cos_shift (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => 1 / ((k+1 : ℕ) : ℝ)^2 * cos (2*π*(↑(k+1) : ℝ)*x))
      (π^2*(x^2-x+1/6)) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx)
  have he : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x^2-x+1/6 := by
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two, bernoulli_one, bernoulli_zero]
    <;> ring
  norm_num at h
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, he] at h
  have hv : (2*π)^2/2/2 = π^2 := by ring
  simpa only [hv, Nat.cast_add, Nat.cast_one, one_div] using h

lemma formula (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    localZeta x = x^2-x/2+1/12 := by
  have h := (zeta_shift.add (cos_shift (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)).div_const (4*π^2)
  have hh : (fun k : ℕ => mode k x ^ 2 / eigenvalue k) =
      (fun k : ℕ => (1 / ((k+1 : ℕ) : ℝ)^2 + 1 / ((k+1 : ℕ) : ℝ)^2 * cos (2*π*(↑(k+1) : ℝ)*(2*x))) / (4*π^2)) := by
    funext k
    unfold mode eigenvalue frequency
    rw [mul_pow, sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    rw [show 2*π*(↑(k+1) : ℝ)*(2*x) = 2*(2*π*(↑(k+1) : ℝ)*x) by ring, cos_two_mul]
    push_cast
    have hk : (↑k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hk]
    <;> ring
  have hv : (π^2/6 + π^2*((2*x)^2-2*x+1/6))/(4*π^2) = x^2-x/2+1/12 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  have h' : HasSum (fun k : ℕ => mode k x ^ 2 / eigenvalue k) (x^2-x/2+1/12) := by
    rw [hh, ← hv]
    exact h
  exact h'.tsum_eq

end OMA.P_mo_365502

open OMA.P_mo_365502

theorem OMA.solution : type_of% @OMA.S_mo_365502.main := by
  refine ⟨?_, ?_, complete_eigen, ?_, ?_⟩
  · intro k
    let a := frequency k
    have ha : 0 < a := freq_pos k
    refine ⟨by unfold eigenvalue; positivity [freq_pos k], ?_, ?_, ?_⟩
    · intro x
      unfold mode
      rw [mul_add, mul_one, show frequency k = (↑(k+1) : ℝ)*(2*π) by unfold frequency; ring, cos_add_nat_mul_two_pi]
    · have he : deriv (mode k) = fun x => sqrt 2 * (-sin (a*x)*a) := by
        funext x
        exact ((dc a x).const_mul (sqrt 2)).deriv
      intro x
      rw [he]
      have h := (((ds a x).neg.mul_const a).const_mul (sqrt 2)).deriv
      change deriv (fun x => sqrt 2 * (-sin (a*x)*a)) x = _ at h
      rw [h]
      unfold eigenvalue mode
      change _ = a^2*(sqrt 2*cos (a*x))
      ring
    · unfold mode
      simp_rw [mul_pow, sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      rw [intervalIntegral.integral_const_mul]
      change 2 * (∫ x in (0:ℝ)..1, (fun y => cos y ^ 2) (a*x)) = 1
      rw [intervalIntegral.integral_comp_mul_left (fun y => cos y ^ 2) ha.ne']
      rw [integral_cos_sq]
      have hs : sin (a*1) = 0 := by
        rw [mul_one, show a = (↑(2*(k+1)) : ℝ)*π by dsimp [a, frequency]; push_cast; ring]
        exact sin_nat_mul_pi _
      rw [mul_one] at hs
      simp [hs]
      field_simp [ha.ne']
  · intro i j hij
    unfold eigenvalue
    have hi := freq_pos i
    have hj := freq_pos j
    have h : frequency i < frequency j := by
      unfold frequency
      gcongr
    exact pow_lt_pow_left₀ h hi.le (by decide)
  · unfold localZeta
    apply continuous_tsum (u := fun k => (1 / ((k+1 : ℕ) : ℝ)^2) / (2*π^2)) (fun k => by unfold mode eigenvalue; fun_prop)
      (zeta_shift.summable.div_const _) 
    intro k x
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by unfold eigenvalue; positivity))]
    unfold mode eigenvalue frequency
    rw [mul_pow, sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    have h : cos (2*π*(↑(k+1) : ℝ)*x)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (2*π*(↑(k+1) : ℝ)*x), sq_nonneg (sin (2*π*(↑(k+1) : ℝ)*x))]
    push_cast at *
    rw [div_div]
    have he : (2 * π * ((k:ℝ)+1))^2 = 2 * (((k:ℝ)+1)^2 * (2*π^2)) := by ring
    rw [he, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right h (by positivity)
  · intro hd
    have even : (fun x : ℝ => localZeta (-x)) = localZeta := by
      funext x
      unfold localZeta mode
      simp [mul_neg]
    have h := hd.hasDerivAt
    have hn := (show HasDerivAt localZeta (deriv localZeta 0) (-(0:ℝ)) by simpa using h).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    have hn' : HasDerivAt localZeta (-deriv localZeta 0) 0 := by simpa [Function.comp_def, even] using hn
    have hz : deriv localZeta 0 = 0 := by linarith [h.unique hn']
    have hp : HasDerivAt (fun x : ℝ => x^2-x/2+1/12) (-1/2) 0 := by
      have h := (((hasDerivAt_id (0:ℝ)).pow 2).sub ((hasDerivAt_id (0:ℝ)).div_const 2)).add_const (1/12)
      exact h.congr_deriv (by norm_num)
    have hh := hp.hasDerivWithinAt.congr_of_mem (s := Icc (0:ℝ) (1/2)) (fun x hx => formula x hx) (by norm_num)
    have hu := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/2) 0 (by norm_num)
    have hEq := hh.derivWithin hu
    rw [h.hasDerivWithinAt.derivWithin hu, hz] at hEq
    norm_num at hEq
