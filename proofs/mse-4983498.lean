import OMAStatements.S_mse_4983498

section
open Real Set
namespace MeanRigidity

noncomputable def B (t : ℝ) := t * cosh t - sinh t
noncomputable def N (t : ℝ) := (t^2 + 3) * sinh t - 3*t*cosh t
noncomputable def A (t : ℝ) := B t / t^3
noncomputable def H (t : ℝ) := cosh t ^ 3 * A t

lemma B_deriv (t : ℝ) : HasDerivAt B (t * sinh t) t := by
  unfold B
  convert ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1 <;> (first | rfl | simp [id, Pi.pow_apply] <;> ring)

lemma B_pos {t : ℝ} (ht : 0 < t) : 0 < B t := by
  have hm : StrictMonoOn B (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (show Continuous B from by unfold B; fun_prop).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(B_deriv x).deriv]
      exact mul_pos hx (sinh_pos_iff.mpr hx)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht
  simpa [B] using h

lemma N_deriv (t : ℝ) : HasDerivAt N (t * B t) t := by
  unfold N B
  convert (((hasDerivAt_id t).pow 2).add_const 3).mul (hasDerivAt_sinh t) |>.sub (((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_cosh t)) using 1 <;> (first | rfl | simp [id, Pi.pow_apply] <;> ring)

lemma N_pos {t : ℝ} (ht : 0 < t) : 0 < N t := by
  have hm : StrictMonoOn N (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (show Continuous N from by unfold N; fun_prop).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(N_deriv x).deriv]
      exact mul_pos hx (B_pos hx)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht
  simpa [N] using h

lemma A_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt A (N t / t^4) t := by
  unfold A
  convert (B_deriv t).div ((hasDerivAt_id t).pow 3) (pow_ne_zero _ ht.ne') using 1 <;> try rfl
  simp [id, Pi.pow_apply,N,B]
  field_simp [ht.ne']
  ring

lemma A_strict : StrictMonoOn A (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (A_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(A_deriv hx).deriv]
    exact div_pos (N_pos hx) (pow_pos hx _)

lemma H_strict : StrictMonoOn H (Ioi 0) := by
  intro x hx y hy hxy
  have hA := A_strict hx hy hxy
  have hcosh : cosh x < cosh y := cosh_strictMonoOn (show x ∈ Ici 0 from (Set.mem_Ioi.mp hx).le) (show y ∈ Ici 0 from (Set.mem_Ioi.mp hy).le) hxy
  have hC : cosh x ^ 3 ≤ cosh y ^ 3 := pow_le_pow_left₀ (cosh_pos x).le hcosh.le _
  have hpos : 0 < cosh x ^ 3 := pow_pos (cosh_pos x) _
  have hypos : 0 ≤ A y := (div_pos (B_pos hy) (pow_pos hy 3)).le
  unfold H
  exact (mul_lt_mul_of_pos_left hA hpos).trans_le (mul_le_mul_of_nonneg_right hC hypos)

noncomputable def G (t : ℝ) := sinh t ^ 2 / t^2
noncomputable def D (a t : ℝ) := 1 - cosh a ^ 2 / cosh t ^ 2
noncomputable def F (a c t : ℝ) := G t - G a - c * D a t

lemma F_deriv {a c t : ℝ} (ht : 0 < t) :
    HasDerivAt (F a c) (2*sinh t / cosh t^3 * (H t - c*cosh a^2)) t := by
  unfold F G D
  have hG := ((hasDerivAt_sinh t).pow 2).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht.ne')
  have hD := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_const t (cosh a ^ 2)).div ((hasDerivAt_cosh t).pow 2) (pow_ne_zero _ (cosh_pos t).ne'))
  convert (hG.sub_const (sinh a ^ 2 / a^2)).sub (hD.const_mul c) using 1 <;> try rfl
  simp [id, Pi.pow_apply,H,A,B]
  field_simp [ht.ne',(cosh_pos t).ne']
  ring

lemma F_unique {a c t u : ℝ} (ha : 0 < a) (ht : a < t) (hu : a < u)
    (h1 : F a c t = 0) (h2 : F a c u = 0) : t = u := by
  have hzero : F a c a = 0 := by unfold F D; rw [div_self (pow_ne_zero _ (cosh_pos a).ne')]; ring
  have hcont (x y : ℝ) (hx : 0 < x) : ContinuousOn (F a c) (Icc x y) := by
    intro v hv
    exact (F_deriv (hx.trans_le hv.1)).continuousAt.continuousWithinAt
  have hn (x y : ℝ) (hx : a < x) (hxy : x < y) (h1 : F a c x = 0) (h2 : F a c y = 0) : False := by
    obtain ⟨v,hv,hvd⟩ := exists_deriv_eq_zero hx (hcont a x ha) (hzero.trans h1.symm)
    obtain ⟨w,hw,hwd⟩ := exists_deriv_eq_zero hxy (hcont x y (ha.trans hx)) (h1.trans h2.symm)
    have hvpos : 0 < v := ha.trans hv.1
    have hwpos : 0 < w := (ha.trans hx).trans hw.1
    rw [(F_deriv hvpos).deriv] at hvd
    rw [(F_deriv hwpos).deriv] at hwd
    have hv' : H v = c*cosh a^2 := sub_eq_zero.mp ((mul_eq_zero.mp hvd).resolve_left (by positivity))
    have hw' : H w = c*cosh a^2 := sub_eq_zero.mp ((mul_eq_zero.mp hwd).resolve_left (by positivity))
    have hh := H_strict (show v ∈ Ioi 0 from hvpos) (show w ∈ Ioi 0 from hwpos) (hv.2.trans hw.1)
    linarith
  rcases lt_trichotomy t u with h|h|h
  · exact (hn t u ht h h1 h2).elim
  · exact h
  · exact (hn u t hu h h2 h1).elim

lemma F_of_components {a b k : ℝ} (ha : 0 < a) (hk : 1 < k)
    (hr : sinh (k*a)*cos (k*b) = k*sinh a*cos b)
    (hi : cosh (k*a)*sin (k*b) = k*cosh a*sin b) :
    F a (sin b^2/a^2) (k*a) = 0 := by
  have hka : 0 < k*a := mul_pos (by linarith) ha
  have hs : sinh (k*a)^2*cosh (k*a)^2 = k^2*(sinh a^2*cosh (k*a)^2 + sin b^2*(sinh (k*a)^2-sinh a^2)) := by
    calc
      _ = (sinh (k*a)*cos (k*b))^2*cosh (k*a)^2 + (cosh (k*a)*sin (k*b))^2*sinh (k*a)^2 := by
        linear_combination -sinh (k*a)^2*cosh (k*a)^2 * (sin_sq_add_cos_sq (k*b))
      _ = _ := by
        rw [hr,hi]
        calc
          _ = k^2*(sinh a^2*cos b^2*cosh (k*a)^2 + cosh a^2*sin b^2*sinh (k*a)^2) := by ring
          _ = _ := by rw [show cos b ^ 2 = 1-sin b^2 by linarith [sin_sq_add_cos_sq b], cosh_sq a, cosh_sq (k*a)]; ring
  have hD : D a (k*a) = (sinh (k*a)^2-sinh a^2)/cosh (k*a)^2 := by
    unfold D
    field_simp [(cosh_pos (k*a)).ne']
    nlinarith only [cosh_sq_sub_sinh_sq a, cosh_sq_sub_sinh_sq (k*a)]
  unfold F G
  rw [hD]
  field_simp [ha.ne', (show k ≠ 0 by linarith), (cosh_pos (k*a)).ne']
  linear_combination hs

end MeanRigidity
end

section
open scoped BigOperators
open Polynomial
namespace MeanRigidity

noncomputable def P (m : ℕ) : Polynomial ℂ :=
  (∑ j ∈ Finset.range (2*m+1), X^j) - C (2*(m:ℂ)+1)*X^m

lemma root_eq {m : ℕ} {z : ℂ} (h : (P m).eval z = 0) :
    ∑ j ∈ Finset.range (2*m+1), z^j = (2*(m:ℂ)+1)*z^m := by
  simpa [P,Polynomial.eval_finsetSum,sub_eq_zero] using h

lemma root_nonzero {m : ℕ} (hm : 0 < m) {z : ℂ} (h : (P m).eval z = 0) : z ≠ 0 := by
  rintro rfl
  have he := root_eq h
  simp [zero_pow hm.ne'] at he

lemma root_unit {m : ℕ} (hm : 0 < m) {z : ℂ} (hn : ‖z‖ = 1) (h : (P m).eval z = 0) : z = 1 := by
  have hz := root_nonzero hm h
  have he := root_eq h
  have hs : ∑ j ∈ Finset.range (2*m+1), z^j / z^m = (2*(m:ℂ)+1) := by
    rw [← Finset.sum_div,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  have hr := congrArg Complex.re hs
  simp [Complex.re_sum, Complex.mul_re] at hr
  have hb (j : ℕ) : (z^j / z^m).re ≤ 1 := by
    have hh := Complex.re_le_norm (z^j / z^m)
    simpa [norm_div,norm_pow,hn] using hh
  have hzsum : ∑ j ∈ Finset.range (2*m+1), (1-(z^j / z^m).re) = 0 := by
    rw [Finset.sum_sub_distrib,hr]
    simp <;> ring
  have hm1 : m+1 ∈ Finset.range (2*m+1) := by simp;omega
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hb j))).mp hzsum (m+1) hm1
  rw [pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ hz),sub_eq_zero] at hterm
  have hn2 := Complex.sq_norm z
  rw [hn,Complex.normSq_apply] at hn2
  apply Complex.ext
  · simpa using hterm.symm
  · simp only [Complex.one_im]
    nlinarith

lemma sinh_re_formula (z : ℂ) : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  have h := congrArg Complex.re (Complex.two_sinh z)
  simp [Complex.mul_re,Complex.exp_re,Real.cos_neg] at h
  rw [Real.sinh_eq]
  nlinarith only [h]

lemma sinh_im_formula (z : ℂ) : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have h := congrArg Complex.im (Complex.two_sinh z)
  simp [Complex.mul_im,Complex.exp_im,Real.sin_neg] at h
  rw [Real.cosh_eq]
  nlinarith only [h]

lemma root_sinh {m : ℕ} {z α : ℂ} (hz : z ≠ 0) (hα : Complex.exp (2*α) = z)
    (h : (P m).eval z = 0) : Complex.sinh ((2*(m:ℂ)+1)*α) = (2*(m:ℂ)+1)*Complex.sinh α := by
  let w := Complex.exp α
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hw2 : w^2 = z := by
    rw [← hα]
    exact (Complex.exp_nat_mul α 2).symm
  have he := geom_sum_mul z (2*m+1)
  rw [root_eq h] at he
  have hpow : w^(2*m+1) = z^m*w := by rw [pow_succ,pow_mul,hw2]
  have hpow2 : (w^(2*m+1))^2 = z^(2*m+1) := by rw [← pow_mul, mul_comm (2*m+1) 2, pow_mul,hw2]
  have he1 : Complex.exp ((2*(m:ℂ)+1)*α) = w^(2*m+1) := by
    convert Complex.exp_nat_mul α (2*m+1) using 1
    push_cast
    ring
  rw [← mul_right_inj' (two_ne_zero : (2:ℂ) ≠ 0), Complex.two_sinh]
  rw [show 2 * ((2*(m:ℂ)+1)*Complex.sinh α) = (2*(m:ℂ)+1)*(2*Complex.sinh α) by ring,Complex.two_sinh,Complex.exp_neg,Complex.exp_neg,he1]
  change w^(2*m+1) - (w^(2*m+1))⁻¹ = (2*(m:ℂ)+1)*(w-w⁻¹)
  apply (mul_right_cancel₀ (pow_ne_zero (2*m+1) hw))
  rw [sub_mul, inv_mul_cancel₀ (pow_ne_zero _ hw), ← pow_two, hpow2]
  rw [mul_assoc, sub_mul, hpow]
  have he' : (w - w⁻¹) * (z^m*w) = z^m*(z-1) := by
    rw [sub_mul, ← mul_assoc, mul_comm w (z^m), mul_assoc, ← pow_two, hw2, ← mul_assoc, mul_comm w⁻¹ _, mul_assoc, inv_mul_cancel₀ hw]
    ring
  rw [← sub_mul,he']
  simpa [mul_assoc] using he.symm

lemma two_sinh_scales {α : ℂ} {k l : ℝ} (ha : 0 < α.re) (hk : 1 < k) (hl : 1 < l)
    (h1 : Complex.sinh ((k:ℂ)*α) = (k:ℂ)*Complex.sinh α)
    (h2 : Complex.sinh ((l:ℂ)*α) = (l:ℂ)*Complex.sinh α) : k = l := by
  have hc (c : ℝ) (hc : 1<c) (h : Complex.sinh ((c:ℂ)*α) = (c:ℂ)*Complex.sinh α) :
      F α.re (Real.sin α.im ^ 2 / α.re^2) (c*α.re) = 0 := by
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [sinh_re_formula,Complex.mul_re] at hr
    simp [sinh_im_formula,Complex.mul_re,Complex.mul_im] at hi
    exact F_of_components ha hc (by simpa [mul_assoc] using hr) (by simpa [mul_assoc] using hi)
  have ht : α.re < k*α.re := by nlinarith
  have hu : α.re < l*α.re := by nlinarith
  exact mul_right_cancel₀ ha.ne' (F_unique ha ht hu (hc k hk h1) (hc l hl h2))

lemma common_root_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) {z : ℂ}
    (h1 : (P m).eval z = 0) (h2 : (P n).eval z = 0) : z = 1 := by
  have hz := root_nonzero hm h1
  by_cases hunit : ‖z‖ = 1
  · exact root_unit hm hunit h1
  let α := Complex.log z / 2
  have hα : Complex.exp (2*α) = z := by rw [show 2*α = Complex.log z by dsimp [α]; ring,Complex.exp_log hz]
  have ha : α.re ≠ 0 := by
    change (Complex.log z / (2:ℂ)).re ≠ 0
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.log_re]
    intro h
    have hh : Real.log ‖z‖ = 0 := by linarith
    exact hunit (Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr hz) hh)
  have hr1 := root_sinh hz hα h1
  have hr2 := root_sinh hz hα h2
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (1:ℝ) < 2*(m:ℝ)+1 := by linarith
  have hl : (1:ℝ) < 2*(n:ℝ)+1 := by linarith
  have hs : (2*(m:ℝ)+1) = 2*(n:ℝ)+1 := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · apply two_sinh_scales (α := -α) (by simpa) hk hl
      · push_cast; rw [mul_neg,Complex.sinh_neg,hr1,Complex.sinh_neg,mul_neg]
      · push_cast; rw [mul_neg,Complex.sinh_neg,hr2,Complex.sinh_neg,mul_neg]
    · apply two_sinh_scales hpos hk hl <;> push_cast <;> assumption
  have : (m:ℝ) = n := by linarith
  exact False.elim (hmn (by exact_mod_cast this))

end MeanRigidity
end

section
open scoped BigOperators
open Polynomial
namespace MeanRigidity

noncomputable def Q (m : ℕ) : Polynomial ℂ := ∑ i ∈ Finset.range m, X^i * (∑ j ∈ Finset.range (m-i), X^j)^2

lemma P_factor (m : ℕ) : P m = (X-1)^2 * Q m := by
  have hsplit : (∑ j ∈ Finset.range (2*m+1), (X:Polynomial ℂ)^j) =
      (∑ i ∈ Finset.range m, X^i) + X^m + ∑ i ∈ Finset.range m, X^(2*m-i) := by
    rw [show 2*m+1 = (m+1)+m by omega, Finset.sum_range_add,Finset.sum_range_succ]
    congr 1
    rw [← Finset.sum_range_reflect (fun i => (X:Polynomial ℂ)^((m+1)+i)) m]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    have := Finset.mem_range.mp hi
    omega
  have hterm (i : ℕ) (hi : i ∈ Finset.range m) : (X-1)^2 * (X^i * (∑ j ∈ Finset.range (m-i), X^j)^2) =
      (X^i + X^(2*m-i) - C (2:ℂ)*X^m : Polynomial ℂ) := by
    have hia := Finset.mem_range.mp hi
    calc
      _ = (X^i*((∑ j ∈ Finset.range (m-i), X^j)*(X-1))^2 : Polynomial ℂ) := by ring
      _ = (X^i*(X^(m-i)-1)^2 : Polynomial ℂ) := by rw [geom_sum_mul]
      _ = (X^i + X^i * (X^(m-i))^2 - 2*(X^i*X^(m-i)) : Polynomial ℂ) := by ring
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add,show i+(m-i)*2 = 2*m-i by omega,show i+(m-i)=m by omega]; rw [Polynomial.C_ofNat]
  unfold P Q
  rw [hsplit,Finset.mul_sum]
  have hh : (∑ i ∈ Finset.range m, (X-1)^2 * (X^i * (∑ j ∈ Finset.range (m-i), X^j)^2) : Polynomial ℂ) = ∑ i ∈ Finset.range m, (X^i + X^(2*m-i) - C (2:ℂ)*X^m) := Finset.sum_congr rfl hterm
  rw [hh]
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Polynomial.C_eq_natCast]
  ring

lemma Q_one_nonzero {m : ℕ} (hm : 0 < m) : (Q m).eval 1 ≠ 0 := by
  have h : (Q m).eval 1 = ∑ i ∈ Finset.range m, ((m-i:ℕ):ℂ)^2 := by
    simp [Q,Polynomial.eval_finsetSum]
  rw [h]
  exact_mod_cast (show (∑ i ∈ Finset.range m, (m-i)^2) ≠ 0 from by
    have hh : 0 < (∑ i ∈ Finset.range m, (m-i)^2) := by
      apply lt_of_lt_of_le (pow_pos hm 2)
      simpa using (Finset.single_le_sum (f := fun i => (m-i)^2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm))
    omega)

lemma Q_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : IsCoprime (Q m) (Q n) := by
  rw [← gcd_isUnit_iff]
  by_contra h
  let g := gcd (Q m) (Q n)
  have hg0 : g ≠ 0 := by
    intro hz
    have hdiv := gcd_dvd_left (Q m) (Q n)
    change g ∣ Q m at hdiv
    rw [hz,zero_dvd_iff] at hdiv
    exact Q_one_nonzero hm (by rw [hdiv,eval_zero])
  have hdeg : g.degree ≠ 0 := fun h0 => h ((Polynomial.isUnit_iff_degree_eq_zero).mpr h0)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g hdeg
  have hleft : (Q m).eval z = 0 := by
    obtain ⟨c,hc⟩ := gcd_dvd_left (Q m) (Q n)
    rw [hc,eval_mul,show (g.eval z)=0 from hz,zero_mul]
  have hright : (Q n).eval z = 0 := by
    obtain ⟨c,hc⟩ := gcd_dvd_right (Q m) (Q n)
    rw [hc,eval_mul,show (g.eval z)=0 from hz,zero_mul]
  have hl : (P m).eval z = 0 := by rw [P_factor,eval_mul,hleft,mul_zero]
  have hr : (P n).eval z = 0 := by rw [P_factor,eval_mul,hright,mul_zero]
  have hz1 := common_root_one hm hn hmn hl hr
  exact Q_one_nonzero hm (hz1 ▸ hleft)

end MeanRigidity
end

section
open scoped BigOperators
open Polynomial
namespace MeanRigidity

noncomputable def shift : Module.End ℂ (ℤ → ℂ) where
  toFun f n := f (n+1)
  map_add' f g := rfl
  map_smul' c f := rfl

@[simp] lemma shift_apply (f : ℤ → ℂ) (n : ℤ) : shift f n = f (n+1) := rfl
set_option maxHeartbeats 2000000 in
lemma shift_pow_apply (k : ℕ) (f : ℤ → ℂ) (n : ℤ) : (shift^k) f n = f (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [pow_succ',Module.End.mul_apply,shift_apply,ih]; congr 1; omega

set_option maxHeartbeats 2000000 in
lemma shifted_mean (m : ℕ) (f : ℤ → ℂ)
    (hm : ∀ n : ℤ, ∑ j ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f (n+j) = (2*(m:ℂ)+1)*f n) (n : ℤ) :
    ∑ j ∈ Finset.range (2*m+1), f (n+j) = (2*(m:ℂ)+1)*f (n+m) := by
  rw [← hm (n+m)]
  apply Finset.sum_bij (fun (j : ℕ) _ => (j:ℤ)-(m:ℤ))
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j hj k hk he
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨(j+m).toNat,?_⟩
    have hj1 : 0 ≤ j+(m:ℤ) := by omega
    have he : ((j+(m:ℤ)).toNat : ℤ) = j+m := Int.toNat_of_nonneg hj1
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    omega
  · intro j hj
    congr 1
    omega

set_option maxHeartbeats 2000000 in
lemma P_annihilates (m : ℕ) (f : ℤ → ℂ)
    (hm : ∀ n : ℤ, ∑ j ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f (n+j) = (2*(m:ℂ)+1)*f n) :
    (Polynomial.aeval shift (P m)) f = 0 := by
  funext n
  unfold P
  simp only [map_sub,map_sum,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_mul,LinearMap.sub_apply,LinearMap.sum_apply,Pi.sub_apply,Finset.sum_apply,Module.End.mul_apply,shift_pow_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact sub_eq_zero.mpr (shifted_mean m f hm n)

set_option maxHeartbeats 2000000 in
lemma progression_complex (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (f : ℤ → ℂ)
    (h1 : ∀ j : ℤ, ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f (j+k) = (2*(m:ℂ)+1)*f j)
    (h2 : ∀ j : ℤ, ∑ k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), f (j+k) = (2*(n:ℂ)+1)*f j) :
    ∀ j : ℤ, f (j-1)+f (j+1)=2*f j := by
  let b := (Polynomial.aeval shift (((X:Polynomial ℂ)-1)^2)) f
  have hb1 : (Polynomial.aeval shift (Q m)) b = 0 := by
    have h := P_annihilates m f h1
    rw [P_factor,mul_comm,map_mul,Module.End.mul_apply] at h
    exact h
  have hb2 : (Polynomial.aeval shift (Q n)) b = 0 := by
    have h := P_annihilates n f h2
    rw [P_factor,mul_comm,map_mul,Module.End.mul_apply] at h
    exact h
  obtain ⟨u,v,huv⟩ := Q_coprime hm hn hmn
  have h := congrArg (fun p : Polynomial ℂ => (Polynomial.aeval shift p) b) huv
  simp [map_add,map_mul,Module.End.mul_apply,hb1,hb2] at h
  have hb : b = 0 := h.symm
  intro j
  have hh := congrFun hb (j-1)
  simp [b,map_pow,map_sub,Polynomial.aeval_X,pow_two,Module.End.mul_apply,LinearMap.sub_apply,Pi.sub_apply] at hh
  linear_combination hh

end MeanRigidity
end

section
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_4983498.main := by
  intro p q hp hq hpq a ha hb
  let m := p.toNat
  let n := q.toNat
  have hm : (m : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hn : (n : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hmn : m ≠ n := by omega
  let f : ℤ → ℂ := fun j => (a j : ℂ)
  have h1 : ∀ j : ℤ, ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), f (j+k) = (2*(m:ℂ)+1)*f j := by
    intro j
    have h := ha j
    rw [← hm] at h
    dsimp [f]
    exact_mod_cast h
  have h2 : ∀ j : ℤ, ∑ k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), f (j+k) = (2*(n:ℂ)+1)*f j := by
    intro j
    have h := hb j
    rw [← hn] at h
    dsimp [f]
    exact_mod_cast h
  intro j
  have h := MeanRigidity.progression_complex m n hm0 hn0 hmn f h1 h2 j
  dsimp [f] at h
  exact_mod_cast h
end
