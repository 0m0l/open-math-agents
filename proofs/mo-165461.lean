import OMAStatements.S_mo_165461
/- References:
Alex R., Limit of a hypergeometric integral, MathOverflow, 2014, https://mathoverflow.net/questions/165461
Johannes Trost, Answer to Limit of a hypergeometric integral, MathOverflow, 2015, https://mathoverflow.net/a/199795
NIST Digital Library of Mathematical Functions, Euler beta integral (5.12.1), 2010, https://dlmf.nist.gov/5.12.E1
-/
open Polynomial MeasureTheory Set Filter
open OMA.S_mo_165461

namespace OMA.HypergeometricLimit

lemma substitute (g : ℝ → ℝ) (hg : Continuous g) (N a b w d : ℕ)
    (ha : N + 1 = a + (2*b + 2)) (hw : N + 1 = (w+d)+b+1)
    (z : ℝ) (hz : 0 < z) :
    z ^ d * (z ^ w * (∫ t in (0 : ℝ)..1,
      (1-t^2)^b / (1-(1-z)*t)^(N+1) * g (t*z/(1-(1-z)*t)))) =
      ∫ u in (0 : ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * g u := by
  let D (u : ℝ) := u+z*(1-u)
  have hD (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : D u ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hu
    have hh : 0 ≤ z*(1-u) := mul_nonneg hz.le (sub_nonneg.mpr hu.2)
    by_cases h : u = 0
    · simpa [D, h] using hz.ne'
    · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hu.1 (Ne.symm h)) hh).ne'
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => u / D u) (z / D u ^ 2) u := by
    have hd' : HasDerivAt D (1 + z*(0-1)) u :=
      (hasDerivAt_id u).add ((hasDerivAt_const u z).mul ((hasDerivAt_const u 1).sub
        (hasDerivAt_id u))) |>.congr_deriv (by simp)
    have hh := (hasDerivAt_id u).div hd' (hD u hu)
    refine hh.congr_deriv ?_
    simp only [id_eq, D]
    ring
  have hc : ContinuousOn (fun u => z / D u ^ 2) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.div (by dsimp [D]; fun_prop) (fun u hu => pow_ne_zero _ (hD u hu))
  let f (t : ℝ) := (1-t^2)^b / (1-(1-z)*t)^(N+1) * g (t*z/(1-(1-z)*t))
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
    have hh : ContinuousOn (fun t : ℝ => 1-(1-z)*t) (Icc 0 1) := by fun_prop
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1-(1-z)*t ≠ 0 := by
      obtain ⟨ht0,ht1⟩ := ht
      by_cases h : t = 0
      · simp [h]
      · have := mul_pos hz (lt_of_le_of_ne ht0 (Ne.symm h))
        linarith
    exact (ContinuousOn.div (by fun_prop) (hh.pow _) (fun t ht => pow_ne_zero _ (hp t ht))).mul
      (hg.continuousOn.comp (ContinuousOn.div (by fun_prop) hh hp) (mapsTo_univ _ _))
  have hmaps : MapsTo (fun u => u / D u) (uIcc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro u hu
    have hn := hD u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hpos : 0 < D u := lt_of_le_of_ne (add_nonneg hu.1
      (mul_nonneg hz.le (sub_nonneg.mpr hu.2))) hn.symm
    exact ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr (by
      dsimp [D]; linarith [mul_nonneg hz.le (sub_nonneg.mpr hu.2)])⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' hd hc (hf.mono hmaps.image_subset)
  have h1 : (1 : ℝ) / D 1 = 1 := by simp [D]
  rw [zero_div, h1] at hsub
  change z^d * (z^w * (∫ t in (0 : ℝ)..1, f t)) = _
  rw [← mul_assoc, ← pow_add, add_comm d w, ← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  have hne := hD u hu
  have hz' := hz.ne'
  have hq : 1-(1-z)*(u/D u) = z/D u := by
    field_simp
    dsimp [D]
    ring
  have hr : 1-(u/D u)^2 = z*(1-u)*(2*u+z*(1-u))/D u^2 := by
    field_simp
    dsimp [D]
    ring
  have hs : u/D u*z/(z/D u) = u := by field_simp
  simp only [Function.comp_apply, f, hq, hr, hs]
  rw [div_pow, div_pow, mul_pow, mul_pow, ← pow_mul]
  rw [show (z^(N+1) : ℝ) = z^(w+d)*z^b*z by rw [hw, pow_add, pow_add, pow_one]]
  rw [show (D u^(N+1) : ℝ) = D u^a * (D u^(2*b)*D u^2) by rw [ha, pow_add, pow_add]]
  field_simp
  ring
lemma hypergeom_sum (N T : ℕ) (hT : T ≤ N) (u : ℝ) :
    F N T u = ∑ k ∈ Finset.range (T+1),
      (-1 : ℝ)^k * (T.choose k : ℝ) *
        (eval ((N : ℝ) + 1) (ascPochhammer ℝ k) /
          eval (((N-T : ℕ) : ℝ) + 2) (ascPochhammer ℝ k)) * u^k := by
  have hcast : ((N-T : ℕ) : ℝ) = (N : ℝ) - (T : ℝ) := Nat.cast_sub hT
  change ordinaryHypergeometric (-(T : ℝ)) ((N : ℝ)+1) ((N : ℝ)+2-(T : ℝ)) u = _
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  rw [tsum_eq_sum (s := Finset.range (T+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hcast,
      show (N : ℝ)+2-(T : ℝ) = (N : ℝ)-(T : ℝ)+2 by ring]
    have hn : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro k hk
    have h : T < k := by simpa using hk
    rw [ascPochhammer_eval_neg_coe_nat_of_lt h]
    simp

lemma hypergeom_cont (N T : ℕ) (hT : T ≤ N) : Continuous (F N T) := by
  simp only [funext (hypergeom_sum N T hT)]
  fun_prop

lemma beta_nat (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x^a*(1-x)^b) =
      (a.factorial : ℝ)*b.factorial/(a+b+1).factorial := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    ((a : ℂ)+1) ((b : ℂ)+1) (by simp; positivity) (by simp; positivity)
  have hadd : (a : ℂ)+1+((b : ℂ)+1) = ((a+b+1 : ℕ) : ℂ)+1 := by push_cast; ring
  rw [hadd, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h
  unfold Complex.betaIntegral at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  have hi : IntervalIntegrable (fun x : ℝ => x^a*(1-x)^b) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => x^a*(1-x)^b)).intervalIntegrable 0 1
  have hco := Complex.ofRealCLM.intervalIntegral_comp_comm hi
  change (∫ x in (0:ℝ)..1, ((x^a*(1-x)^b : ℝ) : ℂ)) = _ at hco
  push_cast at hco
  rw [h] at hco
  apply Complex.ofReal_injective
  push_cast
  exact hco.symm

lemma signed_sum (p : ℝ[X]) (T : ℕ) (hp : p.natDegree < T) :
    ∑ k ∈ Finset.range (T+1), (-1 : ℝ)^k * (T.choose k : ℝ) * p.eval (k : ℝ) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Pi.zero_apply] at h
  have h' := congrArg (fun r : ℝ => (-1 : ℝ)^T * r) h
  rw [Finset.mul_sum, mul_zero] at h'
  convert h' using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ T := by simpa using hk
  have hpow : (-1 : ℝ)^T * (-1 : ℝ)^(T-k) = (-1 : ℝ)^k := by
    calc
      _ = (-1 : ℝ)^(k + 2*(T-k)) := by rw [← pow_add]; congr 1; omega
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  rw [← hpow]
  ring

lemma moment_zero (N T A B : ℕ) (hT : T ≤ N) (hA : N+1-T ≤ A)
    (hAB : A+B+1=N) (hdeg : A-(N+1-T)<T) :
    (∫ u in (0 : ℝ)..1, u^A*(1-u)^B*F N T u) = 0 := by
  let c := N+1-T
  let m := A-c
  let C : ℝ := (B.factorial : ℝ)*c.factorial/N.factorial
  have hcc : (c : ℝ)+1 = ((N-T : ℕ) : ℝ)+2 := by
    have hh : c = N-T+1 := by dsimp [c]; omega
    rw [hh, Nat.cast_add, Nat.cast_one]
    ring
  have hcoef (k : ℕ) :
      (eval ((N : ℝ)+1) (ascPochhammer ℝ k) /
          eval ((c : ℝ)+1) (ascPochhammer ℝ k)) *
          ((A+k).factorial * (B.factorial : ℝ) / (N+k).factorial) =
        C * eval ((c : ℝ)+1+(k : ℝ)) (ascPochhammer ℝ m) := by
    have hN := factorial_mul_ascPochhammer ℝ N k
    have hc := factorial_mul_ascPochhammer ℝ c k
    have hm := factorial_mul_ascPochhammer ℝ (c+k) m
    have he : c+k+m=A+k := by dsimp [m]; omega
    rw [he, Nat.cast_add, add_right_comm] at hm
    have hn (i : ℕ) : (i.factorial : ℝ) ≠ 0 := by positivity
    have hN' : eval ((N : ℝ)+1) (ascPochhammer ℝ k) = (↑(N+k).factorial : ℝ)/↑N.factorial :=
      (eq_div_iff (hn N)).mpr (by rw [mul_comm]; exact hN)
    have hc' : eval ((c : ℝ)+1) (ascPochhammer ℝ k) = (↑(c+k).factorial : ℝ)/↑c.factorial :=
      (eq_div_iff (hn c)).mpr (by rw [mul_comm]; exact hc)
    rw [hN', hc']
    dsimp [C]
    field_simp
    linear_combination -hm
  simp_rw [hypergeom_sum N T hT, ← hcc, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm (k : ℕ) :
      (∫ u in (0 : ℝ)..1, u^A*(1-u)^B*
        ((-1 : ℝ)^k * (T.choose k : ℝ) *
          (eval ((N : ℝ)+1) (ascPochhammer ℝ k) /
            eval ((c : ℝ)+1) (ascPochhammer ℝ k)) * u^k)) =
      C * ((-1 : ℝ)^k * (T.choose k : ℝ) *
        eval ((c : ℝ)+1+(k : ℝ)) (ascPochhammer ℝ m)) := by
      rw [show (fun u : ℝ => u^A*(1-u)^B*
        ((-1 : ℝ)^k * (T.choose k : ℝ) *
          (eval ((N : ℝ)+1) (ascPochhammer ℝ k) /
            eval ((c : ℝ)+1) (ascPochhammer ℝ k)) * u^k)) =
        (fun u : ℝ => ((-1 : ℝ)^k * (T.choose k : ℝ) *
          (eval ((N : ℝ)+1) (ascPochhammer ℝ k) /
            eval ((c : ℝ)+1) (ascPochhammer ℝ k))) * (u^(A+k)*(1-u)^B)) by
              funext u; rw [pow_add]; ring]
      rw [intervalIntegral.integral_const_mul, beta_nat,
        show A+k+B+1=N+k by omega, mul_assoc, hcoef]
      ring
    simp only [hterm, ← Finset.mul_sum]
    let p := (ascPochhammer ℝ m).comp (Polynomial.C ((c : ℝ)+1)+X)
    have hp : p.natDegree < T := by
      have hd := natDegree_comp_le (p := ascPochhammer ℝ m)
        (q := Polynomial.C ((c : ℝ)+1)+X)
      have he := natDegree_add_le (p := Polynomial.C ((c : ℝ)+1)) (q := X)
      simp only [ascPochhammer_natDegree, natDegree_C, natDegree_X, max_eq_right zero_le_one] at *
      exact lt_of_le_of_lt (hd.trans (by simpa using Nat.mul_le_mul_left m he)) hdeg
    have hx := signed_sum p T hp
    simp only [p, eval_comp, eval_add, eval_C, eval_X] at hx
    rw [hx, mul_zero]
  · intro k hk
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1
lemma homogeneous_integral (a b : ℕ) (z : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    let q : ℝ[X] := (1+X)^a*(2+X)^b
    (∫ u in (0 : ℝ)..1, (1-u)^b * (u+z*(1-u))^a * (2*u+z*(1-u))^b * g u) =
      ∑ m ∈ Finset.range (a+b+1), q.coeff m *
        (∫ u in (0 : ℝ)..1, u^(a+b-m)*(1-u)^(b+m)*g u) * z^m := by
  let q : ℝ[X] := (1+X)^a*(2+X)^b
  change _ = ∑ m ∈ _, q.coeff m * _ * _
  have hlin : (1+X : ℝ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_add_le (p := (1 : ℝ[X])) (q := X))
  have hlin' : (2+X : ℝ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_add_le (p := (2 : ℝ[X])) (q := X))
  have hq : q.natDegree ≤ a+b :=
    natDegree_mul_le.trans (add_le_add
      (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a hlin))
      (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left b hlin')))
  have hqsum (x : ℝ) : q.eval x = ∑ m ∈ Finset.range (a+b+1), q.coeff m * x^m := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m hm hn
    have hh : q.natDegree < m := by simpa using hn
    rw [coeff_eq_zero_of_natDegree_lt hh, zero_mul]
  calc
    _ = ∫ u in (0 : ℝ)..1, ∑ m ∈ Finset.range (a+b+1),
        (q.coeff m * z^m) * (u^(a+b-m)*(1-u)^(b+m)*g u) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with u hu
      rw [uIoc_of_le zero_le_one] at hu
      have hn : u ≠ 0 := hu.1.ne'
      let x := z*(1-u)/u
      have h₁ : u+z*(1-u) = u*(1+x) := by dsimp [x]; field_simp
      have h₂ : 2*u+z*(1-u) = u*(2+x) := by dsimp [x]; field_simp
      have he : (1+x)^a*(2+x)^b = q.eval x := by simp [q]
      calc
        _ = ((1-u)^b * u^(a+b) * g u) * q.eval x := by
          rw [h₁, h₂, ← he, mul_pow, mul_pow, pow_add]
          ring
        _ = _ := by
          rw [hqsum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          have hm' : m ≤ a+b := by simpa using hm
          have hu' : u^(a+b) = u^(a+b-m)*u^m := by
            rw [← pow_add, Nat.sub_add_cancel hm']
          simp only [x, div_pow, mul_pow]
          rw [hu', pow_add]
          field_simp
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro m hm
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro m hm
        exact (by fun_prop : Continuous _).intervalIntegrable 0 1

lemma choose_big (n : ℕ) (hn : 3 ≤ n) : 2*n ≤ n.choose 2+3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (3+(k+1)).choose 2 = (3+k).choose 2 + (3+k) := by
      change Nat.choose ((3+k)+1) (1+1) = _
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

end OMA.HypergeometricLimit

open OMA.HypergeometricLimit

theorem OMA.solution : type_of% @OMA.S_mo_165461.main := by
  intro n N T hN hn hnT hTN
  let a := N+3-2*n
  let b := n-2
  let d := T+1-n
  let w := N+1-T
  let q : ℝ[X] := (1+X)^a*(2+X)^b
  let M (m : ℕ) := ∫ u in (0 : ℝ)..1, u^(a+b-m)*(1-u)^(b+m)*F N T u
  have hbig : 2*n ≤ N+3 := hN ▸ choose_big n hn
  have ha : N+1 = a+(2*b+2) := by dsimp [a,b]; omega
  have hw : N+1 = (w+d)+b+1 := by dsimp [w,d,b]; omega
  have hd : d ≤ a+b := by dsimp [d,a,b]; omega
  have hab : a+b-d = N-T := by dsimp [a,b,d]; omega
  have hbd : b+d = T-1 := by dsimp [b,d]; omega
  have hzero (m : ℕ) (hm : m < d) : M m = 0 := by
    apply moment_zero N T (a+b-m) (b+m) hTN
    all_goals dsimp [a,b,d] at *
    all_goals omega
  let R (z : ℝ) := ∑ m ∈ Finset.range (a+b+1),
    if d ≤ m then q.coeff m * M m * z^(m-d) else 0
  have hR : Continuous R := by
    apply continuous_finsetSum
    intro m hm
    by_cases hh : d ≤ m
    · simp only [if_pos hh]
      fun_prop
    · simpa only [if_neg hh] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hR0 : R 0 = q.coeff d * M d := by
    dsimp [R]
    rw [Finset.sum_eq_single d]
    · simp
    · intro m hm hne
      split_ifs with hh
      · rw [zero_pow (by omega), mul_zero]
      · rfl
    · intro hh
      exact (hh (Finset.mem_range.mpr (by omega))).elim
  have hRP (z : ℝ) (hz : 0 < z) : R z = P n N T z := by
    apply mul_left_cancel₀ (pow_ne_zero d hz.ne')
    change z^d * R z = z^d * (z^w * _)
    rw [substitute (F N T) (hypergeom_cont N T hTN) N a b w d ha hw z hz,
      homogeneous_integral a b z (F N T) (hypergeom_cont N T hTN)]
    change z^d * (∑ m ∈ Finset.range (a+b+1), _) =
      ∑ m ∈ Finset.range (a+b+1), q.coeff m * M m * z^m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs with hh
    · rw [show z^m = z^d*z^(m-d) by rw [← pow_add, Nat.add_sub_of_le hh]]
      ring
    · simp [hzero m (by omega)]
  have hlim : Tendsto R (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (q.coeff d * M d)) := by
    rw [← hR0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hR.continuousAt
  have heq : R =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] P n N T := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with z hz
    exact hRP z hz
  have ht := hlim.congr' heq
  dsimp [M] at ht
  rw [hab, hbd] at ht
  exact ht
