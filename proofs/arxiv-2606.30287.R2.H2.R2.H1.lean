import OMAReductions.R_arxiv_2606_30287_R2_H2_R2

namespace BernoulliBinomial

open Finset Polynomial

noncomputable def mass (n k : ℕ) (p : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval p

noncomputable def cdf (n k : ℕ) (p : ℝ) : ℝ :=
  (∑ j ∈ range k, bernsteinPolynomial ℝ n j).eval p

theorem mass_eq (n k : ℕ) (p : ℝ) :
    mass n k p = (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
  simp [mass, bernsteinPolynomial]

theorem mass_zero (n : ℕ) (p : ℝ) : mass n 0 p = (1-p)^n := by
  simp [mass_eq]

theorem cdf_zero (n : ℕ) (p : ℝ) : cdf n 0 p = 0 := by
  simp [cdf]

theorem cdf_succ (n k : ℕ) (p : ℝ) :
    cdf n (k+1) p = cdf n k p + mass n k p := by
  simp [cdf, mass, sum_range_succ]

theorem cdf_derivative_poly (n k : ℕ) :
    derivative (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j) =
      -(n : ℝ[X]) * bernsteinPolynomial ℝ (n-1) k := by
  induction k with
  | zero => simp [bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    rw [sum_range_succ, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

theorem cdf_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (cdf n (k+1)) (-(n:ℝ) * mass (n-1) k p) p := by
  convert! (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j).hasDerivAt p using 1 <;> try rfl
  simp only [cdf_derivative_poly, eval_mul, eval_neg, eval_natCast, mass]

theorem mass_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (mass n (k+1))
      ((n:ℝ) * (mass (n-1) k p - mass (n-1) (k+1) p)) p := by
  convert! (bernsteinPolynomial ℝ n (k+1)).hasDerivAt p using 1 <;> try rfl
  simp only [bernsteinPolynomial.derivative_succ, eval_mul, eval_sub, eval_natCast, mass]

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ mass n k p := by
  rw [mass_eq]
  positivity

theorem mass_step (n k : ℕ) (p : ℝ) :
    mass (n+1) (k+1) p = (1-p)*mass n (k+1) p + p*mass n k p := by
  by_cases hk : k < n
  · simp only [mass_eq, Nat.choose_succ_succ, Nat.cast_add]
    rw [show n+1-(k+1)=n-k from by omega,
      show n-k=(n-(k+1))+1 from by omega, pow_succ]
    ring
  · by_cases he : n = k
    · subst k
      simp [mass_eq, pow_succ, mul_comm]
    · have hnk : n < k := by omega
      simp [mass_eq, Nat.choose_eq_zero_of_lt hnk,
        Nat.choose_eq_zero_of_lt (by omega : n < k+1),
        Nat.choose_eq_zero_of_lt (by omega : n+1 < k+1)]

theorem cdf_step (n k : ℕ) (p : ℝ) :
    cdf (n+1) (k+1) p = (1-p)*cdf n (k+1) p + p*cdf n k p := by
  induction k with
  | zero => simp [cdf_succ, cdf_zero, mass_zero, pow_succ]; ring
  | succ k ih =>
    rw [cdf_succ (n+1) (k+1), ih, mass_step,
      cdf_succ n (k+1), cdf_succ n k]
    ring

theorem mass_ratio (n k : ℕ) (hk : k < n) (p : ℝ) :
    (k+1:ℝ)*(1-p)*mass n (k+1) p =
      ((n-k:ℕ):ℝ)*p*mass n k p := by
  have h := Nat.choose_succ_right_eq n k
  have hr : (n.choose (k+1):ℝ)*(k+1) = (n.choose k:ℝ)*(n-k:ℕ) := by
    exact_mod_cast h
  simp only [mass_eq]
  have he : (1-p)^(n-k) = (1-p)^(n-(k+1))*(1-p) := by
    rw [show n-k=(n-(k+1))+1 from by omega, pow_succ]
  rw [pow_succ p, he]
  linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p))*hr

theorem mass_order (n k : ℕ) (hk : k < n) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hmean : (n+1:ℝ)*p ≤ k+1) :
    mass n (k+1) p ≤ mass n k p := by
  have hr := mass_ratio n k hk p
  have hc : ((n-k:ℕ):ℝ)*p ≤ (k+1:ℝ)*(1-p) := by
    rw [Nat.cast_sub hk.le]
    nlinarith
  have hm := mass_nonneg hp hp1.le n k
  have hm' := mul_le_mul_of_nonneg_right hc hm
  have hpos : 0 < (k+1:ℝ)*(1-p) := by positivity
  exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith [hr])

theorem cdf_antitone (n k : ℕ) : AntitoneOn (cdf n (k+1)) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun p _ => (cdf_hasDerivAt n k p).continuousAt.continuousWithinAt)
    (fun p _ => (cdf_hasDerivAt n k p).differentiableAt.differentiableWithinAt)
  intro p hp
  rw [(cdf_hasDerivAt n k p).deriv]
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := interior_subset hp
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
    (mass_nonneg hp'.1 hp'.2 _ _)

theorem cdf_mean_step (n k : ℕ) (hk : k+1 < n) :
    cdf (n+1) (k+2) ((k+1:ℝ)/(n+1)) ≤ cdf n (k+2) ((k+1:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (k+1:ℝ) < n := by exact_mod_cast hk
  let q : ℝ := (k+1:ℝ)/(n+1)
  let P : ℝ → ℝ := fun t => (k+1-t)/n
  let H : ℝ → ℝ := fun t => cdf n (k+2) (P t) - t * mass n (k+1) (P t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (t : ℝ) : HasDerivAt H
      ((P t-t)*(mass (n-1) (k+1) (P t)-mass (n-1) k (P t))) t := by
    have hp : HasDerivAt P (-1/(n:ℝ)) t := by
      convert! ((hasDerivAt_id t).const_sub (k+1:ℝ)).div_const (n:ℝ) using 1 <;> rfl
    have hc := (cdf_hasDerivAt n (k+1) (P t)).comp t hp
    have hm := (mass_hasDerivAt n k (P t)).comp t hp
    have he := mass_step (n-1) k (P t)
    rw [show n-1+1=n from by omega] at he
    convert! hc.sub ((hasDerivAt_id t).mul hm) using 1 <;> try rfl
    dsimp only [Function.comp_def, id_eq]
    rw [he]
    field_simp
    ring
  have ha : AntitoneOn H (Set.Icc 0 q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) q := interior_subset ht
    have htq : (n+1:ℝ)*t ≤ k+1 := by
      have := (le_div_iff₀ (show (0:ℝ) < n+1 by positivity)).mp ht'.2
      nlinarith
    have hpt : t ≤ P t := by
      apply (le_div_iff₀ hn).mpr
      nlinarith
    have hp0 : 0 ≤ P t := ht'.1.trans hpt
    have hp1 : P t < 1 := by
      apply (div_lt_one hn).mpr
      linarith [ht'.1]
    have hmean : ((n-1:ℕ)+1:ℝ)*P t ≤ k+1 := by
      have hn' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
      rw [hn']
      dsimp [P]
      rw [mul_div_cancel₀ _ hn.ne']
      linarith [ht'.1]
    have hm := mass_order (n-1) k (by omega) hp0 hp1 hmean
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpt) (sub_nonpos.mpr hm)
  have h := ha ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq
  have hpq : P q = q := by
    dsimp [P,q]
    field_simp
    ring
  have hpzero : P 0 = (k+1:ℝ)/n := by simp [P]
  dsimp only [H] at h
  rw [hpq,hpzero,zero_mul,sub_zero] at h
  change cdf (n+1) (k+2) q ≤ _
  rw [cdf_step, cdf_succ n (k+1) q]
  rw [cdf_succ n (k+1) q] at h
  nlinarith [h]

theorem cdf_three_step (n k : ℕ) (p : ℝ) :
    cdf (n+3) (k+3) p =
      (1-p)^3*cdf n (k+3) p + 3*p*(1-p)^2*cdf n (k+2) p +
      3*p^2*(1-p)*cdf n (k+1) p + p^3*cdf n k p := by
  have h0 := cdf_step (n+2) (k+2) p
  have h1 := cdf_step (n+1) (k+2) p
  have h2 := cdf_step (n+1) (k+1) p
  have h3 := cdf_step n (k+2) p
  have h4 := cdf_step n (k+1) p
  have h5 := cdf_step n k p
  rw [h0,h1,h2,h3,h4,h5]
  ring

theorem cdf_third_step (k : ℕ) :
    cdf (3*(k+2)) (k+3) (1/3) ≤ cdf (3*(k+1)) (k+2) (1/3) := by
  let n := 3*(k+1)
  let a := mass n k (1/3)
  let b := mass n (k+1) (1/3)
  let c := mass n (k+2) (1/3)
  have hn0 : k < n := by dsimp [n]; omega
  have hn1 : k+1 < n := by dsimp [n]; omega
  have h0 := mass_ratio n k hn0 (1/3)
  have h1 := mass_ratio n (k+1) hn1 (1/3)
  have hn2 : n-k = 2*k+3 := by dsimp [n]; omega
  have hn3 : n-(k+1) = 2*(k+1) := by dsimp [n]; omega
  rw [hn2] at h0
  rw [hn3] at h1
  push_cast at h0 h1
  change (k+1:ℝ)*(1-1/3)*b = (2*k+3)* (1/3)*a at h0
  change ((k+1)+1:ℝ)*(1-1/3)*c = (2*(k+1))*(1/3)*b at h1
  have hb : 0 ≤ b := mass_nonneg (by norm_num) (by norm_num) _ _
  have he : ((k+2:ℝ)*(2*k+3))*(a+7*b-8*c) = (15*k+22)*b := by
    nlinarith [congrArg (fun z : ℝ => (k+2:ℝ)*z) h0,
      congrArg (fun z : ℝ => (2*k+3:ℝ)*z) h1]
  have hpos : (0:ℝ) < (k+2)*(2*k+3) := by positivity
  have hh : 0 ≤ a+7*b-8*c := by
    apply (mul_nonneg_iff_of_pos_left hpos).mp
    rw [he]
    positivity
  have ht := cdf_three_step n k (1/3)
  have ha := cdf_succ n k (1/3)
  have hb' := cdf_succ n (k+1) (1/3)
  have hc := cdf_succ n (k+2) (1/3)
  change cdf n (k+1) (1/3) = cdf n k (1/3) + a at ha
  change cdf n (k+2) (1/3) = cdf n (k+1) (1/3) + b at hb'
  change cdf n (k+3) (1/3) = cdf n (k+2) (1/3) + c at hc
  change cdf (3*(k+2)) (k+3) (1/3) ≤ cdf n (k+2) (1/3)
  rw [show 3*(k+2)=n+3 from by dsimp [n]; omega]
  linarith

theorem cdf_third (k : ℕ) (hk : 3 ≤ k) :
    cdf (3*k) (k+1) (1/3) ≤ 2/3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [cdf, bernsteinPolynomial, Finset.sum_range_succ, Nat.choose]
  | succ k hk ih =>
    have h := cdf_third_step (k-1)
    rw [show k-1+1=k from by omega, show k-1+2=k+1 from by omega,
      show k-1+3=k+2 from by omega] at h
    exact h.trans ih

theorem cdf_mean_bound (k n : ℕ) (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    cdf n (k+1) ((k:ℝ)/n) ≤ 2/3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (k:ℝ)/(3*k) = 1/3 := by
      have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, he] using cdf_third k hk
  | succ n hn ih =>
    have h := cdf_mean_step n (k-1) (by omega)
    rw [show k-1+2=k+1 from by omega] at h
    simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, sub_add_cancel] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h.trans ih

theorem cdf_bound (n k : ℕ) (hk : 3 ≤ k) {p : ℝ} (hp : 0 ≤ p)
    (hp3 : p ≤ 1/3) (hmean : (k:ℝ) ≤ n*p) : cdf n (k+1) p ≤ 2/3 := by
  have hn3 : 3*k ≤ n := by
    have h := mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg n)
    exact_mod_cast (show (3:ℝ)*k ≤ n by nlinarith)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkp : (k:ℝ)/n ≤ p := (div_le_iff₀ hn).mpr (by nlinarith)
  have hq0 : (0:ℝ) ≤ (k:ℝ)/n := by positivity
  have hq1 : (k:ℝ)/n ≤ 1 := hkp.trans (by linarith)
  exact (cdf_antitone n k ⟨hq0,hq1⟩ ⟨hp,by linarith⟩ hkp).trans
    (cdf_mean_bound k n hk hn3)

noncomputable def expect (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p)*f x

def count {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem count_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    count (Fin.cons b x) = (if b then 1 else 0) + count x := by
  simp only [count, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem expect_split {n : ℕ} (p : ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    expect (n+1) p f = (1-p)*expect n p (fun x => f (Fin.cons false x)) +
      p*expect n p (fun x => f (Fin.cons true x)) := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

theorem cdf_zero_trials (k : ℕ) (p : ℝ) : cdf 0 (k+1) p = 1 := by
  induction k with
  | zero => simp [cdf_succ,cdf_zero,mass_zero]
  | succ k ih => rw [cdf_succ,ih]; simp [mass_eq]

theorem cdf_eq_expect (n k : ℕ) (p : ℝ) :
    cdf n k p = expect n p (fun x => if count x < k then 1 else 0) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [cdf_zero,expect]
    | succ k => simp [cdf_zero_trials,expect,count]
  | succ n ih =>
    cases k with
    | zero => simp [cdf_zero,expect]
    | succ k =>
      rw [cdf_step,ih,ih,expect_split]
      simp [count_cons,Nat.add_comm]

theorem expect_one (n : ℕ) (p : ℝ) : expect n p (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [expect]
  | succ n ih => rw [expect_split,ih]; ring

theorem expect_tail (n k : ℕ) (p : ℝ) :
    expect n p (fun x => if k < count x then 1 else 0) = 1-cdf n (k+1) p := by
  rw [cdf_eq_expect]
  conv_rhs => lhs; rw [← expect_one n p]
  unfold expect
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : k < count x
  · simp [hx,show ¬ count x < k+1 from by omega]
  · simp [hx,show count x < k+1 from by omega]

theorem count_wins (n k : ℕ) (w : Fin n → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hw : ∀ i, p < (k+1:ℝ)*w i) (x : Fin n → Bool) (hx : k < count x) :
    p < ∑ i, w i * (if x i then 1 else 0) := by
  have hex : ∃ i, x i = true := by
    by_contra! h
    have hz : count x = 0 := by simp [count,h]
    omega
  obtain ⟨i,hi⟩ := hex
  have hsum : (∑ j, if x j then p else 0) <
      ∑ j, (k+1:ℝ)*(w j*(if x j then 1 else 0)) := by
    apply sum_lt_sum
    · intro j _
      cases hxj : x j <;> simp only [hxj, Bool.false_eq_true, if_false, if_true, mul_zero, mul_one]
      · exact le_rfl
      · exact (hw j).le
    · exact ⟨i,mem_univ i,by simpa only [hi,if_true,mul_one] using hw i⟩
  have hc : (∑ j, if x j then p else 0) = (count x:ℝ)*p := by
    simp only [count,Nat.cast_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    cases x j <;> simp
  rw [hc,← mul_sum] at hsum
  have hcard : (k+1:ℝ) ≤ count x := by exact_mod_cast hx
  have hmul := mul_le_mul_of_nonneg_right hcard hp
  exact (mul_lt_mul_iff_right₀ (show (0:ℝ) < k+1 by positivity)).mp (lt_of_le_of_lt hmul hsum)

theorem weighted_tail (n k : ℕ) (w : Fin n → ℝ) (hk : 3 ≤ k)
    {p : ℝ} (hp : 0 ≤ p) (hp3 : p ≤ 1/3) (hmean : (k:ℝ) ≤ n*p)
    (hw : ∀ i, p < (k+1:ℝ)*w i) :
    1/3 ≤ ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p)*
      (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0) := by
  have hb := cdf_bound n k hk hp hp3 hmean
  have ht : 1/3 ≤ expect n p (fun x => if k < count x then 1 else 0) := by
    rw [expect_tail]
    linarith
  refine ht.trans (sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left
  · by_cases hx : k < count x
    · simp only [if_pos hx,if_pos (count_wins n k w hp hw x hx),le_refl]
    · simp only [if_neg hx]
      split <;> norm_num
  · apply prod_nonneg
    intro i _
    split <;> linarith

end BernoulliBinomial

/-!
Fixed-mean binomial monotonicity follows by moving t of the mean to one
additional trial: P(t)=(k-t)/n. The CDF derivative factors as
(P(t)-t) times the difference of adjacent binomial masses and is nonpositive.
At bias one third, adding three trials gives an explicit positive tail
increment. The base case has nine trials and strict threshold three.
Finally, every outcome with at least k+1 successes has weight greater than p.

The binomial comparison is classical (Anderson and Samuels, 1967).
Credit: @Ico-NLE for the parent weighted Bernoulli reduction.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R2.H1 := by
  intro m k w hk p hp hp3 hmean hmin
  exact BernoulliBinomial.weighted_tail m k w hk hp hp3 hmean hmin
