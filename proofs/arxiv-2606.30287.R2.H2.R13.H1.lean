import OMAReductions.R_arxiv_2606_30287_R2_H2_R13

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


noncomputable def tail (n k : ℕ) (p : ℝ) : ℝ := 1 - cdf n (k+1) p

theorem cdf_full (n : ℕ) (p : ℝ) : cdf n (n+1) p = 1 := by
  simp [cdf, bernsteinPolynomial.sum]

theorem cdf_mono_index (n : ℕ) {a b : ℕ} (hab : a ≤ b) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : cdf n a p ≤ cdf n b p := by
  simp only [cdf, eval_finset_sum]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
  intro i _ _
  exact mass_nonneg hp hp1 n i

theorem tail_nonneg (n k : ℕ) (hk : k ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ tail n k p := by
  have h := cdf_mono_index n (Nat.add_le_add_right hk 1) hp hp1
  rw [cdf_full] at h
  exact sub_nonneg.mpr h

theorem tail_ge_mass (n k : ℕ) (hk : k < n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    mass n (k+1) p ≤ tail n k p := by
  have h := tail_nonneg n (k+1) (by omega) hp hp1
  rw [tail, cdf_succ n (k+1)] at h
  dsimp [tail]
  linarith

theorem tail_step (n k : ℕ) (hk : 0 < k) (p : ℝ) :
    tail (n+1) k p = (1-p)*tail n k p + p*tail n (k-1) p := by
  simp only [tail, cdf_step, show k-1+1=k by omega]
  ring

theorem tail_succ (n k : ℕ) (p : ℝ) :
    tail n k p = tail n (k+1) p + mass n (k+1) p := by
  simp only [tail, cdf_succ n (k+1)]
  ring

theorem cdf_offset_step (n k : ℕ) (hk : k+3 < n) :
    cdf (n+1) (k+4) ((k+1:ℝ)/(n+1)) ≤ cdf n (k+4) ((k+1:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (k+1:ℝ) < n := by exact_mod_cast (show k+1<n by omega)
  let q : ℝ := (k+1:ℝ)/(n+1)
  let P : ℝ → ℝ := fun t => (k+1-t)/n
  let H : ℝ → ℝ := fun t => cdf n (k+4) (P t) - t * mass n (k+3) (P t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (t : ℝ) : HasDerivAt H
      ((P t-t)*(mass (n-1) (k+3) (P t)-mass (n-1) (k+2) (P t))) t := by
    have hp : HasDerivAt P (-1/(n:ℝ)) t := by
      convert! ((hasDerivAt_id t).const_sub (k+1:ℝ)).div_const (n:ℝ) using 1 <;> rfl
    have hc := (cdf_hasDerivAt n (k+3) (P t)).comp t hp
    have hm := (mass_hasDerivAt n (k+2) (P t)).comp t hp
    have he := mass_step (n-1) (k+2) (P t)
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
    have hmean : ((n-1:ℕ)+1:ℝ)*P t ≤ k+3 := by
      have hn' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
      rw [hn']
      dsimp [P]
      rw [mul_div_cancel₀ _ hn.ne']
      linarith [ht'.1]
    have hm := mass_order (n-1) (k+2) (by omega) hp0 hp1 (by push_cast; linarith)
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
  change cdf (n+1) (k+4) q ≤ _
  rw [cdf_step, cdf_succ n (k+3) q]
  rw [cdf_succ n (k+3) q] at h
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


theorem mass_third (n j : ℕ) (hj : j ≤ n) :
    mass n j (1/3) = (n.choose j:ℝ)*2^(n-j)/3^n := by
  rw [mass_eq]
  norm_num only [show (1:ℝ)-1/3=2/3 by norm_num,div_pow,one_pow]
  have he : (3:ℝ)^n = 3^j*3^(n-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [he]
  field_simp

set_option maxRecDepth 20000 in
private theorem base_integer :
    3*(∑ j ∈ range 56, ((159:ℕ).descFactorial j / j.factorial)*2^(159-j)) ≤ 2*3^159 := by
  decide

theorem cdf_offset_base : cdf 159 56 (1/3) ≤ (2/3:ℝ) := by
  have he : cdf 159 56 (1/3) =
      (∑ j ∈ range 56, (((159:ℕ).choose j:ℝ)*2^(159-j)))/3^159 := by
    simp only [cdf,eval_finsetSum,Finset.sum_div]
    change (∑ j ∈ range 56, mass 159 j (1/3)) = _
    apply sum_congr rfl
    intro j hj
    exact mass_third 159 j (by have := mem_range.mp hj; omega)
  rw [he]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<3^159)).mpr
  have h : (3:ℝ)*(∑ j ∈ range 56, (((159:ℕ).choose j:ℝ)*2^(159-j))) ≤ 2*3^159 := by
    exact_mod_cast (show 3*(∑ j ∈ range 56, ((159:ℕ).choose j)*2^(159-j)) ≤ 2*3^159 by
      simpa only [Nat.choose_eq_descFactorial_div_factorial] using base_integer)
  linarith

theorem cdf_offset_third_step (r : ℕ) (hr : 3 ≤ r) :
    cdf (3*(r+1)) (r+4) (1/3) ≤ cdf (3*r) (r+3) (1/3) := by
  have h := cdf_three_step (3*r) (r+1) (1/3)
  have h1 := cdf_succ (3*r) (r+1) (1/3)
  have h2 := cdf_succ (3*r) (r+2) (1/3)
  have h3 := cdf_succ (3*r) (r+3) (1/3)
  have hm1 := mass_order (3*r) (r+1) (by omega) (by norm_num : (0:ℝ)≤1/3)
    (by norm_num : (1/3:ℝ)<1) (by push_cast; nlinarith)
  have hm2 := mass_order (3*r) (r+2) (by omega) (by norm_num : (0:ℝ)≤1/3)
    (by norm_num : (1/3:ℝ)<1) (by push_cast; nlinarith)
  rw [show 3*(r+1)=3*r+3 by omega]
  norm_num only [show r+1+3=r+4 by omega, show r+1+2=r+3 by omega] at h
  linarith

theorem cdf_offset_third (r : ℕ) (hr : 53 ≤ r) :
    cdf (3*r) (r+3) (1/3) ≤ (2/3:ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => exact cdf_offset_base
  | succ r hr ih =>
    exact (cdf_offset_third_step r (by omega)).trans ih

theorem cdf_offset_mean (r n : ℕ) (hr : 53 ≤ r) (hn : 3*r ≤ n) :
    cdf n (r+3) ((r:ℝ)/n) ≤ 2/3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (r:ℝ)/(3*r)=1/3 := by
      have hr0 : (r:ℝ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
      field_simp
    simpa only [Nat.cast_mul,Nat.cast_ofNat,he] using cdf_offset_third r hr
  | succ n hn ih =>
    have h := cdf_offset_step n (r-1) (by omega)
    rw [show r-1+4=r+3 by omega] at h
    simp only [Nat.cast_sub (show 1≤r by omega),Nat.cast_one,sub_add_cancel] at h
    simpa only [Nat.cast_add,Nat.cast_one] using h.trans ih

theorem cdf_offset_bound (n r : ℕ) (hr : 53 ≤ r) {p : ℝ} (hp : 0 ≤ p)
    (hp3 : p ≤ 1/3) (hmean : (r:ℝ) ≤ n*p) : cdf n (r+3) p ≤ 2/3 := by
  have hn3 : 3*r ≤ n := by
    have h := mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg n)
    exact_mod_cast (show (3:ℝ)*r ≤ n by nlinarith)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hqp : (r:ℝ)/n ≤ p := (div_le_iff₀ hn).mpr (by nlinarith)
  have hq0 : (0:ℝ) ≤ (r:ℝ)/n := by positivity
  exact (cdf_antitone n (r+2) ⟨hq0,hqp.trans (by linarith)⟩ ⟨hp,by linarith⟩ hqp).trans
    (cdf_offset_mean r n hr hn3)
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

theorem near_uniform (n : ℕ) (w : Fin n → ℝ) (hn : 212 ≤ n)
    {p : ℝ} (hp : 1/4 ≤ p) (hp3 : p ≤ 1/3) (hw : ∀ i, 1/(n+4:ℝ) ≤ w i) :
    1/3 ≤ ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p)*
      (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0) := by
  let r := ⌊(n:ℝ)*p⌋₊
  have hp0 : 0 ≤ p := by linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hr : 53 ≤ r := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    have hn' : (212:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hn0]
  have hmean : (r:ℝ) ≤ n*p := Nat.floor_le (mul_nonneg hn0 hp0)
  have hb := cdf_offset_bound n r hr hp0 hp3 hmean
  have hmin (i : Fin n) : p < (r+2+1:ℝ)*w i := by
    have hu : (n:ℝ)*p < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have hnp : p*(n+4:ℝ) < r+3 := by nlinarith
    have hden : (0:ℝ) < n+4 := by positivity
    have hwi : (1:ℝ) ≤ (n+4:ℝ)*w i := by
      simpa only [mul_comm] using (div_le_iff₀ hden).mp (hw i)
    have hmul := mul_le_mul_of_nonneg_left hwi (show (0:ℝ) ≤ r+3 by positivity)
    apply (mul_lt_mul_iff_left₀ hden).mp
    nlinarith [hmul]
  have ht : 1/3 ≤ expect n p (fun x => if r+2 < count x then 1 else 0) := by
    rw [expect_tail]
    linarith
  refine ht.trans (sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left
  · by_cases hx : r+2 < count x
    · simp only [if_pos hx,if_pos (count_wins n (r+2) w hp0 (by simpa using hmin) x hx),le_refl]
    · simp only [if_neg hx]
      split <;> norm_num
  · apply prod_nonneg
    intro i _
    split <;> linarith

noncomputable def avg {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, if x i then p else 1-p) * f x

lemma mass_one {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, ∏ i, if x i then p else 1-p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => if b then p else 1-p)]
  simp

lemma restrict {I : Type*} [Fintype I] [DecidableEq I] (P : I → Prop) [DecidablePred P]
    (p : ℝ) (f : ({i // P i} → Bool) → ℝ) :
    avg p (fun x : I → Bool => f (fun i => x i)) = avg p f := by
  unfold avg
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have hprod (y : {i // ¬ P i} → Bool) :
      (∏ i, if e.symm (x,y) i then p else 1-p) =
        (∏ i, if x i then p else 1-p) * (∏ i, if y i then p else 1-p) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;>
      simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hprod]
  have hrest (y : {i // ¬ P i} → Bool) :
      (fun i : {i // P i} => e.symm (x,y) i) = x := by
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hrest]
  rw [← sum_mul, ← mul_sum, mass_one, mul_one]

lemma reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (p : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x : J → Bool => f (x ∘ e)) = avg p f := by
  unfold avg
  let a := e.arrowCongr (Equiv.refl Bool)
  rw [← Equiv.sum_comp a]
  apply sum_congr rfl
  intro x _
  have hx : a x ∘ e = x := by ext i; simp [a]
  dsimp only
  rw [hx]
  congr 1
  rw [← Equiv.prod_comp e]
  apply prod_congr rfl
  intro i _
  simp [a]

lemma embedding_law {n m : ℕ} (e : Fin n ↪ Fin m) (p : ℝ)
    (f : (Fin n → Bool) → ℝ) :
    avg p (fun x : Fin m → Bool => f (x ∘ e)) = avg p f := by
  classical
  let a := Equiv.ofInjective e e.injective
  change avg p (fun x : Fin m → Bool =>
    (fun y : Set.range e → Bool => f (y ∘ a)) (fun i => x i)) = _
  rw [restrict (fun i : Fin m => i ∈ Set.range e) p
    (fun y : Set.range e → Bool => f (y ∘ a))]
  convert! reindex a p f using 1
  congr 1
  exact Subsingleton.elim _ _


theorem bulk_bound (m n : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : Fin n ↪ Fin m) (hn : 212 ≤ n) {p : ℝ} (hp : 1/4 ≤ p) (hp3 : p ≤ 1/3)
    (hmin : ∀ i, 1/(n+4:ℝ) ≤ w (e i)) :
    1/3 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p)*
      (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0) := by
  have h := near_uniform n (fun i => w (e i)) hn hp hp3 hmin
  change 1/3 ≤ avg p (fun x : Fin n → Bool => if p < ∑ i, w (e i)*(if x i then 1 else 0) then 1 else 0) at h
  rw [← embedding_law e p] at h
  refine h.trans (sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left
  · have hs : (∑ i : Fin n, w (e i)*(if x (e i) then 1 else 0)) ≤
        ∑ i : Fin m, w i*(if x i then 1 else 0) := by
      have h := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
        (f := fun i => w i*(if x i then (1:ℝ) else 0)) (by
          intro i _ _
          split <;> simp only [mul_zero,mul_one] <;> first | exact hw i | rfl)
      simpa only [sum_map,Function.Embedding.coeFn_mk] using h
    dsimp only [Function.comp_apply]
    by_cases hx : p < ∑ i : Fin n, w (e i)*(if x (e i) then 1 else 0)
    · simp only [if_pos hx,if_pos (hx.trans_le hs),le_refl]
    · simp only [if_neg hx]
      split <;> norm_num
  · apply prod_nonneg
    intro i _
    split <;> linarith

end BernoulliBinomial

/-!
At integer mean r >= 53, the strict binomial tail beyond r+2 is at least
one third for p <= 1/3. Adding trials at fixed mean decreases the CDF by
the interpolation from our receipt73824. At bias one third, adding three
trials and shifting the cutoff by one decreases the CDF because the three
relevant masses are decreasing. A kernel-decided integer certificate
checks the base n=159, r=53. Finally r=floor(mp) and each weight >=1/(m+4)
ensure that r+3 successes strictly exceed p. No asymptotic approximation
or unverified numerical computation enters the proof.
Credit: @Ico-NLE for the parent reduction.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R13.H1 := by
  intro m n w hw e hn p hp hp3 hmin
  exact BernoulliBinomial.bulk_bound m n w hw e hn hp hp3 hmin
