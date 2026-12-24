import OMAReductions.R_arxiv_2606_30287_R2_H1_R3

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


theorem mass_pos {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < mass n k p := by
  rw [mass_eq]
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  positivity

theorem mass_down_left (n k : ℕ) (hk : k ≤ n) (p : ℝ) :
    (k+1 : ℝ) * mass (n+1) (k+1) p = (n+1 : ℝ) * p * mass n k p := by
  have hc : (n+1 : ℝ) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [mass_eq, Nat.add_sub_add_right, pow_succ]
  linear_combination -(p^k * p * (1-p)^(n-k)) * hc

theorem mass_down_right (n k : ℕ) (hk : k ≤ n) (p : ℝ) :
    ((n+1-k : ℕ) : ℝ) * mass (n+1) k p = (n+1 : ℝ) * (1-p) * mass n k p := by
  have hc : (n.choose k : ℝ) * (n+1) = ((n+1).choose k : ℝ) * (n+1-k : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  simp only [mass_eq]
  rw [show n+1-k = (n-k)+1 by omega, pow_succ]
  rw [show n+1-k = (n-k)+1 by omega] at hc
  linear_combination -(p^k * (1-p)^(n-k) * (1-p)) * hc

theorem central_choose_lower (k : ℕ) (hk : 3 ≤ k) :
    2^k ≤ (2*k).choose (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h : 2 * (2*k).choose (k+1) ≤ (2*(k+1)).choose (k+2) := by
        rw [show 2*(k+1) = (2*k+1)+1 by omega, Nat.choose_succ_succ,
          Nat.choose_succ_succ, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        omega
      simpa only [pow_succ, Nat.mul_comm, Nat.add_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans h

theorem choose_scaled_mono (N n l : ℕ) (hl : l ≤ N) (hn : N ≤ n) :
    N.choose l * n^l ≤ n.choose l * N^l := by
  have h : (∏ i ∈ range l, n * (N-i)) ≤ ∏ i ∈ range l, N * (n-i) := by
    apply Finset.prod_le_prod'
    intro i hi
    have hiN : i ≤ N := by have := mem_range.mp hi; omega
    have hin : i ≤ n := hiN.trans hn
    have h1 := Nat.sub_add_cancel hiN
    have h2 := Nat.sub_add_cancel hin
    nlinarith
  simp only [prod_mul_distrib, prod_const, card_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : l.factorial * (N.choose l * n^l) ≤ l.factorial * (n.choose l * N^l) := by
    nlinarith [h]
  exact le_of_mul_le_mul_left h' (Nat.factorial_pos l)

theorem choose_endpoint_lower (n k : ℕ) (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    (n:ℝ)^k ≤ (n.choose (k+1):ℝ) * (k:ℝ)^k := by
  have h := choose_scaled_mono (2*k) n (k+1) (by omega) hn
  have hc := central_choose_lower k hk
  have hN : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hp := Nat.mul_le_mul_right (n^(k+1)) hc
  have h' : 2^k * n^(k+1) ≤ n.choose (k+1) * (2*k)^(k+1) := hp.trans h
  rw [pow_succ n, pow_succ (2*k), mul_pow] at h'
  have h'' : 2^k * (n^k*n) ≤ 2^k * (n.choose (k+1) * k^k * (2*k)) := by
    nlinarith [h']
  have ht := le_of_mul_le_mul_left h'' (show 0 < 2^k by positivity)
  have hn' : n^k * (2*k) ≤ n^k*n := Nat.mul_le_mul_left _ hn
  have he : n^k ≤ n.choose (k+1) * k^k := by
    exact le_of_mul_le_mul_right (hn'.trans ht) (show 0 < 2*k by omega)
  exact_mod_cast he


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

noncomputable def block (m k d : ℕ) (p : ℝ) : ℝ :=
  (1-p)*tail (m-d) k p + p*tail (m-d) (k-d) p

theorem block_step (m k d : ℕ) (hk : 0 < k) (hd : d < k) (hm : k < m) (p : ℝ) :
    block m k (d+1) p - block m k d p =
      p*(1-p)*(mass (m-d-1) (k-d) p - mass (m-d-1) k p) := by
  have h0 := tail_step (m-d-1) k hk p
  have h1 := tail_step (m-d-1) (k-d) (by omega) p
  rw [show m-d-1+1=m-d by omega] at h0 h1
  have h2 := tail_succ (m-d-1) (k-1) p
  have h3 := tail_succ (m-d-1) (k-d-1) p
  rw [show k-1+1=k by omega] at h2
  rw [show k-d-1+1=k-d by omega] at h3
  simp only [block, show m-(d+1)=m-d-1 by omega, show k-(d+1)=k-d-1 by omega]
  rw [h0,h1]
  linear_combination p*(1-p)*h3 - p*(1-p)*h2

theorem block_one (m k : ℕ) (hk : 0 < k) (hm : k < m) (p : ℝ) :
    block m k 1 p = tail m k p := by
  rw [block, ← tail_step (m-1) k hk, show m-1+1=m by omega]

theorem block_last_lower (m k : ℕ) (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    (k:ℝ)/m ≤ block m k k ((k:ℝ)/m) := by
  let n := m-k
  let p : ℝ := (k:ℝ)/m
  let q : ℝ := 1-p
  have hn : 2*k ≤ n := by dsimp [n]; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; exact (div_lt_one hm0).mpr (by exact_mod_cast (show k < m by omega))
  have hq : 0 < q := by dsimp [q]; linarith
  have hncast : (n:ℝ) = m-k := by dsimp [n]; rw [Nat.cast_sub (by omega)]
  have hratio : (n:ℝ)*p = k*q := by dsimp [p,q]; field_simp; nlinarith [hncast]
  have hc := choose_endpoint_lower n k hk hn
  have hc' : q^k ≤ (n.choose (k+1):ℝ)*p^k := by
    have h := mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le k)
    have he : (n:ℝ)^k*p^k = (k:ℝ)^k*q^k := by rw [← mul_pow, hratio, mul_pow]
    rw [he] at h
    apply le_of_mul_le_mul_left (a := (k:ℝ)^k) _ (by positivity)
    nlinarith [h]
  have hmass : p*q^n ≤ q*mass n (k+1) p := by
    have h := mul_le_mul_of_nonneg_right hc' (show 0 ≤ p*q^(n-k) by positivity)
    have he : q^n = q^k*q^(n-k) := by rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ n)]
    have he' : q^(n-k) = q*q^(n-(k+1)) := by rw [← pow_succ', show n-(k+1)+1=n-k by omega]
    rw [he'] at h
    rw [mass_eq, pow_succ, ← show q = 1-p from rfl, he, he']
    nlinarith [h]
  have ht := mul_le_mul_of_nonneg_left (tail_ge_mass n k (by omega) hp.le hp1.le) hq.le
  have hb : block m k k p = q*tail n k p + p*(1-q^n) := by
    simp [block, tail, n, q, cdf_succ, cdf_zero, mass_zero]
  change p ≤ block m k k p
  rw [hb]
  nlinarith [hmass,ht]

noncomputable def ratio (m k d : ℕ) (p : ℝ) : ℝ :=
  mass (m-d-1) (k-d) p / mass (m-d-1) k p

theorem ratio_step (m k d : ℕ) (hd : d < k) (hm : 2*k+1 ≤ m)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hc : ((k-d:ℕ):ℝ)*(1-p) ≤ ((m-d-1-k:ℕ):ℝ)*p) :
    ratio m k (d+1) p ≤ ratio m k d p := by
  let n := m-d-2
  have hnk : k ≤ n := by dsimp [n]; omega
  have he : n+1=m-d-1 := by dsimp [n]; omega
  have he' : m-(d+1)-1=n := by dsimp [n]; omega
  have ha := mass_down_left n (k-d-1) (by omega) p
  rw [show k-d-1+1=k-d by omega, he] at ha
  have hb := mass_down_right n k hnk p
  rw [he] at hb
  have hcast : ((k-d:ℕ):ℝ) = (k-d-1:ℕ)+1 := by
    exact_mod_cast (show k-d=(k-d-1)+1 by omega)
  rw [← hcast] at ha
  have hA := mass_pos (show k-d ≤ m-d-1 by omega) hp hp1
  have hB := mass_pos (show k ≤ m-d-1 by omega) hp hp1
  have hB' := mass_pos hnk hp hp1
  have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hA.le hB.le)
  have hnpos : (0:ℝ) < (m-d-1:ℕ) := by exact_mod_cast (show 0 < m-d-1 by omega)
  have hc' : (n:ℝ)+1 = (m-d-1:ℕ) := by exact_mod_cast he
  rw [hc'] at ha hb
  simp only [ratio, he', show k-(d+1)=k-d-1 by omega]
  apply (div_le_div_iff₀ hB' hB).mpr
  apply le_of_mul_le_mul_left (a := (m-d-1:ℕ)*p*(1-p)) _ (by positivity)
  calc
    _ = ((k-d:ℕ):ℝ)*(1-p)*
        (mass (m-d-1) (k-d) p * mass (m-d-1) k p) := by
      linear_combination -(1-p)*mass (m-d-1) k p * ha
    _ ≤ ((m-d-1-k:ℕ):ℝ)*p*
        (mass (m-d-1) (k-d) p * mass (m-d-1) k p) := by nlinarith [hh]
    _ = _ := by linear_combination p*mass (m-d-1) (k-d) p * hb

theorem ratio_antitone (m k : ℕ) (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    AntitoneOn (fun d => ratio m k d ((k:ℝ)/m)) (Set.Icc 1 k) := by
  apply antitoneOn_of_succ_le (Set.ordConnected_Icc)
  intro d _ hd hd'
  have hd0 : 1 ≤ d := hd.1
  have hdk : d < k := by simpa using hd'.2
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply ratio_step m k d hdk (by omega) (by positivity)
    ((div_lt_one hm0).mpr (by exact_mod_cast (show k < m by omega)))
  have hdc : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hmc : (3:ℝ)*k ≤ m := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega : d ≤ k), Nat.cast_sub (by omega : k ≤ m-d-1),
    Nat.cast_sub (by omega : 1 ≤ m-d), Nat.cast_sub (by omega : d ≤ m), Nat.cast_one]
  apply (mul_le_mul_iff_left₀ hm0).mp
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hdc) (show (0:ℝ) ≤ m-2*k by nlinarith)]

theorem block_min_endpoints (m k d : ℕ) (hk : 3 ≤ k) (hm : 3*k ≤ m)
    (hd : 1 ≤ d) (hdk : d ≤ k) :
    min (block m k 1 ((k:ℝ)/m)) (block m k k ((k:ℝ)/m)) ≤
      block m k d ((k:ℝ)/m) := by
  let p : ℝ := (k:ℝ)/m
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]; exact (div_lt_one hm0).mpr (by exact_mod_cast (show k < m by omega))
  have ha := ratio_antitone m k hk hm
  by_cases hr : 1 ≤ ratio m k d p
  · have hs : MonotoneOn (fun i => block m k i p) (Set.Icc 1 d) := by
      apply monotoneOn_of_le_succ Set.ordConnected_Icc
      intro i _ hi hi'
      simp only [Order.succ_eq_add_one] at hi'
      have hik : i < k := by have := hi'.2; omega
      have hr' : 1 ≤ ratio m k i p := hr.trans (ha ⟨hi.1,by omega⟩ ⟨hd,hdk⟩ hi.2)
      have hB := mass_pos (show k ≤ m-i-1 by omega) hp hp1
      have hmass : mass (m-i-1) k p ≤ mass (m-i-1) (k-i) p := by
        exact (one_le_div hB).mp hr'
      have hstep := block_step m k i (by omega) hik (by omega) p
      have hpos := mul_nonneg (show 0 ≤ p*(1-p) by positivity) (sub_nonneg.mpr hmass)
      change block m k i p ≤ block m k (i+1) p
      linarith
    exact (min_le_left _ _).trans (hs ⟨le_rfl,hd⟩ ⟨hd,le_rfl⟩ hd)
  · have hr' : ratio m k d p ≤ 1 := le_of_lt (lt_of_not_ge hr)
    have hs : AntitoneOn (fun i => block m k i p) (Set.Icc d k) := by
      apply antitoneOn_of_succ_le Set.ordConnected_Icc
      intro i _ hi hi'
      simp only [Order.succ_eq_add_one] at hi'
      have hik : i < k := by have := hi'.2; omega
      have hi0 : 1 ≤ i := hd.trans hi.1
      have hr'' : ratio m k i p ≤ 1 := (ha ⟨hd,hdk⟩ ⟨hi0,hi.2⟩ hi.1).trans hr'
      have hB := mass_pos (show k ≤ m-i-1 by omega) hp hp1
      have hmass : mass (m-i-1) (k-i) p ≤ mass (m-i-1) k p := by
        exact (div_le_one hB).mp hr''
      have hstep := block_step m k i (by omega) hik (by omega) p
      have hpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p*(1-p) by positivity)
        (sub_nonpos.mpr hmass)
      change block m k (i+1) p ≤ block m k i p
      linarith
    exact (min_le_right _ _).trans (hs ⟨le_rfl,hdk⟩ ⟨hdk,le_rfl⟩ hdk)

theorem block_mean_lower (m k d : ℕ) (hk : 3 ≤ k) (hm : 3*k ≤ m)
    (hd : 1 ≤ d) (hdk : d ≤ k) :
    (k:ℝ)/m ≤ block m k d ((k:ℝ)/m) := by
  apply le_trans _ (block_min_endpoints m k d hk hm hd hdk)
  apply le_min
  · rw [block_one m k (by omega) (by omega), tail]
    have h := cdf_mean_bound k m hk hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hp : (k:ℝ)/m ≤ 1/3 := by
      apply (div_le_iff₀ hm0).mpr
      have : (3:ℝ)*k ≤ m := by exact_mod_cast hm
      linarith
    linarith
  · exact block_last_lower m k hk hm

theorem tail_sum (n k : ℕ) (hk : k ≤ n) (p : ℝ) :
    tail n k p = ∑ j ∈ Ico (k+1) (n+1), mass n j p := by
  have h := Finset.sum_range_add_sum_Ico (fun j => mass n j p) (Nat.add_le_add_right hk 1)
  have hc (a : ℕ) : ∑ j ∈ range a, mass n j p = cdf n a p := by
    simp [mass, cdf, eval_finsetSum]
  rw [hc, hc, cdf_full] at h
  dsimp [tail]
  linarith

theorem tail_mono (n k : ℕ) : MonotoneOn (tail n k) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have h := cdf_antitone n k hp hq hpq
  dsimp [tail]
  linarith

theorem scaled_mass_mono (n j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) :
    MonotoneOn (fun p : ℝ => (1-p)/p*mass n j p)
      {p : ℝ | 0 < p ∧ p < 1 ∧ (n:ℝ)*p ≤ j-1} := by
  let F : ℝ → ℝ := fun p => (n.choose j:ℝ)*p^(j-1)*(1-p)^(n-j+1)
  have he {p : ℝ} (hp : p ≠ 0) : (1-p)/p*mass n j p = F p := by
    dsimp [F]
    rw [mass_eq, show j=(j-1)+1 by omega, pow_succ]
    rw [show n-(j-1+1)+1=n-j+1 by omega, pow_succ]
    field_simp
    rw [show j-1+1=j by omega]
  have hd (p : ℝ) : HasDerivAt F
      ((n.choose j:ℝ)*p^(j-2)*(1-p)^(n-j)*((j-1:ℕ)*(1-p)-(n-j+1:ℕ)*p)) p := by
    have h := (((hasDerivAt_id p).pow (j-1)).const_mul (n.choose j:ℝ)).mul
      (((hasDerivAt_id p).const_sub 1).pow (n-j+1))
    convert! h using 1 <;> try rfl
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    simp only [show j-1-1=j-2 by omega, Nat.add_sub_cancel]
    rw [show j-1=(j-2)+1 by omega, pow_succ, pow_succ]
    ring
  intro a ha b hb hab
  dsimp only
  rw [he ha.1.ne', he hb.1.ne']
  have hmono : MonotoneOn F (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun p _ => (hd p).continuousAt.continuousWithinAt)
      (fun p _ => (hd p).differentiableAt.differentiableWithinAt)
    intro p hp
    have hp' : p ∈ Set.Icc a b := interior_subset hp
    have hp0 : 0 ≤ p := le_trans ha.1.le hp'.1
    have hp1 : p ≤ 1 := hp'.2.trans hb.2.1.le
    have hnp : (n:ℝ)*p ≤ j-1 := (mul_le_mul_of_nonneg_left hp'.2 (Nat.cast_nonneg n)).trans hb.2.2
    have hc : (0:ℝ) ≤ (j-1:ℕ)*(1-p)-(n-j+1:ℕ)*p := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add,
        Nat.cast_sub hjn, Nat.cast_one]
      nlinarith
    rw [(hd p).deriv]
    positivity
  exact hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem scaled_tail_mono (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    MonotoneOn (fun p : ℝ => (1-p)/p*tail n k p)
      {p : ℝ | 0 < p ∧ p < 1 ∧ (n:ℝ)*p ≤ k} := by
  intro p hp q hq hpq
  dsimp only
  rw [tail_sum n k hkn, tail_sum n k hkn, mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_Ico.mp hj
  have hkj : (k:ℝ) ≤ j-1 := by
    have h : (k:ℝ)+1 ≤ j := by exact_mod_cast hj'.1
    linarith
  exact scaled_mass_mono n j (by omega) (by omega)
    ⟨hp.1,hp.2.1,hp.2.2.trans hkj⟩ ⟨hq.1,hq.2.1,hq.2.2.trans hkj⟩ hpq

theorem block_bias_lower (n k d : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ k)
    {p : ℝ} (hp : 0 < p) (hp3 : p ≤ 1/3) (hmean : (k:ℝ) ≤ (n+d)*p) :
    p ≤ (1-p)*tail n k p + p*tail n (k-d) p := by
  have hmd : 3*k ≤ n+d := by
    have h := mul_le_mul_of_nonneg_left hp3 (show (0:ℝ) ≤ n+d by positivity)
    exact_mod_cast (show (3:ℝ)*k ≤ n+d by nlinarith)
  have hkn : k ≤ n := by omega
  have hm0 : (0:ℝ) < n+d := by exact_mod_cast (show 0 < n+d by omega)
  have hp1 : p < 1 := by linarith
  let p0 : ℝ := (k:ℝ)/(n+d)
  have hp0 : 0 < p0 := by dsimp [p0]; positivity
  have hp0p : p0 ≤ p := by dsimp [p0]; exact (div_le_iff₀ hm0).mpr (by nlinarith)
  have hp01 : p0 < 1 := hp0p.trans_lt hp1
  have hbase := block_mean_lower (n+d) k d hk hmd hd hdk
  simp only [block, Nat.add_sub_cancel, Nat.cast_add] at hbase
  change p0 ≤ (1-p0)*tail n k p0 + p0*tail n (k-d) p0 at hbase
  by_cases hn : (n:ℝ)*p ≤ k
  · have hnp0 : (n:ℝ)*p0 ≤ k := (mul_le_mul_of_nonneg_left hp0p (Nat.cast_nonneg n)).trans hn
    have h1 := scaled_tail_mono n k (by omega) hkn ⟨hp0,hp01,hnp0⟩ ⟨hp,hp1,hn⟩ hp0p
    have h2 := tail_mono n (k-d) ⟨hp0.le,hp01.le⟩ ⟨hp.le,hp1.le⟩ hp0p
    have h0 : 1 ≤ (1-p0)/p0*tail n k p0 + tail n (k-d) p0 := by
      apply le_of_mul_le_mul_left (a := p0) _ hp0
      convert! hbase using 1 <;> field_simp <;> ring
    have h : 1 ≤ (1-p)/p*tail n k p + tail n (k-d) p := by linarith
    have hh := mul_le_mul_of_nonneg_left h hp.le
    field_simp at hh
    nlinarith [hh]
  · have hb := cdf_bound n k hk hp.le hp3 (le_of_lt (lt_of_not_ge hn))
    have hcdf := cdf_mono_index n (show k-d+1 ≤ k+1 by omega) hp.le hp1.le
    have ht : tail n k p ≤ tail n (k-d) p := by dsimp [tail]; linarith
    have hm := mul_le_mul_of_nonneg_left ht hp.le
    dsimp [tail] at *
    nlinarith [hm]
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


theorem tail_trials_mono (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Monotone (fun n => tail n k p) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := cdf_step n k p
  rw [cdf_succ n k] at h
  have hm := mul_nonneg hp (mass_nonneg hp hp1 n k)
  dsimp [tail]
  rw [cdf_succ n k]
  nlinarith [h]

theorem small_tail_mono (n : ℕ) (hn : n=7 ∨ n=8) :
    MonotoneOn (fun p => tail n 2 p - p) (Set.Icc (1/4:ℝ) (1/3)) := by
  have hd (p : ℝ) : HasDerivAt (fun p => tail n 2 p-p)
      ((n:ℝ)*mass (n-1) 2 p-1) p := by
    convert! ((cdf_hasDerivAt n 2 p).const_sub 1).sub (hasDerivAt_id p) using 1 <;>
      first | rfl | ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun p _ => (hd p).continuousAt.continuousWithinAt)
    (fun p _ => (hd p).differentiableAt.differentiableWithinAt)
  intro p hp
  have hp' : p ∈ Set.Icc (1/4:ℝ) (1/3) := interior_subset hp
  have hp2 : (1/16:ℝ) ≤ p^2 := by nlinarith [hp'.1, sq_nonneg (p-1/4)]
  have hq : (2/3:ℝ) ≤ 1-p := by linarith [hp'.2]
  rw [(hd p).deriv, mass_eq]
  rcases hn with rfl | rfl
  · have hq4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hq 4
    have hmul := mul_le_mul hp2 hq4 (by norm_num) (by positivity)
    norm_num [Nat.choose] at hq4 hmul ⊢
    nlinarith [hmul]
  · have hq5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hq 5
    have hmul := mul_le_mul hp2 hq5 (by norm_num) (by positivity)
    norm_num [Nat.choose] at hq5 hmul ⊢
    nlinarith [hmul]

theorem tail_two_lower (n : ℕ) (hn : 7 ≤ n) {p : ℝ} (hp : 1/4 ≤ p)
    (hp3 : p ≤ 1/3) (hmean : 2 ≤ (n:ℝ)*p) : p ≤ tail n 2 p := by
  by_cases hn7 : n=7
  · subst n
    have hp7 : (2/7:ℝ) ≤ p := by norm_num at hmean; linarith
    have h := small_tail_mono 7 (Or.inl rfl) ⟨by norm_num,by norm_num⟩ ⟨hp,hp3⟩ hp7
    have hb : (0:ℝ) ≤ tail 7 2 (2/7) - 2/7 := by
      norm_num [tail,cdf,bernsteinPolynomial,sum_range_succ,Nat.choose]
    linarith
  · have h := small_tail_mono 8 (Or.inr rfl) ⟨le_rfl,by norm_num⟩ ⟨hp,hp3⟩ hp
    have hb : (0:ℝ) ≤ tail 8 2 (1/4) - 1/4 := by
      norm_num [tail,cdf,bernsteinPolynomial,sum_range_succ,Nat.choose]
    have hm := tail_trials_mono 2 (show 0 ≤ p by linarith) (show p ≤ 1 by linarith)
      (show 8 ≤ n by omega)
    linarith

theorem block_bias_between (n k d : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    {p0 p : ℝ} (hp0 : 0 < p0) (hpp : p0 ≤ p) (hp1 : p < 1)
    (hn : (n:ℝ)*p ≤ k)
    (hbase : p0 ≤ (1-p0)*tail n k p0+p0*tail n (k-d) p0) :
    p ≤ (1-p)*tail n k p+p*tail n (k-d) p := by
  have hp : 0 < p := hp0.trans_le hpp
  have hp01 : p0 < 1 := hpp.trans_lt hp1
  have hnp0 : (n:ℝ)*p0 ≤ k := (mul_le_mul_of_nonneg_left hpp (Nat.cast_nonneg n)).trans hn
  have h1 := scaled_tail_mono n k hk hkn ⟨hp0,hp01,hnp0⟩ ⟨hp,hp1,hn⟩ hpp
  have h2 := tail_mono n (k-d) ⟨hp0.le,hp01.le⟩ ⟨hp.le,hp1.le⟩ hpp
  have h0 : 1 ≤ (1-p0)/p0*tail n k p0 + tail n (k-d) p0 := by
    apply le_of_mul_le_mul_left (a := p0) _ hp0
    convert! hbase using 1 <;> field_simp <;> ring
  have h : 1 ≤ (1-p)/p*tail n k p + tail n (k-d) p := by linarith
  have hh := mul_le_mul_of_nonneg_left h hp.le
  field_simp at hh
  nlinarith [hh]

theorem block_bias_two (n d : ℕ) (hd : 1 ≤ d) (hd2 : d ≤ 2)
    {p : ℝ} (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hm : 2 ≤ ((n:ℝ)+d)*p) :
    p ≤ (1-p)*tail n 2 p + p*tail n (2-d) p := by
  have hm7 : 7 ≤ n+d := by
    have hpos : (0:ℝ) < n+d := by nlinarith [show (0:ℝ) ≤ n+d by positivity]
    have h := mul_lt_mul_of_pos_left hp3 hpos
    have : (6:ℝ) < n+d := by linarith
    exact_mod_cast this
  have hn : 5 ≤ n := by omega
  rcases (show d=1 ∨ d=2 by omega) with rfl | rfl
  · have hb := tail_two_lower (n+1) (by omega) hp hp3.le (by simpa using hm)
    rw [tail_step n 2 (by omega)] at hb
    exact hb
  · simp only [Nat.sub_self]
    by_cases hn5 : n=5
    · subst n
      have hpp : (2/7:ℝ) ≤ p := by norm_num at hm; linarith
      have hb : (2/7:ℝ) ≤ (1-2/7)*tail 5 2 (2/7)+(2/7)*tail 5 0 (2/7) := by
        norm_num [tail,cdf,bernsteinPolynomial,sum_range_succ,Nat.choose]
      exact block_bias_between 5 2 2 (by omega) (by omega) (by norm_num) hpp (by linarith)
        (by norm_num; linarith) hb
    · have hb : (1/4:ℝ) ≤ (1-1/4)*tail 6 2 (1/4)+(1/4)*tail 6 0 (1/4) := by
        norm_num [tail,cdf,bernsteinPolynomial,sum_range_succ,Nat.choose]
      have h := block_bias_between 6 2 2 (by omega) (by omega) (by norm_num) hp (by linarith)
        (by norm_num; linarith) hb
      have h2 := tail_trials_mono 2 (show 0 ≤ p by linarith) (show p ≤ 1 by linarith) (show 6≤n by omega)
      have h0 := tail_trials_mono 0 (show 0 ≤ p by linarith) (show p ≤ 1 by linarith) (show 6≤n by omega)
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by linarith))
        (mul_le_mul_of_nonneg_left h0 (by linarith)))

theorem block_bias_lower_extended (n k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ k)
    {p : ℝ} (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hm : (k:ℝ) ≤ (n+d)*p) :
    p ≤ (1-p)*tail n k p + p*tail n (k-d) p := by
  by_cases hk3 : 3 ≤ k
  · exact block_bias_lower n k d hk3 hd hdk (by linarith) hp3.le hm
  · obtain rfl : k=2 := by omega
    exact block_bias_two n d hd hdk hp hp3 (by simpa using hm)

theorem tail_one_lower (n : ℕ) (hn : 4 ≤ n) {p : ℝ} (hp : 1/4 ≤ p) (hp3 : p ≤ 1/3) :
    p ≤ tail n 1 p := by
  have hd (q : ℝ) : HasDerivAt (fun q => tail 4 1 q-q) (12*q*(1-q)^2-1) q := by
    convert! ((cdf_hasDerivAt 4 1 q).const_sub 1).sub (hasDerivAt_id q) using 1 <;> try rfl
    norm_num [mass_eq,Nat.choose]
    ring
  have hmono : MonotoneOn (fun q => tail 4 1 q-q) (Set.Icc (1/4:ℝ) (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun q _ => (hd q).continuousAt.continuousWithinAt)
      (fun q _ => (hd q).differentiableAt.differentiableWithinAt)
    intro q hq
    have hq' : q ∈ Set.Icc (1/4:ℝ) (1/3) := interior_subset hq
    have hq2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) (show 2/3 ≤ 1-q by linarith [hq'.2]) 2
    have hmul := mul_le_mul hq'.1 hq2 (by norm_num) (by linarith [hq'.1])
    rw [(hd q).deriv]
    norm_num at hmul
    nlinarith [hmul]
  have h := hmono ⟨le_rfl,by norm_num⟩ ⟨hp,hp3⟩ hp
  have hb : (0:ℝ) ≤ tail 4 1 (1/4)-1/4 := by
    norm_num [tail,cdf,bernsteinPolynomial,sum_range_succ,Nat.choose]
  have hm := tail_trials_mono 1 (show 0≤p by linarith) (show p≤1 by linarith) hn
  linarith

noncomputable def mixture (n : ℕ) (a b p : ℝ) : ℝ :=
  (1-p)*expect n p (fun x => if p < a*(count x:ℝ) then 1 else 0) +
    p*expect n p (fun x => if p < a*(count x:ℝ)+b then 1 else 0)

theorem expect_tail_lower (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Prop) [DecidablePred f]
    (hf : ∀ x, k < count x → f x) :
    tail n k p ≤ expect n p (fun x => if f x then 1 else 0) := by
  rw [tail, ← expect_tail]
  unfold expect
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · by_cases hx : k < count x
    · simp [hx,hf x hx]
    · simp only [if_neg hx]; split <;> norm_num
  · apply prod_nonneg
    intro i _
    split <;> linarith

theorem mixture_lower (n k l : ℕ) (a b : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : ∀ j : ℕ, k < j → p < a*j)
    (h1 : ∀ j : ℕ, l < j → p < a*j+b) :
    (1-p)*tail n k p + p*tail n l p ≤ mixture n a b p := by
  have h0' := expect_tail_lower n k hp hp1 (fun x => p < a*(count x:ℝ))
    (fun x hx => h0 (count x) hx)
  have h1' := expect_tail_lower n l hp hp1 (fun x => p < a*(count x:ℝ)+b)
    (fun x hx => h1 (count x) hx)
  exact add_le_add (mul_le_mul_of_nonneg_left h0' (by linarith))
    (mul_le_mul_of_nonneg_left h1' hp)

theorem scalar_without (n r : ℕ) (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : (n:ℝ)*a+b=1) (hp : 1/4 ≤ p) (hp3 : p < 1/3)
    (hbp : b < p) (hr : 2 ≤ r) (he : p=(r:ℝ)*a) :
    p ≤ mixture n a b p := by
  let d := ⌈b/a⌉₊
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (div_pos hb ha)
  have hdr : d ≤ r := Nat.ceil_le.mpr ((div_le_iff₀ ha).mpr (by nlinarith))
  have hda : b ≤ (d:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil (b/a))
  have hda' : (d:ℝ)*a < b+a := by
    have h := (mul_lt_mul_iff_left₀ ha).mpr (Nat.ceil_lt_add_one (div_nonneg hb.le ha.le))
    dsimp [d]
    field_simp at h
    nlinarith [h]
  have hm : (r:ℝ) ≤ (n+d)*p := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ ((n:ℝ)+d)*a by nlinarith)
      (Nat.cast_nonneg r)
    rw [he]
    nlinarith [h]
  refine (block_bias_lower_extended n r d hr hd hdr hp hp3 hm).trans ?_
  apply mixture_lower n r (r-d) a b (by linarith) (by linarith)
  · intro j hj
    have hj' : (r:ℝ) < j := by exact_mod_cast hj
    nlinarith
  · intro j hj
    have hj' : ((r-d:ℕ):ℝ)+1 ≤ j := by exact_mod_cast hj
    rw [Nat.cast_sub hdr] at hj'
    nlinarith [mul_le_mul_of_nonneg_left hj' ha.le]

theorem scalar_with_heavy (n r : ℕ) (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : (n:ℝ)*a+b=1) (hp : 1/4 ≤ p) (hp3 : p < 1/3)
    (hr : 1 ≤ r) (hrn : r ≤ n) (he : p=(r:ℝ)*a+b) (hab : a ≤ b) :
    p ≤ mixture n a b p := by
  let d := ⌊b/a⌋₊
  have hd : 1 ≤ d := (Nat.one_le_floor_iff _).mpr ((one_le_div ha).mpr hab)
  have hda : (d:ℝ)*a ≤ b := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hb.le ha.le))
  have hda' : b < ((d:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (b/a))
  have hm : ((r+d:ℕ):ℝ) ≤ (n+d)*p := by
    have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
    have h := mul_nonneg (sub_nonneg.mpr hrn') (sub_nonneg.mpr hda)
    have heq : ((n:ℝ)+d)*p-((r:ℝ)+d) = ((n:ℝ)-r)*(b-(d:ℝ)*a) := by
      rw [he]
      nlinarith [hs]
    push_cast
    linarith
  have hh := block_bias_lower_extended n (r+d) d (by omega) hd (by omega) hp hp3 hm
  rw [Nat.add_sub_cancel] at hh
  refine hh.trans ?_
  apply mixture_lower n (r+d) r a b (by linarith) (by linarith)
  · intro j hj
    have hj' : (r:ℝ)+d+1 ≤ j := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left hj' ha.le]
  · intro j hj
    have hj' : (r:ℝ) < j := by exact_mod_cast hj
    nlinarith

theorem scalar_with_light (n r : ℕ) (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : (n:ℝ)*a+b=1) (hp : 1/4 ≤ p) (hp3 : p < 1/3)
    (hr : 1 ≤ r) (hrn : r ≤ n) (he : p=(r:ℝ)*a+b) (hab : b < a) :
    p ≤ mixture n a b p := by
  have hmean : (r:ℝ) ≤ (n:ℝ)*p := by
    have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
    have h := mul_nonneg (sub_nonneg.mpr hrn') hb.le
    rw [he]
    nlinarith [hs]
  have htail : p ≤ tail n r p := by
    by_cases hr3 : 3 ≤ r
    · have h := cdf_bound n r hr3 (by linarith) hp3.le hmean
      dsimp [tail]; linarith
    · by_cases hr2 : r=2
      · subst r
        have hn : 7 ≤ n := by
          have h := mul_lt_mul_of_pos_left hp3 (show (0:ℝ) < n by exact_mod_cast (show 0<n by omega))
          norm_num at hmean
          have hn' : (6:ℝ) < n := by linarith
          exact_mod_cast hn'
        exact tail_two_lower n hn hp hp3.le (by simpa using hmean)
      · obtain rfl : r=1 := by omega
        have hn : 4 ≤ n := by
          have h := mul_lt_mul_of_pos_left hp3 (show (0:ℝ) < n by exact_mod_cast (show 0<n by omega))
          norm_num at hmean
          have hn' : (3:ℝ) < n := by linarith
          exact_mod_cast hn'
        exact tail_one_lower n hn hp hp3.le
  have hmix : tail n r p ≤ mixture n a b p := by
    have h := mixture_lower n r r a b (show 0 ≤ p by linarith) (show p ≤ 1 by linarith)
      (by intro j hj; have hj' : (r:ℝ)+1 ≤ j := by exact_mod_cast hj
          nlinarith [mul_le_mul_of_nonneg_left hj' ha.le])
      (by intro j hj; have hj' : (r:ℝ) < j := by exact_mod_cast hj
          nlinarith)
    nlinarith [h]
  exact htail.trans hmix

theorem expect_split_at {n : ℕ} (i : Fin (n+1)) (p : ℝ)
    (f : (Fin (n+1) → Bool) → ℝ) :
    expect (n+1) p f = (1-p)*expect n p (fun x => f (i.insertNth false x)) +
      p*expect n p (fun x => f (i.insertNth true x)) := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fintype.sum_bool, Finset.mul_sum, mul_assoc,
    Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

theorem weight_insert {n : ℕ} (w : Fin (n+1) → ℝ) (i : Fin (n+1)) (a : ℝ)
    (hw : ∀ j, j ≠ i → w j=a) (v : Bool) (x : Fin n → Bool) :
    (∑ j, w j*(if i.insertNth (α := fun _ => Bool) v x j then 1 else 0)) =
      w i*(if v then 1 else 0)+a*(count x:ℝ) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  congr 1
  rw [count, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [hw _ (Fin.succAbove_ne i j)]
  cases x j <;> simp

theorem weighted_eq_mixture {n : ℕ} (w : Fin (n+1) → ℝ) (i : Fin (n+1)) (a p : ℝ)
    (hw : ∀ j, j ≠ i → w j=a) :
    (∑ x : Fin (n+1) → Bool, (∏ j, if x j then p else 1-p)*
      (if p < ∑ j, w j*(if x j then 1 else 0) then 1 else 0)) = mixture n a (w i) p := by
  change expect (n+1) p _ = _
  rw [expect_split_at i]
  simp only [weight_insert w i a hw, Bool.false_eq_true, if_false, if_true, mul_zero, mul_one,
    zero_add, mixture, add_comm (w i)]

theorem one_exception {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j=1)
    (S : Finset (Fin m)) (hp : 1/4 < ∑ j ∈ S, w j) (hp3 : (∑ j ∈ S, w j) < 1/3)
    (hsmall : ∀ j, w j < ∑ j ∈ S, w j) (hcard : 2 ≤ S.card)
    (hex : ∃ i : Fin m, ∃ a : ℝ, 0 < a ∧ ∀ j, j ≠ i → w j=a) :
    (∑ j ∈ S, w j) ≤ ∑ x : Fin m → Bool, (∏ j, if x j then (∑ j ∈ S, w j) else 1-(∑ j ∈ S, w j))*
      (if (∑ j ∈ S, w j) < ∑ j, w j*(if x j then 1 else 0) then 1 else 0) := by
  classical
  obtain ⟨i,a,ha,heq⟩ := hex
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let p : ℝ := ∑ j ∈ S, w j
    have htotal : (n:ℝ)*a+w i=1 := by
      rw [Fin.sum_univ_succAbove _ i] at hs
      have hsum : ∑ j : Fin n, w (i.succAbove j) = (n:ℝ)*a := by
        simp only [heq _ (Fin.succAbove_ne i _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum] at hs
      linarith
    change p ≤ _
    rw [weighted_eq_mixture w i a p heq]
    by_cases hi : i ∈ S
    · let T := S.erase i
      let r := T.card
      have hr : 1 ≤ r := by
        have h := Finset.card_erase_of_mem hi
        dsimp [r,T]
        omega
      have hrn : r ≤ n := by
        have hsub : T ⊆ (Finset.univ : Finset (Fin (n+1))).erase i := by
          intro j hj
          exact mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ j⟩
        have h := card_le_card hsub
        simpa [r, card_erase_of_mem (mem_univ i)] using h
      have he : p=(r:ℝ)*a+w i := by
        have h := sum_erase_add S w hi
        have he : ∑ j ∈ T, w j = (r:ℝ)*a := by
          calc
            _ = ∑ _j ∈ T, a := sum_congr rfl (fun j hj => heq j (mem_erase.mp hj).1)
            _ = _ := by simp [r]
        change (∑ j ∈ T, w j)+w i=p at h
        rw [he] at h
        exact h.symm
      by_cases hab : a ≤ w i
      · exact scalar_with_heavy n r a (w i) p ha (hw i) htotal hp.le
          hp3 hr hrn he hab
      · exact scalar_with_light n r a (w i) p ha (hw i) htotal hp.le hp3 hr hrn he
          (lt_of_not_ge hab)
    · have he : p=(S.card:ℝ)*a := by
        dsimp [p]
        calc
          _ = ∑ _j ∈ S, a := sum_congr rfl (fun j hj => heq j (by intro h; subst j; contradiction))
          _ = _ := by simp
      exact scalar_without n S.card a (w i) p ha (hw i) htotal hp.le
        hp3 (hsmall i) hcard he

end BernoulliBinomial

/-!
At integer bias k/m, grouping d unit weights into one Bernoulli coordinate
gives a sequence whose increments have a decreasing ratio of two binomial
masses. Its minimum is therefore attained at d=1 or d=k. The former follows
from the binomial mean bound; a coefficient product estimate handles the latter.
The normalized tail is monotone as the bias increases until the ordinary
binomial mean reaches k. Rounding the exceptional weight then handles both
critical-subset configurations. Two small binomial estimates cover the
remaining cases of a lighter exceptional coordinate and one or two ordinary
weights. Integer threshold two is verified using the five- and six-trial
endpoint polynomials and the same normalized-tail monotonicity.
Credit: @Ico-NLE for the parent reduction and independent stronger non-Lean
results; the reused binomial mean estimate is our proof receipt73824, and
the one-exception argument for larger critical subsets is our receipt76060.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H1_R3.H1 := by
  intro m w hw hs S
  dsimp only
  intro hp hp3 hsmall hcard hex
  exact BernoulliBinomial.one_exception w hw hs S hp hp3 hsmall hcard hex
