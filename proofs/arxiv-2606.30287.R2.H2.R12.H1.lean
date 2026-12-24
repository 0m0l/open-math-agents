import OMAReductions.R_arxiv_2606_30287_R2_H2_R12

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


theorem pair_coefficient {N u v p : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hp2 : p ≤ 1/2) (hmean : u+v ≤ 2*N*p) :
    u*v*(1-p)^2 ≤ (N-u)*(N-v)*p^2 := by
  have hp' : 0 ≤ 1-2*p := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hmean)
    (show 0 ≤ 2*N*p+(1-2*p)*(u+v) by positivity)
  have h2 := mul_nonneg (show 0 ≤ 1-2*p by linarith) (sq_nonneg (v-u))
  nlinarith [h1,h2]

theorem mass_reflect (n a d : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hbound : a+d ≤ n) (hmean : (2*a+d+1:ℕ) ≤ 2*(n+1:ℝ)*p) :
    mass n a p ≤ mass n (a+d) p := by
  have hq : 0 < 1-p := by linarith
  induction d using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one =>
    have h := mass_ratio n a (by omega) p
    have hmean' : (a+1:ℝ) ≤ (n+1:ℝ)*p := by
      push_cast at hmean
      linarith
    have hc : (a+1:ℝ)*(1-p) ≤ ((n-a:ℕ):ℝ)*p := by
      rw [Nat.cast_sub (by omega : a ≤ n)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hc (mass_nonneg hp.le (by linarith) n a)
    apply le_of_mul_le_mul_left (a := (a+1:ℝ)*(1-p)) _ (by positivity)
    nlinarith [h,hmul]
  | more d ih ih' =>
    have hinner := ih (a+1) (by omega) (by
      convert! hmean using 1 <;> congr 1 <;> omega)
    have hleft := mass_ratio n a (by omega) p
    have hright := mass_ratio n (a+d+1) (by omega) p
    have hc := pair_coefficient (N := (n+1:ℝ)) (u := (a+1:ℝ)) (v := (a+d+2:ℝ))
      (by positivity) (by positivity) (by positivity) hp.le hp2 (by push_cast at hmean; nlinarith)
    have hn0 : (0:ℝ) < (n-a:ℕ) := by exact_mod_cast (show 0<n-a by omega)
    have hn1 : (0:ℝ) < (n-(a+d+1):ℕ) := by exact_mod_cast (show 0<n-(a+d+1) by omega)
    have hA : 0 < (n-a:ℕ)*(n-(a+d+1):ℕ)*p^2 := by positivity
    have hc' : (a+1:ℝ)*(a+d+2)*(1-p)^2 ≤ (n-a:ℕ)*(n-(a+d+1):ℕ)*p^2 := by
      rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub (by omega : a+d+1 ≤ n)]
      push_cast
      nlinarith [hc]
    rw [show a+1+d=a+d+1 by omega] at hinner
    have hmul := mul_le_mul_of_nonneg_left hinner (show 0 ≤ (a+1:ℝ)*(1-p)*(n-(a+d+1):ℕ)*p by positivity)
    have hout := mul_le_mul_of_nonneg_right hc' (mass_nonneg hp.le (by linarith) n (a+d+2))
    rw [show a+(d+2)=a+d+2 by omega]
    apply le_of_mul_le_mul_left (a := (n-a:ℕ)*(n-(a+d+1):ℕ)*p^2) _ hA
    calc
      _ = ((a+1:ℝ)*(1-p)*(n-(a+d+1):ℕ)*p)*mass n (a+1) p := by
        linear_combination -((n-(a+d+1):ℕ)*p)*hleft
      _ ≤ ((a+1:ℝ)*(1-p)*(n-(a+d+1):ℕ)*p)*mass n (a+d+1) p := hmul
      _ = ((a+1:ℝ)*(a+d+2)*(1-p)^2)*mass n (a+d+2) p := by
        push_cast at hright
        linear_combination -(a+1:ℝ)*(1-p)*hright
      _ ≤ _ := hout

theorem mass_reflect' (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hab : a ≤ b) (hbn : b ≤ n) (hmean : (a+b+1:ℕ) ≤ 2*(n+1:ℝ)*p) :
    mass n a p ≤ mass n b p := by
  have h := mass_reflect n a (b-a) hp hp2 (by omega) (by
    convert! hmean using 1 <;> congr 1 <;> omega)
  simpa only [Nat.add_sub_of_le hab] using h

theorem cdf_pair (n k j : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hmean : (k+j:ℕ) ≤ 2*(n+1:ℝ)*p) :
    cdf n k p+cdf n j p ≤ 1 := by
  wlog hkj : k ≤ j generalizing k j
  · have h := this j k (by simpa only [Nat.add_comm] using hmean) (by omega)
    linarith
  have hkn : k+j ≤ n+1 := by
    have h := mul_le_mul_of_nonneg_left hp2 (show (0:ℝ) ≤ 2*(n+1) by positivity)
    have hr : ((k+j:ℕ):ℝ) ≤ n+1 := by linarith
    exact_mod_cast hr
  have hc (a : ℕ) : cdf n a p = ∑ i ∈ range a, mass n i p := by
    simp [cdf,mass,eval_finsetSum]
  have href : cdf n k p ≤ ∑ i ∈ range k, mass n (j+i) p := by
    rw [hc, ← Finset.sum_range_reflect (fun i => mass n (j+i) p) k]
    apply sum_le_sum
    intro i hi
    have hik := mem_range.mp hi
    apply mass_reflect' n i (j+(k-1-i)) hp hp2 (by omega) (by omega)
    convert! hmean using 1 <;> congr 1 <;> omega
  have ht := cdf_mono_index n (show j+k ≤ n+1 by omega) hp.le (show p≤1 by linarith)
  rw [cdf_full,hc,Finset.sum_range_add,← hc] at ht
  linarith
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


noncomputable def realTail (n : ℕ) (u p : ℝ) : ℝ :=
  expect n p (fun x => if u < (count x:ℝ) then 1 else 0)

theorem realTail_nonneg (n : ℕ) (u : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ realTail n u p := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg
  · apply prod_nonneg
    intro i _
    split <;> linarith
  · dsimp only
    split <;> norm_num

theorem realTail_negative (n : ℕ) {u : ℝ} (hu : u < 0) (p : ℝ) :
    realTail n u p = 1 := by
  have h (x : Fin n → Bool) : u < (count x:ℝ) := hu.trans_le (Nat.cast_nonneg _)
  simp only [realTail, if_pos (h _), expect_one]

theorem realTail_floor (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (p : ℝ) :
    realTail n u p = tail n ⌊u⌋₊ p := by
  rw [realTail, tail, ← expect_tail]
  congr 1
  funext x
  simp only [Nat.floor_lt hu]

theorem realTail_pair (n : ℕ) (u v : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hcut : u+v+2 ≤ 2*(n+1:ℝ)*p) :
    1 ≤ realTail n u p+realTail n v p := by
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · rw [realTail_floor n hu,realTail_floor n hv,tail,tail]
      have h := cdf_pair n (⌊u⌋₊+1) (⌊v⌋₊+1) hp hp2 (by
        push_cast
        linarith [Nat.floor_le hu,Nat.floor_le hv])
      linarith
    · rw [realTail_negative n (lt_of_not_ge hv)]
      linarith [realTail_nonneg n u hp.le (show p≤1 by linarith)]
  · rw [realTail_negative n (lt_of_not_ge hu)]
    linarith [realTail_nonneg n v hp.le (show p≤1 by linarith)]

noncomputable def mixture2 (n : ℕ) (a b c p : ℝ) : ℝ :=
  (1-p)^2*realTail n (p/a) p + p*(1-p)*realTail n ((p-b)/a) p +
    p*(1-p)*realTail n ((p-c)/a) p + p^2*realTail n ((p-b-c)/a) p

theorem mixture2_lower (n : ℕ) (a b c p : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hp2 : p ≤ 1/2) (hs : (n:ℝ)*a+b+c=1)
    (hheavy : 2*(1-p)*a ≤ (1-2*p)*(b+c)) : p ≤ mixture2 n a b c p := by
  have hcut : (2*p-b-c)/a+2 ≤ 2*(n+1:ℝ)*p := by
    apply (mul_le_mul_iff_right₀ ha).mp
    field_simp
    nlinarith [congrArg (fun z : ℝ => 2*p*z) hs]
  have h0 := realTail_pair n (p/a) ((p-b-c)/a) hp hp2 (by
    convert! hcut using 1 <;> ring)
  have h1 := realTail_pair n ((p-b)/a) ((p-c)/a) hp hp2 (by
    convert! hcut using 1 <;> ring)
  have h0' := mul_le_mul_of_nonneg_left h0 (sq_nonneg p)
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p*(1-p) by
    have : 0≤1-p := by linarith
    positivity)
  have h2 := mul_nonneg (show 0 ≤ (1-p)^2-p^2 by nlinarith)
    (realTail_nonneg n (p/a) hp.le (show p≤1 by linarith))
  dsimp [mixture2]
  nlinarith [h0',h1',h2]

theorem mixture2_four (n : ℕ) (a b c p : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hp3 : p ≤ 1/3) (hs : (n:ℝ)*a+b+c=1)
    (hheavy : 4*a ≤ b+c) : p ≤ mixture2 n a b c p := by
  apply mixture2_lower n a b c p ha hp (by linarith) hs
  have h := mul_le_mul_of_nonneg_left hheavy (show 0≤1-2*p by linarith)
  have h' := mul_nonneg (show 0≤2-6*p by linarith) ha.le
  nlinarith [h,h']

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

theorem weight_insert_two {n : ℕ} (w : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1))
    (a : ℝ) (hw : ∀ k, k ≠ i → k ≠ i.succAbove j → w k=a)
    (v z : Bool) (x : Fin n → Bool) :
    (∑ k, w k*(if i.insertNth (α := fun _ => Bool) v (j.insertNth z x) k then 1 else 0)) =
      w i*(if v then 1 else 0)+w (i.succAbove j)*(if z then 1 else 0)+a*(count x:ℝ) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [weight_insert (fun k => w (i.succAbove k)) j a]
  · ring
  · intro k hk
    exact hw _ (Fin.succAbove_ne i k) (fun h => hk (Fin.succAbove_right_injective h))

theorem weighted_eq_mixture2 {n : ℕ} (w : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1))
    (a p : ℝ) (ha : 0 < a) (hw : ∀ k, k ≠ i → k ≠ i.succAbove j → w k=a) :
    (∑ x : Fin (n+2) → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0)) =
      mixture2 n a (w i) (w (i.succAbove j)) p := by
  change expect (n+2) p _ = _
  rw [expect_split_at i]
  rw [expect_split_at j,expect_split_at j]
  simp only [weight_insert_two w i j a hw, Bool.false_eq_true, if_false, if_true,
    mul_zero,mul_one,zero_add,add_zero]
  have he (b : ℝ) : (fun x : Fin n → Bool => if p < b+a*(count x:ℝ) then (1:ℝ) else 0) =
      (fun x : Fin n → Bool => if (p-b)/a < (count x:ℝ) then 1 else 0) := by
    funext x
    have h : p < b+a*(count x:ℝ) ↔ (p-b)/a < (count x:ℝ) := by
      rw [div_lt_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    simp only [h]
  have he0 : (fun x : Fin n → Bool => if p < a*(count x:ℝ) then (1:ℝ) else 0) =
      (fun x : Fin n → Bool => if p/a < (count x:ℝ) then 1 else 0) := by
    simpa using he 0
  rw [he0,he (w i),he (w (i.succAbove j)),he (w i+w (i.succAbove j))]
  simp only [mixture2,realTail,show p-(w i+w (i.succAbove j))=p-w i-w (i.succAbove j) by ring]
  ring

theorem two_exception_condition {m : ℕ} (w : Fin m → ℝ) (hs : ∑ k, w k=1) (p : ℝ)
    (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hex : ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
      0 < a ∧ 2*(1-p)*a ≤ (1-2*p)*(w i+w j) ∧ ∀ k, k ≠ i → k ≠ j → w k=a) :
    p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0) := by
  obtain ⟨i,j,hij,a,ha,hbig,hw⟩ := hex
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases m with
    | zero => exact (hij (Fin.ext (by omega))).elim
    | succ n =>
      obtain ⟨j',hj'⟩ := Fin.exists_succAbove_eq hij.symm
      subst j
      have hsum : (n:ℝ)*a+w i+w (i.succAbove j')=1 := by
        rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j'] at hs
        have hrest : (∑ k : Fin n, w (i.succAbove (j'.succAbove k))) = (n:ℝ)*a := by
          have he (k : Fin n) : w (i.succAbove (j'.succAbove k)) = a :=
            hw _ (Fin.succAbove_ne i _) (fun h => (Fin.succAbove_ne j' k) (Fin.succAbove_right_injective h))
          simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [hrest] at hs
        linarith
      rw [weighted_eq_mixture2 w i j' a p ha hw]
      exact mixture2_lower n a (w i) (w (i.succAbove j')) p ha hp hp2 hsum hbig


end BernoulliBinomial

/-!
For binomial masses, a <= b and a+b+1 <= 2(n+1)p imply mass(a) <= mass(b)
when p <= 1/2. An inward induction uses adjacent mass ratios and a quadratic
coefficient identity. Summing reflected masses gives complementary CDF
bounds. Strict real cutoffs are rounded with an explicit allowance of two.
Conditioning on the two exceptional bits and pairing complementary head
selections gives the probability lower bound p^2+p(1-p)=p.
Credit: @Ico-NLE for the complementary-head argument and parent reduction;
the elementary reflection proof and improved sufficient ratio are supplied here.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R12.H1 := by
  intro m w hs p hp hp2 hex
  exact BernoulliBinomial.two_exception_condition w hs p hp hp2 hex
