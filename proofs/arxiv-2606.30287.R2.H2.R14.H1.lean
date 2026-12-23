import OMAReductions.R_arxiv_2606_30287_R2_H2_R14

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

def cdfAux (n u q : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, s => [s]
  | left+1, j, a, s => s :: cdfAux n u q left (j+1) (a*(n-j)*u/((j+1)*q)) (s+a)

def cdfs (n u v k : ℕ) : List ℕ := cdfAux n u (v-u) k 0 ((v-u)^n) 0

def certAt (n k a b c u v : ℕ) (cs : List ℕ) : Bool :=
  let q := v-u
  decide (q*q*cs.getD k 0 + u*q*(cs.getD (k-a) 0+cs.getD (k-b) 0) + u*u*cs.getD (k-c) 0 ≤ q*v^(n+1))

def checkK (n k t : ℕ) : Bool :=
  let D := n+t
  if 3*(k-1) ≥ D then true else
  let u := if 4*(k-1) ≤ D then 1 else k-1
  let v := if 4*(k-1) ≤ D then 4 else D
  let cs := cdfs n u v k
  (List.range 5).all fun a => (List.range 5).all fun b => (List.range 5).all fun c =>
    if b ≤ a ∧ a ≤ c ∧ c ≤ k ∧ a < k ∧
      (if c=k then k ≤ a+b+1 else a+b ≤ c+1 ∧ c ≤ a+b+1) ∧
      min 4 (min (a+b) (if c=k then 4 else c)) = t then
      certAt n k a b c u v cs
    else true

def checkN (n : ℕ) : Bool :=
  (List.range (n/3+3)).all fun k =>
    if 2 ≤ k ∧ k ≤ n ∧ n < 4*k ∧ 3*k < n+7 then
      (List.range 5).all fun t => checkK n k t
    else true


def numMass (n u q j : ℕ) : ℕ := n.choose j * u^j * q^(n-j)

def numCdf (n u q k : ℕ) : ℕ := ∑ j ∈ Finset.range k, numMass n u q j

theorem numMass_zero (n u q : ℕ) : numMass n u q 0 = q^n := by simp [numMass]

theorem numCdf_zero (n u q : ℕ) : numCdf n u q 0 = 0 := by simp [numCdf]

theorem numCdf_succ (n u q k : ℕ) :
    numCdf n u q (k+1) = numCdf n u q k + numMass n u q k := by
  simp [numCdf,Finset.sum_range_succ]

theorem numMass_step (n u q j : ℕ) (hq : 0 < q) :
    numMass n u q (j+1) = numMass n u q j * (n-j) * u / ((j+1)*q) := by
  by_cases hj : j < n
  · have h := Nat.choose_succ_right_eq n j
    have he : numMass n u q (j+1)*((j+1)*q) = numMass n u q j*(n-j)*u := by
      simp only [numMass,show n-j=n-(j+1)+1 by omega,pow_succ]
      calc
        _ = (n.choose (j+1)*(j+1))*(u^j*u)*q^(n-(j+1))*q := by ring
        _ = _ := by rw [h,show n-j=n-(j+1)+1 by omega]; ring
    rw [← he,Nat.mul_div_cancel _ (by positivity)]
  · simp [numMass,Nat.choose_eq_zero_of_lt (by omega : n < j+1),Nat.sub_eq_zero_of_le (by omega : n ≤ j)]

theorem cdfAux_spec (n u q : ℕ) (hq : 0 < q) (left j : ℕ) :
    cdfAux n u q left j (numMass n u q j) (numCdf n u q j) =
      (List.range' j (left+1)).map (numCdf n u q) := by
  induction left generalizing j with
  | zero => simp [cdfAux]
  | succ left ih =>
    simp only [cdfAux,← numMass_step n u q j hq,← numCdf_succ]
    rw [ih]
    simp [List.range'_succ]

theorem cdfs_get (n u v k j : ℕ) (huv : u < v) (hj : j ≤ k) :
    (cdfs n u v k).getD j 0 = numCdf n u (v-u) j := by
  have hq : 0 < v-u := Nat.sub_pos_of_lt huv
  have hs := cdfAux_spec n u (v-u) hq k 0
  simp only [numMass_zero,numCdf_zero] at hs
  rw [cdfs,hs]
  have hj' : j < ((List.range' 0 (k+1)).map (numCdf n u (v-u))).length := by simp; omega
  rw [List.getD_eq_getElem _ 0 hj']
  simp


theorem numMass_real (n u v j : ℕ) (huv : u < v) :
    mass n j ((u:ℝ)/v) = (numMass n u (v-u) j:ℝ)/(v:ℝ)^n := by
  have hv : (v:ℝ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have hq : 1-(u:ℝ)/v = ((v-u:ℕ):ℝ)/v := by
    rw [Nat.cast_sub huv.le]
    field_simp
  by_cases hj : j ≤ n
  · rw [mass_eq,hq]
    calc
      _ = (n.choose j:ℝ)*(u:ℝ)^j*((v-u:ℕ):ℝ)^(n-j)/((v:ℝ)^j*(v:ℝ)^(n-j)) := by
        rw [div_pow,div_pow]; ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hj]; simp [numMass]
  · simp [mass_eq,numMass,Nat.choose_eq_zero_of_lt (by omega : n < j)]

theorem numCdf_real (n u v k : ℕ) (huv : u < v) :
    (numCdf n u (v-u) k:ℝ) = (v:ℝ)^n*cdf n k ((u:ℝ)/v) := by
  have hv : (v:ℝ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  simp only [numCdf,Nat.cast_sum,cdf,Polynomial.eval_finset_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  change _ = (v:ℝ)^n*mass n j ((u:ℝ)/v)
  rw [numMass_real n u v j huv]
  field_simp

theorem checkN_spec (n k a b c : ℕ) (hcheck : checkN n = true)
    (hk : 2 ≤ k ∧ k ≤ n ∧ n < 4*k ∧ 3*k < n+7)
    (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (hpat : b ≤ a ∧ a ≤ c ∧ c ≤ k ∧ a < k ∧
      (if c=k then k ≤ a+b+1 else a+b ≤ c+1 ∧ c ≤ a+b+1))
    (hD : 3*(k-1) < n+min 4 (min (a+b) (if c=k then 4 else c))) :
    let D := n+min 4 (min (a+b) (if c=k then 4 else c))
    let u := if 4*(k-1) ≤ D then 1 else k-1
    let v := if 4*(k-1) ≤ D then 4 else D
    let q := v-u
    q*q*numCdf n u q k + u*q*(numCdf n u q (k-a)+numCdf n u q (k-b)) +
      u*u*numCdf n u q (k-c) ≤ q*v^(n+1) := by
  let t := min 4 (min (a+b) (if c=k then 4 else c))
  have ht : t < 5 := by dsimp [t]; omega
  have hkr : k < n/3+3 := by omega
  simp only [checkN,List.all_eq_true,List.mem_range] at hcheck
  have h := hcheck k hkr
  rw [if_pos hk] at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h := h t ht
  simp only [checkK] at h
  rw [if_neg (by dsimp [t]; omega)] at h
  simp only [List.all_eq_true,List.mem_range] at h
  have h := h a ha b hb c hc
  rw [if_pos (show b ≤ a ∧ a ≤ c ∧ c ≤ k ∧ a < k ∧
    (if c=k then k ≤ a+b+1 else a+b ≤ c+1 ∧ c ≤ a+b+1) ∧
    min 4 (min (a+b) (if c=k then 4 else c)) = t from
      ⟨hpat.1,hpat.2.1,hpat.2.2.1,hpat.2.2.2.1,hpat.2.2.2.2,rfl⟩)] at h
  dsimp only [certAt] at h
  have huv : (if 4*(k-1) ≤ n+t then 1 else k-1) < (if 4*(k-1) ≤ n+t then 4 else n+t) := by
    split <;> dsimp [t] at * <;> omega
  simp only [decide_eq_true_eq,cdfs_get n _ _ k k huv le_rfl,
    cdfs_get n _ _ k (k-a) huv (Nat.sub_le _ _),
    cdfs_get n _ _ k (k-b) huv (Nat.sub_le _ _),
    cdfs_get n _ _ k (k-c) huv (Nat.sub_le _ _)] at h
  exact h

theorem integer_probability_bound (n k i j l u v : ℕ) (huv : u < v)
    (h : (v-u)*(v-u)*numCdf n u (v-u) k +
      u*(v-u)*(numCdf n u (v-u) i+numCdf n u (v-u) j) +
      u*u*numCdf n u (v-u) l ≤ (v-u)*v^(n+1)) :
    let p : ℝ := (u:ℝ)/v
    p ≤ (1-p)^2*(1-cdf n k p) + p*(1-p)*(1-cdf n i p) +
      p*(1-p)*(1-cdf n j p) + p^2*(1-cdf n l p) := by
  have hv : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hvn : 0 < (v:ℝ)^n := pow_pos hv _
  have hr : ((v-u:ℕ):ℝ)*((v-u:ℕ):ℝ)*(numCdf n u (v-u) k:ℝ) +
      (u:ℝ)*((v-u:ℕ):ℝ)*((numCdf n u (v-u) i:ℝ)+(numCdf n u (v-u) j:ℝ)) +
      (u:ℝ)*(u:ℝ)*(numCdf n u (v-u) l:ℝ) ≤ ((v-u:ℕ):ℝ)*(v:ℝ)^(n+1) := by exact_mod_cast h
  simp only [numCdf_real n u v _ huv,Nat.cast_sub huv.le,pow_succ] at hr
  have hr' : ((v:ℝ)-u)^2*cdf n k ((u:ℝ)/v) + (u:ℝ)*(v-u)*(cdf n i ((u:ℝ)/v)+cdf n j ((u:ℝ)/v)) +
      (u:ℝ)^2*cdf n l ((u:ℝ)/v) ≤ ((v:ℝ)-u)*v := by
    apply (mul_le_mul_iff_left₀ hvn).mp
    nlinarith only [hr]
  dsimp only
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hv)).mp
  field_simp
  nlinarith only [hr']


theorem threshold_geometry (n k i j l : ℕ) (T b c p : ℝ)
    (hn : 2 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b) (hs : b+c ≤ 4)
    (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hT : T=p*(n+b+c)) (hT1 : 1 < T)
    (hi0 : 1 ≤ i) (hj0 : 1 ≤ j)
    (hkL : (k:ℝ)-1 ≤ T) (hkU : T < k)
    (hiL : (i:ℝ)-1 ≤ T-b) (hiU : T-b < i)
    (hjL : (j:ℝ)-1 ≤ T-c) (hjU : T-c < j)
    (hlL : l ≠ 0 → (l:ℝ)-1 ≤ T-b-c) (hlU : T-b-c < l) :
    (2 ≤ k ∧ k ≤ n ∧ n < 4*k ∧ 3*k < n+7) ∧
    (i ≤ j ∧ j ≤ k ∧ l ≤ i) ∧
    (k-i < 5 ∧ k-j < 5 ∧ k-l < 5) ∧
    (if l=0 then i+j ≤ k+1 else k+l ≤ i+j+1 ∧ i+j ≤ k+l+1) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hpn := mul_nonneg (show 0 ≤ p-1/4 by linarith) (show (0:ℝ) ≤ n+b+c by positivity)
  have hpn3 := mul_pos (show 0 < 1/3-p by linarith) (show (0:ℝ) < n+b+c by linarith)
  have hk2 : 2 ≤ k := by
    have : 1 < k := by exact_mod_cast (show (1:ℝ) < k by linarith)
    omega
  have hkn : k ≤ n := by
    have : k < n+1 := by exact_mod_cast (show (k:ℝ) < (n:ℝ)+1 by nlinarith)
    omega
  have hn4 : n < 4*k := by exact_mod_cast (show (n:ℝ) < 4*(k:ℝ) by nlinarith)
  have hk3 : 3*k < n+7 := by exact_mod_cast (show 3*(k:ℝ) < (n:ℝ)+7 by nlinarith)
  have hij : i ≤ j := by
    have : i < j+1 := by exact_mod_cast (show (i:ℝ) < (j:ℝ)+1 by linarith)
    omega
  have hjk : j ≤ k := by
    have : j < k+1 := by exact_mod_cast (show (j:ℝ) < (k:ℝ)+1 by linarith)
    omega
  have hli : l ≤ i := by
    by_cases hl : l=0
    · omega
    · have h := hlL hl
      have : l < i+1 := by exact_mod_cast (show (l:ℝ) < (i:ℝ)+1 by linarith)
      omega
  have hki : k-i < 5 := by
    have : k < i+5 := by exact_mod_cast (show (k:ℝ) < (i:ℝ)+5 by linarith)
    omega
  have hkj : k-j < 5 := by omega
  have hkl : k-l < 5 := by
    have : k < l+5 := by exact_mod_cast (show (k:ℝ) < (l:ℝ)+5 by linarith)
    omega
  refine ⟨⟨hk2,hkn,hn4,hk3⟩,⟨hij,hjk,hli⟩,⟨hki,hkj,hkl⟩,?_⟩
  split_ifs with hl
  · have hlR : (l:ℝ)=0 := by simp [hl]
    have : i+j < k+2 := by exact_mod_cast (show (i:ℝ)+j < (k:ℝ)+2 by linarith)
    omega
  · have h := hlL hl
    have h1 : k+l < i+j+2 := by exact_mod_cast (show (k:ℝ)+l < (i:ℝ)+j+2 by linarith)
    have h2 : i+j < k+l+2 := by exact_mod_cast (show (i:ℝ)+j < (k:ℝ)+l+2 by linarith)
    omega

theorem threshold_bias (n k i j l : ℕ) (T b c p : ℝ)
    (hk : 2 ≤ k) (hij : i ≤ j) (hjk : j ≤ k) (hli : l ≤ i)
    (hs : b+c ≤ 4) (hp : 0 ≤ p) (hp3 : p < 1/3)
    (hT : T=p*(n+b+c)) (hkL : (k:ℝ)-1 ≤ T)
    (hiL : (i:ℝ)-1 ≤ T-b) (hjL : (j:ℝ)-1 ≤ T-c)
    (hlL : l ≠ 0 → (l:ℝ)-1 ≤ T-b-c) :
    ((k-1:ℕ):ℝ) ≤ p*(n+min 4 (min ((k-i)+(k-j)) (if k-l=k then 4 else k-l)):ℕ) := by
  have h0 : (k:ℝ)-1 ≤ p*(n+4:ℝ) := by
    have h := mul_nonneg hp (show 0 ≤ 4-b-c by linarith)
    nlinarith
  have h1 : (k:ℝ)-1 ≤ p*(n+2*(k:ℝ)-i-j) := by
    have h := mul_nonneg hp (show 0 ≤ 2*T-b-c-i-j+2 by linarith)
    have h' := mul_nonneg (show 0 ≤ 1-2*p by linarith) (show 0 ≤ T-((k:ℝ)-1) by linarith)
    nlinarith
  have h2 : l ≠ 0 → (k:ℝ)-1 ≤ p*(n+(k:ℝ)-l) := by
    intro hl
    have hL := hlL hl
    have h := mul_nonneg hp (show 0 ≤ T-b-c-l+1 by linarith)
    have h' := mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ T-((k:ℝ)-1) by linarith)
    nlinarith
  rw [Nat.cast_sub (by omega : 1 ≤ k)]
  norm_num only [Nat.cast_one]
  rcases le_total 4 (min ((k-i)+(k-j)) (if k-l=k then 4 else k-l)) with ht | ht
  · rw [min_eq_left ht,Nat.cast_add,Nat.cast_ofNat]
    exact h0
  · rw [min_eq_right ht]
    rcases le_total ((k-i)+(k-j)) (if k-l=k then 4 else k-l) with h | h
    · rw [min_eq_left h]
      simp only [Nat.cast_add,Nat.cast_sub (hij.trans hjk),Nat.cast_sub hjk]
      nlinarith only [h1]
    · rw [min_eq_right h]
      split_ifs with he
      · simpa only [Nat.cast_add,Nat.cast_ofNat] using h0
      · have hl : l ≠ 0 := by omega
        rw [Nat.cast_add,Nat.cast_sub (hli.trans (hij.trans hjk))]
        nlinarith only [h2 hl]


noncomputable def cutoff (T : ℝ) : ℕ := if T < 0 then 0 else ⌊T⌋₊+1

theorem cutoff_iff (T : ℝ) (r : ℕ) : T < r ↔ cutoff T ≤ r := by
  by_cases h : T < 0
  · simp only [cutoff,if_pos h,Nat.zero_le,iff_true]
    exact h.trans_le (Nat.cast_nonneg _)
  · simp only [cutoff,if_neg h,Nat.succ_le_iff,Nat.floor_lt (le_of_not_gt h)]

theorem cutoff_upper (T : ℝ) : T < (cutoff T:ℝ) := by
  exact (cutoff_iff T (cutoff T)).mpr le_rfl

theorem cutoff_pos {T : ℝ} (hT : 0 ≤ T) : 1 ≤ cutoff T := by
  simp [cutoff,not_lt.mpr hT]

theorem cutoff_lower {T : ℝ} (h : cutoff T ≠ 0) : (cutoff T:ℝ)-1 ≤ T := by
  have hT : ¬ T < 0 := by intro hT; simp [cutoff,hT] at h
  simp only [cutoff,if_neg hT,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact Nat.floor_le (le_of_not_gt hT)

theorem realTail_cutoff (n : ℕ) (T p : ℝ) :
    realTail n T p = 1-cdf n (cutoff T) p := by
  rw [cdf_eq_expect]
  conv_rhs => lhs; rw [← expect_one n p]
  unfold realTail expect
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : T < (count x:ℝ)
  · have h := (cutoff_iff T (count x)).mp hx
    simp [hx,show ¬ count x < cutoff T by omega]
  · have h := mt (cutoff_iff T (count x)).mpr hx
    simp [hx,show count x < cutoff T by omega]

noncomputable def mixCut (n k i j l : ℕ) (p : ℝ) : ℝ :=
  (1-p)^2*(1-cdf n k p) + p*(1-p)*(1-cdf n i p) +
    p*(1-p)*(1-cdf n j p) + p^2*(1-cdf n l p)

theorem weighted_eq_cuts {n : ℕ} (w : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1))
    (a T p : ℝ) (ha : 0 < a) (hw : ∀ k, k ≠ i → k ≠ i.succAbove j → w k=a) :
    (∑ x : Fin (n+2) → Bool, (∏ k, if x k then p else 1-p)*
      (if T < ∑ k, w k*(if x k then 1 else 0) then 1 else 0)) =
      mixCut n (cutoff (T/a)) (cutoff ((T-w i)/a))
        (cutoff ((T-w (i.succAbove j))/a)) (cutoff ((T-w i-w (i.succAbove j))/a)) p := by
  change expect (n+2) p _ = _
  rw [expect_split_at i]
  rw [expect_split_at j,expect_split_at j]
  simp only [weight_insert_two w i j a hw,Bool.false_eq_true,if_false,if_true,
    mul_zero,mul_one,zero_add,add_zero]
  have he (b : ℝ) : (fun x : Fin n → Bool => if T < b+a*(count x:ℝ) then (1:ℝ) else 0) =
      (fun x : Fin n → Bool => if (T-b)/a < (count x:ℝ) then 1 else 0) := by
    funext x
    have h : T < b+a*(count x:ℝ) ↔ (T-b)/a < (count x:ℝ) := by
      rw [div_lt_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    simp only [h]
  have he0 : (fun x : Fin n → Bool => if T < a*(count x:ℝ) then (1:ℝ) else 0) =
      (fun x : Fin n → Bool => if T/a < (count x:ℝ) then 1 else 0) := by simpa using he 0
  rw [he0,he (w i),he (w (i.succAbove j)),he (w i+w (i.succAbove j))]
  change (1-p)*((1-p)*realTail n (T/a) p+p*realTail n ((T-w (i.succAbove j))/a) p)+
    p*((1-p)*realTail n ((T-w i)/a) p+p*realTail n ((T-(w i+w (i.succAbove j)))/a) p) = _
  simp only [realTail_cutoff,mixCut,show T-(w i+w (i.succAbove j))=T-w i-w (i.succAbove j) by ring]
  ring

theorem finite_cut_bound (n : ℕ) (T b c p : ℝ) (hcheck : checkN n = true)
    (hn : 2 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b) (hs : b+c ≤ 4)
    (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hT : T=p*(n+b+c))
    (hT1 : 1 < T) (hTb : b < T) (hTc : c < T) :
    ∃ r : ℝ, 0 < r ∧ r ≤ p ∧
      r ≤ mixCut n (cutoff T) (cutoff (T-b)) (cutoff (T-c)) (cutoff (T-b-c)) r := by
  let k := cutoff T
  let i := cutoff (T-b)
  let j := cutoff (T-c)
  let l := cutoff (T-b-c)
  have hi0 : 1 ≤ i := cutoff_pos (by linarith)
  have hj0 : 1 ≤ j := cutoff_pos (by linarith)
  have hk0 : 1 ≤ k := cutoff_pos (by linarith)
  have hkL : (k:ℝ)-1 ≤ T := cutoff_lower (by omega)
  have hiL : (i:ℝ)-1 ≤ T-b := cutoff_lower (by omega)
  have hjL : (j:ℝ)-1 ≤ T-c := cutoff_lower (by omega)
  have hlL : l ≠ 0 → (l:ℝ)-1 ≤ T-b-c := fun h => cutoff_lower h
  obtain ⟨hk,⟨hij,hjk,hli⟩,⟨hki,hkj,hkl⟩,hpair⟩ :=
    threshold_geometry n k i j l T b c p hn hb hc hcb hs hp hp3 hT hT1 hi0 hj0
      hkL (cutoff_upper T) hiL (cutoff_upper (T-b)) hjL (cutoff_upper (T-c)) hlL (cutoff_upper (T-b-c))
  let D := n+min 4 (min ((k-i)+(k-j)) (if k-l=k then 4 else k-l))
  have hD0 : 0 < D := by dsimp [D]; omega
  have hDR : 0 < (D:ℝ) := by exact_mod_cast hD0
  have hlow : ((k-1:ℕ):ℝ) ≤ p*D :=
    threshold_bias n k i j l T b c p hk.1 hij hjk hli hs (by linarith) hp3 hT hkL hiL hjL hlL
  have hD : 3*(k-1) < D := by
    have h := mul_pos (show 0 < 1/3-p by linarith) hDR
    exact_mod_cast (show (3:ℝ)*(k-1:ℕ) < D by nlinarith)
  have hpat : (k-j) ≤ (k-i) ∧ (k-i) ≤ (k-l) ∧ (k-l) ≤ k ∧ (k-i) < k ∧
      (if k-l=k then k ≤ (k-i)+(k-j)+1 else (k-i)+(k-j) ≤ (k-l)+1 ∧ (k-l) ≤ (k-i)+(k-j)+1) := by
    split_ifs at hpair ⊢ <;> omega
  have hcert := checkN_spec n k (k-i) (k-j) (k-l) hcheck hk hki hkj hkl hpat hD
  have hei : k-(k-i)=i := by omega
  have hej : k-(k-j)=j := by omega
  have hel : k-(k-l)=l := by omega
  simp only [hei,hej,hel] at hcert
  by_cases hq : 4*(k-1) ≤ D
  · have hq' : 4*(k-1) ≤ n+min 4 (min ((k-i)+(k-j)) (if k-l=k then 4 else k-l)) := hq
    simp only [if_pos hq'] at hcert
    refine ⟨1/4,by norm_num,hp,?_⟩
    simpa only [mixCut,Nat.cast_one,Nat.cast_ofNat] using integer_probability_bound n k i j l 1 4 (by norm_num) hcert
  · have hq' : ¬ 4*(k-1) ≤ n+min 4 (min ((k-i)+(k-j)) (if k-l=k then 4 else k-l)) := hq
    simp only [if_neg hq'] at hcert
    have huv : k-1 < D := by omega
    refine ⟨(k-1:ℕ)/ (D:ℝ),div_pos (by exact_mod_cast (show 0 < k-1 by omega)) hDR,
      (div_le_iff₀ hDR).mpr hlow,?_⟩
    exact integer_probability_bound n k i j l (k-1) D huv hcert


theorem finite_cut_bound_unordered (n : ℕ) (T b c p : ℝ) (hcheck : checkN n = true)
    (hn : 2 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c ≤ 4)
    (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hT : T=p*(n+b+c))
    (hT1 : 1 < T) (hTb : b < T) (hTc : c < T) :
    ∃ r : ℝ, 0 < r ∧ r ≤ p ∧
      r ≤ mixCut n (cutoff T) (cutoff (T-b)) (cutoff (T-c)) (cutoff (T-b-c)) r := by
  by_cases hcb : c ≤ b
  · exact finite_cut_bound n T b c p hcheck hn hb hc hcb hs hp hp3 hT hT1 hTb hTc
  · obtain ⟨r,hr,hrp,hrb⟩ := finite_cut_bound n T c b p hcheck hn hc hb (by linarith)
      (by linarith) hp hp3 (by nlinarith only [hT]) hT1 hTc hTb
    refine ⟨r,hr,hrp,?_⟩
    have he : T-c-b=T-b-c := by ring
    simpa only [mixCut,he,add_comm,add_left_comm,add_assoc] using hrb

theorem weighted_event_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : ℝ) : Monotone (fun x : Fin m → Bool => decide (T < ∑ i, w i*(if x i then 1 else 0))) := by
  classical
  have hl : Monotone (fun x : Fin m → Bool => ∑ i, w i*(if x i then (1:ℝ) else 0)) := by
    intro x y h
    apply sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬ true ≤ false) hi)
  intro x y h
  by_cases hx : T < ∑ i, w i*(if x i then 1 else 0)
  · simp only [hx,hx.trans_le (hl h),decide_true,le_refl]
  · simp only [hx,decide_false,Bool.false_le]

theorem finite_two_bound {n : ℕ} (hcheck : checkN n = true) (hn : 2 ≤ n)
    (w : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1)) (a p : ℝ)
    (ha : 0 < a) (hw0 : ∀ k, 0 ≤ w k) (hp : 1/4 ≤ p) (hp3 : p < 1/3)
    (hsmall : ∀ k, w k < p) (hw : ∀ k, k ≠ i → k ≠ i.succAbove j → w k=a)
    (hs : (n:ℝ)*a+w i+w (i.succAbove j)=1) (hhead : w i+w (i.succAbove j) ≤ 4*a) :
    p ≤ ∑ x : Fin (n+2) → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0) := by
  classical
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hap : a < p := by
    let z : Fin n := ⟨0,by omega⟩
    have h := hsmall (i.succAbove (j.succAbove z))
    rw [hw _ (Fin.succAbove_ne i _) (fun h => (Fin.succAbove_ne j z) (Fin.succAbove_right_injective h))] at h
    exact h
  have hnrm : p/a=p*(n+w i/a+w (i.succAbove j)/a) := by
    apply (mul_left_inj' ha0).mp
    field_simp
    nlinarith [congrArg (fun z : ℝ => p*z) hs]
  obtain ⟨r,hr,hrp,hrb⟩ := finite_cut_bound_unordered n (p/a) (w i/a) (w (i.succAbove j)/a) p hcheck hn
    (div_nonneg (hw0 i) ha.le) (div_nonneg (hw0 _) ha.le)
    (by rw [← add_div,div_le_iff₀ ha]; exact hhead) hp hp3 hnrm
    ((lt_div_iff₀ ha).mpr (by simpa using hap))
    ((div_lt_div_iff_of_pos_right ha).mpr (hsmall i))
    ((div_lt_div_iff_of_pos_right ha).mpr (hsmall _))
  have hb : r ≤ ∑ x : Fin (n+2) → Bool, (∏ k, if x k then r else 1-r)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0) := by
    rw [weighted_eq_cuts w i j a p r ha hw]
    simpa only [sub_div] using hrb
  simpa only [decide_eq_true_eq] using OMA.R_arxiv_2606_30287_R2.increasing_event_bound hr hrp
    (by linarith : p < 1) (fun x => decide (p < ∑ k, w k*(if x k then (1:ℝ) else 0)))
    (weighted_event_monotone w hw0 p) (by simpa only [decide_eq_true_eq] using hb)

theorem two_family_bound (checks : ∀ n : ℕ, 2 ≤ n → n ≤ 211 → checkN n = true)
    {m : ℕ} (w : Fin m → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)
    (p : ℝ) (hp : 1/4 ≤ p) (hp3 : p < 1/3) (hsmall : ∀ k, w k < p)
    (hex : ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ, 0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) :
    p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0) := by
  obtain ⟨i,j,hij,a,ha,hw⟩ := hex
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
      have hn : 2 ≤ n := by
        by_contra hn
        have hlt : (∑ k : Fin (n+2), w k) < (n+2:ℝ)*p := by
          have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+2))))
            (by exact univ_nonempty) (fun k _ => hsmall k)
          simpa using h
        have hnR : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith [mul_pos (show 0 < 1/3-p by linarith) (show (0:ℝ) < n+2 by positivity)]
      by_cases hheavy : 4*a ≤ w i+w (i.succAbove j')
      · rw [weighted_eq_mixture2 w i j' a p ha hw]
        exact mixture2_four n a (w i) (w (i.succAbove j')) p ha (by linarith) hp3.le hsum hheavy
      · have hhead : w i+w (i.succAbove j') ≤ 4*a := le_of_lt (lt_of_not_ge hheavy)
        by_cases hlarge : 212 ≤ n
        · let e : Fin n ↪ Fin (n+2) := ⟨fun k => i.succAbove (j'.succAbove k),
            fun _ _ h => Fin.succAbove_right_injective (Fin.succAbove_right_injective h)⟩
          have hmin : ∀ k, 1/(n+4:ℝ) ≤ w (e k) := by
            intro k
            change 1/(n+4:ℝ) ≤ w (i.succAbove (j'.succAbove k))
            rw [hw _ (Fin.succAbove_ne i _) (fun h => (Fin.succAbove_ne j' k) (Fin.succAbove_right_injective h))]
            apply (div_le_iff₀ (by positivity : (0:ℝ) < n+4)).mpr
            nlinarith
          exact hp3.le.trans (bulk_bound (n+2) n w hw0 e hlarge hp hp3.le hmin)
        · exact finite_two_bound (checks n hn (by omega)) hn w i j' a p ha hw0 hp hp3 hsmall hw hsum hhead


/- The finite certificates use ordinary kernel reduction. The linear
integer recurrence is proved equal to binomial CDF numerators above.
Proof-valued definitions serialize evaluation to keep memory bounded. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert2 : checkN 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert3 : checkN 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert4 : checkN 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert5 : checkN 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert6 : checkN 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert7 : checkN 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert8 : checkN 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert9 : checkN 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert10 : checkN 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert11 : checkN 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert12 : checkN 12 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert13 : checkN 13 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert14 : checkN 14 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert15 : checkN 15 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert16 : checkN 16 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert17 : checkN 17 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert18 : checkN 18 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert19 : checkN 19 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert20 : checkN 20 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert21 : checkN 21 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert22 : checkN 22 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert23 : checkN 23 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert24 : checkN 24 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert25 : checkN 25 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert26 : checkN 26 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert27 : checkN 27 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert28 : checkN 28 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert29 : checkN 29 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert30 : checkN 30 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert31 : checkN 31 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert32 : checkN 32 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert33 : checkN 33 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert34 : checkN 34 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert35 : checkN 35 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert36 : checkN 36 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert37 : checkN 37 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert38 : checkN 38 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert39 : checkN 39 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert40 : checkN 40 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert41 : checkN 41 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert42 : checkN 42 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert43 : checkN 43 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert44 : checkN 44 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert45 : checkN 45 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert46 : checkN 46 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert47 : checkN 47 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert48 : checkN 48 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert49 : checkN 49 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert50 : checkN 50 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert51 : checkN 51 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert52 : checkN 52 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert53 : checkN 53 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert54 : checkN 54 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert55 : checkN 55 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert56 : checkN 56 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert57 : checkN 57 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert58 : checkN 58 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert59 : checkN 59 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert60 : checkN 60 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert61 : checkN 61 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert62 : checkN 62 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert63 : checkN 63 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert64 : checkN 64 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert65 : checkN 65 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert66 : checkN 66 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert67 : checkN 67 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert68 : checkN 68 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert69 : checkN 69 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert70 : checkN 70 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert71 : checkN 71 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert72 : checkN 72 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert73 : checkN 73 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert74 : checkN 74 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert75 : checkN 75 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert76 : checkN 76 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert77 : checkN 77 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert78 : checkN 78 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert79 : checkN 79 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert80 : checkN 80 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert81 : checkN 81 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert82 : checkN 82 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert83 : checkN 83 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert84 : checkN 84 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert85 : checkN 85 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert86 : checkN 86 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert87 : checkN 87 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert88 : checkN 88 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert89 : checkN 89 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert90 : checkN 90 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert91 : checkN 91 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert92 : checkN 92 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert93 : checkN 93 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert94 : checkN 94 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert95 : checkN 95 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert96 : checkN 96 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert97 : checkN 97 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert98 : checkN 98 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert99 : checkN 99 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert100 : checkN 100 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert101 : checkN 101 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert102 : checkN 102 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert103 : checkN 103 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert104 : checkN 104 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert105 : checkN 105 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert106 : checkN 106 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert107 : checkN 107 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert108 : checkN 108 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert109 : checkN 109 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert110 : checkN 110 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert111 : checkN 111 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert112 : checkN 112 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert113 : checkN 113 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert114 : checkN 114 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert115 : checkN 115 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert116 : checkN 116 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert117 : checkN 117 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert118 : checkN 118 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert119 : checkN 119 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert120 : checkN 120 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert121 : checkN 121 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert122 : checkN 122 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert123 : checkN 123 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert124 : checkN 124 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert125 : checkN 125 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert126 : checkN 126 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert127 : checkN 127 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert128 : checkN 128 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert129 : checkN 129 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert130 : checkN 130 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert131 : checkN 131 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert132 : checkN 132 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert133 : checkN 133 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert134 : checkN 134 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert135 : checkN 135 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert136 : checkN 136 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert137 : checkN 137 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert138 : checkN 138 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert139 : checkN 139 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert140 : checkN 140 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert141 : checkN 141 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert142 : checkN 142 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert143 : checkN 143 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert144 : checkN 144 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert145 : checkN 145 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert146 : checkN 146 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert147 : checkN 147 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert148 : checkN 148 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert149 : checkN 149 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert150 : checkN 150 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert151 : checkN 151 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert152 : checkN 152 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert153 : checkN 153 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert154 : checkN 154 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert155 : checkN 155 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert156 : checkN 156 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert157 : checkN 157 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert158 : checkN 158 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert159 : checkN 159 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert160 : checkN 160 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert161 : checkN 161 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert162 : checkN 162 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert163 : checkN 163 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert164 : checkN 164 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert165 : checkN 165 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert166 : checkN 166 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert167 : checkN 167 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert168 : checkN 168 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert169 : checkN 169 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert170 : checkN 170 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert171 : checkN 171 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert172 : checkN 172 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert173 : checkN 173 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert174 : checkN 174 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert175 : checkN 175 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert176 : checkN 176 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert177 : checkN 177 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert178 : checkN 178 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert179 : checkN 179 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert180 : checkN 180 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert181 : checkN 181 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert182 : checkN 182 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert183 : checkN 183 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert184 : checkN 184 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert185 : checkN 185 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert186 : checkN 186 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert187 : checkN 187 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert188 : checkN 188 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert189 : checkN 189 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert190 : checkN 190 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert191 : checkN 191 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert192 : checkN 192 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert193 : checkN 193 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert194 : checkN 194 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert195 : checkN 195 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert196 : checkN 196 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert197 : checkN 197 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert198 : checkN 198 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert199 : checkN 199 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert200 : checkN 200 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert201 : checkN 201 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert202 : checkN 202 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert203 : checkN 203 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert204 : checkN 204 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert205 : checkN 205 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert206 : checkN 206 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert207 : checkN 207 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert208 : checkN 208 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert209 : checkN 209 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert210 : checkN 210 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private def cert211 : checkN 211 = true := by decide

set_option maxHeartbeats 1000000 in
theorem checkN_all (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 211) : checkN n = true := by
  interval_cases n
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147
  · exact cert148
  · exact cert149
  · exact cert150
  · exact cert151
  · exact cert152
  · exact cert153
  · exact cert154
  · exact cert155
  · exact cert156
  · exact cert157
  · exact cert158
  · exact cert159
  · exact cert160
  · exact cert161
  · exact cert162
  · exact cert163
  · exact cert164
  · exact cert165
  · exact cert166
  · exact cert167
  · exact cert168
  · exact cert169
  · exact cert170
  · exact cert171
  · exact cert172
  · exact cert173
  · exact cert174
  · exact cert175
  · exact cert176
  · exact cert177
  · exact cert178
  · exact cert179
  · exact cert180
  · exact cert181
  · exact cert182
  · exact cert183
  · exact cert184
  · exact cert185
  · exact cert186
  · exact cert187
  · exact cert188
  · exact cert189
  · exact cert190
  · exact cert191
  · exact cert192
  · exact cert193
  · exact cert194
  · exact cert195
  · exact cert196
  · exact cert197
  · exact cert198
  · exact cert199
  · exact cert200
  · exact cert201
  · exact cert202
  · exact cert203
  · exact cert204
  · exact cert205
  · exact cert206
  · exact cert207
  · exact cert208
  · exact cert209
  · exact cert210
  · exact cert211

def twoShape {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ S : Finset (Fin m), S.card ≤ 2 ∧
    ∀ i, i ∉ S → w i=0 ∨ w i=a

theorem twoShape_pullback {m n : ℕ} (w : Fin m → ℝ) (hw : twoShape w) (e : Fin n ↪ Fin m) :
    twoShape (fun i => w (e i)) := by
  classical
  obtain ⟨a,ha,S,hS,hw⟩ := hw
  refine ⟨a,ha,S.preimage e e.injective.injOn,?_,?_⟩
  · rw [card_preimage]
    exact (card_filter_le _ _).trans hS
  · intro i hi
    exact hw _ (by simpa only [mem_preimage] using hi)

theorem twoShape_remainder {m : ℕ} (w : Fin m → ℝ) (hw : twoShape w)
    (x : Fin m → Bool) (s : ℝ) (hs : 0 < s) :
    twoShape (fun i => (if x i then 0 else w i)/s) := by
  obtain ⟨a,ha,S,hS,hw⟩ := hw
  refine ⟨a/s,div_pos ha hs,S,hS,?_⟩
  intro i hi
  cases hx : x i
  · simpa only [hx,Bool.false_eq_true,if_false] using (hw i hi).imp (fun h => by rw [h,zero_div]) (fun h => by rw [h])
  · exact Or.inl (by simp [hx])

theorem twoShape_pair {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hm : 2 ≤ m) (hshape : twoShape w) :
    ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ, 0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a := by
  classical
  obtain ⟨a,ha,S,hS,hwa⟩ := hshape
  obtain ⟨U,hSU,_,hU⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (by simpa using hm : 2 ≤ (univ : Finset (Fin m)).card)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hU
  refine ⟨i,j,hij,a,ha,?_⟩
  intro k hki hkj
  have hk : k ∉ S := fun h => (by simpa only [mem_insert,mem_singleton] using hSU h : k=i ∨ k=j).elim hki hkj
  exact (hwa k hk).resolve_left (ne_of_gt (hw k))

theorem twoShape_of_pair {m : ℕ} (w : Fin m → ℝ)
    (hex : ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ, 0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) :
    twoShape w := by
  classical
  obtain ⟨i,j,hij,a,ha,hw⟩ := hex
  refine ⟨a,ha,{i,j},by simp [hij],?_⟩
  intro k hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  exact Or.inr (hw k hk.1 hk.2)

theorem shape_allow_zero (p : ℝ)
    (h : ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      twoShape w → p ≤ OMA.S_arxiv_2606_30287.probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hshape : twoShape w) : p ≤ OMA.S_arxiv_2606_30287.probAboveMean m w p := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    by_cases pos : ∀ i, 0 < w i
    · exact h _ w (by omega) pos hsum hshape
    · push Not at pos
      obtain ⟨i,hi⟩ := pos
      have hzero := le_antisymm hi (hw i)
      rw [OMA.R_arxiv_2606_30287_R2.erase_zero i w hzero]
      apply ih _ (fun j => hw (i.succAbove j))
      · simpa only [Fin.sum_univ_succAbove w i,hzero,zero_add] using hsum
      · exact twoShape_pullback w hshape ⟨i.succAbove,Fin.succAbove_right_injective⟩

theorem shape_strip
    (strict : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ k, 0 ≤ w k) → (∑ k, w k)=1 →
      ∀ p : ℝ, 1/4 ≤ p → p < 1/3 → (∀ k, w k < p) →
      (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ, 0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
      p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
        (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0))
    (p : ℝ) (hp : 1/4 < p) (hp3 : p ≤ 1/3)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (hshape : twoShape w) :
    p ≤ OMA.S_arxiv_2606_30287.probAboveMean m w p := by
  classical
  by_cases he : p=1/3
  · subst p
    exact OMA.R_arxiv_2606_30287_R2.reciprocal 3 (by decide) m w hs
  · have hp3' : p < 1/3 := lt_of_le_of_ne hp3 he
    apply shape_allow_zero p (fun m w hm hw hs hshape => ?_) m w hw hs hshape
    by_cases hsmall : ∀ i, w i < p
    · have hm2 : 2 ≤ m := by
        by_contra hm2
        have hm1 : m=1 := by omega
        subst m
        have ht := hsmall 0
        simp only [Fin.sum_univ_one] at hs
        linarith
      have h := strict m w (fun i => (hw i).le) hs p hp.le hp3' hsmall (twoShape_pair w hw hm2 hshape)
      apply h.trans
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left
      · split_ifs <;> norm_num at * <;> linarith
      · apply prod_nonneg
        intro i _
        split <;> linarith
    · push Not at hsmall
      obtain ⟨i,hi⟩ := hsmall
      exact OMA.R_arxiv_2606_30287_R2.of_large_weight w p (by linarith) (by linarith) (fun i => (hw i).le) i hi


open OMA.S_arxiv_2606_30287 OMA.R_arxiv_2606_30287_R2

theorem shape_all_bias
    (strip : ∀ p : ℝ, 1/4 < p → p ≤ 1/3 →
      ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i=1 →
      twoShape w → p ≤ probAboveMean m w p)
    (p : ℝ) (hp : 0 ≤ p) (hp3 : p ≤ 1/3)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hshape : twoShape w) : p ≤ probAboveMean m w p := by
  classical
  let coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

  let outcomeMass {m : ℕ} (r : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, coin r (x i)

  let selected {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * (if x i then 1 else 0)

  let remaining {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) : ℝ :=
    if x i then 0 else w i

  have disjoint_sample (p r : ℝ) (he : (1-r)*p = r) (m : ℕ) (w : Fin m → ℝ) :
      probAboveMean m w r =
        ∑ x : Fin m → Bool, outcomeMass r x * ∑ y : Fin m → Bool, outcomeMass p y *
          (if r ≤ selected (remaining w x) y then 1 else 0) := by
    classical
    let d (a : Bool × Bool) := coin r a.1 * coin p a.2
    let f (a : Bool × Bool) := !a.1 && a.2
    have hd : ∑ a, d a = 1 := by
      simp [Fintype.sum_prod_type, d, coin]
      ring
    rw [colouring_law f d r (balanced_of_true d f r hd (by
      simpa [Fintype.sum_prod_type, f, d, coin] using he)) m w]
    let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (∏ i, coin r (x i) * coin p (y i)) *
      (if r ≤ ∑ i, w i * (if (!x i && y i) then 1 else 0) then 1 else 0) = _
    rw [Finset.prod_mul_distrib, mul_assoc]
    have h : (∑ i, w i * (if (!x i && y i) then 1 else 0)) = selected (remaining w x) y := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> simp [remaining, h]
    rw [h]

  have lift_remainder {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
      (good : ∀ x : Fin m → Bool, let v := remaining w x
        let s := ∑ i, v i
        0 < s → p ≤ probAboveMean m (fun i => v i / s) p) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    classical
    let r := p / (1+p)
    have hd : 0 < 1+p := by linarith
    have hr : 0 < r := div_pos hp hd
    have hr₁ : r < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let P := probAboveMean m w r
    let second (x : Fin m → Bool) := ∑ y : Fin m → Bool, outcomeMass p y *
      (if r ≤ selected (remaining w x) y then (1 : ℝ) else 0)
    have nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Fin m → Bool) : 0 ≤ outcomeMass a x :=
      Finset.prod_nonneg (fun i _ => by unfold coin; split <;> linarith)
    have bound (x : Fin m → Bool) : (if r ≤ selected w x then 0 else p) ≤ second x := by
      split_ifs with hx
      · apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (nonneg hp.le hp₁ y) (by split <;> norm_num)
      · let v := remaining w x
        let s := ∑ i, v i
        have hs : s + selected w x = 1 := by
          dsimp only [s, selected]
          refine Eq.trans ?_ hw
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          cases h : x i <;> simp [v, remaining, h]
        have hs₀ : 0 < s := by linarith
        apply (good x hs₀).trans
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (nonneg hp.le hp₁ y)
        have hy : selected (fun i => v i / s) y = selected v y / s := by
          unfold selected
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
        change (if p ≤ selected (fun i => v i / s) y then (1 : ℝ) else 0) ≤
          (if r ≤ selected v y then 1 else 0)
        rw [hy]
        by_cases h : p ≤ selected v y / s
        · have h₁ := (le_div_iff₀ hs₀).mp h
          have h₂ := mul_le_mul_of_nonneg_left (show 1-r ≤ s by linarith) hp.le
          have : r ≤ selected v y := by linarith
          simp [h, this]
        · simp only [if_neg h]
          split <;> norm_num
    have mass_one : (∑ x : Fin m → Bool, outcomeMass r x) = 1 := by
      unfold outcomeMass
      rw [← Fintype.prod_sum (fun (_ : Fin m) b => coin r b)]
      simp [coin]
    have split_mass : ∑ x : Fin m → Bool, outcomeMass r x *
        (if r ≤ selected w x then 0 else p) = p * (1-P) := by
      rw [← mass_one]
      dsimp only [P, probAboveMean]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change outcomeMass r x * (if r ≤ selected w x then 0 else p) =
        p * (outcomeMass r x - outcomeMass r x * if r ≤ selected w x then 1 else 0)
      split <;> ring
    have h : p * (1-P) ≤ P := by
      rw [← split_mass]
      change _ ≤ probAboveMean m w r
      rw [disjoint_sample p r he]
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg hr.le hr₁.le x))
    apply (div_le_iff₀ hd).mpr
    change p ≤ P * (1+p)
    linarith

  have lift_shape {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i=1 →
        twoShape w → p ≤ probAboveMean m w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
      (hshape : twoShape w) : p/(1+p) ≤ probAboveMean m w (p/(1+p)) := by
    apply lift_remainder hp hp1 m w hsum
    intro x
    dsimp only
    intro hs
    apply good
    · intro i
      apply div_nonneg _ hs.le
      unfold remaining
      split <;> simp [hw i]
    · rw [← Finset.sum_div,div_self hs.ne']
    · exact twoShape_remainder w hshape x _ hs
  rcases eq_or_lt_of_le hp with he | hp
  · subst p
    unfold probAboveMean
    apply sum_nonneg
    intro x _
    exact mul_nonneg (prod_nonneg (fun i _ => by split <;> norm_num)) (by split <;> norm_num)
  have hrec : 3 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  let n := ⌊1/p-3⌋₊
  let a := 1/p-(n:ℝ)
  have ha : 3 ≤ a := by
    have h : (n:ℝ) ≤ 1/p-3 := Nat.floor_le (by linarith)
    dsimp [a]
    linarith
  have ha' : a < 4 := by
    have h : 1/p-3 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    dsimp [a]
    linarith
  have ha0 : 0 < a := by linarith
  have iter (j : ℕ) : ∀ (m : ℕ) (u : Fin m → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i=1 →
      twoShape u → 1/(a+j) ≤ probAboveMean m u (1/(a+j)) := by
    induction j with
    | zero =>
      simpa only [Nat.cast_zero,add_zero] using
        strip (1/a) ((div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) ha0).mpr (by linarith))
          (one_div_le_one_div_of_le (by norm_num) ha)
    | succ j ih =>
      intro m u hu hs hshape
      have hd : 0 < a+j := by positivity
      have h1 : 1/(a+(j:ℝ)) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg j (α := ℝ)])
      have hh := lift_shape (one_div_pos.mpr hd) h1 ih m u hu hs hshape
      have eq : (1/(a+(j:ℝ)))/(1+1/(a+j)) = 1/(a+(j+1)) := by
        field_simp
        ring
      simpa only [Nat.cast_succ,eq] using hh
  have he : 1/(a+(n:ℝ))=p := by simp [a]
  simpa only [he] using iter n m w hw hsum hshape

theorem full_two_family
    (strict : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ k, 0 ≤ w k) → (∑ k, w k)=1 →
      ∀ p : ℝ, 1/4 ≤ p → p < 1/3 → (∀ k, w k < p) →
      (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ, 0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
      p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
        (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0))
    (p : ℝ) (hp : 0 ≤ p) (hp3 : p ≤ 1/3) (m : ℕ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (hshape : twoShape w) :
    p ≤ probAboveMean m w p := by
  exact shape_all_bias (shape_strip strict) p hp hp3 m w hw hs hshape



end BernoulliBinomial

/-!
For exceptional total B >= 4a, reflected binomial masses pair the four
head selections. For B <= 4a and n >= 212 ordinary coordinates, the
ordinary coordinates alone have strict success probability at least 1/3.
For 2 <= n <= 211, strict cutoffs give a finite collection of integer
patterns. The smaller bias max(1/4,(k-1)/(n+t)), where t is the minimum
of three explicit offsets, lies below the original bias. Kernel-decided
integer CDF certificates prove the bound there; the parent's increasing
event theorem propagates it to the original bias. All rounding,
normalization, enumeration coverage, and recurrence identities are proved.
Deleting zero coordinates and normalizing unselected coordinates preserve
the family with at most two positive exceptions. The parent's disjoint
sampling argument then propagates the upper strip to every bias in
0 <= p <= 1/3, including the endpoints.
Credit: @Ico-NLE for the independent non-Lean two-exception method and
parent reduction. The full weighted Bernoulli conjecture remains open.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R14.H1 := by
  constructor
  · intro m w hw hs p hp hp3 hsmall hex
    exact BernoulliBinomial.two_family_bound BernoulliBinomial.checkN_all w hw hs p hp hp3 hsmall hex
  · intro p hp hp3 m w hw hs hshape
    apply BernoulliBinomial.full_two_family ?_ p hp hp3 m w hw hs hshape
    intro m w hw hs p hp hp3 hsmall hex
    exact BernoulliBinomial.two_family_bound BernoulliBinomial.checkN_all w hw hs p hp hp3 hsmall hex
