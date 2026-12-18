import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1
-- Credit: @MK-Henry
-- Method: second moment of the number of assignments with the profile (9, 126, 81, 24)/40.
-- First moment: the instances with a given profile are counted exactly (type sequences times
-- C(3,t) n^3 per clause), and the type class of the empirical law has probability at least
-- 1/(m+1)^3 (multinomial theorem plus the mode inequality a! a^b <= b! a^a).
-- Pairs: for assignments with agreement k a Chernoff bound with duals x gives
-- #{I with both profiles} * prod x^(2M) <= (8 n^3 phi(k/n, x))^m. Summing over the agreement
-- reduces everything to C(n,k) phi(k/n, xs y)^(6n) <= 2^n prod y^(2M) for every k.
-- For k/n <= 5/8 the fixed duals xs give phi = 1 + 27/400 r^2 + r^3/16 (r = 2k/n - 1), and the
-- Hoeffding bound C(n,k) <= 2^n exp(-n r^2/2) (cosh x <= exp(x^2/2)) suffices.
-- For k/n >= 5/8 fifteen cells with rational duals y, a tilting point and a tangent for log phi
-- reduce the claim to cubic polynomials with rational coefficients; their Bernstein coefficients
-- and certified logarithm bounds (Mathlib error bound for the log series) are checked exactly
-- by decide +kernel on rationals.


open Finset Real

namespace FeigeH3a

/-! ## Certified bounds for logarithms of rationals -/

def lser (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | N+1 => lser x N + x ^ (N+1) / ((N:ℚ) + 1)

lemma lser_cast (x : ℚ) (N : ℕ) :
    ((lser x N : ℚ) : ℝ) = ∑ i ∈ range N, (x:ℝ) ^ (i+1) / ((i:ℝ) + 1) := by
  induction N with
  | zero => simp [lser]
  | succ N ih =>
    rw [lser, Finset.sum_range_succ, ← ih]
    push_cast
    ring

def lrem (x : ℚ) (N : ℕ) : ℚ := |x| ^ (N+1) / (1 - |x|)

lemma log_series (x : ℚ) (N : ℕ) (h : |x| < 1) :
    |((lser x N : ℚ) : ℝ) + Real.log (1 - (x:ℝ))| ≤ ((lrem x N : ℚ) : ℝ) := by
  have h' : |(x:ℝ)| < 1 := by
    have : ((|x| : ℚ) : ℝ) < 1 := by exact_mod_cast h
    simpa [Rat.cast_abs] using this
  have key := Real.abs_log_sub_add_sum_range_le h' N
  rw [lser_cast]
  have e : ((lrem x N : ℚ) : ℝ) = |(x:ℝ)| ^ (N+1) / (1 - |(x:ℝ)|) := by
    simp [lrem, Rat.cast_abs]
  rw [e]
  exact key

def l2lo : ℚ := 6931471803 / 10000000000
def l2hi : ℚ := 6931471808 / 10000000000

lemma l2lo_le : ((l2lo : ℚ) : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  have e : ((l2lo : ℚ) : ℝ) = 0.6931471803 := by norm_num [l2lo]
  rw [e]; exact h.le

lemma le_l2hi : Real.log 2 ≤ ((l2hi : ℚ) : ℝ) := by
  have h := Real.log_two_lt_d9
  have e : ((l2hi : ℚ) : ℝ) = 0.6931471808 := by norm_num [l2hi]
  rw [e]; exact h.le

-- lower bound for log z, computed at the shifted point z * 2^j / 2^k
def logLB (z : ℚ) (j k N : ℕ) : ℚ :=
  -(lser (1 - z * 2 ^ j / 2 ^ k) N) - lrem (1 - z * 2 ^ j / 2 ^ k) N - j * l2hi + k * l2lo

def logUB (z : ℚ) (N : ℕ) : ℚ := -(lser (1 - z) N) + lrem (1 - z) N

lemma logLB_le (z : ℚ) (j k N : ℕ) (hz : 0 < z) (h : |1 - z * 2 ^ j / 2 ^ k| < 1) :
    ((logLB z j k N : ℚ) : ℝ) ≤ Real.log z := by
  have hs := log_series (1 - z * 2 ^ j / 2 ^ k) N h
  have hw : ((1 : ℝ) - ((1 - z * 2 ^ j / 2 ^ k : ℚ) : ℝ)) = (z:ℝ) * 2 ^ j / 2 ^ k := by
    push_cast; ring
  rw [hw] at hs
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hlog : Real.log ((z:ℝ) * 2 ^ j / 2 ^ k) = Real.log z + j * Real.log 2 - k * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  rw [hlog] at hs
  have h1 := (abs_le.mp hs).1
  have a1 := l2lo_le
  have a2 := le_l2hi
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m1 := mul_le_mul_of_nonneg_left a2 hj
  have m2 := mul_le_mul_of_nonneg_left a1 hk
  unfold logLB
  push_cast
  linarith

lemma le_logUB (z : ℚ) (N : ℕ) (h : |1 - z| < 1) :
    Real.log z ≤ ((logUB z N : ℚ) : ℝ) := by
  have hs := log_series (1 - z) N h
  have hw : ((1 : ℝ) - ((1 - z : ℚ) : ℝ)) = (z:ℝ) := by push_cast; ring
  rw [hw] at hs
  have h1 := (abs_le.mp hs).2
  unfold logUB
  push_cast
  linarith

/-! ## The pair function φ -/

def ntp (p : Fin 3 → Bool) : ℕ := #(univ.filter (fun j : Fin 3 => p j = true))

lemma ntp_vec (x y z : Bool) : ntp ![x, y, z] = x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> decide

lemma beq_vec (x y z u v w : Bool) :
    (fun j => (![x, y, z] j == ![u, v, w] j)) = ![x == u, y == v, z == w] := by
  funext j
  fin_cases j <;> rfl

lemma sum_cons_bool {R : Type*} [AddCommMonoid R] (k : ℕ) (G : (Fin (k+1) → Bool) → R) :
    ∑ p, G p = ∑ c : Bool, ∑ y : Fin k → Bool, G (Fin.cons c y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_fin3 {R : Type*} [AddCommMonoid R] (F : (Fin 3 → Bool) → R) :
    ∑ p, F p = ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, F ![x, y, z] := by
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro x _
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro y _
  rw [sum_cons_bool]
  apply Finset.sum_congr rfl; intro z _
  rw [Fintype.sum_eq_single ![]]
  · rfl
  · intro w hw
    exact absurd (funext (fun i => Fin.elim0 i)) hw

-- normalized pair weight: the agreement probability is α
noncomputable def phi (α : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ p : Fin 3 → Bool, ∑ q : Fin 3 → Bool,
    (∏ j, (if q j then α else 1 - α)) * (x (ntp p) * x (ntp (fun j => (p j == q j)))) / 8

noncomputable def bB0 {K : Type*} [Field K] (x0 x1 x2 x3 : K) : K := (2*x0*x3 + 6*x1*x2) / 8
noncomputable def bB1 {K : Type*} [Field K] (x0 x1 x2 x3 : K) : K := (2*x0*x2 + 2*x1^2 + 2*x1*x3 + 2*x2^2) / 8
noncomputable def bB2 {K : Type*} [Field K] (x0 x1 x2 x3 : K) : K := (2*x0*x1 + 4*x1*x2 + 2*x2*x3) / 8
noncomputable def bB3 {K : Type*} [Field K] (x0 x1 x2 x3 : K) : K := (x0^2 + 3*x1^2 + 3*x2^2 + x3^2) / 8

lemma phi_eq (α : ℝ) (x : ℕ → ℝ) :
    phi α x = bB0 (x 0) (x 1) (x 2) (x 3) * (1-α)^3 + 3 * bB1 (x 0) (x 1) (x 2) (x 3) * α * (1-α)^2
      + 3 * bB2 (x 0) (x 1) (x 2) (x 3) * α^2 * (1-α) + bB3 (x 0) (x 1) (x 2) (x 3) * α^3 := by
  unfold phi
  rw [sum_fin3]
  simp only [Fintype.sum_bool]
  simp only [sum_fin3 (fun q => _), Fintype.sum_bool, beq_vec, ntp_vec, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Bool.toNat_true, Bool.toNat_false, ite_true, ite_false]
  norm_num [bB0, bB1, bB2, bB3]
  ring

noncomputable def xs (t : ℕ) : ℝ := if t = 0 then 3/10 else if t = 1 then 7/5 else if t = 2 then 9/10 else 4/5

lemma phi_xs (α : ℝ) : phi α xs = 1 + 27/400 * (2*α-1)^2 + (2*α-1)^3/16 := by
  rw [phi_eq]
  norm_num [xs, bB0, bB1, bB2, bB3]
  ring

lemma phi_pos (α : ℝ) (x : ℕ → ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hx3 : 0 < x 3) : 0 < phi α x := by
  rw [phi_eq]
  have b0 : 0 < bB0 (x 0) (x 1) (x 2) (x 3) := by unfold bB0; positivity
  have b1 : 0 < bB1 (x 0) (x 1) (x 2) (x 3) := by unfold bB1; positivity
  have b2 : 0 < bB2 (x 0) (x 1) (x 2) (x 3) := by unfold bB2; positivity
  have b3 : 0 < bB3 (x 0) (x 1) (x 2) (x 3) := by unfold bB3; positivity
  have h1' : 0 ≤ 1 - α := by linarith
  have t1 : 0 ≤ 3 * bB1 (x 0) (x 1) (x 2) (x 3) * α * (1-α)^2 := by positivity
  have t2 : 0 ≤ 3 * bB2 (x 0) (x 1) (x 2) (x 3) * α^2 * (1-α) := by positivity
  rcases le_or_gt α (1/2) with h | h
  · have : (1/2:ℝ)^3 ≤ (1-α)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have : 0 < bB0 (x 0) (x 1) (x 2) (x 3) * (1-α)^3 := by
      apply mul_pos b0; linarith [show (0:ℝ) < (1/2)^3 by norm_num]
    have : 0 ≤ bB3 (x 0) (x 1) (x 2) (x 3) * α^3 := by positivity
    linarith
  · have : 0 < bB3 (x 0) (x 1) (x 2) (x 3) * α^3 := by
      apply mul_pos b3; positivity
    have : 0 ≤ bB0 (x 0) (x 1) (x 2) (x 3) * (1-α)^3 := by positivity
    linarith

/-! ## Binomial coefficient bounds -/

lemma choose_tilt (n k : ℕ) (hk : k ≤ n) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (n.choose k : ℝ) * (θ ^ k * (1 - θ) ^ (n - k)) ≤ 1 := by
  have h := add_pow θ (1 - θ) n
  rw [add_sub_cancel, one_pow] at h
  have h1' : 0 ≤ 1 - θ := by linarith
  have hle : θ ^ k * (1 - θ) ^ (n - k) * (n.choose k : ℝ) ≤
      ∑ m ∈ range (n + 1), θ ^ m * (1 - θ) ^ (n - m) * (n.choose m : ℝ) := by
    apply Finset.single_le_sum (f := fun m => θ ^ m * (1 - θ) ^ (n - m) * (n.choose m : ℝ))
    · intro i _
      exact mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1' _)) (Nat.cast_nonneg _)
    · exact Finset.mem_range.mpr (by omega)
  rw [← h] at hle
  linarith

lemma choose_hoeff (n k : ℕ) (hk : k ≤ n) (hn : 0 < n) :
    (n.choose k : ℝ) ≤ 2 ^ n * Real.exp (-(n:ℝ) * (2 * (k:ℝ) / n - 1) ^ 2 / 2) := by
  set r : ℝ := 2 * (k:ℝ) / n - 1 with hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnr : (n:ℝ) * r = 2 * k - n := by
    rw [hr]; field_simp
  set l : ℝ := 2 * r with hl
  -- C(n,k) e^{l k} ≤ (1 + e^l)^n
  have h := add_pow (Real.exp l) 1 n
  simp only [one_pow, mul_one] at h
  have hle : Real.exp l ^ k * (n.choose k : ℝ) ≤
      ∑ m ∈ range (n + 1), Real.exp l ^ m * (n.choose m : ℝ) := by
    apply Finset.single_le_sum (f := fun m => Real.exp l ^ m * (n.choose m : ℝ))
    · intro i _
      positivity
    · exact Finset.mem_range.mpr (by omega)
  rw [← h] at hle
  -- 1 + e^l ≤ 2 e^{l/2} e^{l^2/8}
  have hc := Real.cosh_le_exp_half_sq (l/2)
  rw [Real.cosh_eq] at hc
  have hb : Real.exp l + 1 ≤ 2 * Real.exp (l/2 + l^2/8) := by
    have e1 : Real.exp l = Real.exp (l/2) * Real.exp (l/2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (l/2) * Real.exp (-(l/2)) = 1 := by
      rw [← Real.exp_add]; simp
    have e3 : Real.exp (l/2 + l^2/8) = Real.exp (l/2) * Real.exp ((l/2)^2/2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e3]
    have hp : 0 < Real.exp (l/2) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left hc hp.le
    nlinarith [this, e1, e2]
  have hpow : (Real.exp l + 1) ^ n ≤ (2 * Real.exp (l/2 + l^2/8)) ^ n :=
    pow_le_pow_left₀ (by positivity) hb n
  have hek : Real.exp l ^ k = Real.exp (k * l) := by rw [← Real.exp_nat_mul]
  have hpn : (2 * Real.exp (l/2 + l^2/8)) ^ n = 2 ^ n * Real.exp (n * (l/2 + l^2/8)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
  rw [hek] at hle
  rw [hpn] at hpow
  have hC : (n.choose k : ℝ) ≤ 2 ^ n * Real.exp (n * (l/2 + l^2/8)) * Real.exp (-(k * l)) := by
    have hpos : 0 < Real.exp (k * l) := Real.exp_pos _
    have : (n.choose k : ℝ) = Real.exp (k * l) * (n.choose k : ℝ) * Real.exp (-(k * l)) := by
      rw [mul_comm (Real.exp (k*l)), mul_assoc, ← Real.exp_add]; simp
    rw [this]
    have hneg : 0 < Real.exp (-(k * l)) := Real.exp_pos _
    exact mul_le_mul_of_nonneg_right (le_trans hle hpow) hneg.le
  rw [mul_assoc, ← Real.exp_add] at hC
  have hexp : (n:ℝ) * (l/2 + l^2/8) + -(k * l) = -(n:ℝ) * r ^ 2 / 2 := by
    rw [hl]
    have : (k:ℝ) = ((n:ℝ) * r + n) / 2 := by rw [hnr]; ring
    rw [this]; ring
  rw [hexp] at hC
  exact hC

/-! ## Region near one half: fixed duals -/

lemma inner_bound (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (hα : (k:ℝ) / n ≤ 5/8) :
    (n.choose k : ℝ) * phi ((k:ℝ) / n) xs ^ (6 * n) ≤ 2 ^ n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set r : ℝ := 2 * (k:ℝ) / n - 1 with hr
  have hα0 : 0 ≤ (k:ℝ) / n := by positivity
  have hr1 : -1 ≤ r := by
    rw [hr]; have : 0 ≤ 2 * (k:ℝ) / n := by positivity
    linarith
  have hr2 : r ≤ 1/4 := by
    rw [hr]
    have : 2 * (k:ℝ) / n = 2 * ((k:ℝ) / n) := by ring
    rw [this]; linarith
  have hphi : phi ((k:ℝ) / n) xs = 1 + (27/400 * r^2 + r^3/16) := by
    rw [phi_xs, hr]; ring
  set u : ℝ := 27/400 * r^2 + r^3/16 with hu
  have hu1 : 0 ≤ 1 + u := by
    rw [hu]
    have : -1 ≤ r^3 := by nlinarith [sq_nonneg r, sq_nonneg (r+1)]
    nlinarith [sq_nonneg r]
  have hphi_le : phi ((k:ℝ) / n) xs ^ (6 * n) ≤ Real.exp (6 * n * u) := by
    rw [hphi]
    have e : Real.exp (6 * n * u) = Real.exp u ^ (6 * n) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    apply pow_le_pow_left₀ hu1
    have := Real.add_one_le_exp u
    linarith
  have hC := choose_hoeff n k hk hn
  rw [← hr] at hC
  have hprod : (n.choose k : ℝ) * phi ((k:ℝ) / n) xs ^ (6 * n) ≤
      2 ^ n * Real.exp (-(n:ℝ) * r ^ 2 / 2) * Real.exp (6 * n * u) := by
    apply mul_le_mul hC hphi_le (pow_nonneg (by rw [hphi]; exact hu1) _) (by positivity)
  rw [mul_assoc, ← Real.exp_add] at hprod
  have hneg : -(n:ℝ) * r ^ 2 / 2 + 6 * n * u ≤ 0 := by
    rw [hu]
    have : -(n:ℝ) * r ^ 2 / 2 + 6 * n * (27/400 * r^2 + r^3/16) = n * r^2 * (3/8 * r - 19/200) := by ring
    rw [this]
    have h3 : 3/8 * r - 19/200 ≤ 0 := by linarith
    have : 0 ≤ (n:ℝ) * r^2 := by positivity
    nlinarith
  have : Real.exp (-(n:ℝ) * r ^ 2 / 2 + 6 * n * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact hneg
  calc (n.choose k : ℝ) * phi ((k:ℝ) / n) xs ^ (6 * n)
      ≤ 2 ^ n * Real.exp (-(n:ℝ) * r ^ 2 / 2 + 6 * n * u) := hprod
    _ ≤ 2 ^ n * 1 := by apply mul_le_mul_of_nonneg_left this; positivity
    _ = 2 ^ n := by ring

/-! ## Cells for the region beyond 5/8 -/

structure Cell where
  lo : ℚ
  hi : ℚ
  th : ℚ
  P0 : ℚ
  y0 : ℚ
  y1 : ℚ
  y2 : ℚ
  y3 : ℚ
  jt : ℕ
  j1 : ℕ
  k0 : ℕ

def NL : ℕ := 40

-- Bernstein coefficients, on [lo, lo + w], of the cubic e0 + e1 a + e2 a^2 + e3 a^3
noncomputable def dd0 {K : Type*} [Field K] (e0 e1 e2 e3 lo : K) : K := e0 + e1*lo + e2*lo^2 + e3*lo^3
noncomputable def dd1 {K : Type*} [Field K] (e1 e2 e3 lo w : K) : K := (e1 + 2*e2*lo + 3*e3*lo^2) * w
noncomputable def dd2 {K : Type*} [Field K] (e2 e3 lo w : K) : K := (e2 + 3*e3*lo) * w^2
noncomputable def dd3 {K : Type*} [Field K] (e3 w : K) : K := e3 * w^3
noncomputable def bb0 {K : Type*} [Field K] (e0 e1 e2 e3 lo : K) : K := dd0 e0 e1 e2 e3 lo
noncomputable def bb1 {K : Type*} [Field K] (e0 e1 e2 e3 lo w : K) : K := dd0 e0 e1 e2 e3 lo + dd1 e1 e2 e3 lo w / 3
noncomputable def bb2 {K : Type*} [Field K] (e0 e1 e2 e3 lo w : K) : K :=
  dd0 e0 e1 e2 e3 lo + 2 * dd1 e1 e2 e3 lo w / 3 + dd2 e2 e3 lo w / 3
noncomputable def bb3 {K : Type*} [Field K] (e0 e1 e2 e3 lo w : K) : K :=
  dd0 e0 e1 e2 e3 lo + dd1 e1 e2 e3 lo w + dd2 e2 e3 lo w + dd3 e3 w

lemma cubic_le_zero (e0 e1 e2 e3 lo w α : ℝ) (hw : 0 < w) (h1 : lo ≤ α) (h2 : α ≤ lo + w)
    (b0 : bb0 e0 e1 e2 e3 lo ≤ 0) (b1 : bb1 e0 e1 e2 e3 lo w ≤ 0)
    (b2 : bb2 e0 e1 e2 e3 lo w ≤ 0) (b3 : bb3 e0 e1 e2 e3 lo w ≤ 0) :
    e0 + e1*α + e2*α^2 + e3*α^3 ≤ 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, α = lo + w * u := ⟨(α - lo) / w, by field_simp; ring⟩
  have hu0 : 0 ≤ u := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hu1 : u ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have key : e0 + e1*(lo + w*u) + e2*(lo + w*u)^2 + e3*(lo + w*u)^3 =
      bb0 e0 e1 e2 e3 lo * (1-u)^3 + 3 * bb1 e0 e1 e2 e3 lo w * u * (1-u)^2
        + 3 * bb2 e0 e1 e2 e3 lo w * u^2 * (1-u) + bb3 e0 e1 e2 e3 lo w * u^3 := by
    unfold bb0 bb1 bb2 bb3 dd0 dd1 dd2 dd3
    ring
  rw [key]
  have v : 0 ≤ 1 - u := by linarith
  have t0 : bb0 e0 e1 e2 e3 lo * (1-u)^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg b0 (by positivity)
  have t1 : 3 * bb1 e0 e1 e2 e3 lo w * u * (1-u)^2 ≤ 0 := by
    have : 0 ≤ u * (1-u)^2 := by positivity
    nlinarith
  have t2 : 3 * bb2 e0 e1 e2 e3 lo w * u^2 * (1-u) ≤ 0 := by
    have : 0 ≤ u^2 * (1-u) := by positivity
    nlinarith
  have t3 : bb3 e0 e1 e2 e3 lo w * u^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg b3 (by positivity)
  linarith

def cLt (c : Cell) : ℚ := logLB c.th c.jt 0 NL
def cL1 (c : Cell) : ℚ := logLB (1 - c.th) c.j1 0 NL
def cUP (c : Cell) : ℚ := logUB c.P0 NL
def cLy0 (c : Cell) : ℚ := logLB c.y0 0 c.k0 NL
def cLy1 (c : Cell) : ℚ := logLB c.y1 0 0 NL
def cLy2 (c : Cell) : ℚ := logLB c.y2 0 0 NL
def cLy3 (c : Cell) : ℚ := logLB c.y3 0 0 NL
def cA (c : Cell) : ℚ := -cL1 c + 6 * cUP c - 6 - l2lo -
  (9/20 * cLy0 c + 63/10 * cLy1 c + 81/20 * cLy2 c + 6/5 * cLy3 c)
def cB (c : Cell) : ℚ := -cLt c + cL1 c
def cX0 (c : Cell) : ℚ := 3/10 * c.y0
def cX1 (c : Cell) : ℚ := 7/5 * c.y1
def cX2 (c : Cell) : ℚ := 9/10 * c.y2
def cX3 (c : Cell) : ℚ := 4/5 * c.y3
noncomputable def cQ0 (c : Cell) : ℚ := bB0 (cX0 c) (cX1 c) (cX2 c) (cX3 c)
noncomputable def cQ1 (c : Cell) : ℚ := bB1 (cX0 c) (cX1 c) (cX2 c) (cX3 c)
noncomputable def cQ2 (c : Cell) : ℚ := bB2 (cX0 c) (cX1 c) (cX2 c) (cX3 c)
noncomputable def cQ3 (c : Cell) : ℚ := bB3 (cX0 c) (cX1 c) (cX2 c) (cX3 c)
noncomputable def ce0 (c : Cell) : ℚ := cA c + 6 * cQ0 c / c.P0
noncomputable def ce1 (c : Cell) : ℚ := cB c + 6 * (-3 * cQ0 c + 3 * cQ1 c) / c.P0
noncomputable def ce2 (c : Cell) : ℚ := 6 * (3 * cQ0 c - 6 * cQ1 c + 3 * cQ2 c) / c.P0
noncomputable def ce3 (c : Cell) : ℚ := 6 * (-cQ0 c + 3 * cQ1 c - 3 * cQ2 c + cQ3 c) / c.P0

noncomputable def cellOK (c : Cell) : Bool :=
  [decide (0 ≤ c.lo), decide (c.lo < c.hi), decide (c.hi ≤ 1), decide (0 < c.th),
   decide (c.th < 1), decide (0 < c.P0), decide (|1 - c.P0| < 1), decide (0 < c.y0),
   decide (0 < c.y1), decide (0 < c.y2), decide (0 < c.y3),
   decide (|1 - c.th * 2 ^ c.jt / 2 ^ 0| < 1),
   decide (|1 - (1 - c.th) * 2 ^ c.j1 / 2 ^ 0| < 1),
   decide (|1 - c.y0 * 2 ^ 0 / 2 ^ c.k0| < 1), decide (|1 - c.y1 * 2 ^ 0 / 2 ^ 0| < 1),
   decide (|1 - c.y2 * 2 ^ 0 / 2 ^ 0| < 1), decide (|1 - c.y3 * 2 ^ 0 / 2 ^ 0| < 1),
   decide (bb0 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo ≤ 0),
   decide (bb1 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0),
   decide (bb2 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0),
   decide (bb3 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0)].all id

lemma cellOK_iff (c : Cell) (h : cellOK c = true) :
    0 ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ 1 ∧ 0 < c.th ∧ c.th < 1 ∧ 0 < c.P0 ∧ |1 - c.P0| < 1 ∧
    0 < c.y0 ∧ 0 < c.y1 ∧ 0 < c.y2 ∧ 0 < c.y3 ∧
    |1 - c.th * 2 ^ c.jt / 2 ^ 0| < 1 ∧ |1 - (1 - c.th) * 2 ^ c.j1 / 2 ^ 0| < 1 ∧
    |1 - c.y0 * 2 ^ 0 / 2 ^ c.k0| < 1 ∧ |1 - c.y1 * 2 ^ 0 / 2 ^ 0| < 1 ∧
    |1 - c.y2 * 2 ^ 0 / 2 ^ 0| < 1 ∧ |1 - c.y3 * 2 ^ 0 / 2 ^ 0| < 1 ∧
    bb0 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo ≤ 0 ∧
    bb1 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0 ∧
    bb2 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0 ∧
    bb3 (ce0 c) (ce1 c) (ce2 c) (ce3 c) c.lo (c.hi - c.lo) ≤ 0 := by
  unfold cellOK at h
  simp only [List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h

def yv (c : Cell) (t : ℕ) : ℝ :=
  if t = 0 then (c.y0 : ℝ) else if t = 1 then (c.y1 : ℝ) else if t = 2 then (c.y2 : ℝ) else (c.y3 : ℝ)

lemma cast_bb {a b c d lo w : ℚ} :
    ((bb0 a b c d lo : ℚ) : ℝ) = bb0 (a:ℝ) b c d lo ∧
    ((bb1 a b c d lo w : ℚ) : ℝ) = bb1 (a:ℝ) b c d lo w ∧
    ((bb2 a b c d lo w : ℚ) : ℝ) = bb2 (a:ℝ) b c d lo w ∧
    ((bb3 a b c d lo w : ℚ) : ℝ) = bb3 (a:ℝ) b c d lo w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [bb0, bb1, bb2, bb3, dd0, dd1, dd2, dd3]
    push_cast
    ring

theorem cell_sound (c : Cell) (h : cellOK c = true) (α : ℝ) (h1 : (c.lo:ℝ) ≤ α) (h2 : α ≤ (c.hi:ℝ)) :
    -α * Real.log c.th - (1 - α) * Real.log (1 - (c.th:ℝ)) +
        6 * Real.log (phi α (fun t => xs t * yv c t)) ≤
      Real.log 2 + (9/20 * Real.log c.y0 + 63/10 * Real.log c.y1 + 81/20 * Real.log c.y2 +
        6/5 * Real.log c.y3) := by
  obtain ⟨hlo, hlohi, hhi, hth0, hth1, hP0, hP0a, hy0, hy1, hy2, hy3, ht, ht1, hy0a, hy1a,
    hy2a, hy3a, b0, b1, b2, b3⟩ := cellOK_iff c h
  have hLt : ((cLt c : ℚ) : ℝ) ≤ Real.log c.th := logLB_le c.th c.jt 0 NL hth0 ht
  have hL1 : ((cL1 c : ℚ) : ℝ) ≤ Real.log (1 - (c.th:ℝ)) := by
    have := logLB_le (1 - c.th) c.j1 0 NL (by linarith) ht1
    have e : (((1 - c.th : ℚ)) : ℝ) = 1 - (c.th:ℝ) := by push_cast; ring
    rw [e] at this
    exact this
  have hUP : Real.log c.P0 ≤ ((cUP c : ℚ) : ℝ) := le_logUB c.P0 NL (by simpa using hP0a)
  have hLy0 : ((cLy0 c : ℚ) : ℝ) ≤ Real.log c.y0 := logLB_le c.y0 0 c.k0 NL hy0 hy0a
  have hLy1 : ((cLy1 c : ℚ) : ℝ) ≤ Real.log c.y1 := logLB_le c.y1 0 0 NL hy1 hy1a
  have hLy2 : ((cLy2 c : ℚ) : ℝ) ≤ Real.log c.y2 := logLB_le c.y2 0 0 NL hy2 hy2a
  have hLy3 : ((cLy3 c : ℚ) : ℝ) ≤ Real.log c.y3 := logLB_le c.y3 0 0 NL hy3 hy3a
  have hl2 := l2lo_le
  have hα0 : 0 ≤ α := le_trans (by exact_mod_cast hlo) h1
  have hα1 : α ≤ 1 := le_trans h2 (by exact_mod_cast hhi)
  have hP0' : (0:ℝ) < c.P0 := by exact_mod_cast hP0
  have hy0' : (0:ℝ) < c.y0 := by exact_mod_cast hy0
  have hy1' : (0:ℝ) < c.y1 := by exact_mod_cast hy1
  have hy2' : (0:ℝ) < c.y2 := by exact_mod_cast hy2
  have hy3' : (0:ℝ) < c.y3 := by exact_mod_cast hy3
  set ph := phi α (fun t => xs t * yv c t) with hph
  have hphpos : 0 < ph := by
    apply phi_pos α _ hα0 hα1 <;> simp [xs, yv] <;> positivity
  -- log φ ≤ log P0 + φ/P0 - 1
  have hlogph : Real.log ph ≤ Real.log c.P0 + ph / c.P0 - 1 := by
    have e : Real.log ph = Real.log c.P0 + Real.log (ph / c.P0) := by
      rw [Real.log_div hphpos.ne' hP0'.ne']; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (div_pos hphpos hP0')
    linarith
  -- the cubic bound
  have hw : (0:ℝ) < (c.hi:ℝ) - c.lo := by
    have : (c.lo:ℝ) < c.hi := by exact_mod_cast hlohi
    linarith
  obtain ⟨cb0, cb1, cb2, cb3⟩ := (cast_bb (a := ce0 c) (b := ce1 c) (c := ce2 c) (d := ce3 c)
    (lo := c.lo) (w := c.hi - c.lo))
  have r0 : bb0 ((ce0 c : ℚ) : ℝ) (ce1 c) (ce2 c) (ce3 c) c.lo ≤ 0 := by
    rw [← cb0]; exact_mod_cast b0
  have r1 : bb1 ((ce0 c : ℚ) : ℝ) (ce1 c) (ce2 c) (ce3 c) c.lo ((c.hi - c.lo : ℚ) : ℝ) ≤ 0 := by
    rw [← cb1]; exact_mod_cast b1
  have r2 : bb2 ((ce0 c : ℚ) : ℝ) (ce1 c) (ce2 c) (ce3 c) c.lo ((c.hi - c.lo : ℚ) : ℝ) ≤ 0 := by
    rw [← cb2]; exact_mod_cast b2
  have r3 : bb3 ((ce0 c : ℚ) : ℝ) (ce1 c) (ce2 c) (ce3 c) c.lo ((c.hi - c.lo : ℚ) : ℝ) ≤ 0 := by
    rw [← cb3]; exact_mod_cast b3
  have hcast : ((c.hi - c.lo : ℚ) : ℝ) = (c.hi:ℝ) - c.lo := by push_cast; ring
  rw [hcast] at r1 r2 r3
  have hcub := cubic_le_zero _ _ _ _ _ _ α hw h1 (by linarith) r0 r1 r2 r3
  have hE : ((ce0 c : ℚ) : ℝ) + (ce1 c : ℝ) * α + (ce2 c : ℝ) * α^2 + (ce3 c : ℝ) * α^3 =
      (cA c : ℝ) + (cB c : ℝ) * α + 6 * ph / c.P0 := by
    rw [hph, phi_eq]
    simp only [ce0, ce1, ce2, ce3, cQ0, cQ1, cQ2, cQ3, cX0, cX1, cX2, cX3, xs, yv, bB0, bB1, bB2,
      bB3]
    push_cast
    norm_num
    field_simp
    ring
  have hAc : (cA c : ℝ) = -(cL1 c : ℝ) + 6 * (cUP c : ℝ) - 6 - (l2lo : ℝ) -
      (9/20 * (cLy0 c : ℝ) + 63/10 * (cLy1 c : ℝ) + 81/20 * (cLy2 c : ℝ) + 6/5 * (cLy3 c : ℝ)) := by
    simp only [cA]; push_cast; ring
  have hBc : (cB c : ℝ) = -(cLt c : ℝ) + (cL1 c : ℝ) := by
    simp only [cB]; push_cast; ring
  have m1 := mul_le_mul_of_nonneg_left hLt hα0
  have m2 := mul_le_mul_of_nonneg_left hL1 (show (0:ℝ) ≤ 1 - α by linarith)
  rw [hE, hAc, hBc] at hcub
  have hdiv : 6 * ph / c.P0 = 6 * (ph / c.P0) := by ring
  rw [hdiv] at hcub
  linarith [m1, m2, hlogph, hUP, hLy0, hLy1, hLy2, hLy3, hl2]
def cells : List Cell := [
  ⟨(5/8), (13/20), (51/80), (4999/5000), (209/200), (247/250), (249/250), (1029/1000), 1, 1, 0⟩,
  ⟨(13/20), (27/40), (53/80), (5001/5000), (213/200), (983/1000), (249/250), (519/500), 1, 1, 0⟩,
  ⟨(27/40), (7/10), (11/16), (9999/10000), (1089/1000), (122/125), (997/1000), (1047/1000), 0, 2, 0⟩,
  ⟨(7/10), (29/40), (57/80), (2501/2500), (1119/1000), (969/1000), (499/500), (132/125), 0, 2, 0⟩,
  ⟨(29/40), (3/4), (59/80), (9999/10000), (1153/1000), (24/25), 1, (213/200), 0, 2, 0⟩,
  ⟨(3/4), (31/40), (61/80), (2499/2500), (1193/1000), (19/20), (1003/1000), (537/500), 0, 2, 0⟩,
  ⟨(31/40), (4/5), (63/80), (2499/2500), (1239/1000), (47/50), (503/500), (541/500), 0, 2, 0⟩,
  ⟨(4/5), (33/40), (13/16), (4999/5000), (1291/1000), (929/1000), (1011/1000), (136/125), 0, 2, 0⟩,
  ⟨(33/40), (17/20), (67/80), (10003/10000), (1349/1000), (459/500), (127/125), (547/500), 0, 3, 1⟩,
  ⟨(17/20), (7/8), (69/80), (2499/2500), (353/250), (453/500), (1021/1000), (1099/1000), 0, 3, 1⟩,
  ⟨(7/8), (9/10), (71/80), (10007/10000), (37/25), (179/200), (1027/1000), (138/125), 0, 3, 1⟩,
  ⟨(9/10), (37/40), (73/80), (5001/5000), (1553/1000), (883/1000), (1033/1000), (277/250), 0, 3, 1⟩,
  ⟨(37/40), (19/20), (15/16), (2001/2000), (407/250), (109/125), (1039/1000), (1111/1000), 0, 4, 1⟩,
  ⟨(19/20), (39/40), (77/80), (2501/2500), (1707/1000), (861/1000), (209/200), (557/500), 0, 5, 1⟩,
  ⟨(39/40), 1, (79/80), (9997/10000), (893/500), (17/20), (1051/1000), (1117/1000), 0, 6, 1⟩]

def covers : List Cell → ℚ → ℚ → Bool
  | [], _, _ => false
  | c :: l, a, b => decide (c.lo ≤ a) && (decide (b ≤ c.hi) || covers l c.hi b)

lemma covers_sound (l : List Cell) : ∀ (a b : ℚ), covers l a b = true → ∀ α : ℝ, (a:ℝ) ≤ α → α ≤ b →
    ∃ c ∈ l, (c.lo:ℝ) ≤ α ∧ α ≤ c.hi := by
  induction l with
  | nil => intro a b h; simp [covers] at h
  | cons c l ih =>
    intro a b h α ha hb
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hca, hrest⟩ := h
    have hca' : (c.lo:ℝ) ≤ a := by exact_mod_cast hca
    by_cases hα : α ≤ (c.hi:ℝ)
    · exact ⟨c, List.mem_cons_self .., by linarith, hα⟩
    · push_neg at hα
      rcases hrest with hb' | hl
      · have : (b:ℝ) ≤ c.hi := by exact_mod_cast hb'
        linarith
      · obtain ⟨c', hc', h1, h2⟩ := ih c.hi b hl α hα.le hb
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

lemma cells_ok : cells.all cellOK = true := by decide +kernel

lemma cells_cover : covers cells (5/8) 1 = true := by decide +kernel

/-! ## The bound for one agreement count -/

lemma outer_bound (q k : ℕ) (hq : 0 < q) (hk : k ≤ 40 * q)
    (hα : (5/8 : ℝ) ≤ (k:ℝ) / ((40 * q : ℕ) : ℝ)) :
    ∃ y : ℕ → ℝ, (∀ t, 0 < y t) ∧
      (((40 * q).choose k : ℕ) : ℝ) * phi ((k:ℝ) / ((40 * q : ℕ) : ℝ)) (fun t => xs t * y t) ^ (240 * q)
        ≤ 2 ^ (40 * q) * (y 0 ^ (18 * q) * y 1 ^ (252 * q) * y 2 ^ (162 * q) * y 3 ^ (48 * q)) := by
  set n : ℕ := 40 * q with hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set α : ℝ := (k:ℝ) / (n:ℝ) with hαdef
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hn']; exact_mod_cast hk
  obtain ⟨c, hc, hc1, hc2⟩ := covers_sound cells (5/8) 1 cells_cover α (by push_cast; linarith)
    (by push_cast; linarith)
  have hok : cellOK c = true := List.all_eq_true.mp cells_ok c hc
  have hs := cell_sound c hok α hc1 hc2
  -- positivity facts from the check
  obtain ⟨-, -, -, hth0, hth1, -, -, hy0, hy1, hy2, hy3, -⟩ := cellOK_iff c hok
  refine ⟨yv c, ?_, ?_⟩
  · intro t
    unfold yv
    split_ifs <;> exact_mod_cast (by assumption)
  have hth0' : (0:ℝ) < c.th := by exact_mod_cast hth0
  have hth1' : (c.th:ℝ) < 1 := by exact_mod_cast hth1
  have hy0' : (0:ℝ) < c.y0 := by exact_mod_cast hy0
  have hy1' : (0:ℝ) < c.y1 := by exact_mod_cast hy1
  have hy2' : (0:ℝ) < c.y2 := by exact_mod_cast hy2
  have hy3' : (0:ℝ) < c.y3 := by exact_mod_cast hy3
  have hα0 : 0 ≤ α := by positivity
  set ph := phi α (fun t => xs t * yv c t) with hph
  have hphpos : 0 < ph := by
    apply phi_pos α _ hα0 hα1 <;> simp [xs, yv] <;> positivity
  -- tilting bound for the binomial coefficient
  have htilt := choose_tilt n k hk (c.th:ℝ) hth0'.le hth1'.le
  have hCpos : (0:ℝ) < (n.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hk
  have hlogC : Real.log (n.choose k : ℕ) + k * Real.log c.th + (n - k : ℕ) * Real.log (1 - (c.th:ℝ)) ≤ 0 := by
    have h1m : (0:ℝ) < 1 - c.th := by linarith
    have hA : (0:ℝ) < (c.th:ℝ) ^ k := by positivity
    have hB : (0:ℝ) < (1 - (c.th:ℝ)) ^ (n - k) := by positivity
    have hpos : 0 < (n.choose k : ℝ) * ((c.th:ℝ) ^ k * (1 - (c.th:ℝ)) ^ (n - k)) := by positivity
    have := Real.log_le_log hpos htilt
    rw [Real.log_one, Real.log_mul hCpos.ne' (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      Real.log_pow, Real.log_pow] at this
    linarith
  have hnk : ((n - k : ℕ) : ℝ) = n - k := by push_cast [Nat.cast_sub hk]; ring
  rw [hnk] at hlogC
  have hk_eq : (k:ℝ) = n * α := by rw [hαdef]; field_simp
  -- scale the cell inequality by n
  have hsn := mul_le_mul_of_nonneg_left hs hn'.le
  have hq' : (n:ℝ) = 40 * q := by rw [hn]; push_cast; ring
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul hCpos.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow]
  simp only [yv, if_true, show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega,
    show (3:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 1 by omega,
    show (3:ℕ) ≠ 2 by omega, if_false]
  push_cast
  rw [hk_eq] at hlogC
  rw [hq'] at hsn hlogC ⊢
  linarith [hsn, hlogC]

theorem per_k (q k : ℕ) (hq : 0 < q) (hk : k ≤ 40 * q) :
    ∃ y : ℕ → ℝ, (∀ t, 0 < y t) ∧
      (((40 * q).choose k : ℕ) : ℝ) * phi ((k:ℝ) / ((40 * q : ℕ) : ℝ)) (fun t => xs t * y t) ^ (240 * q)
        ≤ 2 ^ (40 * q) * (y 0 ^ (18 * q) * y 1 ^ (252 * q) * y 2 ^ (162 * q) * y 3 ^ (48 * q)) := by
  by_cases hα : (5/8 : ℝ) ≤ (k:ℝ) / ((40 * q : ℕ) : ℝ)
  · exact outer_bound q k hq hk hα
  · push_neg at hα
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    have hx : (fun t => xs t * (fun _ => (1:ℝ)) t) = xs := by funext t; simp
    rw [hx]
    have := inner_bound (40 * q) k (by omega) hk hα.le
    simp only [one_pow, mul_one]
    have e : 6 * (40 * q) = 240 * q := by ring
    rw [e] at this
    exact this

end FeigeH3a

open Finset

namespace FeigeH3a

section Clause

variable {n : ℕ}

-- flipping signs so that the truth value of a literal becomes its sign
def flipE (a : Fin n → Bool) : Fin n × Bool ≃ Fin n × Bool where
  toFun x := (x.1, decide (a x.1 = x.2))
  invFun x := (x.1, if x.2 then a x.1 else !a x.1)
  left_inv x := by
    rcases x with ⟨v, s⟩
    cases h : a v <;> cases s <;> simp [h]
  right_inv x := by
    rcases x with ⟨v, t⟩
    cases h : a v <;> cases t <;> simp [h]

def splitE : (Fin 3 → Fin n × Bool) ≃ (Fin 3 → Fin n) × (Fin 3 → Bool) where
  toFun c := (fun j => (c j).1, fun j => (c j).2)
  invFun q := fun j => (q.1 j, q.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_sign_nat (F : (Fin 3 → Fin n) → (Fin 3 → Bool) → ℕ) :
    ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).1) (fun j => (c j).2) =
      ∑ vs : Fin 3 → Fin n, ∑ p : Fin 3 → Bool, F vs p := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv splitE _ _ (fun c => rfl)

theorem card_bool_fun_eq_choose {Q : Type*} [Fintype Q] [DecidableEq Q] (r : ℕ) :
    #(univ.filter (fun y : Q → Bool => #(univ.filter (fun q => y q = true)) = r)) =
      (Fintype.card Q).choose r := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun y _ => univ.filter (fun q => y q = true))
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp [Finset.mem_powersetCard, hy]
  · intro y1 _ y2 _ h
    funext q
    have := congrArg (fun s => q ∈ s) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases h1 : y1 q <;> cases h2 : y2 q <;> simp_all
  · intro s hs
    refine ⟨fun q => decide (q ∈ s), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact (Finset.mem_powersetCard.mp hs).2
    · ext q; simp

-- the type of a clause: the number of its true literals
def ctype (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : ℕ :=
  #(univ.filter (fun k : Fin 3 => a (c k).1 = (c k).2))

lemma ctype_le (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : ctype a c ≤ 3 := by
  unfold ctype
  have := Finset.card_le_univ (univ.filter (fun k : Fin 3 => a (c k).1 = (c k).2))
  simpa using this

def ctypeF (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : Fin 4 :=
  ⟨ctype a c, by have := ctype_le a c; omega⟩

theorem card_clause_type (a : Fin n → Bool) (t : ℕ) :
    #(univ.filter (fun c : Fin 3 → Fin n × Bool =>
        #(univ.filter (fun k : Fin 3 => a (c k).1 = (c k).2)) = t)) =
      Nat.choose 3 t * n ^ 3 := by
  rw [Finset.card_filter]
  have e1 : ∑ c : Fin 3 → Fin n × Bool,
      (if #(univ.filter (fun k : Fin 3 => a (c k).1 = (c k).2)) = t then 1 else 0) =
      ∑ c : Fin 3 → Fin n × Bool,
      (if #(univ.filter (fun k : Fin 3 => (c k).2 = true)) = t then 1 else 0) := by
    apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (flipE a))
    intro c
    simp [Equiv.arrowCongr, flipE]
  rw [e1, sum_sign_nat (fun _ p => if #(univ.filter (fun k : Fin 3 => p k = true)) = t
    then 1 else 0)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.card_filter,
    card_bool_fun_eq_choose, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

theorem card_clause_typeF (a : Fin n → Bool) (s : Fin 4) :
    #(univ.filter (fun c : Fin 3 → Fin n × Bool => ctypeF a c = s)) =
      Nat.choose 3 s * n ^ 3 := by
  rw [← card_clause_type a s]
  congr 1
  apply Finset.filter_congr
  intro c _
  simp [ctypeF, ctype, Fin.ext_iff]

end Clause

theorem card_fiber_type (n m : ℕ) (a : Fin n → Bool) (τ : Fin m → Fin 4) :
    #(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => (fun j => ctypeF a (I j)) = τ)) =
      ∏ t : Fin 4, ((Nat.choose 3 t) * n ^ 3) ^ #(univ.filter (fun j => τ j = t)) := by
  have h1 : univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
      (fun j => ctypeF a (I j)) = τ) =
      Fintype.piFinset (fun j => univ.filter (fun c => ctypeF a c = τ j)) := by
    ext I
    simp [Fintype.mem_piFinset, funext_iff]
  rw [h1, Fintype.card_piFinset]
  simp only [card_clause_typeF]
  rw [← Finset.prod_fiberwise' univ τ (fun t : Fin 4 => Nat.choose 3 t * n ^ 3)]
  apply Finset.prod_congr rfl
  intro t _
  rw [Finset.prod_const]

theorem count_prof (n m : ℕ) (a : Fin n → Bool) (M : Fin 4 → ℕ) :
    #(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∀ t : Fin 4, #(univ.filter (fun j : Fin m =>
          #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) = M t)) =
      #(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = M t)) *
        ∏ t : Fin 4, ((Nat.choose 3 t) * n ^ 3) ^ (M t) := by
  set Q : (Fin m → Fin 4) → Prop := fun τ => ∀ t, #(univ.filter (fun j => τ j = t)) = M t
    with hQ
  let T : (Fin m → Fin 3 → Fin n × Bool) → (Fin m → Fin 4) := fun I j => ctypeF a (I j)
  have hfil : univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∀ t : Fin 4, #(univ.filter (fun j : Fin m =>
          #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) = M t) =
      univ.filter (fun I => Q (T I)) := by
    apply Finset.filter_congr
    intro I _
    simp only [hQ, T, ctypeF, ctype, Fin.ext_iff]
  rw [hfil, Finset.card_eq_sum_card_fiberwise (f := T) (t := univ.filter Q)
    (by intro I hI; simpa using hI)]
  have hfib : ∀ τ ∈ univ.filter Q,
      #(univ.filter (fun I => Q (T I)) |>.filter (fun I => T I = τ)) =
        ∏ t : Fin 4, ((Nat.choose 3 t) * n ^ 3) ^ (M t) := by
    intro τ hτ
    have hτ' : Q τ := by simpa using hτ
    have e : (univ.filter (fun I => Q (T I)) |>.filter (fun I => T I = τ)) =
        univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
          (fun j => ctypeF a (I j)) = τ) := by
      ext I
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; refine ⟨?_, h⟩
        show Q (T I)
        have : T I = τ := h
        rw [this]; exact hτ'
    rw [e, card_fiber_type]
    apply Finset.prod_congr rfl
    intro t _
    rw [hτ' t]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

end FeigeH3a

open Finset

namespace FeigeH3a

open scoped Nat

/-- Exponent vector of a function, as a finitely supported function. -/
noncomputable def expVec (k : Fin 4 → ℕ) : Fin 4 →₀ ℕ := ∑ t, Finsupp.single t (k t)

lemma expVec_apply (k : Fin 4 → ℕ) (s : Fin 4) : expVec k s = k s := by
  classical
  simp [expVec, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma expVec_inj {k l : Fin 4 → ℕ} : expVec k = expVec l ↔ k = l := by
  constructor
  · intro h
    funext s
    rw [← expVec_apply k s, ← expVec_apply l s, h]
  · intro h
    rw [h]

/-- The size of a type class equals the multinomial coefficient. -/
theorem card_typeClass_eq_multinomial (m : ℕ) (N : Fin 4 → ℕ) (hN : ∑ t, N t = m) :
    #(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = N t)) =
      Nat.multinomial univ N := by
  classical
  have h1 : ((∑ t, (MvPolynomial.X t : MvPolynomial (Fin 4) ℕ)) ^ m).coeff (expVec N) =
      #(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = N t)) := by
    rw [Fintype.sum_pow, MvPolynomial.coeff_sum, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro τ _
    have hX : ∀ j, (MvPolynomial.X (τ j) : MvPolynomial (Fin 4) ℕ) =
        MvPolynomial.monomial (Finsupp.single (τ j) 1) 1 := fun j => rfl
    simp_rw [hX]
    rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
    congr 1
    apply propext
    rw [Finsupp.ext_iff]
    apply forall_congr'
    intro t
    rw [expVec_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have h2 : ((∑ t, (MvPolynomial.X t : MvPolynomial (Fin 4) ℕ)) ^ m).coeff (expVec N) =
      Nat.multinomial univ N := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hterm : ∀ k : Fin 4 → ℕ,
        MvPolynomial.coeff (expVec N)
          (((Nat.multinomial univ k : ℕ) : MvPolynomial (Fin 4) ℕ) *
            ∏ t, (MvPolynomial.X t : MvPolynomial (Fin 4) ℕ) ^ k t) =
          if k = N then Nat.multinomial univ k else 0 := by
      intro k
      rw [← nsmul_eq_mul, MvPolynomial.coeff_smul]
      simp_rw [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
      have : (∑ t, Finsupp.single t (k t)) = expVec k := rfl
      rw [this]
      by_cases hk : k = N
      · subst hk
        simp
      · simp [hk, expVec_inj]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
    rw [if_pos]
    rw [mem_piAntidiag]
    exact ⟨hN, fun i _ => mem_univ i⟩
  rw [← h1, h2]

/-- Key one-dimensional inequality `a! * a^n ≤ n! * a^a`. -/
lemma factorial_mul_pow_le (a n : ℕ) : a ! * a ^ n ≤ n ! * a ^ a := by
  rcases le_total a n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 := Nat.factorial_mul_pow_sub_le_factorial h
    rw [Nat.add_sub_cancel_left] at h3
    calc a ! * a ^ (a + k) = (a ! * a ^ k) * a ^ a := by rw [pow_add]; ring
      _ ≤ (a + k)! * a ^ a := Nat.mul_le_mul_right _ h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 := Nat.factorial_mul_descFactorial (n := n + k) (k := k) (by omega)
    rw [Nat.add_sub_cancel] at h3
    have h4 := Nat.descFactorial_le_pow (n + k) k
    calc (n + k)! * (n + k) ^ n = n ! * (n + k).descFactorial k * (n + k) ^ n := by rw [h3]
      _ ≤ n ! * (n + k) ^ k * (n + k) ^ n := by gcongr
      _ = n ! * (n + k) ^ (n + k) := by rw [add_comm n k, pow_add]; ring

/-- Mode inequality in natural numbers. -/
lemma multinomial_mode_nat (m : ℕ) (M N : Fin 4 → ℕ) (hM : ∑ t, M t = m) (hN : ∑ t, N t = m) :
    Nat.multinomial univ N * ∏ t, M t ^ N t ≤ Nat.multinomial univ M * ∏ t, M t ^ M t := by
  have hA : (∏ t, (N t)!) * Nat.multinomial univ N = m ! := by rw [Nat.multinomial_spec, hN]
  have hB : (∏ t, (M t)!) * Nat.multinomial univ M = m ! := by rw [Nat.multinomial_spec, hM]
  have hprod : (∏ t, (M t)!) * ∏ t, M t ^ N t ≤ (∏ t, (N t)!) * ∏ t, M t ^ M t := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact Finset.prod_le_prod' fun t _ => factorial_mul_pow_le (M t) (N t)
  have hpos : 0 < (∏ t, (N t)!) * ∏ t, (M t)! := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  have e1 : (∏ t, (N t)!) * (∏ t, (M t)!) * (Nat.multinomial univ N * ∏ t, M t ^ N t) =
      m ! * ((∏ t, (M t)!) * ∏ t, M t ^ N t) := by rw [← hA]; ring
  have e2 : (∏ t, (N t)!) * (∏ t, (M t)!) * (Nat.multinomial univ M * ∏ t, M t ^ M t) =
      m ! * ((∏ t, (N t)!) * ∏ t, M t ^ M t) := by rw [← hB]; ring
  rw [e1, e2]
  exact Nat.mul_le_mul_left _ hprod

/-- There are at most `(m+1)^3` exponent vectors on four letters with sum `m`. -/
lemma card_piAntidiag_four_le (m : ℕ) :
    #(piAntidiag (univ : Finset (Fin 4)) m) ≤ (m + 1) ^ 3 := by
  have hc : #(range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)) = (m + 1) ^ 3 := by
    simp only [card_product, card_range]; ring
  rw [← hc]
  apply card_le_card_of_injOn (fun N : Fin 4 → ℕ => (N 0, N 1, N 2))
  · intro N hN
    simp only [mem_coe, mem_piAntidiag, Fin.sum_univ_four,
      mem_univ, implies_true, and_true] at hN
    simp only [mem_coe, mem_product, mem_range]
    omega
  · intro N hN N' hN' h
    simp only [mem_coe, mem_piAntidiag, Fin.sum_univ_four,
      mem_univ, implies_true, and_true] at hN hN'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext t
    fin_cases t <;> simp <;> omega

theorem type_class_lb (m : ℕ) (M : Fin 4 → ℕ) (hM : ∑ t, M t = m) :
    (1:ℝ) ≤ ((m:ℝ)+1)^3 * (#(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = M t)) : ℝ) * ∏ t, ((M t : ℝ) / m) ^ (M t) := by
  rw [card_typeClass_eq_multinomial m M hM]
  set ν : Fin 4 → ℝ := fun t => (M t : ℝ) / m with hν
  set p : (Fin 4 → ℕ) → ℝ := fun N => (Nat.multinomial univ N : ℝ) * ∏ t, ν t ^ N t with hp
  have hprodν : ∀ N : Fin 4 → ℕ, ∑ t, N t = m →
      ∏ t, ν t ^ N t = (∏ t, (M t : ℝ) ^ N t) / (m : ℝ) ^ m := by
    intro N hN
    simp only [hν, div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hN]
  have hsum : ∑ N ∈ piAntidiag univ m, p N = 1 := by
    simp only [hp]
    rw [← Finset.sum_pow_eq_sum_piAntidiag]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero]
    · have : ∑ t, ν t = 1 := by
        simp only [hν]
        rw [← Finset.sum_div, ← Nat.cast_sum, hM, div_self]
        exact_mod_cast h0.ne'
      rw [this, one_pow]
  have hle : ∀ N ∈ piAntidiag univ m, p N ≤ p M := by
    intro N hN
    rw [mem_piAntidiag] at hN
    simp only [hp]
    rw [hprodν N hN.1, hprodν M hM, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := multinomial_mode_nat m M N hM hN.1
    exact_mod_cast this
  have hp0 : 0 ≤ p M := by
    simp only [hp, hν]
    positivity
  have hcard : (#(piAntidiag (univ : Finset (Fin 4)) m) : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_piAntidiag_four_le m
  calc (1 : ℝ) = ∑ N ∈ piAntidiag univ m, p N := hsum.symm
    _ ≤ ∑ _N ∈ piAntidiag univ m, p M := Finset.sum_le_sum hle
    _ = (#(piAntidiag (univ : Finset (Fin 4)) m) : ℝ) * p M := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) ^ 3 * p M := by gcongr
    _ = ((m : ℝ) + 1) ^ 3 * (Nat.multinomial univ M : ℝ) * ∏ t, ((M t : ℝ) / m) ^ (M t) := by
        simp only [hp, hν]; ring

end FeigeH3a

namespace FeigeH3a

open Finset

/-! ## Pair sums over clauses -/

section Pairs

variable {n : ℕ}

def tau (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : Fin 3 → Bool :=
  fun j => decide (a (c j).1 = (c j).2)

lemma ntp_tau (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : ntp (tau a c) = ctype a c := by
  unfold ntp tau ctype
  congr 1
  ext k
  simp

lemma sum_sign (F : (Fin 3 → Fin n) → (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).1) (fun j => (c j).2) =
      ∑ vs : Fin 3 → Fin n, ∑ p : Fin 3 → Bool, F vs p := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv splitE _ _ (fun c => rfl)

lemma flip_aux (x y s : Bool) :
    decide (y = s) = (decide (x = s) == decide (x = y)) := by
  cases x <;> cases y <;> cases s <;> rfl

lemma sum_fib3 (g : Fin n → Bool) (H : (Fin 3 → Bool) → ℝ) :
    ∑ vs : Fin 3 → Fin n, H (fun j => g (vs j)) =
      ∑ q, (∏ j, (#(univ.filter (fun v => g v = q j)) : ℝ)) * H q := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun vs : Fin 3 → Fin n => fun j => g (vs j))
    (f := fun vs => H (fun j => g (vs j)))]
  apply Finset.sum_congr rfl
  intro q _
  have hc : ∀ vs ∈ univ.filter (fun vs : Fin 3 → Fin n => (fun j => g (vs j)) = q),
      H (fun j => g (vs j)) = H q := by
    intro vs hvs
    rw [(Finset.mem_filter.mp hvs).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hset : univ.filter (fun vs : Fin 3 → Fin n => (fun j => g (vs j)) = q) =
      Fintype.piFinset (fun j => univ.filter (fun v => g v = q j)) := by
    ext vs
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset, Fintype.card_piFinset]
  push_cast
  rfl

def agr (a b : Fin n → Bool) : ℕ := #(univ.filter (fun v => a v = b v))

lemma card_agr_false (a b : Fin n → Bool) :
    (#(univ.filter (fun v => decide (a v = b v) = false)) : ℝ) = n - agr a b := by
  have h := @Finset.card_filter_add_card_filter_not _ univ (fun v => a v = b v) _ _
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have e : univ.filter (fun v => decide (a v = b v) = false) = univ.filter (fun v => ¬ a v = b v) := by
    ext v; simp
  rw [e, agr]
  have : ((#(univ.filter (fun v => a v = b v)) + #(univ.filter (fun v => ¬ a v = b v)) : ℕ) : ℝ) = n := by
    rw [h]
  push_cast at this
  linarith

lemma card_agr_true (a b : Fin n → Bool) :
    (#(univ.filter (fun v => decide (a v = b v) = true)) : ℝ) = agr a b := by
  rw [agr]; congr 2; ext v; simp

lemma sum_pair (a b : Fin n → Bool) (F : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, F (tau a c) (tau b c) =
      ∑ p : Fin 3 → Bool, ∑ q : Fin 3 → Bool,
        (∏ j, (if q j then (agr a b : ℝ) else (n:ℝ) - agr a b)) *
          F p (fun j => (p j == q j)) := by
  have hc : ∀ t : Bool, (#(univ.filter (fun v => decide (a v = b v) = t)) : ℝ) =
      if t then (agr a b : ℝ) else (n:ℝ) - agr a b := by
    intro t
    cases t
    · rw [card_agr_false]; simp
    · rw [card_agr_true]; simp
  have e1 : ∑ c : Fin 3 → Fin n × Bool, F (tau a c) (tau b c) =
      ∑ c : Fin 3 → Fin n × Bool, F (fun j => (c j).2)
        (fun j => ((c j).2 == decide (a (c j).1 = b (c j).1))) := by
    apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (flipE a))
    intro c
    congr 1
    funext j
    exact flip_aux _ _ _
  rw [e1, sum_sign (fun vs p => F p (fun j => (p j == decide (a (vs j) = b (vs j)))))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [sum_fib3 (fun v => decide (a v = b v)) (fun q => F p (fun j => (p j == q j)))]
  simp only [hc]

lemma pair_phi (a b : Fin n → Bool) (hn : 0 < n) (x : ℕ → ℝ) :
    ∑ c : Fin 3 → Fin n × Bool, x (ctype a c) * x (ctype b c) =
      8 * (n:ℝ) ^ 3 * phi ((agr a b : ℝ) / n) x := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e0 : ∑ c : Fin 3 → Fin n × Bool, x (ctype a c) * x (ctype b c) =
      ∑ c : Fin 3 → Fin n × Bool, x (ntp (tau a c)) * x (ntp (tau b c)) := by
    simp only [ntp_tau]
  rw [e0, sum_pair a b (fun p p' => x (ntp p) * x (ntp p'))]
  unfold phi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hprod : (∏ j, (if q j then (agr a b : ℝ) else (n:ℝ) - agr a b)) =
      (n:ℝ) ^ 3 * ∏ j, (if q j then (agr a b : ℝ) / n else 1 - (agr a b : ℝ) / n) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    split_ifs <;> field_simp <;> ring
  rw [hprod]
  ring

theorem sum_agr (a : Fin n → Bool) (h : ℕ → ℝ) :
    ∑ b, h (agr a b) = ∑ k ∈ range (n+1), (n.choose k : ℝ) * h k := by
  let agrE : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b => fun v => decide (a v = b v)
      invFun := fun d => fun v => if d v then a v else !a v
      left_inv := by
        intro b
        funext v
        cases h : a v <;> cases h' : b v <;> simp [h, h']
      right_inv := by
        intro d
        funext v
        cases h : a v <;> cases h' : d v <;> simp [h, h'] }
  have e : ∑ b, h (agr a b) = ∑ d : Fin n → Bool, h (#(univ.filter (fun v => d v = true))) := by
    apply Fintype.sum_equiv agrE
    intro b
    congr 1
    unfold agr
    congr 1
    ext v
    simp [agrE]
  rw [e, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (n+1))
    (g := fun d : Fin n → Bool => #(univ.filter (fun v => d v = true)))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_congr rfl (g := fun _ => h k) (fun d hd => by rw [(Finset.mem_filter.mp hd).2])]
    rw [Finset.sum_const, nsmul_eq_mul, card_bool_fun_eq_choose, Fintype.card_fin]
  · intro d _
    rw [Finset.mem_range]
    have := Finset.card_le_univ (univ.filter (fun v => d v = true))
    rw [Fintype.card_fin] at this
    omega

end Pairs

/-! ## Chernoff bound for a pair of assignments -/

lemma prod_by_type {m : ℕ} (h : Fin m → ℕ) (hh : ∀ j, h j < 4) (M : ℕ → ℕ)
    (hc : ∀ t : Fin 4, #(univ.filter (fun j => h j = (t:ℕ))) = M t) (x : ℕ → ℝ) :
    ∏ j, x (h j) = ∏ t ∈ range 4, x t ^ M t := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := range 4) (g := h)
    (fun j _ => Finset.mem_range.mpr (hh j))]
  apply Finset.prod_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [Finset.prod_congr rfl (g := fun _ => x t) (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
    Finset.prod_const]
  congr 1
  exact hc ⟨t, ht'⟩

lemma sum_prod_pow {n m : ℕ} (g : (Fin 3 → Fin n × Bool) → ℝ) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, ∏ i, g (I i) = (∑ c, g c) ^ m := by
  have e : ∑ I : Fin m → Fin 3 → Fin n × Bool, ∏ i, g (I i) = ∏ _i : Fin m, ∑ c, g c := by
    rw [Finset.prod_univ_sum (fun _ => univ) (fun _ c => g c), Fintype.piFinset_univ]
  rw [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem chernoff_pair {n m : ℕ} (a b : Fin n → Bool) (M : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ t, 0 < x t) :
    (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = M t) ∧
        (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = M t))) : ℝ) *
      (∏ t ∈ range 4, x t ^ M t) ^ 2 ≤
    (∑ c : Fin 3 → Fin n × Bool, x (ctype a c) * x (ctype b c)) ^ m := by
  rw [← sum_prod_pow]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  have hle : ∀ I ∈ univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = M t) ∧
        (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = M t)),
      ((1:ℕ):ℝ) * (∏ t ∈ range 4, x t ^ M t) ^ 2 = ∏ i, x (ctype a (I i)) * x (ctype b (I i)) := by
    intro I hI
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hI).2
    rw [Finset.prod_mul_distrib,
      prod_by_type (fun j => ctype a (I j)) (fun j => by have := ctype_le a (I j); omega) M ha x,
      prod_by_type (fun j => ctype b (I j)) (fun j => by have := ctype_le b (I j); omega) M hb x]
    push_cast
    ring
  rw [Finset.sum_congr rfl hle]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro I _ _
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (hx _).le (hx _).le

end FeigeH3a

namespace FeigeH3a

open Finset

/-! ## Assembly of the second-moment bound -/

lemma card_triple_sum {α β : Type*} [Fintype α] [Fintype β] (P : β → α → Prop)
    [∀ y x, Decidable (P y x)] :
    #(univ.filter (fun x : α × β × β => P x.2.1 x.1 ∧ P x.2.2 x.1)) =
      ∑ y, ∑ z, #(univ.filter (fun I => P y I ∧ P z I)) := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

lemma card_pair_sum {α β : Type*} [Fintype α] [Fintype β] (P : β → α → Prop)
    [∀ y x, Decidable (P y x)] :
    #(univ.filter (fun x : α × β => P x.2 x.1)) = ∑ y, #(univ.filter (fun I => P y I)) := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

def cN (t : ℕ) : ℕ := if t = 0 then 9 else if t = 1 then 126 else if t = 2 then 81 else 24

lemma cN_fin (t : Fin 4) : (![9, 126, 81, 24] : Fin 4 → ℕ) t = cN t := by
  fin_cases t <;> rfl

lemma xs_pos (t : ℕ) : 0 < xs t := by
  unfold xs; split_ifs <;> norm_num

lemma prof_iff (q : ℕ) {m : ℕ} (a : Fin (40*q) → Bool) (I : Fin m → Fin 3 → Fin (40*q) × Bool) :
    (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin m =>
        #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ↔
    (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q) := by
  constructor
  · intro h t
    have h1 := h t
    rw [cN_fin, show cN t * (40*q) = 40 * (cN t * q) by ring] at h1
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  · intro h t
    rw [cN_fin, show cN t * (40*q) = 40 * (cN t * q) by ring]
    exact congrArg (40 * ·) (h t)

-- the bound for one agreement count, with the product over the four types
lemma per_k' (q k : ℕ) (hq : 0 < q) (hk : k ≤ 40 * q) :
    ∃ y : ℕ → ℝ, (∀ t, 0 < y t) ∧
      (((40 * q).choose k : ℕ) : ℝ) * phi ((k:ℝ) / ((40 * q : ℕ) : ℝ)) (fun t => xs t * y t) ^ (240 * q)
        ≤ 2 ^ (40 * q) * (∏ t ∈ range 4, y t ^ (cN t * q)) ^ 2 := by
  obtain ⟨y, hy, h⟩ := per_k q k hq hk
  refine ⟨y, hy, ?_⟩
  have e : (∏ t ∈ range 4, y t ^ (cN t * q)) ^ 2 =
      y 0 ^ (18 * q) * y 1 ^ (252 * q) * y 2 ^ (162 * q) * y 3 ^ (48 * q) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, cN]
    norm_num
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  rw [e]; exact h

theorem H1_main (n : ℕ) (hn : 0 < n) :
    Fintype.card (Fin (6*n) → Fin 3 → Fin n × Bool) *
      #(univ.filter (fun x : (Fin (6*n) → Fin 3 → Fin n × Bool) × (Fin n → Bool) × (Fin n → Bool) =>
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2.1 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)))
    ≤ (6*n+1) ^ 7 *
      #(univ.filter (fun x : (Fin (6*n) → Fin 3 → Fin n × Bool) × (Fin n → Bool) =>
        ∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)) ^ 2 := by
  rw [card_triple_sum (fun (a : Fin n → Bool) (I : Fin (6*n) → Fin 3 → Fin n × Bool) =>
      ∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
        #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * n),
    card_pair_sum (fun (a : Fin n → Bool) (I : Fin (6*n) → Fin 3 → Fin n × Bool) =>
      ∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
        #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)]
  by_cases h40 : n % 40 = 0
  swap
  · -- no instance has the profile
    have hz : ∀ a b : Fin n → Bool, #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
        (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
        (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => b (I j k).1 = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n))) = 0 := by
      intro a b
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro I _ h
      have h0 := h.1 0
      simp only [Fin.isValue, Matrix.cons_val_zero] at h0
      omega
    simp [hz]
  obtain ⟨q, rfl⟩ : ∃ q, n = 40 * q := ⟨n / 40, by omega⟩
  have hq : 0 < q := by omega
  -- the two counts in terms of ctype
  simp only [prof_iff q]
  set N := 40 * q with hN
  -- notation
  set m := 6 * N with hm
  have hm' : m = 240 * q := by rw [hm, hN]; ring
  have hNr : (0:ℝ) < N := by exact_mod_cast hn
  set A : ℝ := (8 * (N:ℝ) ^ 3) ^ m with hA
  set Q : ℝ := ∏ t ∈ range 4, xs t ^ (cN t * q) with hQ
  have hQpos : 0 < Q := Finset.prod_pos (fun t _ => pow_pos (xs_pos t) _)
  have hApos : 0 < A := by positivity
  -- the card of the instance space
  have hK : ((Fintype.card (Fin m → Fin 3 → Fin N × Bool) : ℕ) : ℝ) = A := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hA]; push_cast; congr 1; ring
  -- choice of duals for every agreement count
  have hpk : ∀ k, ∃ y : ℕ → ℝ, (∀ t, 0 < y t) ∧ (k ≤ N →
      ((N.choose k : ℕ) : ℝ) * phi ((k:ℝ) / (N:ℝ)) (fun t => xs t * y t) ^ m
        ≤ 2 ^ N * (∏ t ∈ range 4, y t ^ (cN t * q)) ^ 2) := by
    intro k
    by_cases hk : k ≤ N
    · obtain ⟨y, hy, h⟩ := per_k' q k hq hk
      refine ⟨y, hy, fun _ => ?_⟩
      rw [hm']; exact h
    · exact ⟨fun _ => 1, fun _ => one_pos, fun h => absurd h hk⟩
  choose Y hYpos hY using hpk
  set X : ℕ → ℕ → ℝ := fun k t => xs t * Y k t with hX
  have hXpos : ∀ k t, 0 < X k t := fun k t => mul_pos (xs_pos t) (hYpos k t)
  set PY : ℕ → ℝ := fun k => ∏ t ∈ range 4, Y k t ^ (cN t * q) with hPY
  have hPYpos : ∀ k, 0 < PY k := fun k => Finset.prod_pos (fun t _ => pow_pos (hYpos k t) _)
  have hPX : ∀ k, ∏ t ∈ range 4, X k t ^ (cN t * q) = Q * PY k := by
    intro k
    simp only [hX, hQ, hPY, mul_pow, Finset.prod_mul_distrib]
  -- the pair count
  set h : ℕ → ℝ := fun k => (8 * (N:ℝ) ^ 3 * phi ((k:ℝ) / N) (X k)) ^ m / (Q * PY k) ^ 2 with hh
  have hpair : ∀ a b : Fin N → Bool,
      ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q) ∧
        (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = cN t * q))) : ℕ) : ℝ)
        ≤ h (agr a b) := by
    intro a b
    have hc := chernoff_pair (m := m) a b (fun t => cN t * q) (X (agr a b)) (hXpos _)
    beta_reduce at hc
    rw [pair_phi a b hn, hPX] at hc
    rw [hh]
    simp only
    rw [le_div_iff₀ (by have := hPYpos (agr a b); positivity)]
    exact hc
  have hk_term : ∀ k ∈ range (N+1), ((N.choose k : ℕ) : ℝ) * h k ≤ A * 2 ^ N / Q ^ 2 := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hb : ((N.choose k : ℕ) : ℝ) * phi ((k:ℝ) / N) (X k) ^ m ≤ 2 ^ N * PY k ^ 2 := hY k hk'
    have key : ((N.choose k : ℕ) : ℝ) * h k =
        A * (((N.choose k : ℕ) : ℝ) * phi ((k:ℝ) / N) (X k) ^ m) / (Q ^ 2 * PY k ^ 2) := by
      simp only [hh, hA]; ring
    have hPY2 : 0 < PY k ^ 2 := by have := hPYpos k; positivity
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ A * Q ^ 2)
    nlinarith [this]
  have hPairs : (∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
      ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q) ∧
        (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = cN t * q))) : ℕ) : ℝ))
      ≤ 2 ^ N * ((N + 1) * (A * 2 ^ N / Q ^ 2)) := by
    have : ∀ a : Fin N → Bool, ∑ b : Fin N → Bool,
        ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
          (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q) ∧
          (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = cN t * q))) : ℕ) : ℝ)
        ≤ (N + 1) * (A * 2 ^ N / Q ^ 2) := by
      intro a
      calc _ ≤ ∑ b : Fin N → Bool, h (agr a b) := Finset.sum_le_sum (fun b _ => hpair a b)
        _ = ∑ k ∈ range (N+1), ((N.choose k : ℕ) : ℝ) * h k := sum_agr a h
        _ ≤ ∑ k ∈ range (N+1), A * 2 ^ N / Q ^ 2 := Finset.sum_le_sum hk_term
        _ = (N + 1) * (A * 2 ^ N / Q ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc _ ≤ ∑ a : Fin N → Bool, (N + 1) * (A * 2 ^ N / Q ^ 2) := Finset.sum_le_sum (fun a _ => this a)
      _ = 2 ^ N * ((N + 1) * (A * 2 ^ N / Q ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  -- the single count
  set Mf : Fin 4 → ℕ := fun t => cN t * q with hMf
  have hMsum : ∑ t, Mf t = m := by
    simp only [hMf, Fin.sum_univ_four, cN]; norm_num; rw [hm']; ring
  have hOne : ∀ a : Fin N → Bool,
      A ≤ ((m:ℝ) + 1) ^ 3 * Q * ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        ∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q)) : ℕ) : ℝ) := by
    intro a
    have hcp := count_prof N m a Mf
    have hcp' : #(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        ∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q)) =
        #(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = Mf t)) *
          ∏ t : Fin 4, ((Nat.choose 3 t) * N ^ 3) ^ (Mf t) := hcp
    rw [hcp']
    have htc := type_class_lb m Mf hMsum
    set cnt := (#(univ.filter (fun τ : Fin m → Fin 4 => ∀ t, #(univ.filter (fun j => τ j = t)) = Mf t)) : ℝ)
    -- per-type identity: C(3,t) N^3 xs_t = 8 N^3 (Mf t / m)
    have hm0 : (0:ℝ) < m := by rw [hm']; positivity
    have hid : ∀ t : Fin 4, ((Nat.choose 3 t : ℕ) * (N:ℝ) ^ 3) * xs t = 8 * (N:ℝ) ^ 3 * ((Mf t : ℝ) / m) := by
      intro t
      rw [hMf, hm']
      have hq' : (q:ℝ) ≠ 0 := by positivity
      fin_cases t <;> simp [cN, xs] <;> field_simp <;> ring
    have hQf : Q = ∏ t : Fin 4, xs t ^ Mf t := by
      rw [hQ, hMf, ← Fin.prod_univ_eq_prod_range (fun t => xs t ^ (cN t * q)) 4]
    have hAf : A * ∏ t : Fin 4, ((Mf t : ℝ) / m) ^ Mf t =
        (∏ t : Fin 4, (((Nat.choose 3 t : ℕ) * (N:ℝ) ^ 3)) ^ Mf t) * Q := by
      rw [hQf, ← Finset.prod_mul_distrib]
      have e : ∀ t : Fin 4, (((Nat.choose 3 t : ℕ) : ℝ) * (N:ℝ) ^ 3) ^ (Mf t) * xs t ^ (Mf t) =
          (8 * (N:ℝ) ^ 3) ^ (Mf t) * ((Mf t : ℝ) / m) ^ (Mf t) := by
        intro t; rw [← mul_pow, hid t, mul_pow]
      rw [Finset.prod_congr rfl (fun t _ => e t), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hMsum, hA]
    push_cast
    have hP : 0 ≤ ∏ t : Fin 4, ((Mf t : ℝ) / m) ^ Mf t := by positivity
    calc A = A * 1 := by ring
      _ ≤ A * (((m:ℝ) + 1) ^ 3 * cnt * ∏ t : Fin 4, ((Mf t : ℝ) / m) ^ Mf t) :=
          mul_le_mul_of_nonneg_left htc hApos.le
      _ = ((m:ℝ) + 1) ^ 3 * cnt * (A * ∏ t : Fin 4, ((Mf t : ℝ) / m) ^ Mf t) := by ring
      _ = ((m:ℝ) + 1) ^ 3 * Q * (cnt * ∏ t : Fin 4, (((Nat.choose 3 t : ℕ) * (N:ℝ) ^ 3)) ^ Mf t) := by
          rw [hAf]; ring
  set S1 : ℝ := ∑ a : Fin N → Bool, ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        ∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q)) : ℕ) : ℝ) with hS1
  have hS1le : 2 ^ N * A ≤ ((m:ℝ) + 1) ^ 3 * Q * S1 := by
    have := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin N → Bool))) => hOne a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum] at this
    push_cast at this
    rw [hS1]; linarith
  -- final comparison, in the reals
  have hfin : A * (2 ^ N * ((N + 1) * (A * 2 ^ N / Q ^ 2))) ≤ ((6 * (N:ℝ) + 1) ^ 7) * S1 ^ 2 := by
    have hm1 : ((m:ℝ) + 1) = 6 * N + 1 := by rw [hm]; push_cast; ring
    rw [hm1] at hS1le
    have h6 : (0:ℝ) < 6 * N + 1 := by positivity
    have hsq : (2 ^ N * A) ^ 2 ≤ ((6 * (N:ℝ) + 1) ^ 3 * Q * S1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS1le 2
    have hN1 : (N:ℝ) + 1 ≤ 6 * N + 1 := by linarith
    have e1 : A * (2 ^ N * ((N + 1) * (A * 2 ^ N / Q ^ 2))) = (N + 1) * (2 ^ N * A) ^ 2 / Q ^ 2 := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    calc ((N:ℝ) + 1) * (2 ^ N * A) ^ 2 ≤ (6 * N + 1) * (2 ^ N * A) ^ 2 :=
          mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ ≤ (6 * N + 1) * ((6 * (N:ℝ) + 1) ^ 3 * Q * S1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq h6.le
      _ = (6 * (N:ℝ) + 1) ^ 7 * S1 ^ 2 * Q ^ 2 := by ring
  have hreal : ((Fintype.card (Fin m → Fin 3 → Fin N × Bool) : ℕ) : ℝ) *
      (∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
      ((#(univ.filter (fun I : Fin m → Fin 3 → Fin N × Bool =>
        (∀ t : Fin 4, #(univ.filter (fun j => ctype a (I j) = (t:ℕ))) = cN t * q) ∧
        (∀ t : Fin 4, #(univ.filter (fun j => ctype b (I j) = (t:ℕ))) = cN t * q))) : ℕ) : ℝ))
      ≤ ((6 * (N:ℝ) + 1) ^ 7) * S1 ^ 2 := by
    rw [hK]
    exact le_trans (mul_le_mul_of_nonneg_left hPairs hApos.le) hfin
  rw [hS1] at hreal
  exact_mod_cast hreal

end FeigeH3a

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H1 := by
  intro n hn
  exact FeigeH3a.H1_main n hn
