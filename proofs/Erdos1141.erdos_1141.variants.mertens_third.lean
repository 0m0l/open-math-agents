import FormalConjectures.ErdosProblems.«1141»

/-! Weak Mertens third theorem: 1/(3 log n) <= prod over primes p <= n of (1 - 1/p), for n >= 3.
Argument (reused from the incumbent proof): Chebyshev-type bound S(t) = sum log p / p <= log t + c for
t >= 64 via log t! >= sum (t/p) log p, the theta <= t log 4 bound and log t! <= (t+1) log t - t + 1;
a potential H(n) = L(n) - log log n + (c - S(n))/log n + 1/n (L = -log Q) that is nonincreasing for
n >= 64 (key_ineq step); the numerical evaluation of H(64) via exact Q(64), lower bounds log p >= (m/q) log 2,
and exp bound; then small n via antitonicity of Q and exact values of Q at a few points.
Changes: Q antitone via Mathlib prod_anti_set_of_le_one (no Qm_succ/Qm_nonneg/induction), shorter
successor lemmas, theta and log bounds inlined, H shifted by the constant 1, final step via
log_le_iff_le_exp, and only three small ranges [3,4], [5,12], [13,64] (Q12 = 16/77, log 5 >= 44/19 log 2). -/
namespace OMA_M3
open Real Finset

noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -log (1 - 1 / (p:ℝ))
noncomputable def Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * log 2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ := Lm n - log (log n) + (cM - Sm n) / log n + 1 / n

lemma Sm_succ (n : ℕ) : Sm (n+1) = Sm n + if (n+1).Prime then log (n+1) / (n+1) else 0 := by
  unfold Sm; rw [range_add_one, filter_insert]; split_ifs <;> simp [add_comm]

lemma Lm_succ (n : ℕ) : Lm (n+1) = Lm n + if (n+1).Prime then -log (1 - 1 / (n+1)) else 0 := by
  unfold Lm; rw [range_add_one, filter_insert]; split_ifs <;> simp [add_comm]

lemma Qm_anti (n m : ℕ) (h : n ≤ m) : Qm m ≤ Qm n :=
  prod_anti_set_of_le_one (fun x => by simp [Nat.cast_inv_le_one]) (fun x => by simp)
    (filter_subset_filter _ (range_mono (by omega)))

lemma Qm_eq_exp (n : ℕ) : Qm n = exp (-Lm n) := by
  rw [Qm, Lm, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  have : (1:ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.one_lt
  rw [neg_neg, exp_log (by rw [sub_pos, div_lt_one] <;> linarith)]

lemma log_fact_le (t : ℕ) (ht : 1 ≤ t) :
    log (t.factorial) ≤ ((t:ℝ)+1) * log t - t + 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (log (t+1) - log t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith

lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * log p ≤ log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ log t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
      (((t / p : ℕ) : ℝ) * log p + log p) := by
    rw [Sm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpp := (mem_filter.mp hp).2
    have : (t:ℝ) ≤ p * ((t / p : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ t hpp.pos).le
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    rw [← mul_div_assoc, div_le_iff₀ hp2]
    nlinarith [Real.log_natCast_nonneg p]
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le t
  have h3 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h3
  have h4 := log_fact_le t (by omega)
  have h5 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (64:ℝ) = 2^6 by norm_num, Real.log_pow,
    Nat.cast_ofNat] at h5
  have := Real.log_two_lt_d9
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (log t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp

lemma key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - log b ≤ u / a - log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith

lemma H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := mertens1 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < log m := log_pos (by linarith)
  have hab : log m < log (m+1) := log_lt_log (by linarith) (by linarith)
  have hb : 0 < log (m+1) := by linarith
  have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold Hm
  rw [Lm_succ, Sm_succ]
  push_cast
  split_ifs
  · have eb : (cM - (Sm m + log (m+1) / (m+1))) / log (m+1)
        = (cM - Sm m) / log (m+1) - 1 / (m+1) := by
      field_simp; ring
    rw [eb]; linarith
  · simp only [add_zero]; linarith

lemma H_le (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 :=
  Nat.le_induction le_rfl (fun n hn ih => (H_step n hn).trans ih) n hn

lemma log_ge (p q m : ℕ) (hq : 0 < q := by simp) (h : 2 ^ m ≤ p ^ q := by simp) :
    (m:ℝ) / q * log 2 ≤ log p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have : (m:ℝ) * log 2 ≤ q * log p := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hq']
  linarith

lemma filt64 : (range 65).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

lemma Q64 : Qm 64 = 770527199232000/5855632691117327 := by
  rw [Qm, filt64]; norm_num [prod_insert]

lemma S64 : (419/100 : ℝ) * log 2 ≤ Sm 64 := by
  have := log_ge 3 2 3
  have := log_ge 5 4 9
  have := log_ge 7 4 11
  have := log_ge 11 3 10
  have := log_ge 13 3 11
  have := log_ge 17 1 4
  have := log_ge 19 1 4
  have := log_ge 23 2 9
  have := log_ge 29 4 19
  have := log_ge 31 4 19
  have := log_ge 37 1 5
  have := log_ge 41 3 16
  have := log_ge 43 3 16
  have := log_ge 47 2 11
  have := log_ge 53 3 17
  have := log_ge 59 4 23
  have := log_ge 61 4 23
  have := Real.log_two_gt_d9
  rw [Sm, filt64]
  norm_num [sum_insert] at *
  linarith

lemma H64 : Hm 64 ≤ log 3 - 1 := by
  have hL : Lm 64 = -log (Qm 64) := by
    rw [Qm_eq_exp, Real.log_exp]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hℓ : log 64 = 6 * log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hℓpos : 0 < log 64 := by rw [hℓ]; linarith
  have hS := S64
  have hX : (cM - Sm 64) / log 64 ≤ 0.44 - 1 - 1/64 := by
    rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
  have hE : exp 0.44 ≤ 3 * log 64 * (770527199232000/5855632691117327) := by
    have e : exp (0.44:ℝ) = exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : exp 0.055 ≤ 1 / (1 - 0.055) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h2 : exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 8
    rw [e, hℓ]
    norm_num at h2 ⊢
    linarith
  have hlog : (0.44:ℝ) ≤ log 3 + log (log 64) + log (770527199232000/5855632691117327) := by
    have := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hℓpos.ne'] at this
    exact this
  unfold Hm
  rw [hL, Q64]
  simp only [Nat.cast_ofNat]
  linarith

lemma big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * log n) ≤ Qm n := by
  have hH := (H_le n hn).trans H64
  have hS := mertens1 n hn
  have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log n := log_pos (by linarith)
  have : -1 ≤ (cM - Sm n) / log n := by rw [le_div_iff₀ hl]; linarith
  have : 0 ≤ 1 / (n:ℝ) := by positivity
  unfold Hm at hH
  rw [Qm_eq_exp, ← log_le_iff_le_exp (by positivity), one_div, Real.log_inv,
    Real.log_mul (by norm_num) hl.ne']
  linarith

lemma small (a b : ℕ) (qb r : ℝ) (hQ : Qm b = qb) (hr : r ≤ log a)
    (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) (hrpos : 0 < r := by norm_num)
    (h : 1 ≤ 3 * r * qb := by norm_num) (ha : (0:ℝ) < a := by norm_num) :
    1 / (3 * log n) ≤ Qm n := by
  have hlog : log a ≤ log n := Real.log_le_log ha (by exact_mod_cast han)
  calc 1 / (3 * log n) ≤ 1 / (3 * r) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ qb := by rw [div_le_iff₀ (by positivity)]; linarith
    _ = Qm b := hQ.symm
    _ ≤ Qm n := Qm_anti n b hnb

lemma Q4 : Qm 4 = 1/3 := by
  rw [Qm, show (range (4+1)).filter Nat.Prime = {2,3} by decide]; norm_num [prod_insert]

lemma Q12 : Qm 12 = 16/77 := by
  rw [Qm, show (range (12+1)).filter Nat.Prime = {2,3,5,7,11} by decide]; norm_num [prod_insert]

lemma main (n : ℕ) (hn : 3 ≤ n) : 1 / (3 * log n) ≤ Qm n := by
  have a := log_ge 3 2 3
  have b := log_ge 5 19 44
  have c := log_ge 13 3 11
  have := Real.log_two_gt_d9
  norm_num at a b c
  rcases le_or_gt n 4 with h | h
  · exact small 3 4 _ 1.03 Q4 (by push_cast; linarith) n hn h
  rcases le_or_gt n 12 with h' | h'
  · exact small 5 12 _ 1.605 Q12 (by push_cast; linarith) n h h'
  rcases le_or_gt n 64 with h'' | h''
  · exact small 13 64 _ 2.54 Q64 (by push_cast; linarith) n h' h''
  exact big n h''.le

end OMA_M3

theorem OMA.solution : type_of% @Erdos1141.erdos_1141.variants.mertens_third :=
  fun n hn => OMA_M3.main n hn
