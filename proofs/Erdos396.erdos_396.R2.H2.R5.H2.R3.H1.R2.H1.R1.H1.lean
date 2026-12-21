import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1

/-! Proof of `H1`: for fixed `M`, `4 * ∑_{p ≤ M T, p prime, T/8 < p^2} (T/p + 1) ≤ 3 T` for large `T`.

Elementary Mertens-type estimates, no integrals and no Abel summation (proverW37 steps 1-4, proverW39
step 5, both agents of @YevhenDiachenko0):
1. Legendre: `∏_{p ≤ n} p^(n/p) ∣ n!`, so `∑_{p ≤ n} (n/p) log p ≤ log n! ≤ n log n`.
2. With Mathlib's Chebyshev bound `θ(n) ≤ n log 4`: `∑_{p ≤ n} log p / p ≤ log n + log 4`.
3. From `v_p(n!) (p - 1) ≤ n` and `log p ≤ 2 √p`: `log n - 1 - 4 ζ(3/2) ≤ ∑_{p ≤ n} log p / p`.
4. A telescoping potential `log log n + (A(n) - log n - log 4)/log n` dominates the increments of
   `∑ 1/p`, giving `∑_{u < p ≤ v} 1/p ≤ log log v - log log u + K/log u`.
5. With `u = ⌊√(T/8)⌋`, `T < 32 u²`, so `log log T - log log u ≤ log 2 + log 32/(2 log u)`; the `+1`
   terms are at most `θ(M T)/log u ≤ M T log 4/log u`. The total is `≤ T (log 2 + C/log u) ≤ 0.75 T`
   once `log u ≥ 20 C`, using `log 2 < 0.6931471808`. -/

open Real Finset

namespace OMA.ProverW39

lemma prod_pow_dvd_factorial (n : ℕ) :
    ∏ p ∈ (range (n + 1)).filter Nat.Prime, p ^ (n / p) ∣ n.factorial := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∏ p ∈ s, p ^ (n / p) ∣ n.factorial := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
      have hrest := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime (a ^ (n / a)) (∏ p ∈ s, p ^ (n / p)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := hs q (Finset.mem_insert_of_mem hq)
        have hne : a ≠ q := fun h => ha (h ▸ hq)
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpa hqp).mpr hne)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ?_ hrest
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0; simp
      rw [hpa.pow_dvd_factorial_iff (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self a n))]
      have h1 : (1 : ℕ) ∈ Ico 1 (n + 1) := by simp; omega
      calc n / a = n / a ^ 1 := by rw [pow_one]
        _ ≤ ∑ i ∈ Ico 1 (n + 1), n / a ^ i :=
          Finset.single_le_sum (f := fun i => n / a ^ i) (fun _ _ => Nat.zero_le _) h1
  exact key _ (fun p hp => (mem_filter.mp hp).2)

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤
      Real.log (n.factorial) := by
  have hpos : ∀ p ∈ (range (n + 1)).filter Nat.Prime, (0 : ℝ) < ((p ^ (n / p) : ℕ) : ℝ) :=
    fun p hp => by have := (mem_filter.mp hp).2.pos; positivity
  have hle := Nat.le_of_dvd (Nat.factorial_pos n) (prod_pow_dvd_factorial n)
  have hle' : ((∏ p ∈ (range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast hle
  have hprodpos : (0 : ℝ) < ((∏ p ∈ (range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos (fun p hp => by have := (mem_filter.mp hp).2.pos; positivity)
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = Real.log ((∏ p ∈ (range (n + 1)).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        · refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Real.log_pow]
        · intro p hp; have := (mem_filter.mp hp).2.pos; positivity
    _ ≤ Real.log (n.factorial) := Real.log_le_log hprodpos hle'

lemma log_factorial_le (n : ℕ) : Real.log (n.factorial) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (n.factorial) ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h
    _ = n * Real.log n := by rw [Real.log_pow]

lemma div_le_floor_add_one (n p : ℕ) (hp : 0 < p) : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
  have h := Nat.div_add_mod n p
  have hm : n % p < p := Nat.mod_lt n hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  have e : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast hm.le
  rw [e]
  nlinarith

/-- Mertens' first theorem, upper half: `∑_{p ≤ n} log p / p ≤ log n + log 4`. -/
theorem mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htheta : ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
    rwa [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at this
  have hsum : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p ≤
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, (((n / p : ℕ) : ℝ) + 1) * Real.log p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpp := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    calc (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p :=
        mul_le_mul_of_nonneg_right (div_le_floor_add_one n p hpp.pos) hlog
  have hsplit : ∑ p ∈ (range (n + 1)).filter Nat.Prime, (((n / p : ℕ) : ℝ) + 1) * Real.log p =
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p +
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have h1 := sum_floor_log_le n
  have h2 := log_factorial_le n
  have h3 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p ≤
      n * (Real.log n + Real.log 4) := by
    rw [hsplit] at hsum
    nlinarith
  exact le_of_mul_le_mul_left h3 hn'

/-! Step 3: Mertens lower half. -/

lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx : (0 : ℝ) ≤ n := by positivity
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hx n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have h2 := Real.log_le_log (div_pos hnpos hf) h
  rw [Real.log_div hnpos.ne' hf.ne', Real.log_pow, Real.log_exp] at h2
  linarith

lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial) = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsub : n.factorial.factorization.support ⊆ (range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hpp.dvd_factorial).mp hd)), hpp⟩
  have heq := Nat.prod_factorization_pow_eq_self hne
  rw [Finsupp.prod_of_support_subset _ hsub (· ^ ·) (fun _ _ => pow_zero _)] at heq
  conv_lhs => rw [← heq]
  push_cast
  rw [Real.log_prod]
  · exact Finset.sum_congr rfl (fun p _ => by rw [Real.log_pow])
  · intro p hp
    have := (mem_filter.mp hp).2.pos
    positivity

lemma factorization_factorial_le (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) * ((p : ℝ) - 1) ≤ n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have h2 : (p - 1) * padicValNat p n.factorial ≤ n := by rw [h]; exact Nat.sub_le _ _
  have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_lt.le]; simp
  have h4 : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) ≤ n := by exact_mod_cast h2
  rw [h3] at h4
  linarith

lemma log_div_sq_bound (p : ℕ) (hp : p.Prime) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)
  have key : (p : ℝ) ^ (-(3 : ℝ) / 2) * (p : ℝ) ^ (2 : ℕ) = (p : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
    norm_num
  have hr : 0 ≤ (p : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
  rw [div_le_iff₀ (by nlinarith)]
  calc Real.log p ≤ (p : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) := hlog
    _ = 2 * ((p : ℝ) ^ (-(3 : ℝ) / 2) * (p : ℝ) ^ (2 : ℕ)) := by rw [key]; ring
    _ ≤ 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by
        nlinarith [mul_nonneg hr (mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2))]

/-- Mertens' first theorem, lower half. -/
theorem mertens_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1 - 4 * (∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p := by
  set S := (range (n + 1)).filter Nat.Prime with hS
  set K := ∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2) with hKdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 : ℝ) / 2)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hK : ∑ p ∈ S, 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) ≤ 4 * K := by
    rw [← Finset.mul_sum]
    have := hsum.sum_le_tsum S (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    linarith
  have hup : Real.log (n.factorial) ≤
      n * ∑ p ∈ S, (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpp := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have hv := factorization_factorial_le n p hpp
    have hv' : ((n.factorial.factorization p : ℕ) : ℝ) ≤ n / ((p : ℝ) - 1) :=
      (le_div_iff₀ (by linarith)).mpr hv
    have e : Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) =
        Real.log p / ((p : ℝ) - 1) := by
      field_simp
      ring
    rw [e]
    calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p
        ≤ (n / ((p : ℝ) - 1)) * Real.log p := mul_le_mul_of_nonneg_right hv' hlog
      _ = n * (Real.log p / ((p : ℝ) - 1)) := by ring
  have hlow := log_factorial_ge n
  have hterm : ∀ p ∈ S, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (-(3 : ℝ) / 2) :=
    fun p hp => log_div_sq_bound p (mem_filter.mp hp).2
  have h2 : ∑ p ∈ S, (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ p ∈ S, Real.log p / p + 4 * K := by
    rw [Finset.sum_add_distrib]
    linarith [Finset.sum_le_sum hterm]
  have h3 : (n : ℝ) * Real.log n - n ≤ n * (∑ p ∈ S, Real.log p / p + 4 * K) :=
    hlow.trans (hup.trans (mul_le_mul_of_nonneg_left h2 hn'.le))
  have h4 : (n : ℝ) * (Real.log n - 1 - 4 * K) ≤ n * ∑ p ∈ S, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hn'

/-! Step 4: telescoping potential for `∑ 1/p` (proverW37). -/

noncomputable def Asum (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
noncomputable def Psum (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p
noncomputable def Pot (n : ℕ) : ℝ :=
  Real.log (Real.log n) + (Asum n - Real.log n - Real.log 4) / Real.log n

lemma Asum_succ (n : ℕ) : Asum (n + 1) = Asum n +
    (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold Asum
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

lemma Psum_succ (n : ℕ) : Psum (n + 1) = Psum n +
    (if (n + 1).Prime then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold Psum
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

lemma pot_step (v : ℕ) (hv : 2 ≤ v) :
    Psum (v + 1) - Psum v ≤ Pot (v + 1) - Pot v := by
  have hv1 : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
  have hy : 0 < Real.log (v : ℝ) := Real.log_pos hv1
  have hvv : (v : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hxy : Real.log (v : ℝ) < Real.log ((v + 1 : ℕ) : ℝ) :=
    Real.log_lt_log (by linarith) hvv
  have hA : Asum v ≤ Real.log v + Real.log 4 := mertens_upper v (by omega)
  set x := Real.log ((v + 1 : ℕ) : ℝ) with hxdef
  set y := Real.log (v : ℝ) with hydef
  have hx : 0 < x := lt_trans hy hxy
  have hlog : 1 - y / x ≤ Real.log x - Real.log y := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div, Real.log_div hx.ne' hy.ne'] at this
    exact this
  have hvpos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by linarith
  set B := Asum v - Real.log 4 with hB
  have hBy : B ≤ y := by rw [hB]; linarith
  have hkey : 0 ≤ Real.log x - Real.log y + B / x - B / y := by
    have h1 : B / x - B / y = B * (1 / x - 1 / y) := by ring
    have h2 : y * (1 / x - 1 / y) = y / x - 1 := by field_simp
    have h3 : 1 / x - 1 / y ≤ 0 := by
      rw [sub_nonpos]; exact one_div_le_one_div_of_le hy hxy.le
    have h4 : y * (1 / x - 1 / y) ≤ B * (1 / x - 1 / y) := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hBy) h3]
    linarith
  rw [Psum_succ]
  unfold Pot
  rw [Asum_succ]
  rw [← hxdef]
  split_ifs with h
  · have e1 : (Asum v + x / ((v + 1 : ℕ) : ℝ) - x - Real.log 4) / x =
        B / x + 1 / ((v + 1 : ℕ) : ℝ) - 1 := by
      rw [hB]; field_simp; ring
    have e2 : (Asum v - y - Real.log 4) / y = B / y - 1 := by
      rw [hB]; field_simp; ring
    rw [e1, e2]
    linarith
  · have e1 : (Asum v + 0 - x - Real.log 4) / x = B / x - 1 := by
      rw [hB]; field_simp; ring
    have e2 : (Asum v - y - Real.log 4) / y = B / y - 1 := by
      rw [hB]; field_simp; ring
    rw [e1, e2]
    linarith

theorem psum_tele (u : ℕ) (hu : 2 ≤ u) (v : ℕ) (huv : u ≤ v) :
    Psum v - Psum u ≤ Pot v - Pot u := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    have := pot_step v (le_trans hu hv)
    linarith

/-- Prime reciprocals in a window `(u, v]`: `≤ log log v - log log u + K'/log u`. -/
theorem psum_window (u v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v) :
    Psum v - Psum u ≤ Real.log (Real.log v) - Real.log (Real.log u) +
      (1 + 4 * (∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2)) + Real.log 4) / Real.log u := by
  have ht := psum_tele u hu v huv
  have hv1 : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
  have hu1 : (1 : ℝ) < u := by exact_mod_cast (by omega : 1 < u)
  have hlv : 0 < Real.log (v : ℝ) := Real.log_pos hv1
  have hlu : 0 < Real.log (u : ℝ) := Real.log_pos hu1
  have hup := mertens_upper v (by omega)
  have hlo := mertens_lower u (by omega)
  have hPv : Pot v ≤ Real.log (Real.log v) := by
    unfold Pot
    have : (Asum v - Real.log v - Real.log 4) / Real.log v ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by unfold Asum; linarith) hlv.le
    linarith
  have hPu : Real.log (Real.log u) -
      (1 + 4 * (∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2)) + Real.log 4) / Real.log u ≤ Pot u := by
    unfold Pot
    have : -(1 + 4 * (∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2)) + Real.log 4) / Real.log u ≤
        (Asum u - Real.log u - Real.log 4) / Real.log u := by
      apply div_le_div_of_nonneg_right _ hlu.le
      unfold Asum; linarith
    rw [neg_div] at this
    linarith
  linarith

/-! Step 5 (proverW39, 2026-12-17): asymptotic assembly. -/

noncomputable def Kc : ℝ := 1 + 4 * (∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2)) + Real.log 4

lemma Kc_nonneg : 0 ≤ Kc := by
  unfold Kc
  have h1 : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (-(3 : ℝ) / 2) :=
    tsum_nonneg (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

lemma sum_div_le (T u : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u < p) (hu : u ≤ T) :
    ((∑ p ∈ S, T / p : ℕ) : ℝ) ≤ T * (Psum T - Psum u) := by
  have hBA : (range (u + 1)).filter Nat.Prime ⊆ (range (T + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hdiff : Psum T - Psum u = ∑ p ∈ (range (T + 1)).filter Nat.Prime \
      (range (u + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    unfold Psum
    rw [← Finset.sum_sdiff hBA]
    ring
  rw [hdiff, Finset.mul_sum, Nat.cast_sum]
  have hz : ∑ p ∈ S, ((T / p : ℕ) : ℝ) = ∑ p ∈ S.filter (fun p => p ≤ T), ((T / p : ℕ) : ℝ) := by
    refine (Finset.sum_filter_of_ne (fun p _ hne => ?_)).symm
    by_contra h
    push Not at h
    apply hne
    rw [Nat.div_eq_of_lt h]
    simp
  rw [hz]
  have hsub : S.filter (fun p => p ≤ T) ⊆ (range (T + 1)).filter Nat.Prime \
      (range (u + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpS, hpT⟩ := hp
    obtain ⟨hpp, hup⟩ := hS p hpS
    simp only [mem_sdiff, mem_filter, mem_range]
    exact ⟨⟨by omega, hpp⟩, fun h => absurd h.1 (by omega)⟩
  calc ∑ p ∈ S.filter (fun p => p ≤ T), ((T / p : ℕ) : ℝ)
      ≤ ∑ p ∈ S.filter (fun p => p ≤ T), (T : ℝ) * (1 / p) := by
        apply Finset.sum_le_sum
        intro p _
        rw [mul_one_div]
        exact Nat.cast_div_le
    _ ≤ ∑ p ∈ (range (T + 1)).filter Nat.Prime \ (range (u + 1)).filter Nat.Prime,
          (T : ℝ) * (1 / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p _ _
        positivity

lemma card_mul_log_le (S : Finset ℕ) (u n : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u < p ∧ p ≤ n)
    (hu : 1 ≤ u) : (S.card : ℝ) * Real.log u ≤ Real.log 4 * n := by
  have htheta : ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    rwa [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at this
  have hsub : S ⊆ (range (n + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, _, h3⟩ := hS p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h1⟩
  have h1 : ∑ p ∈ S, Real.log p ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
  have h2 : S.card • Real.log u ≤ ∑ p ∈ S, Real.log p := by
    apply Finset.card_nsmul_le_sum
    intro p hp
    obtain ⟨_, h2, _⟩ := hS p hp
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast h2.le)
  rw [nsmul_eq_mul] at h2
  linarith

lemma loglog_gap (T u : ℕ) (hu : 2 ≤ u) (hT : T < 32 * (u * u)) (huT : u ≤ T) :
    Real.log (Real.log T) - Real.log (Real.log u) ≤
      Real.log 2 + Real.log 32 / (2 * Real.log u) := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hb : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have ha : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hTr : (T : ℝ) < 32 * ((u : ℝ) * u) := by exact_mod_cast hT
  have hlogT : Real.log T < Real.log 32 + 2 * Real.log u := by
    have := Real.log_lt_log hTpos hTr
    rw [Real.log_mul (by norm_num) (mul_pos hu0 hu0).ne', Real.log_mul hu0.ne' hu0.ne'] at this
    linarith
  have h2b : 0 < 2 * Real.log (u : ℝ) := by linarith
  have key := Real.log_le_sub_one_of_pos (div_pos ha h2b)
  rw [Real.log_div ha.ne' h2b.ne', Real.log_mul (by norm_num) hb.ne'] at key
  have h3 : Real.log T / (2 * Real.log u) - 1 ≤ Real.log 32 / (2 * Real.log u) := by
    rw [div_sub_one h2b.ne']
    exact div_le_div_of_nonneg_right (by linarith) h2b.le
  linarith

theorem main_bound (M : ℕ) : ∃ N : ℕ, ∀ T ≥ N, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≤ M * T ∧ T / 8 < p * p) →
    4 * (∑ p ∈ S, (T / p + 1)) ≤ 3 * T := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.log 32 / 2 + Kc + M * Real.log 4 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 := Kc_nonneg
    have h4 : (0 : ℝ) ≤ M * Real.log 4 := mul_nonneg (Nat.cast_nonneg M) h2
    rw [hC]
    linarith
  obtain ⟨U0, h2U0, hU0e⟩ : ∃ U0 : ℕ, 2 ≤ U0 ∧ Real.exp (20 * C) ≤ U0 :=
    ⟨max 2 (Nat.ceil (Real.exp (20 * C))), le_max_left _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  refine ⟨8 * (U0 * U0), fun T hT S hS => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = Nat.sqrt (T / 8) := ⟨_, rfl⟩
  have hsq : u * u ≤ T / 8 := by rw [hu]; exact Nat.sqrt_le _
  have hsq2 : T / 8 < (u + 1) * (u + 1) := by rw [hu]; exact Nat.lt_succ_sqrt _
  have hU0u : U0 ≤ u := by
    rw [hu]
    apply Nat.le_sqrt.mpr
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have hu2 : 2 ≤ u := le_trans h2U0 hU0u
  have huT : u ≤ T := by
    rw [hu]; exact le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)
  have hT32 : T < 32 * (u * u) := by
    have h3 : (u + 1) * (u + 1) ≤ 4 * (u * u) := by nlinarith
    omega
  have hS' : ∀ p ∈ S, p.Prime ∧ u < p := by
    intro p hp
    obtain ⟨h1, _, h3⟩ := hS p hp
    refine ⟨h1, ?_⟩
    by_contra h
    push Not at h
    have := Nat.mul_le_mul h h
    omega
  have hX := sum_div_le T u S hS' huT
  have hY := card_mul_log_le S u (M * T)
    (fun p hp => ⟨(hS p hp).1, (hS' p hp).2, (hS p hp).2.1⟩) (by omega)
  have hwin : Psum T - Psum u ≤ Real.log (Real.log T) - Real.log (Real.log u) +
      Kc / Real.log u := psum_window u T hu2 huT
  have hgap := loglog_gap T u hu2 hT32 huT
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hb : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hlogu : 20 * C ≤ Real.log (u : ℝ) := by
    have h2 : (U0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hU0u
    have h3 := Real.log_le_log (Real.exp_pos _) (hU0e.trans h2)
    rwa [Real.log_exp] at h3
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hD : Psum T - Psum u ≤ Real.log 2 + (Real.log 32 / 2 + Kc) / Real.log u := by
    have e : Real.log 32 / (2 * Real.log u) + Kc / Real.log u =
        (Real.log 32 / 2 + Kc) / Real.log u := by
      field_simp
    linarith
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, ∑ p ∈ S, T / p = Xn := ⟨_, rfl⟩
  rw [hXn] at hX
  have hX2 : (Xn : ℝ) ≤ T * (Real.log 2 + (Real.log 32 / 2 + Kc) / Real.log u) :=
    hX.trans (mul_le_mul_of_nonneg_left hD hT0)
  have hY2 : (S.card : ℝ) ≤ T * (M * Real.log 4 / Real.log u) := by
    rw [mul_div_assoc', le_div_iff₀ hb]
    push_cast at hY
    linarith
  have hsplit : T * (Real.log 2 + (Real.log 32 / 2 + Kc) / Real.log u) +
      T * (M * Real.log 4 / Real.log u) = T * (Real.log 2 + C / Real.log u) := by
    rw [hC]; ring
  have hCb : C / Real.log u ≤ 1 / 20 := by
    rw [div_le_iff₀ hb]; linarith
  have hfin1 : T * (Real.log 2 + C / Real.log u) ≤ T * (3 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hT0
  have hfin : (4 : ℝ) * ((Xn : ℝ) + (S.card : ℝ)) ≤ 3 * (T : ℝ) := by
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hXn]
  exact_mod_cast hfin

end OMA.ProverW39

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1.H1 := by
  intro M
  obtain ⟨N, hN⟩ := OMA.ProverW39.main_bound M
  refine ⟨N, fun T hT => hN T hT _ ?_⟩
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨hp.2.1, by omega, hp.2.2⟩
