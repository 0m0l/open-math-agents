import OMAStatements.S_oeis_a095180

namespace OMA.S_oeis_a095180

open Finset Filter Real
open scoped Topology Nat.Prime

private theorem reverse_mod (k p : ℕ) (hlo : 10 ^ k ≤ p) (hhi : p < 10 ^ (k + 1)) :
    reverseDigits p % 10 = p / 10 ^ k := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hlo ⊢
    have hp : p < 10 := by simpa using hhi
    simp [reverseDigits, Nat.digits_of_lt 10 p (by omega) hp, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    have hlo' : 10 ^ k ≤ p / 10 := by rw [pow_succ] at hlo; omega
    have hhi' : p / 10 < 10 ^ (k + 1) := by rw [pow_succ] at hhi; omega
    have hp : p ≠ 0 := by have := pow_pos (by decide : 0 < (10 : ℕ)) (k + 1); omega
    have htail : (Nat.digits 10 (p / 10)).length ≠ 0 := by
      have hpow : 0 < (10 : ℕ) ^ k := by positivity
      simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : p / 10 ≠ 0))
    unfold reverseDigits
    rw [Nat.digits_eq_cons_digits_div (by decide) hp, Nat.ofDigits_reverse_cons]
    have hdvd : 10 ∣ (10 : ℕ) ^ (Nat.digits 10 (p / 10)).length * (p % 10) :=
      dvd_mul_of_dvd_left (dvd_pow_self 10 htail) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
    calc
      _ = (p / 10) / 10 ^ k := ih _ hlo' hhi'
      _ = p / 10 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm 10]

private theorem reverse_not_prime (k p : ℕ) (hk : 0 < k)
    (hlo : 4 * 10 ^ k ≤ p) (hhi : p ≤ 7 * 10 ^ k) (hp : p.Prime) :
    ¬ (reverseDigits p).Prime := by
  have hpow : 0 < (10 : ℕ) ^ k := by positivity
  have hpow10 : 10 ≤ (10 : ℕ) ^ k := by
    exact le_trans (by simp) (pow_right_mono₀ (by decide : 1 ≤ (10 : ℕ)) (show 1 ≤ k by omega))
  have hlt : p < 7 * 10 ^ k := by
    refine lt_of_le_of_ne hhi ?_
    intro he
    have hd : 7 ∣ p := ⟨10 ^ k, he⟩
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 7)).mp hd
    omega
  have hmod := reverse_mod k p (by omega) (by rw [pow_succ]; omega)
  have hd1 : 4 ≤ p / 10 ^ k := (Nat.le_div_iff_mul_le hpow).mpr hlo
  have hd2 : p / 10 ^ k < 7 := (Nat.div_lt_iff_lt_mul hpow).mpr (by simpa [mul_comm] using hlt)
  have hpmod : 0 < p % 10 := by
    by_contra! hz
    have h10 : 10 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 10)).mp h10
    omega
  have hrev : 10 ≤ reverseDigits p := by
    have htail : (Nat.digits 10 (p / 10)).length ≠ 0 := by
      simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : p / 10 ≠ 0))
    have ht : 10 ≤ (10 : ℕ) ^ (Nat.digits 10 (p / 10)).length := by
      exact le_trans (by simp) (pow_right_mono₀ (by decide : 1 ≤ (10 : ℕ)) (show 1 ≤ _ by omega))
    unfold reverseDigits
    rw [Nat.digits_eq_cons_digits_div (by decide) hp.ne_zero, Nat.ofDigits_reverse_cons]
    exact ht.trans (le_trans (Nat.le_mul_of_pos_right _ hpmod) (Nat.le_add_left _ _))
  intro hr
  have hr2 := Nat.dvd_prime_two_le hr (by decide : 2 ≤ 2)
  have hr5 := Nat.dvd_prime_two_le hr (by decide : 2 ≤ 5)
  have he := Nat.mod_add_div (reverseDigits p) 10
  rw [hmod] at he
  have hd : p / 10 ^ k = 4 ∨ p / 10 ^ k = 5 ∨ p / 10 ^ k = 6 := by omega
  rcases hd with hd | hd | hd
  · have := hr2.mp (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  · have := hr5.mp (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  · have := hr2.mp (Nat.dvd_of_mod_eq_zero (by omega))
    omega

private def scale (k : ℕ) : ℕ := 5 * 10 ^ k

private theorem constant_count (k : ℕ) :
    reversalCount (π (8 * scale k)) = reversalCount (π (14 * scale k)) := by
  unfold reversalCount
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  have hmul := Nat.monotone_primeCounting (show 8 * scale k ≤ 14 * scale k by omega)
  refine ⟨fun h => ⟨h.1.trans_le hmul, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  by_contra! hn
  have hlo : 8 * scale k + 1 ≤ Nat.nth Nat.Prime i :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hn
  have hhi := Nat.nth_lt_of_lt_count h.1
  have he1 : 8 * scale k = 4 * 10 ^ (k + 1) := by simp [scale, pow_succ]; ring
  have he2 : 14 * scale k = 7 * 10 ^ (k + 1) := by simp [scale, pow_succ]; ring
  exact reverse_not_prime (k + 1) _ (by omega)
    (by change 8 * scale k + 1 ≤ _ at hlo; rw [← he1]; omega)
    (by change _ < 14 * scale k + 1 at hhi; rw [← he2]; omega)
    (Nat.prime_nth_prime i) h.2

private theorem theta_diff {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff_eq_sub]
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans hab, hp.2⟩

private theorem log_choose_sum (n j : ℕ) (_hj : j ≤ n) :
    log (n.choose j) = ∑ p ∈ Nat.primesLE n, (n.choose j).factorization p * log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
  · have hz := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr ⟨not_lt.mp (fun hh => hz
      (Nat.factorization_choose_eq_zero_of_lt hh)), by
        by_contra hnp
        exact hz (Nat.factorization_eq_zero_of_not_prime _ hnp)⟩
  · simp [Finsupp.notMem_support_iff.mp hp]

/-- Bound the log-prime weight of the short interval by a binomial coefficient. -/
private theorem short_band (t : ℕ) :
    Chebyshev.theta (8 * t : ℕ) - Chebyshev.theta (7 * t : ℕ) ≤
      (t : ℝ) * (8 * log 8 - 7 * log 7) := by
  have hx : 0 < (8 * t).choose t := Nat.choose_pos (by omega)
  calc
    _ ≤ log ((8 * t).choose t) := by
      rw [theta_diff (by omega), log_choose_sum _ _ (by omega)]
      refine le_trans (sum_le_sum (g := fun p => ((8 * t).choose t).factorization p * log p) ?_)
        (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
      · intro p hp
        rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
        obtain ⟨⟨hle, hpr⟩, hu⟩ := hp
        have hgt : 7 * t < p := lt_of_not_ge (fun h => hu ⟨h, hpr⟩)
        have hfact : 1 ≤ ((8 * t).choose t).factorization p := by
          rw [Nat.factorization_choose hpr (by omega : t ≤ 8 * t) (Nat.lt_add_one _)]
          refine card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, ?_⟩, ?_⟩⟩
          · exact Nat.lt_add_one_iff.mpr (Nat.log_pos hpr.one_lt hle)
          · rw [pow_one, Nat.mod_eq_of_lt (show t < p by omega),
              show 8 * t - t = 7 * t by omega, Nat.mod_eq_of_lt hgt]
            omega
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ _ by exact_mod_cast hfact)
          (Real.log_natCast_nonneg p)
      · intro p _ _
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
    _ ≤ _ := by
      have hu : ((8 * t).choose t) * 7 ^ (7 * t) ≤ (8 : ℕ) ^ (8 * t) := by
        calc
          _ = (7 : ℕ) ^ (8 * t - t) * 1 ^ t * (8 * t).choose t := by
            rw [one_pow, mul_one, show 8 * t - t = 7 * t by omega, mul_comm]
          _ ≤ ∑ j ∈ range (8 * t + 1), (7 : ℕ) ^ (8 * t - j) * 1 ^ j * (8 * t).choose j :=
            Finset.single_le_sum (a := t) (s := range (8 * t + 1))
              (f := fun j => (7 : ℕ) ^ (8 * t - j) * 1 ^ j * (8 * t).choose j)
              (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
          _ = _ := by simpa [Nat.mul_comm] using (add_pow (1 : ℕ) 7 (8 * t)).symm
      have hlog := Real.log_le_log (by positivity : 0 < (((8 * t).choose t : ℕ) : ℝ) * (7 : ℝ) ^ (7 * t))
        (show (((8 * t).choose t : ℕ) : ℝ) * (7 : ℝ) ^ (7 * t) ≤ (8 : ℝ) ^ (8 * t) by exact_mod_cast hu)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      nlinarith

/-- The central binomial coefficient supplies log-prime weight above `7 * t`. -/
private theorem long_band (t : ℕ) (ht : 1 ≤ t) :
    (14 : ℝ) * t * log 2 - log (7 * (t : ℝ)) ≤
      (14 / 3 : ℝ) * t * log 4 +
      (Chebyshev.theta (14 * t : ℕ) - Chebyshev.theta (7 * t : ℕ)) +
      2 * √((14 : ℝ) * t) * log ((14 : ℝ) * t) := by
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlo : (14 : ℝ) * t * log 2 - log (7 * (t : ℝ)) ≤ log ((14 * t).choose (7 * t)) := by
    have h : (4 : ℕ) ^ (7 * t) < (7 * t) * (14 * t).choose (7 * t) := by
      simpa [Nat.centralBinom, show 2 * (7 * t) = 14 * t by omega]
        using Nat.four_pow_lt_mul_centralBinom (7 * t) (by omega)
    have hl := Real.log_le_log (by positivity : 0 < (4 : ℝ) ^ (7 * t))
      (show (4 : ℝ) ^ (7 * t) ≤ (7 * (t : ℝ)) * ((14 * t).choose (7 * t) : ℝ) by
        exact_mod_cast h.le)
    have hchoose : (0 : ℝ) < (↑((14 * t).choose (7 * t)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 7 * t ≤ 14 * t by omega)
    rw [Real.log_pow, Real.log_mul (by positivity) hchoose.ne', hlog4] at hl
    push_cast at hl
    nlinarith
  have hprime : ∀ p ∈ Nat.primesLE (14 * t),
      ((14 * t).choose (7 * t)).factorization p ≤
        (if p ≤ 14 * t / 3 then 1 else 0) + (if 7 * t < p then 1 else 0) + (Nat.log p (14 * t) - 1) := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hl := Nat.factorization_choose_le_log (p := p) (n := 14 * t) (k := 7 * t)
    have hpos := Nat.log_pos hpr.one_lt hle
    by_cases hh : p ≤ 14 * t / 3
    · split <;> simp [*] <;> omega
    · by_cases hhi : 7 * t < p
      · simp [hh, hhi]; omega
      · have hzero : ((14 * t).choose (7 * t)).factorization p = 0 := by
          simpa [Nat.centralBinom, show 2 * (7 * t) = 14 * t by omega] using
            Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
              (p := p) (n := 7 * t) (by omega) (by omega) (by omega)
        simp [hzero]
  have hsum : log ((14 * t).choose (7 * t)) ≤
      Chebyshev.theta (14 * t / 3 : ℕ) +
      (Chebyshev.theta (14 * t : ℕ) - Chebyshev.theta (7 * t : ℕ)) +
      (Chebyshev.psi (14 * t : ℕ) - Chebyshev.theta (14 * t : ℕ)) := by
    rw [log_choose_sum _ _ (by omega), Chebyshev.psi_eq_sum_mul_log_prime,
      theta_diff (by omega)]
    simp only [Chebyshev.theta_eq_sum_primesLE_log]
    let s := Nat.primesLE (14 * t)
    have ha : s.filter (fun p => p ≤ 14 * t / 3) = Nat.primesLE (14 * t / 3) := by
      ext p
      simp only [s, mem_filter, Nat.mem_primesLE]
      have hbound : p ≤ 14 * t / 3 → p ≤ 14 * t := by omega
      tauto
    have hb : s.filter (fun p => 7 * t < p) = s \ Nat.primesLE (7 * t) := by
      ext p
      simp only [s, mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · exact fun ⟨h, hb⟩ => ⟨h, fun hp => (not_le_of_gt hb) hp.1⟩
      · exact fun ⟨h, hb⟩ => ⟨h, lt_of_not_ge (fun hp => hb ⟨hp, h.2⟩)⟩
    rw [← ha, ← hb, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    have hpos := Nat.log_pos hp'.2.one_lt hp'.1
    have hbnd := Nat.cast_le (α := ℝ) |>.mpr (hprime p hp)
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.log p (14 * t))] at hbnd
    have hh := mul_le_mul_of_nonneg_right hbnd (Real.log_natCast_nonneg p)
    by_cases ha : p ≤ 14 * t / 3 <;> by_cases hb : 7 * t < p <;>
      simp [ha, hb] at hh ⊢ <;> linarith
  have hθ := Chebyshev.theta_le_log4_mul_x (x := ((14 * t / 3 : ℕ) : ℝ)) (by positivity)
  have hdiv : (((14 * t / 3 : ℕ) : ℝ)) ≤ (14 / 3 : ℝ) * t := by
    have h : 3 * (14 * t / 3) ≤ 14 * t := by omega
    exact (by exact_mod_cast h : (3 : ℝ) * ((14 * t / 3 : ℕ) : ℝ) ≤ 14 * t) |> fun h => by linarith
  have hθ' := mul_le_mul_of_nonneg_left hdiv (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have hψ := Chebyshev.psi_sub_theta_le (x := ((14 * t : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ 14 * t by omega))
  push_cast at hψ hsum hθ ⊢
  nlinarith

private noncomputable def margin : ℝ := 7 * log 7 - (58 / 3) * log 2

private theorem margin_pos : 0 < margin := by
  have h := Real.log_lt_log (show 0 < (2 : ℝ) ^ (58 : ℕ) by positivity)
    (show (2 : ℝ) ^ (58 : ℕ) < (7 : ℝ) ^ (21 : ℕ) by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  unfold margin
  norm_num at h
  linarith

/-- The interval from `8 * t` to `14 * t` contains a fixed fraction of
the primes counted up to `8 * t`, for sufficiently large `t`. -/
private theorem eventually_growth :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      (1 + δ) * (π (8 * t) : ℝ) ≤ (π (14 * t) : ℝ) := by
  let ε := margin / 100
  have he : 0 < ε := by dsimp [ε]; positivity [margin_pos]
  have hx : Tendsto (fun t : ℕ => (14 : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hh : ∀ᶠ t : ℕ in atTop,
      ‖log ((14 : ℝ) * t)‖ ≤ ε * ‖((14 : ℝ) * t) ^ (1 / 2 : ℝ)‖ :=
    hx.eventually ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound he)
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  let K := 32 * log 4 + 14 * ε
  have hlog4pos : 0 < log (4 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨margin / (2 * K), by positivity [margin_pos], ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hh] with t ht h
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h14 : 0 < (14 : ℝ) * t := by positivity
  have hlog : 0 < log ((14 : ℝ) * t) := Real.log_pos (by linarith)
  have hsmall : log ((14 : ℝ) * t) ≤ ε * √((14 : ℝ) * t) := by
    rw [Real.sqrt_eq_rpow]
    exact (le_norm_self _).trans (h.trans_eq (by rw [norm_of_nonneg (by positivity)]))
  have hs := Real.sq_sqrt h14.le
  have hs' : √((14 : ℝ) * t) ≤ 14 * t := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have herr₁ := mul_le_mul_of_nonneg_left hs' he.le
  have herr₂ : √((14 : ℝ) * t) * log ((14 : ℝ) * t) ≤ ε * (14 * (t : ℝ)) := by
    calc
      _ ≤ √((14 : ℝ) * t) * (ε * √((14 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, ← pow_two, hs]
  have hlog7 := Real.log_le_log (show 0 < (7 : ℝ) * t by positivity) (show (7 : ℝ) * t ≤ 14 * t by linarith)
  have herr₃ := hlog7.trans (hsmall.trans herr₁)
  have hlong := long_band t ht
  have hshort := short_band t
  push_cast at hshort hlong
  have hθ : (margin / 2) * t ≤
      Chebyshev.theta ((14 * t : ℕ) : ℝ) - Chebyshev.theta ((8 * t : ℕ) : ℝ) := by
    push_cast
    dsimp [ε] at herr₂ herr₃
    rw [hlog4] at hlong
    rw [hlog8] at hshort
    unfold margin at *
    have hm : 0 ≤ (7 * log 7 - 58 / 3 * log 2) * t :=
      mul_nonneg margin_pos.le (by positivity)
    nlinarith only [herr₂, herr₃, hshort, hlong, hm]
  have hθpi : Chebyshev.theta ((14 * t : ℕ) : ℝ) - Chebyshev.theta ((8 * t : ℕ) : ℝ) ≤
      ((π (14 * t) : ℝ) - (π (8 * t) : ℝ)) * log ((14 : ℝ) * t) := by
    rw [theta_diff (by omega)]
    calc
      _ ≤ ∑ _p ∈ Nat.primesLE (14 * t) \ Nat.primesLE (8 * t), log ((14 : ℝ) * t) := by
        apply sum_le_sum
        intro p hp
        have hd := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
        exact Real.log_le_log (by exact_mod_cast hd.2.pos) (by exact_mod_cast hd.1)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset]
        · rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, Nat.cast_sub]
          exact Nat.monotone_primeCounting (by omega)
        · intro p hp
          rw [Nat.mem_primesLE] at hp ⊢
          exact ⟨by omega, hp.2⟩
  have hu := Chebyshev.pi_le_log4_mul_div (x := (8 : ℝ) * t) (by linarith)
  have hcast : (8 : ℝ) * (t : ℝ) = ((8 * t : ℕ) : ℝ) := by norm_num
  rw [show ⌊(8 : ℝ) * (t : ℝ)⌋₊ = 8 * t by rw [hcast, Nat.floor_natCast]] at hu
  have hlog8pos : 0 < log (√((8 : ℝ) * t)) := Real.log_pos ((by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)))
  have hlratio : log ((14 : ℝ) * t) ≤ 4 * log (√((8 : ℝ) * t)) := by
    have hh := Real.log_le_log h14 (show (14 : ℝ) * t ≤ (8 * t) ^ (2 : ℕ) by nlinarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    rw [Real.log_sqrt (by linarith : 0 ≤ (8 : ℝ) * t)]
    linarith
  have hupper : (π (8 * t) : ℝ) * log ((14 : ℝ) * t) ≤ K * t := by
    have hp := mul_le_mul_of_nonneg_right hu hlog.le
    have hl := mul_le_mul_of_nonneg_left hlratio
      (show 0 ≤ log 4 * (8 * (t : ℝ)) / log (√((8 : ℝ) * t)) by positivity)
    have hroot := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (show (8 : ℝ) * t ≤ 14 * t by linarith)) hlog.le
    have hc : log 4 * (8 * (t : ℝ)) / log (√((8 : ℝ) * t)) *
        (4 * log (√((8 : ℝ) * t))) = 32 * log 4 * t := by
      field_simp <;> ring
    rw [hc] at hl
    refine hp.trans ?_
    rw [add_mul]
    calc
      _ ≤ 32 * log 4 * t + ε * (14 * (t : ℝ)) := add_le_add hl (hroot.trans herr₂)
      _ = _ := by dsimp [K]; ring
  have hδ : 0 ≤ margin / (2 * K) := by positivity [margin_pos]
  have huu := mul_le_mul_of_nonneg_left hupper hδ
  have hz : margin / (2 * K) * (K * (t : ℝ)) = (margin / 2) * t := by
    field_simp <;> ring
  rw [hz] at huu
  have hfin := huu.trans (hθ.trans hθpi)
  have hfin' := le_of_mul_le_mul_right (show
    (margin / (2 * K) * (π (8 * t) : ℝ)) * log ((14 : ℝ) * t) ≤
      ((π (14 * t) : ℝ) - (π (8 * t) : ℝ)) * log ((14 : ℝ) * t) by simpa [mul_assoc] using hfin) hlog
  rw [add_mul, one_mul, add_comm]
  exact le_sub_iff_add_le.mp hfin'

end OMA.S_oeis_a095180

open OMA.S_oeis_a095180 Filter
open scoped Topology Nat.Prime

theorem OMA.solution : type_of% @OMA.S_oeis_a095180.main := by
  intro h
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 10 by decide)).const_mul_atTop' (by decide)
  let lower := fun k => π (8 * scale k)
  let upper := fun k => π (14 * scale k)
  have hl : Tendsto lower atTop atTop := Nat.tendsto_primeCounting.comp (hs.const_mul_atTop' (by decide))
  have hu : Tendsto upper atTop atTop := Nat.tendsto_primeCounting.comp (hs.const_mul_atTop' (by decide))
  have hratio := (h.comp hu).div (h.comp hl) (by norm_num : (2 : ℝ) ≠ 0)
  have hratio' : Tendsto (fun k => statistic (upper k) / statistic (lower k)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Pi.div_def] using hratio
  obtain ⟨δ, hδ, hg⟩ := eventually_growth
  have hlarge := (tendsto_order.mp hratio').2 (1 + δ) (by linarith)
  have hnonzero := (tendsto_order.mp (h.comp hl)).1 0 (by norm_num : (0 : ℝ) < 2)
  obtain ⟨k, hlt, hpos, hgk⟩ := (hlarge.and (hnonzero.and (hs.eventually hg))).exists
  change statistic (upper k) / statistic (lower k) < 1 + δ at hlt
  change 0 < statistic (lower k) at hpos
  have hc : reversalCount (lower k) = reversalCount (upper k) := constant_count k
  have h0 : (lower k : ℝ) ≠ 0 := by
    intro hz
    simp [statistic, hz] at hpos
  have hr : (reversalCount (lower k) : ℝ) ≠ 0 := by
    intro hz
    simp [statistic, hz] at hpos
  have hb : benfordMass ≠ 0 := by
    intro hz
    simp [statistic, hz] at hpos
  have hu0 : (upper k : ℝ) ≠ 0 := by
    change (1 + δ) * (lower k : ℝ) ≤ (upper k : ℝ) at hgk
    exact (lt_of_lt_of_le (mul_pos (by linarith)
      (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm)) hgk).ne'
  have heq : statistic (upper k) / statistic (lower k) = (upper k : ℝ) / (lower k : ℝ) := by
    unfold statistic
    rw [← hc]
    field_simp
  rw [heq, div_lt_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm)] at hlt
  exact (not_lt_of_ge hgk) hlt
