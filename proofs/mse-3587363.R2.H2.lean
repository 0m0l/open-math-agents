import OMAReductions.R_mse_3587363_R2

-- Step mse-3587363.R2.H2: hypothesis H2 of reduction mse-3587363.R2
-- Credit: @mettavector

namespace MSE3587363_P145

open Nat

/-! ### Part 1: Dichotomy (prime shift in `(n/2, n)` vs power shift `k = c^e`) -/

private lemma extend_factor (d x n : ℕ) (hx : 0 < x) (hxn : x ≤ n)
    (hd : d ∣ (x - 1).factorial) : d * x ∣ n.factorial := by
  have h : d * x ∣ x.factorial := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ x by omega), Nat.factorial_succ]
    simpa [Nat.sub_add_cancel (show 1 ≤ x by omega), Nat.mul_comm] using
      Nat.mul_dvd_mul_left x hd
  exact h.trans (Nat.factorial_dvd_factorial hxn)

private lemma pair_dvd (r s n : ℕ) (hr : 0 < r) (hrs : r < s) (hs : s ≤ n) :
    r * s ∣ n.factorial :=
  extend_factor r s n (by omega) hs (Nat.dvd_factorial hr (by omega))

private lemma square_dvd_of_composite {k n : ℕ} (hk : 4 < k) (hkn : k ≤ n)
    (hc : ¬ k.Prime) : k ^ 2 ∣ n.factorial := by
  obtain ⟨r, ⟨s, heq⟩, hr, hrk⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 1 < k) hc
  have hs : 1 < s := by
    by_contra! h
    interval_cases s <;> simp_all
  have hsk : s < k := by nlinarith
  have hd : k ∣ (k - 1).factorial := by
    rcases lt_trichotomy r s with h | h | h
    · rw [heq]
      exact pair_dvd r s _ (by omega) h (by omega)
    · subst s
      have hr3 : 3 ≤ r := by nlinarith
      have htwo : 2 * r < k := by nlinarith
      have hpair := pair_dvd r (2 * r) (k - 1) (by omega) (by omega) (by omega)
      exact dvd_trans ⟨2, by nlinarith⟩ hpair
    · rw [heq, Nat.mul_comm r s]
      exact pair_dvd s r _ (by omega) h (by rw [Nat.mul_comm s r]; omega)
  simpa [pow_two] using extend_factor k k n (by omega) hkn hd

private lemma powers_of_square_dvd {n k a b : ℕ} (hk : 0 < k)
    (hd : k ^ 2 ∣ n.factorial) (he : n.factorial + k = a ^ b) :
    ∃ c d : ℕ, k = c ^ b ∧ n.factorial / k + 1 = d ^ b := by
  obtain ⟨t, ht⟩ := hd
  have he' : k * (k * t + 1) = a ^ b := by rw [← he, ht]; ring
  have hcop : k.Coprime (k * t + 1) := by simp
  have left := exists_eq_pow_of_mul_eq_pow (a := k) (b := k * t + 1)
    (by rw [show GCDMonoid.gcd k (k * t + 1) = 1 from hcop.gcd_eq_one]; exact isUnit_one) he'
  obtain ⟨c, hc⟩ := left
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (a := k * t + 1) (b := k)
    (by rw [show GCDMonoid.gcd (k * t + 1) k = 1 from hcop.symm.gcd_eq_one]; exact isUnit_one)
    (mul_comm k _ ▸ he')
  refine ⟨c, d, hc, ?_⟩
  rwa [ht, pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ hk]

theorem dichotomy {n k m e : ℕ} (hn : 8 ≤ n) (he : e.Prime) (he2 : e ≠ 2)
    (hk3 : 3 < k) (hkn : k < n) (heq : n.factorial + k = m ^ e) :
    (k.Prime ∧ n < 2 * k) ∨
      (∃ c d : ℕ, 2 ≤ c ∧ 2 ≤ d ∧ k = c ^ e ∧ m = c * d ∧ n.factorial = c ^ e * (d ^ e - 1)) := by
  have he3 : 3 ≤ e := by have := he.two_le; omega
  by_cases hkp : k.Prime
  · left
    refine ⟨hkp, ?_⟩
    by_contra! h2k
    have hd : k ^ 2 ∣ n.factorial :=
      dvd_trans ⟨2, by ring⟩ (pair_dvd k (2 * k) n hkp.pos (by omega) h2k)
    have hkm : k ∣ m := hkp.dvd_of_dvd_pow (heq ▸ dvd_add (Nat.dvd_factorial hkp.pos hkn.le) (dvd_refl k))
    have hpow : k ^ 2 ∣ m ^ e :=
      (pow_dvd_pow_of_dvd hkm 2).trans (pow_dvd_pow m (by omega : 2 ≤ e))
    rw [← heq] at hpow
    have hbad := (Nat.dvd_add_right hd).mp hpow
    have := Nat.le_of_dvd (by omega) hbad
    nlinarith [hkp.two_le]
  · right
    have hsq : k ^ 2 ∣ n.factorial := by
      by_cases hk4 : k = 4
      · subst k
        exact dvd_trans (by decide : 4 ^ 2 ∣ Nat.factorial 8) (Nat.factorial_dvd_factorial hn)
      · exact square_dvd_of_composite (by omega) hkn.le hkp
    obtain ⟨c, d, hkc, hnd⟩ := powers_of_square_dvd (by omega) hsq heq
    have hc2 : 2 ≤ c := by
      by_contra! hc
      interval_cases c
      · simp [hkc, show e ≠ 0 by omega] at hk3
      · simp [hkc] at hk3
    have hkd : k ∣ n.factorial := dvd_trans (dvd_pow_self k (by decide : 2 ≠ 0)) hsq
    have hfac_eq : n.factorial = k * (n.factorial / k) := (Nat.mul_div_cancel' hkd).symm
    have hpos_div : 0 < n.factorial / k :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hkd) (by omega)
    have hd2 : 2 ≤ d := by
      by_contra! hd
      interval_cases d
      · simp [show e ≠ 0 by omega] at hnd
      · rw [one_pow] at hnd; omega
    have hde_pos : 1 ≤ d ^ e := Nat.one_le_pow _ _ (by omega)
    have hdiv_eq : n.factorial / k = d ^ e - 1 := by rw [← hnd]; omega
    have hfac_d : n.factorial = c ^ e * (d ^ e - 1) := by
      rw [hfac_eq, ← hkc, hdiv_eq]
    have hme : m ^ e = (c * d) ^ e := by
      rw [mul_pow, ← heq, hfac_d, hkc]
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hde_pos]
    have hm_eq : m = c * d := (Nat.pow_left_injective (by omega : e ≠ 0)) hme
    exact ⟨c, d, hc2, hd2, hkc, hm_eq, hfac_d⟩

/-! ### Part 4: Fifth-power finite bound (`e = 5 → 1100 < n`) -/

private lemma mod_pow5_25 (m : ℕ) :
    m ^ 5 % 25 = 0 ∨ m ^ 5 % 25 = 1 ∨ m ^ 5 % 25 = 7 ∨ m ^ 5 % 25 = 18 ∨ m ^ 5 % 25 = 24 := by
  have h : ∀ r : Fin 25,
      r.val ^ 5 % 25 = 0 ∨ r.val ^ 5 % 25 = 1 ∨ r.val ^ 5 % 25 = 7 ∨
      r.val ^ 5 % 25 = 18 ∨ r.val ^ 5 % 25 = 24 := by decide
  rw [Nat.pow_mod]
  exact h ⟨m % 25, Nat.mod_lt _ (by decide)⟩

private lemma mod_pow5_11 (m : ℕ) :
    m ^ 5 % 11 = 0 ∨ m ^ 5 % 11 = 1 ∨ m ^ 5 % 11 = 10 := by
  have h : ∀ r : Fin 11, r.val ^ 5 % 11 = 0 ∨ r.val ^ 5 % 11 = 1 ∨ r.val ^ 5 % 11 = 10 := by decide
  rw [Nat.pow_mod]
  exact h ⟨m % 11, Nat.mod_lt _ (by decide)⟩

private lemma mod_pow5_31 (m : ℕ) :
    (m ^ 5 % 31) ^ 6 % 31 = 0 ∨ (m ^ 5 % 31) ^ 6 % 31 = 1 := by
  have h : ∀ r : Fin 31, (r.val ^ 5 % 31) ^ 6 % 31 = 0 ∨ (r.val ^ 5 % 31) ^ 6 % 31 = 1 := by decide
  have hr := h ⟨m % 31, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.pow_mod] using hr

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    (Finset.Icc 1 n).prod (fun j => j) = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma factSkipMod_eq (n p mod : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    (n.factorial / p) % mod =
      ((Finset.Icc 1 n).prod (fun j => if j = p then 1 else j)) % mod := by
  have hmem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp.one_le, hpn⟩
  have hsplit : (Finset.Icc 1 n).prod (fun j => j) =
      p * (Finset.Icc 1 n).prod (fun j => if j = p then 1 else j) := by
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.Icc 1 n) (fun j => if j = p then 1 else j) hmem]
    simp only [↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ p := (Finset.mem_erase.mp hj).1
      simp [hne]
  rw [← prod_Icc_one_eq_factorial n, hsplit, Nat.mul_div_cancel_left _ hp.pos]

private def factSkipLoop (n p mod : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i =>
    let j := i + 1
    if j = p then acc else (acc * j) % mod) (1 % mod)

private lemma factSkipLoop_eq_mod (n p mod : ℕ) :
    factSkipLoop n p mod =
      ((Finset.Icc 1 n).prod (fun j => if j = p then 1 else j)) % mod := by
  unfold factSkipLoop
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [Finset.prod_Icc_succ_top (by omega)]
    dsimp only
    split_ifs with h
    · simp
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma small_n_pow_check (n p r : ℕ) (hp : p.Prime) (hpn : p ≤ n)
    (hdvd : p ^ r ∣ n.factorial / p + 1) :
    (factSkipLoop n p (p ^ r) + 1) % (p ^ r) = 0 := by
  rw [factSkipLoop_eq_mod, ← factSkipMod_eq n p (p ^ r) hp hpn]
  have := Nat.mod_eq_zero_of_dvd hdvd
  simpa [Nat.add_mod, Nat.mod_mod] using this

private lemma no_fifth_small_n :
    ∀ n ∈ Finset.Icc 8 24, ∀ p ∈ Finset.Icc (n / 2 + 1) (n - 1),
      p.Prime → (factSkipLoop n p (p ^ 4) + 1) % (p ^ 4) ≠ 0 := by
  decide

private lemma no_prime_pow5_sieve_25_30 :
    ∀ p ∈ Finset.Icc 13 29,
      (p % 25 = 0 ∨ p % 25 = 1 ∨ p % 25 = 7 ∨ p % 25 = 18 ∨ p % 25 = 24) → ¬ p.Prime := by
  decide

private lemma pow5Sieve_all_1100 :
    ∀ q : Fin 44, ∀ r ∈ ([1, 7, 18, 24] : List ℕ),
      let p := 25 * q.val + r
      16 ≤ p → (p % 11 = 1 ∨ p % 11 = 10) → (p % 31) ^ 6 % 31 = 1 →
      (p % 2 = 0 ∨ p % 3 = 0 ∨ p % 7 = 0) := by
  decide

theorem fifth_power_bound {n p m : ℕ} (hn : 8 ≤ n) (hn1100 : n ≤ 1100)
    (hp : p.Prime) (hpn : p < n) (h2p : n < 2 * p) (heq : n.factorial + p = m ^ 5) : False := by
  by_cases h24 : n ≤ 24
  · have hpm : p ∣ m := hp.dvd_of_dvd_pow (heq ▸ dvd_add (Nat.dvd_factorial hp.pos hpn.le) (dvd_refl p))
    have hp5 : p ^ 5 ∣ n.factorial + p := heq ▸ pow_dvd_pow_of_dvd hpm 5
    have hfac : n.factorial = p * (n.factorial / p) :=
      (Nat.mul_div_cancel' (Nat.dvd_factorial hp.pos hpn.le)).symm
    have hp4 : p ^ 4 ∣ n.factorial / p + 1 := by
      rw [hfac, show p * (n.factorial / p) + p = p * (n.factorial / p + 1) by ring] at hp5
      rw [show p ^ 5 = p * p ^ 4 by ring] at hp5
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp5
    have hzero := small_n_pow_check n p 4 hp hpn.le hp4
    exact no_fifth_small_n n (Finset.mem_Icc.mpr ⟨hn, h24⟩)
      p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hp hzero
  · have hn25 : 25 ≤ n := by omega
    have h25 : 25 ∣ n.factorial :=
      dvd_trans (by decide : 25 ∣ 5 * 10) (pair_dvd 5 10 n (by omega) (by omega) (by omega))
    have hp25 : p % 25 = m ^ 5 % 25 := by
      rw [← heq]; obtain ⟨t, ht⟩ := h25; rw [ht, Nat.mul_add_mod]
    have hmod25 := mod_pow5_25 m
    rw [← hp25] at hmod25
    by_cases h30 : n ≤ 30
    · exact no_prime_pow5_sieve_25_30 p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmod25 hp
    · have hn31 : 31 ≤ n := by omega
      have hp_ne5 : p ≠ 5 := by omega
      have h5_ndvd : ¬ 5 ∣ p := fun h => hp_ne5 ((hp.dvd_iff_eq (by decide)).mp h)
      have hp25_nz : p % 25 ≠ 0 := fun h =>
        h5_ndvd (dvd_trans (by decide : 5 ∣ 25) (Nat.dvd_of_mod_eq_zero h))
      have hmod25' : p % 25 = 1 ∨ p % 25 = 7 ∨ p % 25 = 18 ∨ p % 25 = 24 := by
        rcases hmod25 with h | h | h | h | h
        · exact (hp25_nz h).elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have h11 : 11 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
      have hp11 : p % 11 = m ^ 5 % 11 := by
        rw [← heq]; obtain ⟨t, ht⟩ := h11; rw [ht, Nat.mul_add_mod]
      have hmod11 := mod_pow5_11 m
      rw [← hp11] at hmod11
      have hp_ne11 : p ≠ 11 := by omega
      have h11_nz : p % 11 ≠ 0 := fun h =>
        hp_ne11 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h))
      have hmod11' : p % 11 = 1 ∨ p % 11 = 10 := by
        rcases hmod11 with h | h | h
        · exact (h11_nz h).elim
        · exact Or.inl h
        · exact Or.inr h
      have h31 : 31 ∣ n.factorial := Nat.dvd_factorial (by decide) hn31
      have hp31 : p % 31 = m ^ 5 % 31 := by
        rw [← heq]; obtain ⟨t, ht⟩ := h31; rw [ht, Nat.mul_add_mod]
      have hmod31 := mod_pow5_31 m
      rw [← hp31] at hmod31
      have hp_ne31 : p ≠ 31 := by
        intro h; subst h; omega
      have h31_nz : (p % 31) ^ 6 % 31 ≠ 0 := by
        intro h
        have hd31 : 31 ∣ (p % 31) ^ 6 := Nat.dvd_of_mod_eq_zero h
        have hd31' : 31 ∣ p % 31 := (by decide : Nat.Prime 31).dvd_of_dvd_pow hd31
        have hzero : p % 31 = 0 := Nat.eq_zero_of_dvd_of_lt hd31' (Nat.mod_lt p (by decide))
        exact hp_ne31 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hzero))
      have hmod31' : (p % 31) ^ 6 % 31 = 1 := hmod31.resolve_left h31_nz
      clear heq h25 hp25 hmod25 h11 hp11 hmod11 h31 hp31 hmod31 h31_nz
      have hrmem : p % 25 ∈ ([1, 7, 18, 24] : List ℕ) := by
        rcases hmod25' with h | h | h | h <;> simp [h]
      have hdiv_lt : p / 25 < 44 := Nat.div_lt_of_lt_mul (by omega)
      have hspec := pow5Sieve_all_1100 ⟨p / 25, hdiv_lt⟩ (p % 25) hrmem
      have hpeq : 25 * (p / 25) + p % 25 = p := Nat.div_add_mod p 25
      dsimp only at hspec
      rw [hpeq] at hspec
      have hdiv_or := hspec (by omega) hmod11' hmod31'
      rcases hdiv_or with h2 | h3 | h7
      · have := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h2); omega
      · have := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h3); omega
      · have := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h7); omega

/-! ### Part 5: Large prime divisor of `m` (`∃ q > n + 2, q.Prime ∧ q ∣ m`) -/

private lemma not_dvd_n_add_one {n p m e : ℕ} (hpn : p < n) (hp1 : 1 < p)
    (heq : n.factorial + p = m ^ e) (hq : (n + 1).Prime) : ¬ (n + 1) ∣ m := by
  intro hd
  have : Fact (n + 1).Prime := ⟨hq⟩
  have hme : (n + 1) ∣ m ^ e := by
    by_cases he0 : e = 0
    · subst he0; simp at heq; omega
    · exact dvd_pow hd he0
  have hz : ((n.factorial + p : ℕ) : ZMod (n + 1)) = 0 := by
    rw [heq]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hme
  have hwil : ((n.factorial : ℕ) : ZMod (n + 1)) = -1 := by
    simpa using ZMod.wilsons_lemma (n + 1)
  rw [Nat.cast_add, hwil] at hz
  have hp1_eq : ((p - 1 : ℕ) : ZMod (n + 1)) = 0 := by
    have hcast : ((p - 1 : ℕ) : ZMod (n + 1)) = (p : ZMod (n + 1)) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast]
    linear_combination hz
  have hdvd : (n + 1) ∣ (p - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hp1_eq
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma not_dvd_n_add_two {n p m e : ℕ} (hpn : p < n) (hp1 : 1 < p)
    (heq : n.factorial + p = m ^ e) (hq : (n + 2).Prime) : ¬ (n + 2) ∣ m := by
  intro hd
  have : Fact (n + 2).Prime := ⟨hq⟩
  have hme : (n + 2) ∣ m ^ e := by
    by_cases he0 : e = 0
    · subst he0; simp at heq; omega
    · exact dvd_pow hd he0
  have hz : ((n.factorial + p : ℕ) : ZMod (n + 2)) = 0 := by
    rw [heq]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hme
  have hwil : (((n + 1).factorial : ℕ) : ZMod (n + 2)) = -1 := by
    simpa using ZMod.wilsons_lemma (n + 2)
  rw [Nat.factorial_succ, Nat.cast_mul] at hwil
  have hn1 : ((n + 1 : ℕ) : ZMod (n + 2)) = -1 := by
    have h0 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self (n + 2)
    have h1 : ((n + 2 : ℕ) : ZMod (n + 2)) = ((n + 1 : ℕ) : ZMod (n + 2)) + 1 := by push_cast; ring
    linear_combination h0 - h1
  rw [hn1, neg_one_mul] at hwil
  have hfac : ((n.factorial : ℕ) : ZMod (n + 2)) = 1 := by linear_combination -hwil
  rw [Nat.cast_add, hfac] at hz
  have hp1_eq : ((p + 1 : ℕ) : ZMod (n + 2)) = 0 := by
    push_cast; linear_combination hz
  have hdvd : (n + 2) ∣ (p + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hp1_eq
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma padicValNat_two_pow_sub_one_odd {x r : ℕ} (hx : Odd x) (hx1 : 1 < x) (hr : Odd r) :
    padicValNat 2 (x ^ r - 1) = padicValNat 2 (x - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgeom : (x - 1) * (∑ i ∈ Finset.range r, x ^ i) = x ^ r - 1 := by
    have h := geom_sum_mul_add (x - 1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
    zify [show 1 ≤ x by omega, Nat.one_le_pow r x (by omega)] at h ⊢
    linarith
  have hsum_odd : Odd (∑ i ∈ Finset.range r, x ^ i) := by
    have hmod : (∑ i ∈ Finset.range r, x ^ i) % 2 = r % 2 := by
      have : ∀ i, x ^ i % 2 = 1 := fun i => by
        rw [Nat.pow_mod, Nat.odd_iff.mp hx]; simp
      rw [Finset.sum_nat_mod]
      simp [this]
    rw [Nat.odd_iff, hmod, Nat.odd_iff.mp hr]
  have hsum_pos : ∑ i ∈ Finset.range r, x ^ i ≠ 0 := by
    intro h; rw [h] at hsum_odd; exact Nat.not_odd_zero hsum_odd
  have hv0 : padicValNat 2 (∑ i ∈ Finset.range r, x ^ i) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hsum_odd)
  rw [← hgeom, padicValNat.mul (by omega) hsum_pos, hv0, add_zero]

private lemma padicValNat_two_pow_sub_one_even {x s : ℕ} (hx : Odd x) (hx1 : 1 < x) (hs : 0 < s) :
    padicValNat 2 (x ^ (2 * s) - 1) = padicValNat 2 (x ^ 2 - 1) + padicValNat 2 s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · have hvs0 : padicValNat 2 s = 0 :=
        padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd)
      rw [hvs0, add_zero, pow_mul]
      exact padicValNat_two_pow_sub_one_odd hx.pow (by nlinarith) hodd
    · have heven : Even s := Nat.not_odd_iff_even.mp hodd
      obtain ⟨t, rfl⟩ := heven
      have ht : 0 < t := by omega
      have hfactor : x ^ (2 * (t + t)) - 1 = (x ^ (2 * t) - 1) * (x ^ (2 * t) + 1) := by
        have h1 : 1 ≤ x ^ (2 * t) := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ x ^ (2 * (t + t)) := Nat.one_le_pow _ _ (by omega)
        zify [h1, h2]
        have : (x : ℤ) ^ (2 * (t + t)) = ((x : ℤ) ^ (2 * t)) ^ 2 := by rw [← pow_mul]; ring_nf
        rw [this]; ring
      have hmod4 : (x ^ (2 * t) + 1) % 4 = 2 := by
        have hx2 : x ^ 2 % 4 = 1 := by
          obtain ⟨k, rfl⟩ := hx
          have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
          rw [this]; omega
        rw [pow_mul, Nat.add_mod, Nat.pow_mod, hx2, one_pow]
        rfl
      have hv_add : padicValNat 2 (x ^ (2 * t) + 1) = 1 := by
        have hd2 : 2 ^ 1 ∣ x ^ (2 * t) + 1 := by omega
        have hnd4 : ¬ 2 ^ 2 ∣ x ^ (2 * t) + 1 := by omega
        have hge : 1 ≤ padicValNat 2 (x ^ (2 * t) + 1) :=
          (padicValNat_dvd_iff_le (by positivity)).mp hd2
        have hlt : padicValNat 2 (x ^ (2 * t) + 1) < 2 := by
          by_contra! h
          exact hnd4 ((padicValNat_dvd_iff_le (by positivity)).mpr h)
        omega
      have hne1 : x ^ (2 * t) - 1 ≠ 0 := by
        have : 1 < x ^ (2 * t) := one_lt_pow₀ hx1 (by omega)
        omega
      rw [hfactor, padicValNat.mul hne1 (by positivity), hv_add, ih t (by omega) ht]
      rw [show t + t = 2 * t by ring, padicValNat.mul (by decide) ht.ne',
        padicValNat.self (by decide : 1 < 2)]
      omega

private lemma padicValNat_two_factorial_ge (n : ℕ) :
    n / 2 + n / 4 + n / 8 ≤ padicValNat 2 n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlog : Nat.log 2 n < n + 4 := by
    have hle : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    omega
  rw [padicValNat_factorial hlog]
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Ico 1 (n + 4) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_Ico]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => n / 2 ^ i) hsub
  simpa [Finset.sum_insert, Finset.sum_singleton, add_assoc] using hle

private lemma two_pow_half_gt (n : ℕ) (hn : 6 ≤ n) : n < 2 ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : n < 10
    · interval_cases n <;> decide
    · have hprev := ih (n - 2) (by omega) (by omega)
      have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      omega

private lemma pow4_le_two_pow_three_quarters (n : ℕ) (hn : 24 ≤ n) :
    n ^ 4 ≤ 2 ^ (n / 2 + n / 4 + n / 8) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h32 : n < 32
    · interval_cases n <;> decide
    · have hprev := ih (n - 8) (by omega) (by omega)
      have hexp : n / 2 + n / 4 + n / 8 = ((n - 8) / 2 + (n - 8) / 4 + (n - 8) / 8) + 7 := by omega
      rw [hexp, pow_add]
      have h4 : n ≤ 2 * (n - 8) := by omega
      calc n ^ 4 ≤ (2 * (n - 8)) ^ 4 := Nat.pow_le_pow_left h4 4
        _ = (n - 8) ^ 4 * 16 := by ring
        _ ≤ (n - 8) ^ 4 * 2 ^ 7 := Nat.mul_le_mul_left _ (by decide)
        _ ≤ 2 ^ ((n - 8) / 2 + (n - 8) / 4 + (n - 8) / 8) * 2 ^ 7 := Nat.mul_le_mul_right _ hprev

private lemma no_cube_small_n_23 :
    ∀ n ∈ Finset.Icc 8 23, ∀ p ∈ Finset.Icc (n / 2 + 1) (n - 1),
      p.Prime → (factSkipLoop n p (p ^ 3) + 1) % (p ^ 3) ≠ 0 := by
  decide

private lemma cube_lt_factorial (n : ℕ) (hn : 8 ≤ n) : n ^ 3 < n.factorial := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 8
    · have : k = 7 := by omega
      subst this; decide
    · have hprev := ih (by omega)
      rw [Nat.factorial_succ]
      have hsq : (k + 1) ^ 2 ≤ k ^ 3 := by nlinarith
      calc (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
        _ ≤ (k + 1) * k ^ 3 := Nat.mul_le_mul_left _ hsq
        _ < (k + 1) * k.factorial := Nat.mul_lt_mul_of_pos_left hprev (by omega)

theorem large_prime_factor {n p m e : ℕ} (hn : 8 ≤ n) (he : e.Prime)
    (hp : p.Prime) (hp3 : 3 < p) (hpn : p < n) (h2p : n < 2 * p)
    (heq : n.factorial + p = m ^ e) :
    ∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! hall
  have honly : ∀ q : ℕ, q.Prime → q ∣ m → q = p := by
    intro q hq hqm
    have hqle : q ≤ n + 2 := by
      by_contra! hgt
      exact hall q hq hgt hqm
    by_cases hqn : q ≤ n
    · have hqf : q ∣ n.factorial := Nat.dvd_factorial hq.pos hqn
      have hqme : q ∣ m ^ e := dvd_pow hqm he.ne_zero
      rw [← heq] at hqme
      have hqp : q ∣ p := (Nat.dvd_add_right hqf).mp hqme
      exact ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
    · have : q = n + 1 ∨ q = n + 2 := by omega
      rcases this with rfl | rfl
      · exact (not_dvd_n_add_one hpn (by omega) heq hq hqm).elim
      · exact (not_dvd_n_add_two hpn (by omega) heq hq hqm).elim
  have hm_pos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0, zero_pow he.ne_zero] at heq
    omega
  have hm_pow : ∃ a : ℕ, m = p ^ a := by
    refine ⟨m.factorization p, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
    rw [Finsupp.prod]
    have hsub : m.factorization.support ⊆ {p} := by
      intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      exact Finset.mem_singleton.mpr (honly q hq.1 hq.2.1)
    by_cases hp_in : p ∈ m.factorization.support
    · have hsup : m.factorization.support = {p} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_in)
      rw [hsup, Finset.prod_singleton]
    · have hsup : m.factorization.support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
          hp_in (Finset.mem_singleton.mp (hsub hq) ▸ hq)
      have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_in
      rw [hsup, Finset.prod_empty, h0, pow_zero]
  obtain ⟨a, rfl⟩ := hm_pow
  rw [← pow_mul] at heq
  have hae_ge4 : 4 ≤ a * e := by
    by_contra! hlt
    have hp3_le : p ^ (a * e) ≤ n ^ 3 := by
      calc p ^ (a * e) ≤ n ^ (a * e) := Nat.pow_le_pow_left hpn.le _
        _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hcub := cube_lt_factorial n hn
    omega
  set r := a * e - 1 with hr_def
  have hr3 : 3 ≤ r := by omega
  have hfac_eq : n.factorial = p * (p ^ r - 1) := by
    have h1 : p ^ (a * e) = p * p ^ r := by
      rw [← _root_.pow_succ', show r + 1 = a * e by omega]
    have h2 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    zify [h2]
    have : (n.factorial : ℤ) + p = (p : ℤ) * (p : ℤ) ^ r := by exact_mod_cast (h1 ▸ heq)
    linarith
  by_cases hn23 : n ≤ 23
  · have hpr : p ^ 3 ∣ n.factorial / p + 1 := by
      have hdiv : n.factorial / p = p ^ r - 1 := by
        rw [hfac_eq, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
      exact pow_dvd_pow p hr3
    have hzero := small_n_pow_check n p 3 hp hpn.le hpr
    exact no_cube_small_n_23 n (Finset.mem_Icc.mpr ⟨hn, hn23⟩)
      p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hp hzero
  · have hn24 : 24 ≤ n := by omega
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hv_eq : padicValNat 2 n.factorial = padicValNat 2 (p ^ r - 1) := by
      rw [hfac_eq, padicValNat.mul hp.ne_zero (by have := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0); omega)]
      have hvp0 : padicValNat 2 p = 0 :=
        padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hp_odd)
      rw [hvp0, zero_add]
    by_cases hr_odd : Odd r
    · rw [padicValNat_two_pow_sub_one_odd hp_odd hp.one_lt hr_odd] at hv_eq
      have hle1 : 2 ^ padicValNat 2 (p - 1) ≤ p - 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have hge1 : n / 2 ≤ padicValNat 2 n.factorial := by
        have := padicValNat_two_factorial_ge n; omega
      have h2half := two_pow_half_gt n (by omega)
      have hpow_le : 2 ^ (n / 2) ≤ 2 ^ padicValNat 2 (p - 1) :=
        Nat.pow_le_pow_right (by decide) (hv_eq ▸ hge1)
      omega
    · obtain ⟨s, hs_eq⟩ := Nat.not_odd_iff_even.mp hr_odd
      have hr2s : r = 2 * s := by omega
      have hs_pos : 0 < s := by omega
      rw [hr2s, padicValNat_two_pow_sub_one_even hp_odd hp.one_lt hs_pos] at hv_eq
      have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
      have hle_p2 : 2 ^ padicValNat 2 (p ^ 2 - 1) ≤ p ^ 2 - 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have hle_s : 2 ^ padicValNat 2 s ≤ s :=
        Nat.le_of_dvd hs_pos pow_padicValNat_dvd
      have hmul_le : 2 ^ padicValNat 2 n.factorial ≤ (p ^ 2 - 1) * s := by
        rw [hv_eq, pow_add]
        exact Nat.mul_le_mul hle_p2 hle_s
      have hpr_le : p ^ r ≤ n.factorial := by
        have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
        zify [hpr1] at hfac_eq ⊢
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have hpr2 : (2 : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast (by have := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0); omega : 2 ≤ p ^ r)
        nlinarith
      have hr_lt_n2 : r < n ^ 2 := by
        by_contra! hge
        have h4r : 4 ^ (n ^ 2) ≤ p ^ r := by
          calc 4 ^ (n ^ 2) ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hge
            _ ≤ p ^ r := Nat.pow_le_pow_left (by omega) r
        have hfac_le : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        have hnn_lt : n ^ n < 4 ^ (n ^ 2) := by
          have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
          calc n ^ n < (2 ^ n) ^ n := Nat.pow_lt_pow_left hn2 (by omega)
            _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
            _ < 4 ^ (n ^ 2) := Nat.pow_lt_pow_left (by decide) (by positivity)
        omega
      have hpow_ge : n ^ 4 ≤ 2 ^ padicValNat 2 n.factorial :=
        (pow4_le_two_pow_three_quarters n hn24).trans
          (Nat.pow_le_pow_right (by decide) (padicValNat_two_factorial_ge n))
      have hlt_n4 : (p ^ 2 - 1) * s < n ^ 4 := by
        have hp2_lt : p ^ 2 - 1 < n ^ 2 := by
          have : p ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hpn (by decide)
          omega
        have hs_lt : s < n ^ 2 := by omega
        calc (p ^ 2 - 1) * s < n ^ 2 * n ^ 2 := Nat.mul_lt_mul'' hp2_lt hs_lt
          _ = n ^ 4 := by ring
      omega

end MSE3587363_P145

namespace MSE3587363_P2

/-! ### Section 1: Common Core for Power Shifts (`n! = c^e * (d^e - 1)`) -/

def geomSum (d e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range e, d ^ i

lemma geomSum_mul_sub_one (d e : ℕ) (hd : 1 ≤ d) :
    (d - 1) * geomSum d e = d ^ e - 1 := by
  unfold geomSum
  have h1 : (d - 1 : ℤ) * ∑ i ∈ Finset.range e, (d : ℤ) ^ i = (d : ℤ) ^ e - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (d : ℤ) e
  have hge : 1 ≤ d ^ e := Nat.one_le_pow e d hd
  zify [hd, hge]
  simpa using h1

lemma pow_lt_geomSum {d e : ℕ} (he : 2 ≤ e) :
    d ^ (e - 1) < geomSum d e := by
  unfold geomSum
  have hmem0 : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
  have hmem1 : e - 1 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ e - 1 := by omega
  have hsub : ({0, e - 1} : Finset ℕ) ⊆ Finset.range e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => d ^ i)
  rw [Finset.sum_pair hne, pow_zero] at hle
  omega

lemma geomSum_pos {d e : ℕ} (he : 1 ≤ e) : 0 < geomSum d e := by
  unfold geomSum
  have hmem : 0 ∈ Finset.range e := Finset.mem_range.mpr he
  have hle : d ^ 0 ≤ ∑ i ∈ Finset.range e, d ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  simp only [pow_zero] at hle
  omega

lemma geomSum_odd {d e : ℕ} (he_odd : e % 2 = 1) : geomSum d e % 2 = 1 := by
  unfold geomSum
  have hmod : ∀ m : ℕ, (∑ i ∈ Finset.range m, d ^ i) % 2 = (∑ i ∈ Finset.range m, (d ^ i) % 2) % 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih]
      simp [Nat.add_mod]
  rw [hmod e]
  by_cases hd : d % 2 = 0
  · have hterm : ∀ i ∈ Finset.range e, d ^ i % 2 = if i = 0 then 1 else 0 := by
      intro i _
      cases i with
      | zero => simp
      | succ k => rw [pow_succ, Nat.mul_mod, hd]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h0 : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
    simp [h0]
  · have hd1 : d % 2 = 1 := by omega
    have hterm : ∀ i ∈ Finset.range e, d ^ i % 2 = 1 := by
      intro i _; rw [Nat.pow_mod, hd1, one_pow]; decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact he_odd

lemma geomSum_prime_dvd {d e q : ℕ} (he : e.Prime) (he2 : e ≠ 2) (hd : 2 ≤ d)
    (hq : q.Prime) (hq_dvd : q ∣ geomSum d e) : q = e ∨ q % (2 * e) = 1 := by
  have he_odd : e % 2 = 1 := by
    obtain ⟨k, hk⟩ := he.odd_of_ne_two he2
    omega
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    have hodd := geomSum_odd (d := d) he_odd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd_sub : q ∣ d ^ e - 1 := by
    rw [← geomSum_mul_sub_one d e (by omega)]
    exact dvd_mul_of_dvd_right hq_dvd (d - 1)
  have hd_pow : (d : ZMod q) ^ e = 1 := by
    have h0 : ((d ^ e - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_sub
    have hge : 1 ≤ d ^ e := Nat.one_le_pow e d (by omega)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  by_cases hd1 : (d : ZMod q) = 1
  · left
    have hsum0 : (geomSum d e : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd
    have hsum_e : (geomSum d e : ZMod q) = (e : ZMod q) := by
      unfold geomSum
      push_cast
      simp [hd1]
    rw [hsum_e] at hsum0
    have hqe : q ∣ e := (ZMod.natCast_eq_zero_iff e q).mp hsum0
    exact ((he.dvd_iff_eq hq.ne_one).mp hqe).symm
  · right
    have hd0 : (d : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow he.ne_zero] at hd_pow
      exact zero_ne_one hd_pow
    let u : (ZMod q)ˣ := Units.mk0 (d : ZMod q) hd0
    have hu_pow : u ^ e = 1 := Units.ext (by simpa [u] using hd_pow)
    have hu_ne1 : u ≠ 1 := fun h => hd1 (congrArg Units.val h)
    have hord_dvd : orderOf u ∣ e := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_ne1 : orderOf u ≠ 1 := by
      intro h1; exact hu_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf u = e := ((he.dvd_iff_eq hord_ne1).mp hord_dvd).symm
    have hu_card : u ^ (q - 1) = 1 := Units.ext (by simpa [u] using ZMod.pow_card_sub_one_eq_one hd0)
    have he_dvd : e ∣ q - 1 := by
      rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hu_card
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq_ne2
      exact ⟨k, by omega⟩
    have hcop : Nat.Coprime 2 e := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have h2e_dvd : 2 * e ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd he_dvd
    have hq2 : 2 < q := by have := hq.two_le; omega
    obtain ⟨m, hm⟩ := h2e_dvd
    have hq_eq : q = 2 * e * m + 1 := by omega
    rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := he.two_le; omega)]

lemma padicValNat_geomSum_self {d e : ℕ} (he : e.Prime) (he2 : e ≠ 2) (hd : 2 ≤ d) :
    padicValNat e (geomSum d e) ≤ 1 := by
  have : Fact e.Prime := ⟨he⟩
  by_contra! hgt
  have h2 : 2 ≤ padicValNat e (geomSum d e) := hgt
  have he2_dvd : e ^ 2 ∣ geomSum d e := by
    have hne : geomSum d e ≠ 0 := (geomSum_pos he.pos).ne'
    exact (padicValNat_dvd_iff_le hne).mpr h2
  have he_dvd : e ∣ geomSum d e := dvd_trans (dvd_pow_self e (by decide)) he2_dvd
  have he_dvd_sub : e ∣ d ^ e - 1 := by
    rw [← geomSum_mul_sub_one d e (by omega)]
    exact dvd_mul_of_dvd_right he_dvd (d - 1)
  have hd_mod : d % e = 1 := by
    have h0 : ((d ^ e - 1 : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr he_dvd_sub
    have hge : 1 ≤ d ^ e := Nat.one_le_pow e d (by omega)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, sub_eq_zero, ZMod.pow_card] at h0
    have hd1 : e ∣ d - 1 := by
      apply (ZMod.natCast_eq_zero_iff (d - 1) e).mp
      rw [Nat.cast_sub (by omega), Nat.cast_one, h0, sub_self]
    obtain ⟨k, hk⟩ := hd1
    have hdeq : d = e * k + 1 := by omega
    rw [hdeq, Nat.mul_add_mod, Nat.mod_eq_of_lt he.one_lt]
  obtain ⟨k, hk⟩ : ∃ k, d = 1 + e * k := ⟨d / e, by have := Nat.div_add_mod d e; omega⟩
  have hpow_mod : ∀ i : ℕ, ((d : ZMod (e ^ 2)) ^ i) = 1 + (i : ZMod (e ^ 2)) * (e : ZMod (e ^ 2)) * (k : ZMod (e ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (d : ZMod (e ^ 2)) m, ih, hk]
      push_cast
      have he2_zero : (e : ZMod (e ^ 2)) * (e : ZMod (e ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      linear_combination (m : ZMod (e ^ 2)) * (k : ZMod (e ^ 2)) ^ 2 * he2_zero
  have hsum_mod : (geomSum d e : ZMod (e ^ 2)) = (e : ZMod (e ^ 2)) := by
    unfold geomSum
    push_cast
    rw [Finset.sum_congr rfl fun i _ => hpow_mod i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    have htr : ∑ i ∈ Finset.range e, (i : ZMod (e ^ 2)) * (e : ZMod (e ^ 2)) * (k : ZMod (e ^ 2)) =
        (∑ i ∈ Finset.range e, (i : ℕ)) * (e : ZMod (e ^ 2)) * (k : ZMod (e ^ 2)) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [htr]
    have hsum_id : ∑ i ∈ Finset.range e, i = e * (e - 1) / 2 := Finset.sum_range_id e
    rw [hsum_id]
    obtain ⟨t, ht⟩ := he.odd_of_ne_two he2
    have hdiv2 : e * (e - 1) / 2 = e * t := by
      have : e * (e - 1) = 2 * (e * t) := by
        have : e - 1 = 2 * t := by omega
        rw [this]; ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv2]
    push_cast
    have he2_zero : (e : ZMod (e ^ 2)) * (e : ZMod (e ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    linear_combination (t : ZMod (e ^ 2)) * (k : ZMod (e ^ 2)) * he2_zero
  have hzero : (geomSum d e : ZMod (e ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr he2_dvd
  rw [hsum_mod] at hzero
  have hle : e ^ 2 ≤ e := Nat.le_of_dvd he.pos ((ZMod.natCast_eq_zero_iff e (e ^ 2)).mp hzero)
  nlinarith [he.two_le]

/-! ### Elementary Stirling and Harmonic Bounds -/

lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log n.factorial := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have ih' := ih hk1
      have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm1pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hfac : Real.log (m + 2).factorial = Real.log (m + 1).factorial + Real.log (m + 2 : ℕ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
      have hstep : ((m + 1 : ℕ) : ℝ) * Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
        have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rw [hsub] at hlog
        have := mul_le_mul_of_nonneg_left hlog hmpos.le
        rwa [mul_one_div_cancel hmpos.ne'] at this
      rw [Real.log_div hm1pos.ne' hmpos.ne'] at hstep
      rw [hfac]
      have h2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [h2]
      push_cast at hstep ih' ⊢
      linarith

lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have ih' := ih hk1
      have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm1pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hfac : Real.log (m + 2).factorial = Real.log (m + 1).factorial + Real.log (m + 2 : ℕ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
      have hstep : 1 ≤ ((m + 2 : ℕ) : ℝ) * Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        have hsub : 1 - (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m + 2 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rw [hsub] at hlog
        have := mul_le_mul_of_nonneg_left hlog hm1pos.le
        rwa [mul_one_div_cancel hm1pos.ne'] at this
      rw [Real.log_div hm1pos.ne' hmpos.ne'] at hstep
      rw [hfac]
      have h2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [h2]
      push_cast at hstep ih' ⊢
      linarith

lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ih' := ih (by omega)
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        have hsub : 1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k + 2 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rwa [hsub] at hlog
      linarith

lemma log_eq_sum_factorization {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ q ∈ m.primeFactors, (padicValNat q m : ℝ) * Real.log (q : ℝ) := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ padicValNat q m = m := by
    have h1 := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod] at h1
    rw [Nat.support_factorization] at h1
    refine (Finset.prod_congr rfl fun q hq => ?_).trans h1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_def m hqp]
  conv_lhs => rw [← hprod]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Real.log_pow]
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hqp.ne_zero)

lemma padicValNat_le_of_dvd {q a b : ℕ} (hq : q.Prime) (hb : b ≠ 0) (hdvd : a ∣ b) :
    padicValNat q a ≤ padicValNat q b := by
  have : Fact q.Prime := ⟨hq⟩
  exact (padicValNat_dvd_iff_le hb).mp (dvd_trans pow_padicValNat_dvd hdvd)

/-! ### Core Inequalities `A(n, e)` and `B(n, e)` -/

noncomputable def sumLogCong1 (n e : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
    (padicValNat q n.factorial : ℝ) * Real.log q

noncomputable def sumLogNotCong1 (n e : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
    (padicValNat q n.factorial : ℝ) * Real.log q

lemma power_shift_lower_A {n c d e : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hd : 2 ≤ d) (hcn : c ^ e < n)
    (heq : n.factorial = c ^ e * (d ^ e - 1)) :
    ((e - 1 : ℝ) / e) * (Real.log n.factorial - Real.log n) - Real.log e < sumLogCong1 n e := by
  have hn_pos : 0 < n := by omega
  have hg_pos : 0 < geomSum d e := geomSum_pos he.pos
  have hg_dvd : geomSum d e ∣ n.factorial := by
    rw [heq, ← geomSum_mul_sub_one d e (by omega)]
    exact ⟨c ^ e * (d - 1), by ring⟩
  have hlog_g_le : Real.log (geomSum d e : ℝ) ≤ Real.log (e : ℝ) + sumLogCong1 n e := by
    rw [log_eq_sum_factorization hg_pos.ne']
    have hsplit : (geomSum d e).primeFactors ⊆
        insert e ((Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1)) := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ geomSum d e := Nat.dvd_of_mem_primeFactors hq
      rcases geomSum_prime_dvd he he2 hd hqp hqd with rfl | hmod
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, ?_⟩, hqp, hmod⟩)
        exact hqp.dvd_factorial.mp (dvd_trans hqd hg_dvd)
    have hle1 : ∑ q ∈ (geomSum d e).primeFactors, (padicValNat q (geomSum d e) : ℝ) * Real.log q ≤
        ∑ q ∈ insert e ((Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1)),
          (padicValNat q (geomSum d e) : ℝ) * Real.log q := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsplit fun q hq _ => ?_
      have hqp : 1 ≤ q := by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq
        rcases hq with rfl | ⟨⟨h1, _⟩, _⟩
        · exact he.one_le
        · exact h1
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp))
    have he_not_mem : e ∉ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      intro ⟨_, _, hmod⟩
      have : e % (2 * e) = e := Nat.mod_eq_of_lt (by have := he.two_le; omega)
      have := he.two_le; omega
    rw [Finset.sum_insert he_not_mem] at hle1
    have hterm_e : (padicValNat e (geomSum d e) : ℝ) * Real.log e ≤ Real.log e := by
      have hv : (padicValNat e (geomSum d e) : ℝ) ≤ 1 := by exact_mod_cast padicValNat_geomSum_self he he2 hd
      have hl : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he.one_le)
      nlinarith
    have hterm_rest : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
        (padicValNat q (geomSum d e) : ℝ) * Real.log q ≤ sumLogCong1 n e := by
      unfold sumLogCong1
      refine Finset.sum_le_sum fun q hq => ?_
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      have hv : padicValNat q (geomSum d e) ≤ padicValNat q n.factorial :=
        padicValNat_le_of_dvd hqp (Nat.factorial_ne_zero n) hg_dvd
      have hl : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hl
    linarith
  have hfac_lt : (n.factorial : ℝ) < (n : ℝ) * (d : ℝ) ^ e := by
    have h1 : n.factorial < n * d ^ e := by
      have hsub : d ^ e - 1 < d ^ e := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) one_pos
      calc n.factorial = c ^ e * (d ^ e - 1) := heq
        _ ≤ n * (d ^ e - 1) := Nat.mul_le_mul_right _ hcn.le
        _ < n * d ^ e := Nat.mul_lt_mul_of_pos_left hsub hn_pos
    exact_mod_cast h1
  have hdg : (d : ℝ) ^ (e - 1) < (geomSum d e : ℝ) := by
    exact_mod_cast pow_lt_geomSum (d := d) he.two_le
  have hlog_fac_lt : Real.log (n.factorial : ℝ) < Real.log (n : ℝ) + (e : ℝ) * Real.log (d : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hfac_lt
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have hlog_dg : ((e - 1 : ℕ) : ℝ) * Real.log (d : ℝ) < Real.log (geomSum d e : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hdg
    rwa [Real.log_pow] at h1
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he.pos
  have he1_cast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub he.one_le, Nat.cast_one]
  rw [he1_cast] at hlog_dg
  have hstep : ((e : ℝ) - 1) * (Real.log (n.factorial : ℝ) - Real.log (n : ℝ)) <
      (e : ℝ) * Real.log (geomSum d e : ℝ) := by
    have h1 : (Real.log (n.factorial : ℝ) - Real.log (n : ℝ)) < (e : ℝ) * Real.log (d : ℝ) := by linarith
    have he1_pos : (0 : ℝ) < (e : ℝ) - 1 := by
      have : (2 : ℝ) ≤ e := by exact_mod_cast he.two_le
      linarith
    have h2 : ((e : ℝ) - 1) * (Real.log (n.factorial : ℝ) - Real.log (n : ℝ)) <
        ((e : ℝ) - 1) * ((e : ℝ) * Real.log (d : ℝ)) := mul_lt_mul_of_pos_left h1 he1_pos
    have h3 : (e : ℝ) * (((e : ℝ) - 1) * Real.log (d : ℝ)) < (e : ℝ) * Real.log (geomSum d e : ℝ) :=
      mul_lt_mul_of_pos_left hlog_dg he_pos
    linarith
  have hdiv : ((e - 1 : ℝ) / e) * (Real.log n.factorial - Real.log n) < Real.log (geomSum d e : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ he_pos]
    linarith
  linarith

lemma power_shift_upper_B {n c d e : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ e < n)
    (heq : n.factorial = c ^ e * (d ^ e - 1)) :
    sumLogNotCong1 n e < (1 / (e : ℝ)) * Real.log n.factorial + ((e - 1 : ℝ) / e) * Real.log n := by
  have hn_pos : 0 < n := by omega
  have hce_pos : 0 < c ^ e := by positivity
  have hd1_pos : 0 < d - 1 := by omega
  have hm_pos : 0 < c ^ e * (d - 1) := Nat.mul_pos hce_pos hd1_pos
  have hg_pos : 0 < geomSum d e := geomSum_pos he.pos
  have hfac_eq : n.factorial = c ^ e * (d - 1) * geomSum d e := by
    rw [heq, ← geomSum_mul_sub_one d e (by omega)]; ring
  have hB_le : sumLogNotCong1 n e ≤ Real.log ((c ^ e * (d - 1) : ℕ) : ℝ) := by
    rw [log_eq_sum_factorization hm_pos.ne']
    have hterm_eq : ∀ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
        padicValNat q n.factorial = padicValNat q (c ^ e * (d - 1)) := by
      intro q hq
      obtain ⟨_, hqp, hqe, hqmod⟩ := Finset.mem_filter.mp hq
      have : Fact q.Prime := ⟨hqp⟩
      rw [hfac_eq, padicValNat.mul hm_pos.ne' hg_pos.ne']
      have hvg : padicValNat q (geomSum d e) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hdvd
        rcases geomSum_prime_dvd he he2 hd hqp hdvd with rfl | hm
        · exact hqe rfl
        · exact hqmod hm
      rw [hvg, add_zero]
    unfold sumLogNotCong1
    have hsum_eq : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
        (padicValNat q n.factorial : ℝ) * Real.log q =
        ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
          (padicValNat q (c ^ e * (d - 1)) : ℝ) * Real.log q :=
      Finset.sum_congr rfl fun q hq => by rw [hterm_eq q hq]
    rw [hsum_eq]
    have hzero : ∀ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
        q ∉ (c ^ e * (d - 1)).primeFactors →
        (padicValNat q (c ^ e * (d - 1)) : ℝ) * Real.log q = 0 := by
      intro q hq hnot
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      have hnd : ¬ q ∣ c ^ e * (d - 1) := fun hdvd =>
        hnot (Nat.mem_primeFactors.mpr ⟨hqp, hdvd, hm_pos.ne'⟩)
      rw [padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_mul]
    calc ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
            (padicValNat q (c ^ e * (d - 1)) : ℝ) * Real.log q
        = ∑ q ∈ ((Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1)) ∩
            (c ^ e * (d - 1)).primeFactors,
            (padicValNat q (c ^ e * (d - 1)) : ℝ) * Real.log q := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
          exact hzero q hq (fun hm => hnot (Finset.mem_inter.mpr ⟨hq, hm⟩))
      _ ≤ ∑ q ∈ (c ^ e * (d - 1)).primeFactors,
            (padicValNat q (c ^ e * (d - 1)) : ℝ) * Real.log q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun q hq _ => ?_
          have hqp := Nat.prime_of_mem_primeFactors hq
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp.one_le))
  have hpow_lt : ((c ^ e * (d - 1) : ℕ) : ℝ) ^ e < (n : ℝ) ^ (e - 1) * (n.factorial : ℝ) := by
    have hnat : (c ^ e * (d - 1)) ^ e < n ^ (e - 1) * n.factorial := by
      have hd_ineq : (d - 1) ^ e ≤ d ^ e - 1 := by
        have h1 : (d - 1) ^ e + 1 ≤ ((d - 1) + 1) ^ e := by
          have hbin := add_pow (d - 1) 1 e
          simp only [one_pow, mul_one, Nat.cast_id] at hbin
          have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
          have he_mem : e ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
          have hne : (0 : ℕ) ≠ e := he.ne_zero.symm
          have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset hsub (f := fun m => (d - 1) ^ m * e.choose m)
          rw [Finset.sum_pair hne] at hle
          simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.choose_self] at hle
          linarith
        rw [Nat.sub_add_cancel (by omega)] at h1
        omega
      have hc_lt : (c ^ e) ^ (e - 1) < n ^ (e - 1) :=
        Nat.pow_lt_pow_left hcn (by have := he.two_le; omega)
      calc (c ^ e * (d - 1)) ^ e
          = (c ^ e) ^ e * (d - 1) ^ e := mul_pow _ _ _
        _ = (c ^ e) ^ (e - 1 + 1) * (d - 1) ^ e := by rw [Nat.sub_add_cancel he.one_le]
        _ = (c ^ e) ^ (e - 1) * (c ^ e * (d - 1) ^ e) := by rw [pow_succ]; ring
        _ ≤ (c ^ e) ^ (e - 1) * (c ^ e * (d ^ e - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd_ineq)
        _ = (c ^ e) ^ (e - 1) * n.factorial := by rw [heq]
        _ < n ^ (e - 1) * n.factorial := Nat.mul_lt_mul_of_pos_right hc_lt (Nat.factorial_pos n)
    exact_mod_cast hnat
  have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_lt
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he.pos
  have he1_cast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub he.one_le, Nat.cast_one]
  rw [he1_cast] at hlog_lt
  have hdiv : Real.log ((c ^ e * (d - 1) : ℕ) : ℝ) <
      (1 / (e : ℝ)) * Real.log n.factorial + ((e - 1 : ℝ) / e) * Real.log n := by
    have : (e : ℝ) * Real.log ((c ^ e * (d - 1) : ℕ) : ℝ) <
        (e : ℝ) * ((1 / (e : ℝ)) * Real.log n.factorial + ((e - 1 : ℝ) / e) * Real.log n) := by
      have hcancel : (e : ℝ) * ((1 / (e : ℝ)) * Real.log n.factorial + ((e - 1 : ℝ) / e) * Real.log n) =
          Real.log n.factorial + ((e : ℝ) - 1) * Real.log n := by field_simp
      rw [hcancel]; linarith
    exact lt_of_mul_lt_mul_left this he_pos.le
  linarith

/-! ### Section 2: Unified Character-Divisor Engine for `e ∈ {3, 5, 7}` -/

structure RealChar where
  χ : ℕ → ℤ
  map_zero : χ 0 = 0
  map_one : χ 1 = 1
  map_mul : ∀ a b, χ (a * b) = χ a * χ b
  values : ∀ n, χ n = 0 ∨ χ n = 1 ∨ χ n = -1

namespace RealChar

def r (C : RealChar) (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, C.χ d

def R (C : RealChar) (y : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 y, C.r m

def S (C : RealChar) (t : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 t, C.χ a

lemma map_pow (C : RealChar) (p i : ℕ) : C.χ (p ^ i) = C.χ p ^ i := by
  induction i with
  | zero => simp [C.map_one]
  | succ k ih => rw [pow_succ, C.map_mul, ih, pow_succ]

lemma r_prime_pow (C : RealChar) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    C.r (p ^ a) = ∑ i ∈ Finset.range (a + 1), C.χ p ^ i := by
  unfold r
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  exact C.map_pow p i

lemma r_mul_coprime (C : RealChar) {a b : ℕ} (hcop : Nat.Coprime a b) :
    C.r (a * b) = C.r a * C.r b := by
  unfold r
  rw [Finset.sum_mul]
  have hprod : (∑ d₁ ∈ a.divisors, C.χ d₁ * ∑ d₂ ∈ b.divisors, C.χ d₂) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, C.χ (p.1 * p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => (C.map_mul d₁ d₂).symm
  rw [hprod]
  symm
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hp hq
    dsimp only at hpq
    have hc1 : Nat.Coprime p.1 q.2 := Nat.Coprime.coprime_dvd_left hp.1.1 (Nat.Coprime.coprime_dvd_right hq.2.1 hcop)
    have hc2 : Nat.Coprime q.1 p.2 := Nat.Coprime.coprime_dvd_left hq.1.1 (Nat.Coprime.coprime_dvd_right hp.2.1 hcop)
    have h1 : p.1 ∣ q.1 := hc1.dvd_of_dvd_mul_right ⟨p.2, hpq.symm⟩
    have h2 : q.1 ∣ p.1 := hc2.dvd_of_dvd_mul_right ⟨q.2, hpq⟩
    have heq1 : p.1 = q.1 := Nat.dvd_antisymm h1 h2
    have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hp.1.2)
    have heq2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rwa [← heq1] at hpq)
    exact Prod.ext heq1 heq2
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    have hmul_ne := hd.2
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hmul_ne
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha_ne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb_ne⟩⟩), ?_⟩
    dsimp only
    apply Nat.dvd_antisymm
    · have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right d a) (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right d b) hcop)
      exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    · rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_right d b))
        (Nat.dvd_gcd (dvd_mul_left d a) hd.1)
  · intro _ _; rfl

lemma r_nonneg (C : RealChar) (m : ℕ) : 0 ≤ C.r m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [r]
    by_cases hm1 : m = 1
    · subst hm1; simp [r, C.map_one]
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have : Fact p.Prime := ⟨hp⟩
    set a := padicValNat p m
    have ha_pos : 0 < a := one_le_padicValNat_of_dvd hm0 hpm
    obtain ⟨k, hk⟩ : p ^ a ∣ m := pow_padicValNat_dvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; exact (hm0 hk).elim
      · exact h
    have hnd : ¬ p ∣ k := by
      intro hpk
      have hpa1 : p ^ (a + 1) ∣ m := by
        rw [hk, pow_succ]; exact mul_dvd_mul_left (p ^ a) hpk
      have hle := (padicValNat_dvd_iff_le hm0).mp hpa1
      omega
    have hcop : Nat.Coprime (p ^ a) k := (hp.coprime_iff_not_dvd.mpr hnd).pow_left a
    have hk_lt : k < m := by
      have hpa2 : 2 ≤ p ^ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
      nlinarith
    rw [hk, C.r_mul_coprime hcop]
    refine mul_nonneg ?_ (ih k hk_lt)
    rw [C.r_prime_pow hp a]
    rcases C.values p with h0 | h1 | hneg
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, h0, zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, zero_add]
      norm_num
    · simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      omega
    · simp only [hneg]
      clear ih hk hk_lt hcop hnd ha_pos hpm hm1 hm0
      induction a with
      | zero => simp
      | succ j ihj =>
        cases j with
        | zero => simp
        | succ l =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hpair : (-1 : ℤ) ^ (l + 1) + (-1 : ℤ) ^ (l + 2) = 0 := by
            rw [pow_succ]; ring
          have hl : 0 ≤ ∑ i ∈ Finset.range (l + 1), (-1 : ℤ) ^ i := by
            by_cases heven : Even l
            · obtain ⟨t, ht⟩ := heven
              have hsum_even : ∀ t : ℕ, ∑ i ∈ Finset.range (2 * t + 1), (-1 : ℤ) ^ i = 1 := by
                intro t; induction t with
                | zero => simp
                | succ u ihu =>
                  rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 1 + 1 by omega,
                    Finset.sum_range_succ, Finset.sum_range_succ, ihu]
                  have : (-1 : ℤ) ^ (2 * u + 1) + (-1 : ℤ) ^ (2 * u + 2) = 0 := by rw [pow_succ]; ring
                  linarith
              rw [show l + 1 = 2 * t + 1 by omega, hsum_even t]; norm_num
            · rw [Nat.not_even_iff_odd] at heven
              obtain ⟨t, ht⟩ := heven
              have hsum_odd : ∀ t : ℕ, ∑ i ∈ Finset.range (2 * t + 2), (-1 : ℤ) ^ i = 0 := by
                intro t; induction t with
                | zero => simp
                | succ u ihu =>
                  rw [show 2 * (u + 1) + 2 = (2 * u + 2) + 1 + 1 by omega,
                    Finset.sum_range_succ, Finset.sum_range_succ, ihu]
                  have : (-1 : ℤ) ^ (2 * u + 2) + (-1 : ℤ) ^ (2 * u + 3) = 0 := by rw [pow_succ]; ring
                  linarith
              rw [show l + 1 = 2 * t + 2 by omega, hsum_odd t]
          linarith

lemma r_mul_padicVal_of_chi_eq_one (C : RealChar) {q m : ℕ} (hq : q.Prime)
    (hchi : C.χ q = 1) (hm : m ≠ 0) :
    C.r m * (padicValNat q m : ℤ) =
      2 * ∑ j ∈ Finset.Icc 1 (padicValNat q m), C.r (m / q ^ j) := by
  have : Fact q.Prime := ⟨hq⟩
  set b := padicValNat q m
  obtain ⟨k, hk⟩ : q ^ b ∣ m := pow_padicValNat_dvd
  have hnd : ¬ q ∣ k := by
    intro hqk
    have hle := (padicValNat_dvd_iff_le hm).mp (by rw [hk, pow_succ]; exact mul_dvd_mul_left _ hqk)
    omega
  have hcop : ∀ a : ℕ, Nat.Coprime (q ^ a) k := fun a => (hq.coprime_iff_not_dvd.mpr hnd).pow_left a
  have hqa : ∀ a : ℕ, C.r (q ^ a) = (a + 1 : ℤ) := fun a => by
    rw [C.r_prime_pow hq a]
    simp only [hchi, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hdiv : ∀ j ∈ Finset.Icc 1 b, m / q ^ j = q ^ (b - j) * k := by
    intro j hj
    have hjle : j ≤ b := (Finset.mem_Icc.mp hj).2
    rw [hk, show q ^ b * k = q ^ j * (q ^ (b - j) * k) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjle]]
    exact Nat.mul_div_cancel_left _ (pow_pos hq.pos j)
  rw [Finset.sum_congr rfl fun j hj => by rw [hdiv j hj, C.r_mul_coprime (hcop _), hqa]]
  rw [hk, C.r_mul_coprime (hcop b), hqa b]
  rw [← Finset.sum_mul]
  have hsum : 2 * ∑ j ∈ Finset.Icc 1 b, ((b - j : ℕ) + 1 : ℤ) = ((b : ℤ) + 1) * (b : ℤ) := by
    clear hdiv hqa hcop hnd hk hm hchi hq
    induction b with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift : ∑ j ∈ Finset.Icc 1 t, ((t + 1 - j : ℕ) + 1 : ℤ) =
          ∑ j ∈ Finset.Icc 1 t, (((t - j : ℕ) + 1 : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
        have : t + 1 - j = (t - j) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : t + 1 - 1 = t := by omega
      rw [this, Nat.sub_self]
      push_cast at ih ⊢
      linarith
  calc ((b : ℤ) + 1) * C.r k * (b : ℤ)
      = ((b : ℤ) + 1) * (b : ℤ) * C.r k := by ring
    _ = (2 * ∑ j ∈ Finset.Icc 1 b, ((b - j : ℕ) + 1 : ℤ)) * C.r k := by rw [← hsum]
    _ = 2 * ((∑ j ∈ Finset.Icc 1 b, ((b - j : ℕ) + 1 : ℤ)) * C.r k) := by ring

lemma R_eq_floor_sum (C : RealChar) (y : ℕ) :
    C.R y = ∑ a ∈ Finset.Icc 1 y, C.χ a * ((y / a : ℕ) : ℤ) := by
  unfold R r
  have h1 : ∑ m ∈ Finset.Icc 1 y, ∑ d ∈ m.divisors, C.χ d =
      ∑ m ∈ Finset.Icc 1 y, ∑ a ∈ Finset.Icc 1 y, if a ∣ m then C.χ a else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmy⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 y).filter (fun m => a ∣ m)).card = y / a := by
    have hbij : ((Finset.Icc 1 y).filter (fun m => a ∣ m)) =
        (Finset.Icc 1 (y / a)).image (fun k => a * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmy⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hm1
          · exact hk
        · exact (Nat.le_div_iff_mul_le ha_pos).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hky⟩, rfl⟩
        have hmul : k * a ≤ y := (Nat.le_div_iff_mul_le ha_pos).mp hky
        exact ⟨⟨by nlinarith, by linarith⟩, ⟨k, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left ha_pos h),
      Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast hcard

lemma char_divisor_main_ineq (C : RealChar) (n : ℕ) :
    2 * ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ C.χ q = 1),
      Real.log (q : ℝ) * ∑ j ∈ Finset.Icc 1 (Nat.log q n), (C.R (n / q ^ j) : ℝ) ≤
    ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * Real.log (m : ℝ) := by
  have hrhs_eq : ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * Real.log (m : ℝ) =
      ∑ q ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (q : ℝ) * ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * (padicValNat q m : ℝ) := by
    have hstep : ∀ m ∈ Finset.Icc 1 n,
        (C.r m : ℝ) * Real.log (m : ℝ) =
        ∑ q ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (C.r m : ℝ) * (padicValNat q m : ℝ) * Real.log (q : ℝ) := by
      intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
      rw [log_eq_sum_factorization hm_pos.ne', Finset.mul_sum]
      have hsub : m.primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, (Nat.le_of_dvd hm_pos hqd).trans hm_le⟩, hqp⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun q _ => by ring
      · intro q hq hnot
        have hqp : q.Prime := (Finset.mem_filter.mp hq).2
        have hnd : ¬ q ∣ m := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hqp, hd, hm_pos.ne'⟩)
        rw [padicValNat.eq_zero_of_not_dvd hnd]; simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrhs_eq]
  have hsub_q : (Finset.Icc 1 n).filter (fun q => q.Prime ∧ C.χ q = 1) ⊆
      (Finset.Icc 1 n).filter Nat.Prime := by
    intro q hq
    have := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩
  have hle_filter : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ C.χ q = 1),
        Real.log (q : ℝ) * ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * (padicValNat q m : ℝ) ≤
      ∑ q ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (q : ℝ) * ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * (padicValNat q m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun q hq _ => ?_
    have hqp := (Finset.mem_filter.mp hq).2
    refine mul_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) ?_
    exact Finset.sum_nonneg fun m _ => mul_nonneg (by exact_mod_cast C.r_nonneg m) (Nat.cast_nonneg _)
  refine le_trans ?_ hle_filter
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨_, hqp, hchi⟩ := Finset.mem_filter.mp hq
  have : Fact q.Prime := ⟨hqp⟩
  have hinner : 2 * ∑ j ∈ Finset.Icc 1 (Nat.log q n), (C.R (n / q ^ j) : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * (padicValNat q m : ℝ) := by
    have hint : 2 * ∑ j ∈ Finset.Icc 1 (Nat.log q n), C.R (n / q ^ j) =
        ∑ m ∈ Finset.Icc 1 n, C.r m * (padicValNat q m : ℤ) := by
      have hterm : ∀ m ∈ Finset.Icc 1 n,
          C.r m * (padicValNat q m : ℤ) =
            2 * ∑ j ∈ Finset.Icc 1 (Nat.log q n), if q ^ j ∣ m then C.r (m / q ^ j) else 0 := by
        intro m hm
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
        rw [C.r_mul_padicVal_of_chi_eq_one hqp hchi hm_pos.ne']
        congr 1
        have hv_le : padicValNat q m ≤ Nat.log q n := by
          have hpow : q ^ padicValNat q m ≤ n :=
            (Nat.le_of_dvd hm_pos pow_padicValNat_dvd).trans hm_le
          exact Nat.le_log_of_pow_le hqp.one_lt hpow
        have hsub_j : Finset.Icc 1 (padicValNat q m) ⊆ Finset.Icc 1 (Nat.log q n) :=
          Finset.Icc_subset_Icc_right hv_le
        rw [← Finset.sum_subset hsub_j]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos ((padicValNat_dvd_iff_le hm_pos.ne').mpr (Finset.mem_Icc.mp hj).2)]
        · intro j hj hnot
          have hj_gt : padicValNat q m < j := by
            simp only [Finset.mem_Icc] at hj hnot; omega
          rw [if_neg (fun hd => by
            have := (padicValNat_dvd_iff_le hm_pos.ne').mp hd; omega)]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold R
      have hqj_pos : 0 < q ^ j := pow_pos hqp.pos j
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun k => q ^ j * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, rfl⟩⟩)
        · exact Nat.mul_pos hqj_pos hk.1
        · have hmul : k * q ^ j ≤ n := (Nat.le_div_iff_mul_le hqj_pos).mp hk.2
          linarith
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hqj_pos hab
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩ := hm
        refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hm1
          · exact hk
        · exact (Nat.le_div_iff_mul_le hqj_pos).mpr (by linarith)
      · intro k _
        rw [Nat.mul_div_cancel_left k hqj_pos]
    have hcast : ((2 * ∑ j ∈ Finset.Icc 1 (Nat.log q n), C.R (n / q ^ j) : ℤ) : ℝ) =
        ((∑ m ∈ Finset.Icc 1 n, C.r m * (padicValNat q m : ℤ) : ℤ) : ℝ) := by rw [hint]
    simpa using hcast
  rw [← hinner]
  linarith

lemma sum_r_log_le (C : RealChar) {n : ℕ} {c_low : ℝ} (hn : 1 ≤ n) (hc_nonneg : 0 ≤ c_low)
    (hR_low : ∀ m : ℕ, 1 ≤ m → c_low * (m : ℝ) ≤ (C.R m : ℝ)) :
    ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * Real.log (m : ℝ) ≤
      (C.R n : ℝ) * Real.log (n : ℝ) - c_low * ((n : ℝ) - 2 - Real.log (n : ℝ)) := by
  have hpart : ∑ m ∈ Finset.Icc 1 n, (C.r m : ℝ) * Real.log (m : ℝ) =
      (C.R n : ℝ) * Real.log (n : ℝ) -
      ∑ m ∈ Finset.Icc 1 (n - 1), (C.R m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    clear hR_low hc_nonneg
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [R]
      | succ t =>
        have ih' := ih (by omega)
        have hsplit1 : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hR_step : (C.R (t + 2) : ℝ) = (C.R (t + 1) : ℝ) + (C.r (t + 2) : ℝ) := by
          unfold R; rw [hsplit1, Finset.sum_insert (by simp)]; push_cast; ring
        have hsub : t + 1 + 1 - 1 = t + 1 := by omega
        have hsub' : t + 1 - 1 = t := by omega
        rw [hsub'] at ih'
        rw [hsplit1, Finset.sum_insert (by simp), ih', hsub, hsplit2, Finset.sum_insert (by simp)]
        have h2 : t + 1 + 1 = t + 2 := by omega
        rw [h2, hR_step]
        ring
  rw [hpart]
  have htail : c_low * ((n : ℝ) - 2 - Real.log (n : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 (n - 1), (C.R m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 (n - 1), c_low * (1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (n - 1), (C.R m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        have hsub : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rwa [hsub] at h1
      have hRm := hR_low m hm1
      have hfrac : (m : ℝ) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      calc c_low * (1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
          = (c_low * (m : ℝ)) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by rw [← hfrac]; ring
        _ ≤ (C.R m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
          exact mul_le_mul hRm hlog (by positivity) (le_trans (mul_nonneg hc_nonneg hmpos.le) hRm)
    have hharm : ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have hshift : ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_nbij (fun m => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
          dsimp only; omega
        · intro _ _; rfl
      rw [hshift]
      calc ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
              (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n hn
    have hsum_eval : ∑ m ∈ Finset.Icc 1 (n - 1), c_low * (1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        c_low * (((n - 1 : ℕ) : ℝ) - ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : n - 1 + 1 - 1 = n - 1 := by omega
      rw [this]
    have hsub_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    calc c_low * ((n : ℝ) - 2 - Real.log (n : ℝ))
        ≤ c_low * (((n - 1 : ℕ) : ℝ) - ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [hsub_n]; exact mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
      _ = ∑ m ∈ Finset.Icc 1 (n - 1), c_low * (1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := hsum_eval.symm
      _ ≤ _ := hstep1
  linarith

/-! ### Exact Finite-K Hyperbola Bounds on `R(y)` -/

lemma R_tail_eq_sum_S (C : RealChar) (K y : ℕ) (hSK : C.S K = 0) :
    ∑ a ∈ Finset.Icc (K + 1) y, C.χ a * ((y / a : ℕ) : ℤ) =
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), C.S (y / b) := by
  have h1 : ∑ a ∈ Finset.Icc (K + 1) y, C.χ a * ((y / a : ℕ) : ℤ) =
      ∑ a ∈ Finset.Icc (K + 1) y, ∑ b ∈ Finset.Icc 1 (y / (K + 1)), if a * b ≤ y then C.χ a else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : K + 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hfilt : (Finset.Icc 1 (y / (K + 1))).filter (fun b => a * b ≤ y) = Finset.Icc 1 (y / a) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hb1, _⟩, hmul⟩
        exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
      · rintro ⟨hb1, hby⟩
        have hmul : b * a ≤ y := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hby
        have hle : b ≤ y / (K + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).mpr (by nlinarith)
        exact ⟨⟨hb1, hle⟩, by linarith⟩
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ y / (K + 1) := (Finset.mem_Icc.mp hb).2
  have hK_le : K + 1 ≤ y / b := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr ?_
    have := (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).mp hb_le
    linarith
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc (K + 1) y).filter (fun a => a * b ≤ y) = Finset.Icc (K + 1) (y / b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha1, _⟩, hmul⟩
      exact ⟨ha1, (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hmul⟩
    · rintro ⟨ha1, hab⟩
      have hmul : a * b ≤ y := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hab
      exact ⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a (by omega)) hmul⟩, hmul⟩
  rw [hfilt]
  unfold S
  have hsplit : Finset.Icc 1 (y / b) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (y / b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (y / b)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  change ∑ a ∈ Finset.Icc (K + 1) (y / b), C.χ a = C.S K + ∑ a ∈ Finset.Icc (K + 1) (y / b), C.χ a
  rw [hSK, zero_add]

lemma R_upper_hyperbola (C : RealChar) (K y : ℕ) (s_max : ℤ) (hs_max_nn : 0 ≤ s_max)
    (hSK : C.S K = 0) (hS_le : ∀ t, C.S t ≤ s_max) :
    (C.R y : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / a + (s_max : ℝ) / ((K + 1 : ℕ) : ℝ)) * (y : ℝ) +
      ((Finset.Icc 1 K).filter (fun a => C.χ a = -1)).card := by
  rw [C.R_eq_floor_sum y]
  have hsplit : ∑ a ∈ Finset.Icc 1 y, C.χ a * ((y / a : ℕ) : ℤ) =
      ∑ a ∈ Finset.Icc 1 K, C.χ a * ((y / a : ℕ) : ℤ) +
      ∑ a ∈ Finset.Icc (K + 1) y, C.χ a * ((y / a : ℕ) : ℤ) := by
    by_cases hKy : K ≤ y
    · have hu : Finset.Icc 1 y = Finset.Icc 1 K ∪ Finset.Icc (K + 1) y := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) y) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    · have hempty : Finset.Icc (K + 1) y = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, add_zero]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun a ha hnot => ?_
      have hay : y < a := by simp only [Finset.mem_Icc] at ha hnot; omega
      rw [Nat.div_eq_of_lt hay]; simp
  rw [hsplit, C.R_tail_eq_sum_S K y hSK]
  have hhead : ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) * ((y / a : ℕ) : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / (a : ℝ)) * (y : ℝ) +
      (((Finset.Icc 1 K).filter (fun a => C.χ a = -1)).card : ℝ) := by
    rw [Finset.sum_mul]
    have hcard : (((Finset.Icc 1 K).filter (fun a => C.χ a = -1)).card : ℝ) =
        ∑ a ∈ Finset.Icc 1 K, if C.χ a = -1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have hdiv_le : ((y / a : ℕ) : ℝ) ≤ (y : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast Nat.div_mul_le_self y a
    have hdiv_ge : (y : ℝ) / (a : ℝ) - 1 ≤ ((y / a : ℕ) : ℝ) := by
      have h1 : y < a * (y / a + 1) := by
        have := Nat.div_add_mod y a
        have := Nat.mod_lt y (Finset.mem_Icc.mp ha).1
        nlinarith
      have h1r : (y : ℝ) < (a : ℝ) * (((y / a : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      linarith
    rcases C.values a with h0 | h1 | hneg
    · simp [h0]
    · simp only [h1, Int.cast_one, one_mul, one_div, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, add_zero]
      linarith [show (y : ℝ) / (a : ℝ) = (a : ℝ)⁻¹ * (y : ℝ) by ring]
    · simp only [hneg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ↓reduceIte]
      have : (-1 : ℝ) / (a : ℝ) * (y : ℝ) = -((y : ℝ) / (a : ℝ)) := by ring
      linarith
  have htail : ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ) ≤
      (s_max : ℝ) / ((K + 1 : ℕ) : ℝ) * (y : ℝ) := by
    calc ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ)
        ≤ ∑ _b ∈ Finset.Icc 1 (y / (K + 1)), (s_max : ℝ) :=
          Finset.sum_le_sum fun b _ => by exact_mod_cast hS_le (y / b)
      _ = ((y / (K + 1) : ℕ) : ℝ) * (s_max : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ((y : ℝ) / ((K + 1 : ℕ) : ℝ)) * (s_max : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast hs_max_nn)
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self y (K + 1)
      _ = (s_max : ℝ) / ((K + 1 : ℕ) : ℝ) * (y : ℝ) := by ring
  have hlhs_cast : ((∑ a ∈ Finset.Icc 1 K, C.χ a * ((y / a : ℕ) : ℤ) +
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), C.S (y / b) : ℤ) : ℝ) =
      ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) * ((y / a : ℕ) : ℝ) +
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ) := by
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hlhs_cast]
  linarith

lemma R_lower_hyperbola (C : RealChar) (K y : ℕ) (s_min : ℤ) (hs_min_np : s_min ≤ 0)
    (hSK : C.S K = 0) (hS_ge : ∀ t, s_min ≤ C.S t) :
    (∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / a + (s_min : ℝ) / ((K + 1 : ℕ) : ℝ)) * (y : ℝ) -
      ((Finset.Icc 1 K).filter (fun a => C.χ a = 1)).card ≤ (C.R y : ℝ) := by
  rw [C.R_eq_floor_sum y]
  have hsplit : ∑ a ∈ Finset.Icc 1 y, C.χ a * ((y / a : ℕ) : ℤ) =
      ∑ a ∈ Finset.Icc 1 K, C.χ a * ((y / a : ℕ) : ℤ) +
      ∑ a ∈ Finset.Icc (K + 1) y, C.χ a * ((y / a : ℕ) : ℤ) := by
    by_cases hKy : K ≤ y
    · have hu : Finset.Icc 1 y = Finset.Icc 1 K ∪ Finset.Icc (K + 1) y := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) y) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    · have hempty : Finset.Icc (K + 1) y = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, add_zero]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun a ha hnot => ?_
      have hay : y < a := by simp only [Finset.mem_Icc] at ha hnot; omega
      rw [Nat.div_eq_of_lt hay]; simp
  rw [hsplit, C.R_tail_eq_sum_S K y hSK]
  have hhead : (∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / (a : ℝ)) * (y : ℝ) -
      (((Finset.Icc 1 K).filter (fun a => C.χ a = 1)).card : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) * ((y / a : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    have hcard : (((Finset.Icc 1 K).filter (fun a => C.χ a = 1)).card : ℝ) =
        ∑ a ∈ Finset.Icc 1 K, if C.χ a = 1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have hdiv_le : ((y / a : ℕ) : ℝ) ≤ (y : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast Nat.div_mul_le_self y a
    have hdiv_ge : (y : ℝ) / (a : ℝ) - 1 ≤ ((y / a : ℕ) : ℝ) := by
      have h1 : y < a * (y / a + 1) := by
        have := Nat.div_add_mod y a
        have := Nat.mod_lt y (Finset.mem_Icc.mp ha).1
        nlinarith
      have h1r : (y : ℝ) < (a : ℝ) * (((y / a : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      linarith
    rcases C.values a with h0 | h1 | hneg
    · simp [h0]
    · simp only [h1, Int.cast_one, one_mul, one_div, ↓reduceIte]
      linarith [show (y : ℝ) / (a : ℝ) = (a : ℝ)⁻¹ * (y : ℝ) by ring]
    · simp only [hneg, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, sub_zero]
      have : (-1 : ℝ) / (a : ℝ) * (y : ℝ) = -((y : ℝ) / (a : ℝ)) := by ring
      linarith
  have htail : (s_min : ℝ) / ((K + 1 : ℕ) : ℝ) * (y : ℝ) ≤
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ) := by
    calc (s_min : ℝ) / ((K + 1 : ℕ) : ℝ) * (y : ℝ)
        = ((y : ℝ) / ((K + 1 : ℕ) : ℝ)) * (s_min : ℝ) := by ring
      _ ≤ ((y / (K + 1) : ℕ) : ℝ) * (s_min : ℝ) := by
          refine mul_le_mul_of_nonpos_right ?_ (by exact_mod_cast hs_min_np)
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self y (K + 1)
      _ = ∑ _b ∈ Finset.Icc 1 (y / (K + 1)), (s_min : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ) :=
          Finset.sum_le_sum fun b _ => by exact_mod_cast hS_ge (y / b)
  have hrhs_cast : ((∑ a ∈ Finset.Icc 1 K, C.χ a * ((y / a : ℕ) : ℤ) +
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), C.S (y / b) : ℤ) : ℝ) =
      ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) * ((y / a : ℕ) : ℝ) +
      ∑ b ∈ Finset.Icc 1 (y / (K + 1)), (C.S (y / b) : ℝ) := by
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hrhs_cast]
  linarith

lemma sumLogCong1_le_of_chi (C : RealChar) {n e : ℕ} {c_low : ℝ} (hn : 1 ≤ n)
    (hc_pos : 0 < c_low)
    (hchi_cong : ∀ q : ℕ, q.Prime → q % (2 * e) = 1 → C.χ q = 1)
    (hR_low : ∀ y : ℕ, 1 ≤ y → c_low * (y : ℝ) ≤ (C.R y : ℝ)) :
    2 * c_low * sumLogCong1 n e ≤
      (C.R n : ℝ) * Real.log (n : ℝ) - c_low * ((n : ℝ) - 2 - Real.log (n : ℝ)) := by
  have h1 : 2 * c_low * sumLogCong1 n e ≤
      2 * ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ C.χ q = 1),
        Real.log (q : ℝ) * ∑ j ∈ Finset.Icc 1 (Nat.log q n), (C.R (n / q ^ j) : ℝ) := by
    have hsub : (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1) ⊆
        (Finset.Icc 1 n).filter (fun q => q.Prime ∧ C.χ q = 1) := by
      intro q hq
      obtain ⟨hI, hqp, hmod⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hI, hqp, hchi_cong q hqp hmod⟩
    unfold sumLogCong1
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_)
    · refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, hqp, _⟩ := Finset.mem_filter.mp hq
      have : Fact q.Prime := ⟨hqp⟩
      have hleg : padicValNat q n.factorial = ∑ j ∈ Finset.Icc 1 (Nat.log q n), n / q ^ j := by
        rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log q n))]
        have hEq : Finset.Ico 1 (Nat.log q n + 1) = Finset.Icc 1 (Nat.log q n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hEq]
      have hsum_le : c_low * (padicValNat q n.factorial : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (Nat.log q n), (C.R (n / q ^ j) : ℝ) := by
        rw [hleg, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ Nat.log q n := (Finset.mem_Icc.mp hj).2
        have hpos : 1 ≤ n / q ^ j := Nat.div_pos
          (Nat.pow_log_le_self q (by omega) |> le_trans (Nat.pow_le_pow_right hqp.pos hj_le))
          (pow_pos hqp.pos j)
        exact hR_low (n / q ^ j) hpos
      have hl : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
      calc c_low * ((padicValNat q n.factorial : ℝ) * Real.log (q : ℝ))
          = Real.log (q : ℝ) * (c_low * (padicValNat q n.factorial : ℝ)) := by ring
        _ ≤ Real.log (q : ℝ) * ∑ j ∈ Finset.Icc 1 (Nat.log q n), (C.R (n / q ^ j) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le hl
    · have hqp := (Finset.mem_filter.mp hq).2.1
      refine mul_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) ?_
      refine Finset.sum_nonneg fun j _ => ?_
      unfold R
      exact_mod_cast Finset.sum_nonneg fun m _ => C.r_nonneg m
  exact h1.trans ((C.char_divisor_main_ineq n).trans (C.sum_r_log_le hn hc_pos.le hR_low))

end RealChar

/-! ### Explicit Characters `χ₃, χ₅, χ₇` and Fast Binary-Tree Verification -/

def chi3Fun (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def chi5Fun (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

def chi7Fun (n : ℕ) : ℤ :=
  if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1
  else if n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then -1 else 0

private lemma chi3_mul_mod : ∀ a b : Fin 3, chi3Fun (a.val * b.val) = chi3Fun a.val * chi3Fun b.val := by decide
private lemma chi5_mul_mod : ∀ a b : Fin 5, chi5Fun (a.val * b.val) = chi5Fun a.val * chi5Fun b.val := by decide
private lemma chi7_mul_mod : ∀ a b : Fin 7, chi7Fun (a.val * b.val) = chi7Fun a.val * chi7Fun b.val := by decide

def char3 : RealChar where
  χ := chi3Fun
  map_zero := by decide
  map_one := by decide
  map_mul a b := by
    have hmod : ∀ x : ℕ, chi3Fun x = chi3Fun (x % 3) := fun x => by unfold chi3Fun; simp
    rw [hmod (a * b), Nat.mul_mod, ← hmod ((a % 3) * (b % 3)), hmod a, hmod b]
    exact chi3_mul_mod ⟨a % 3, Nat.mod_lt a (by decide)⟩ ⟨b % 3, Nat.mod_lt b (by decide)⟩
  values n := by unfold chi3Fun; split_ifs <;> simp

def char5 : RealChar where
  χ := chi5Fun
  map_zero := by decide
  map_one := by decide
  map_mul a b := by
    have hmod : ∀ x : ℕ, chi5Fun x = chi5Fun (x % 5) := fun x => by unfold chi5Fun; simp
    rw [hmod (a * b), Nat.mul_mod, ← hmod ((a % 5) * (b % 5)), hmod a, hmod b]
    exact chi5_mul_mod ⟨a % 5, Nat.mod_lt a (by decide)⟩ ⟨b % 5, Nat.mod_lt b (by decide)⟩
  values n := by unfold chi5Fun; split_ifs <;> simp

def char7 : RealChar where
  χ := chi7Fun
  map_zero := by decide
  map_one := by decide
  map_mul a b := by
    have hmod : ∀ x : ℕ, chi7Fun x = chi7Fun (x % 7) := fun x => by unfold chi7Fun; simp
    rw [hmod (a * b), Nat.mul_mod, ← hmod ((a % 7) * (b % 7)), hmod a, hmod b]
    exact chi7_mul_mod ⟨a % 7, Nat.mod_lt a (by decide)⟩ ⟨b % 7, Nat.mod_lt b (by decide)⟩
  values n := by unfold chi7Fun; split_ifs <;> simp

private lemma S_periodic (C : RealChar) (M : ℕ) (hM : 0 < M)
    (hper : ∀ a, C.χ (a + M) = C.χ a) (hSM : C.S M = 0) (t : ℕ) :
    C.S t = C.S (t % M) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hlt : t < M
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : M ≤ t := by omega
      have hsplit : Finset.Icc 1 t = Finset.Icc 1 M ∪ Finset.Icc (M + 1) t := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) t) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hshift : ∑ a ∈ Finset.Icc (M + 1) t, C.χ a = C.S (t - M) := by
        unfold RealChar.S
        symm
        refine Finset.sum_nbij (fun a => a + M) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro a ha; simp only [Finset.mem_coe, Finset.mem_Icc] at ha
          refine ⟨a - M, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
          dsimp only; omega
        · intro a _; exact (hper a).symm
      have hEq : C.S t = C.S M + C.S (t - M) := by
        unfold RealChar.S at hshift ⊢
        rw [hsplit, Finset.sum_union hdisj, hshift]
      rw [hEq, hSM, zero_add, ih (t - M) (by omega)]
      congr 1
      have : t = (t - M) + M := by omega
      conv_rhs => rw [this, Nat.add_mod_right]

private lemma S3_bounds (t : ℕ) : 0 ≤ char3.S t ∧ char3.S t ≤ 1 := by
  have hS3 : char3.S 3 = 0 := by decide
  rw [S_periodic char3 3 (by decide) (fun a => by simp [char3, chi3Fun]) hS3]
  have hfin : ∀ r : Fin 3, 0 ≤ char3.S r.val ∧ char3.S r.val ≤ 1 := by decide
  exact hfin ⟨t % 3, Nat.mod_lt t (by decide)⟩

private lemma S5_bounds (t : ℕ) : -1 ≤ char5.S t ∧ char5.S t ≤ 1 := by
  have hS5 : char5.S 5 = 0 := by decide
  rw [S_periodic char5 5 (by decide) (fun a => by simp [char5, chi5Fun]) hS5]
  have hfin : ∀ r : Fin 5, -1 ≤ char5.S r.val ∧ char5.S r.val ≤ 1 := by decide
  exact hfin ⟨t % 5, Nat.mod_lt t (by decide)⟩

private lemma S7_bounds (t : ℕ) : 0 ≤ char7.S t ∧ char7.S t ≤ 2 := by
  have hS7 : char7.S 7 = 0 := by decide
  rw [S_periodic char7 7 (by decide) (fun a => by simp [char7, chi7Fun]) hS7]
  have hfin : ∀ r : Fin 7, 0 ≤ char7.S r.val ∧ char7.S r.val ≤ 2 := by decide
  exact hfin ⟨t % 7, Nat.mod_lt t (by decide)⟩

/-! ### Binary-Tree Range Checker (Depth `O(log N)`, Zero `maxRecDepth`) -/

private def checkRange (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => P lo
  | d + 1, lo, hi =>
    if hi ≤ lo then P lo
    else
      let mid := (lo + hi) / 2
      checkRange P d lo mid && checkRange P d (mid + 1) hi

private lemma checkRange_spec (P : ℕ → Bool) (d lo hi : ℕ) (hlen : hi - lo < 2 ^ d)
    (h : checkRange P d lo hi = true) :
    ∀ y, lo ≤ y → y ≤ hi → P y = true := by
  induction d generalizing lo hi with
  | zero =>
    intro y h1 h2
    have heq : y = lo := by omega
    subst heq; exact h
  | succ k ih =>
    unfold checkRange at h
    split_ifs at h with hle
    · intro y h1 h2
      have heq : y = lo := by omega
      subst heq; exact h
    · simp only [Bool.and_eq_true] at h
      intro y h1 h2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hy : y ≤ (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) (by omega) h.1 y h1 hy
      · exact ih ((lo + hi) / 2 + 1) hi (by omega) h.2 y (by omega) h2

private def sumTree (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, _ => f lo
  | d + 1, lo, hi =>
    if hi ≤ lo then f lo
    else
      let mid := (lo + hi) / 2
      sumTree f d lo mid + sumTree f d (mid + 1) hi

private lemma sumTree_eq (f : ℕ → ℤ) (d lo hi : ℕ) (hle : lo ≤ hi) (hlen : hi - lo < 2 ^ d) :
    sumTree f d lo hi = ∑ i ∈ Finset.Icc lo hi, f i := by
  induction d generalizing lo hi with
  | zero =>
    have heq : lo = hi := by omega
    subst heq; simp [sumTree]
  | succ k ih =>
    unfold sumTree
    split_ifs with h
    · have heq : lo = hi := by omega
      subst heq; simp
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      set mid := (lo + hi) / 2
      have h1 := ih lo mid (by omega) (by omega)
      have h2 := ih (mid + 1) hi (by omega) (by omega)
      dsimp only
      rw [h1, h2]
      have hu : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hu, Finset.sum_union hd]

private def RFloorTree (χ : ℕ → ℤ) (y : ℕ) : ℤ :=
  sumTree (fun a => χ a * ((y / a : ℕ) : ℤ)) 9 1 y

private lemma RFloorTree_eq_R (C : RealChar) {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 512) :
    RFloorTree C.χ y = C.R y := by
  rw [C.R_eq_floor_sum y]
  exact sumTree_eq (fun a => C.χ a * ((y / a : ℕ) : ℤ)) 9 1 y hy1 (by omega)

private lemma foldl_add_init {α : Type*} {G : Type*} [AddCommMonoid G] (f : α → G) (l : List α) (init : G) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

/-! ### Fast Exact Integer-Scaled Rational Sums (100% Pure `ℤ` `decide`) -/

private def zSumLo (χ : ℕ → ℤ) (M K : ℕ) : ℤ :=
  sumTree (fun a => if χ a = 1 then ((M / a : ℕ) : ℤ)
    else if χ a = -1 then -((M / a + 1 : ℕ) : ℤ) else 0) 6 1 K

private def zSumHi (χ : ℕ → ℤ) (M K : ℕ) : ℤ :=
  sumTree (fun a => if χ a = 1 then ((M / a + 1 : ℕ) : ℤ)
    else if χ a = -1 then -((M / a : ℕ) : ℤ) else 0) 6 1 K

private lemma zSumLo_le_real (C : RealChar) (M K : ℕ) (hM : 0 < M) (hK1 : 1 ≤ K) (hK64 : K ≤ 64) :
    (zSumLo C.χ M K : ℝ) / (M : ℝ) ≤ ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / (a : ℝ) := by
  unfold zSumLo
  rw [sumTree_eq _ 6 1 K hK1 (by omega)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_iff₀ hMpos, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hdiv_le : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ hapos]; exact_mod_cast Nat.div_mul_le_self M a
  have hdiv_ge : (M : ℝ) / (a : ℝ) ≤ ((M / a + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hapos]
    have hlt : M < a * (M / a + 1) := by
      have := Nat.div_add_mod M a
      have := Nat.mod_lt M ha1
      nlinarith
    have : (M : ℝ) < (a : ℝ) * (((M / a + 1 : ℕ) : ℝ)) := by exact_mod_cast hlt
    linarith
  rcases C.values a with h0 | h1 | hneg
  · simp [h0]
  · simp only [h1, ↓reduceIte, Int.cast_natCast, Int.cast_one, one_div]
    linarith [show (a : ℝ)⁻¹ * (M : ℝ) = (M : ℝ) / (a : ℝ) by ring]
  · simp only [hneg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
      Int.cast_one]
    have : (-1 : ℝ) / (a : ℝ) * (M : ℝ) = -((M : ℝ) / (a : ℝ)) := by ring
    linarith

private lemma real_le_zSumHi (C : RealChar) (M K : ℕ) (hM : 0 < M) (hK1 : 1 ≤ K) (hK64 : K ≤ 64) :
    ∑ a ∈ Finset.Icc 1 K, (C.χ a : ℝ) / (a : ℝ) ≤ (zSumHi C.χ M K : ℝ) / (M : ℝ) := by
  unfold zSumHi
  rw [sumTree_eq _ 6 1 K hK1 (by omega)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [le_div_iff₀ hMpos, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hdiv_le : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ hapos]; exact_mod_cast Nat.div_mul_le_self M a
  have hdiv_ge : (M : ℝ) / (a : ℝ) ≤ ((M / a + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hapos]
    have hlt : M < a * (M / a + 1) := by
      have := Nat.div_add_mod M a
      have := Nat.mod_lt M ha1
      nlinarith
    have : (M : ℝ) < (a : ℝ) * (((M / a + 1 : ℕ) : ℝ)) := by exact_mod_cast hlt
    linarith
  rcases C.values a with h0 | h1 | hneg
  · simp [h0]
  · simp only [h1, ↓reduceIte, Int.cast_natCast, Int.cast_one, one_div]
    linarith [show (a : ℝ)⁻¹ * (M : ℝ) = (M : ℝ) / (a : ℝ) by ring]
  · simp only [hneg, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
      Int.cast_one]
    have : (-1 : ℝ) / (a : ℝ) * (M : ℝ) = -((M : ℝ) / (a : ℝ)) := by ring
    linarith

private lemma sum_chi3_36_gt :
    (595 : ℝ) / 1000 ≤ ∑ a ∈ Finset.Icc 1 36, (char3.χ a : ℝ) / (a : ℝ) := by
  have hz : (595000 : ℤ) ≤ zSumLo chi3Fun 1000000 36 := by decide
  have h1 := zSumLo_le_real char3 1000000 36 (by decide) (by decide) (by decide)
  have hzr : (595000 : ℝ) ≤ (zSumLo char3.χ 1000000 36 : ℝ) := by exact_mod_cast hz
  linarith

private lemma sum_chi3_36_lt :
    ∑ a ∈ Finset.Icc 1 36, (char3.χ a : ℝ) / (a : ℝ) ≤ (5955 : ℝ) / 10000 := by
  have hz : zSumHi chi3Fun 1000000 36 ≤ (595500 : ℤ) := by decide
  have h1 := real_le_zSumHi char3 1000000 36 (by decide) (by decide) (by decide)
  have hzr : (zSumHi char3.χ 1000000 36 : ℝ) ≤ (595500 : ℝ) := by exact_mod_cast hz
  linarith

private lemma sum_chi5_50_gt :
    (430 : ℝ) / 1000 ≤ ∑ a ∈ Finset.Icc 1 50, (char5.χ a : ℝ) / (a : ℝ) := by
  have hz : (430000 : ℤ) ≤ zSumLo chi5Fun 1000000 50 := by decide
  have h1 := zSumLo_le_real char5 1000000 50 (by decide) (by decide) (by decide)
  have hzr : (430000 : ℝ) ≤ (zSumLo char5.χ 1000000 50 : ℝ) := by exact_mod_cast hz
  linarith

private lemma sum_chi5_50_lt :
    ∑ a ∈ Finset.Icc 1 50, (char5.χ a : ℝ) / (a : ℝ) ≤ (4305 : ℝ) / 10000 := by
  have hz : zSumHi chi5Fun 1000000 50 ≤ (430500 : ℤ) := by decide
  have h1 := real_le_zSumHi char5 1000000 50 (by decide) (by decide) (by decide)
  have hzr : (zSumHi char5.χ 1000000 50 : ℝ) ≤ (430500 : ℝ) := by exact_mod_cast hz
  linarith

private lemma sum_chi7_49_gt :
    (1167 : ℝ) / 1000 ≤ ∑ a ∈ Finset.Icc 1 49, (char7.χ a : ℝ) / (a : ℝ) := by
  have hz : (1167000 : ℤ) ≤ zSumLo chi7Fun 1000000 49 := by decide
  have h1 := zSumLo_le_real char7 1000000 49 (by decide) (by decide) (by decide)
  have hzr : (1167000 : ℝ) ≤ (zSumLo char7.χ 1000000 49 : ℝ) := by exact_mod_cast hz
  linarith

private lemma sum_chi7_49_lt :
    ∑ a ∈ Finset.Icc 1 49, (char7.χ a : ℝ) / (a : ℝ) ≤ (1168 : ℝ) / 1000 := by
  have hz : zSumHi chi7Fun 1000000 49 ≤ (1168000 : ℤ) := by decide
  have h1 := real_le_zSumHi char7 1000000 49 (by decide) (by decide) (by decide)
  have hzr : (zSumHi char7.χ 1000000 49 : ℝ) ≤ (1168000 : ℝ) := by exact_mod_cast hz
  linarith

private lemma checkR3_130 : checkRange (fun y => decide ((y : ℤ) ≤ 2 * RFloorTree chi3Fun y)) 8 1 130 = true := by decide
private lemma checkR5_1 : checkRange (fun y => decide ((y : ℤ) ≤ 3 * RFloorTree chi5Fun y)) 7 1 70 = true := by decide
private lemma checkR5_2 : checkRange (fun y => decide ((y : ℤ) ≤ 3 * RFloorTree chi5Fun y)) 7 71 140 = true := by decide
private lemma checkR5_3 : checkRange (fun y => decide ((y : ℤ) ≤ 3 * RFloorTree chi5Fun y)) 7 141 205 = true := by decide
private lemma checkR5_4 : checkRange (fun y => decide ((y : ℤ) ≤ 3 * RFloorTree chi5Fun y)) 7 206 265 = true := by decide
private lemma checkR7_130 : checkRange (fun y => decide ((y : ℤ) ≤ RFloorTree chi7Fun y)) 8 1 130 = true := by decide

private lemma R3_lower (y : ℕ) (hy : 1 ≤ y) : (1 / 2 : ℝ) * (y : ℝ) ≤ (char3.R y : ℝ) := by
  by_cases hsmall : y ≤ 130
  · have hspec := checkRange_spec _ 8 1 130 (by decide) checkR3_130 y hy hsmall
    rw [decide_eq_true_eq] at hspec
    change (y : ℤ) ≤ 2 * RFloorTree char3.χ y at hspec
    rw [RFloorTree_eq_R char3 hy (by omega)] at hspec
    have hr : (y : ℝ) ≤ 2 * (char3.R y : ℝ) := by exact_mod_cast hspec
    linarith
  · have hS36 : char3.S 36 = 0 := by decide
    have hpos : ((Finset.Icc 1 36).filter (fun a => char3.χ a = 1)).card = 12 := by decide
    have hhyp := char3.R_lower_hyperbola 36 y 0 (le_refl 0) hS36 (fun t => (S3_bounds t).1)
    rw [hpos] at hhyp
    have hsum := sum_chi3_36_gt
    have hyr : (131 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 131 ≤ y by omega)
    nlinarith

private lemma R5_lower (y : ℕ) (hy : 1 ≤ y) : (1 / 3 : ℝ) * (y : ℝ) ≤ (char5.R y : ℝ) := by
  by_cases hsmall : y ≤ 265
  · have hspec : (y : ℤ) ≤ 3 * RFloorTree chi5Fun y := by
      by_cases h1 : y ≤ 70
      · exact decide_eq_true_eq.mp (checkRange_spec _ 7 1 70 (by decide) checkR5_1 y hy h1)
      · by_cases h2 : y ≤ 140
        · exact decide_eq_true_eq.mp (checkRange_spec _ 7 71 140 (by decide) checkR5_2 y (by omega) h2)
        · by_cases h3 : y ≤ 205
          · exact decide_eq_true_eq.mp (checkRange_spec _ 7 141 205 (by decide) checkR5_3 y (by omega) h3)
          · exact decide_eq_true_eq.mp (checkRange_spec _ 7 206 265 (by decide) checkR5_4 y (by omega) hsmall)
    change (y : ℤ) ≤ 3 * RFloorTree char5.χ y at hspec
    rw [RFloorTree_eq_R char5 hy (by omega)] at hspec
    have hr : (y : ℝ) ≤ 3 * (char5.R y : ℝ) := by exact_mod_cast hspec
    linarith
  · have hS50 : char5.S 50 = 0 := by decide
    have hpos : ((Finset.Icc 1 50).filter (fun a => char5.χ a = 1)).card = 20 := by decide
    have hhyp := char5.R_lower_hyperbola 50 y (-1) (by decide) hS50 (fun t => (S5_bounds t).1)
    rw [hpos] at hhyp
    have hsum := sum_chi5_50_gt
    have hyr : (266 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 266 ≤ y by omega)
    norm_num at hhyp
    nlinarith

private lemma R7_lower (y : ℕ) (hy : 1 ≤ y) : (1 : ℝ) * (y : ℝ) ≤ (char7.R y : ℝ) := by
  by_cases hsmall : y ≤ 130
  · have hspec := checkRange_spec _ 8 1 130 (by decide) checkR7_130 y hy hsmall
    rw [decide_eq_true_eq] at hspec
    change (y : ℤ) ≤ RFloorTree char7.χ y at hspec
    rw [RFloorTree_eq_R char7 hy (by omega)] at hspec
    have hr : (y : ℝ) ≤ (char7.R y : ℝ) := by exact_mod_cast hspec
    linarith
  · have hS49 : char7.S 49 = 0 := by decide
    have hpos : ((Finset.Icc 1 49).filter (fun a => char7.χ a = 1)).card = 21 := by decide
    have hhyp := char7.R_lower_hyperbola 49 y 0 (le_refl 0) hS49 (fun t => (S7_bounds t).1)
    rw [hpos] at hhyp
    have hsum := sum_chi7_49_gt
    have hyr : (131 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 131 ≤ y by omega)
    nlinarith

/-! ### Helper Log Bounds via `Real.log_two_gt_d9` -/

lemma log_ge_of_pow_le {q a b : ℕ} (hb : 0 < b) (h : 2 ^ a ≤ q ^ b) :
    ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ Real.log (q : ℝ) := by
  have h1 : ((2 : ℝ) ^ a) ≤ (q : ℝ) ^ b := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  linarith

lemma log_le_of_le_pow {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (h : q ^ b ≤ 2 ^ a) :
    Real.log (q : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 := by
  have h1 : (q : ℝ) ^ b ≤ (2 : ℝ) ^ a := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  linarith

/-! ### Closing `e = 7` (All `n ≥ 129` at Once!) -/

theorem no_power_shift_e7 {n c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ 7 < n)
    (heq : n.factorial = c ^ 7 * (d ^ 7 - 1)) : False := by
  have hn129 : 129 ≤ n := by
    have : 128 ≤ c ^ 7 := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ c ^ 7 := Nat.pow_le_pow_left hc 7
    omega
  have hA := power_shift_lower_A (by decide : Nat.Prime 7) (by decide) hd hcn heq
  have hA_hi := char7.sumLogCong1_le_of_chi (n := n) (e := 7) (c_low := 1) (by omega) one_pos
    (fun q _ hmod => by
      simp only [char7, chi7Fun]
      have : q % 7 = 1 := by omega
      simp [this]) R7_lower
  have hS49 : char7.S 49 = 0 := by decide
  have hneg : ((Finset.Icc 1 49).filter (fun a => char7.χ a = -1)).card = 21 := by decide
  have hR_hi := char7.R_upper_hyperbola 49 n 2 (by decide) hS49 (fun t => (S7_bounds t).2)
  rw [hneg] at hR_hi
  have hsum7 := sum_chi7_49_lt
  have hlog_fac := log_factorial_ge n (by omega)
  have hlog_n_ge : (48 : ℝ) / 10 ≤ Real.log (n : ℝ) := by
    have h1 : (128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 128 ≤ n by omega)
    have h2 : Real.log (128 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
    have h3 : (7 : ℝ) * Real.log 2 = Real.log (128 : ℝ) := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hlog7_le : Real.log (7 : ℝ) ≤ 21 / 10 := by
    have := log_le_of_le_pow (q := 7) (a := 3) (b := 1) (by decide) (by decide) (by decide)
    linarith [Real.log_two_lt_d9]
  have hnr : (129 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn129
  have hlog_n_pos : 0 ≤ Real.log (n : ℝ) := by linarith
  have hR_hi' : (char7.R n : ℝ) ≤ (1208 : ℝ) / 1000 * (n : ℝ) + 21 := by
    norm_num at hR_hi
    nlinarith
  have hR_mul : (char7.R n : ℝ) * Real.log (n : ℝ) ≤
      ((1208 : ℝ) / 1000 * (n : ℝ) + 21) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hR_hi' hlog_n_pos
  norm_num at hA hA_hi
  nlinarith

/-! ### Linear `v_q(n!)` Lower Bounds for Small-Prime Exclusions -/

private lemma padicValNat_factorial_ge_fin (q n D : ℕ) (hq : q.Prime) :
    ∑ k ∈ Finset.Icc 1 D, n / q ^ k ≤ padicValNat q n.factorial := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log q n))]
  have hEq : Finset.Ico 1 (Nat.log q n + 1) = Finset.Icc 1 (Nat.log q n) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hEq]
  by_cases hD : D ≤ Nat.log q n
  · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hD)
  · have hsub : Finset.Icc 1 (Nat.log q n) ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub]
    intro k hk hnot
    have hk_gt : Nat.log q n < k := by simp only [Finset.mem_Icc] at hk hnot; omega
    exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hq.one_lt hk_gt)

lemma padicValNat_factorial_linear_lb (q n D : ℕ) (hq : q.Prime) :
    (n : ℝ) * (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (q : ℝ) ^ k) - (D : ℝ) ≤
      (padicValNat q n.factorial : ℝ) := by
  have h1 : (∑ k ∈ Finset.Icc 1 D, ((n / q ^ k : ℕ) : ℝ)) ≤ (padicValNat q n.factorial : ℝ) := by
    exact_mod_cast padicValNat_factorial_ge_fin q n D hq
  refine le_trans ?_ h1
  rw [Finset.mul_sum]
  have hD : (D : ℝ) = ∑ _k ∈ Finset.Icc 1 D, (1 : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hpos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqpos k
  have hlt : n < q ^ k * (n / q ^ k + 1) := by
    have := Nat.div_add_mod n (q ^ k)
    have := Nat.mod_lt n (pow_pos hq.pos k)
    nlinarith
  have hltr : (n : ℝ) < (q : ℝ) ^ k * (((n / q ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hpos]
  linarith

lemma padicValNat_factorial_geom_lb (q n D : ℕ) (hq : q.Prime) :
    (n : ℝ) * ((1 - (1 : ℝ) / (q : ℝ) ^ D) / ((q : ℝ) - 1)) - (D : ℝ) ≤
      (padicValNat q n.factorial : ℝ) := by
  have hlin := padicValNat_factorial_linear_lb q n D hq
  have hgeom : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (q : ℝ) ^ k =
      (1 - (1 : ℝ) / (q : ℝ) ^ D) / ((q : ℝ) - 1) := by
    have hq_ne1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      linarith
    have hq_ne0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    clear hlin
    induction D with
    | zero => simp
    | succ d ih =>
      have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      field_simp
      ring
  rwa [hgeom] at hlin

lemma sumLogNotCong1_ge_finset (n e : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1) :
    ∑ q ∈ S, (padicValNat q n.factorial : ℝ) * Real.log q ≤ sumLogNotCong1 n e := by
  unfold sumLogNotCong1
  have hzero : ∀ q ∈ S,
      q ∉ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1) →
      (padicValNat q n.factorial : ℝ) * Real.log q = 0 := by
    intro q hq hnot
    obtain ⟨hqp, hne, hmod⟩ := hS q hq
    have hgt : n < q := by
      by_contra! hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, hle⟩, hqp, hne, hmod⟩)
    have hnd : ¬ q ∣ n.factorial := fun hd => by
      have := hqp.dvd_factorial.mp hd; omega
    rw [padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_mul]
  calc ∑ q ∈ S, (padicValNat q n.factorial : ℝ) * Real.log q
      = ∑ q ∈ S ∩ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
          (padicValNat q n.factorial : ℝ) * Real.log q := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
        exact hzero q hq (fun hm => hnot (Finset.mem_inter.mpr ⟨hq, hm⟩))
    _ ≤ ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q ≠ e ∧ q % (2 * e) ≠ 1),
          (padicValNat q n.factorial : ℝ) * Real.log q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun q hq _ => ?_
        have hqp := (Finset.mem_filter.mp hq).2.1
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hqp.one_le))

/-! ### Closing `e = 5` (Analytic for `n ≥ 450`, Linear 5-Prime Bound for `33 ≤ n < 450`) -/

theorem no_power_shift_e5 {n c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ 5 < n)
    (heq : n.factorial = c ^ 5 * (d ^ 5 - 1)) : False := by
  have hn33 : 33 ≤ n := by
    have : 32 ≤ c ^ 5 := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ c ^ 5 := Nat.pow_le_pow_left hc 5
    omega
  by_cases hbig : 450 ≤ n
  · have hA := power_shift_lower_A (by decide : Nat.Prime 5) (by decide) hd hcn heq
    have hA_hi := char5.sumLogCong1_le_of_chi (n := n) (e := 5) (c_low := 1 / 3) (by omega)
      (by norm_num)
      (fun q _ hmod => by
        simp only [char5, chi5Fun]
        have : q % 5 = 1 := by omega
        simp [this]) R5_lower
    have hS50 : char5.S 50 = 0 := by decide
    have hneg : ((Finset.Icc 1 50).filter (fun a => char5.χ a = -1)).card = 20 := by decide
    have hR_hi := char5.R_upper_hyperbola 50 n 1 (by decide) hS50 (fun t => (S5_bounds t).2)
    rw [hneg] at hR_hi
    have hsum5 := sum_chi5_50_lt
    have hlog_fac := log_factorial_ge n (by omega)
    have hlog_n_ge : (606 : ℝ) / 100 ≤ Real.log (n : ℝ) := by
      have h1 : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
      have h2 : Real.log (450 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
      have h3 := log_ge_of_pow_le (q := 450) (a := 35) (b := 4) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    have hlog5_le : Real.log (5 : ℝ) ≤ 17 / 10 := by
      have := log_le_of_le_pow (q := 5) (a := 12) (b := 5) (by decide) (by decide) (by decide)
      linarith [Real.log_two_lt_d9]
    have hnr : (450 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
    have hlog_n_pos : 0 ≤ Real.log (n : ℝ) := by linarith
    have hR_hi' : (char5.R n : ℝ) ≤ (4502 : ℝ) / 10000 * (n : ℝ) + 20 := by
      norm_num at hR_hi
      nlinarith
    have hR_mul : (char5.R n : ℝ) * Real.log (n : ℝ) ≤
        ((4502 : ℝ) / 10000 * (n : ℝ) + 20) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hR_hi' hlog_n_pos
    norm_num at hA hA_hi
    nlinarith
  · have hB := power_shift_upper_B (by decide : Nat.Prime 5) (by decide) hc hd hcn heq
    have hfac := log_factorial_le n (by omega)
    have hlog_n_le : Real.log (n : ℝ) ≤ (624 : ℝ) / 100 := by
      have h1 : (n : ℝ) ≤ 450 := by exact_mod_cast (show n ≤ 450 by omega)
      have h2 : Real.log (n : ℝ) ≤ Real.log (450 : ℝ) := Real.log_le_log (by positivity) h1
      have h3 := log_le_of_le_pow (q := 450) (a := 18) (b := 2) (by decide) (by decide) (by decide)
      linarith [Real.log_two_lt_d9]
    have hS : ∑ q ∈ ({2, 3, 7, 13, 17} : Finset ℕ),
        (padicValNat q n.factorial : ℝ) * Real.log q ≤ sumLogNotCong1 n 5 := by
      apply sumLogNotCong1_ge_finset n 5 {2, 3, 7, 13, 17}
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
    have hS_exp : ∑ q ∈ ({2, 3, 7, 13, 17} : Finset ℕ),
        (padicValNat q n.factorial : ℝ) * Real.log q =
        (padicValNat 2 n.factorial : ℝ) * Real.log 2 +
        (padicValNat 3 n.factorial : ℝ) * Real.log 3 +
        (padicValNat 7 n.factorial : ℝ) * Real.log 7 +
        (padicValNat 13 n.factorial : ℝ) * Real.log 13 +
        (padicValNat 17 n.factorial : ℝ) * Real.log 17 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hS_exp] at hS
    have hv2 := padicValNat_factorial_geom_lb 2 n 5 (by decide)
    have hv3 := padicValNat_factorial_geom_lb 3 n 3 (by decide)
    have hv7 := padicValNat_factorial_geom_lb 7 n 2 (by decide)
    have hv13 := padicValNat_factorial_geom_lb 13 n 1 (by decide)
    have hv17 := padicValNat_factorial_geom_lb 17 n 1 (by decide)
    have hl2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl3 : (1039 : ℝ) / 1000 ≤ Real.log 3 := by
      have := log_ge_of_pow_le (q := 3) (a := 15) (b := 10) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    have hl7 : (1940 : ℝ) / 1000 ≤ Real.log 7 := by
      have := log_ge_of_pow_le (q := 7) (a := 28) (b := 10) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    have hl13 : (2564 : ℝ) / 1000 ≤ Real.log 13 := by
      have := log_ge_of_pow_le (q := 13) (a := 37) (b := 10) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    have hl17 : (2772 : ℝ) / 1000 ≤ Real.log 17 := by
      have := log_ge_of_pow_le (q := 17) (a := 40) (b := 10) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    norm_num at hv2 hv3 hv7 hv13 hv17 hB
    have hnr : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn33
    have ht2 : ((31 : ℝ) / 32 * (n : ℝ) - 5) * ((693 : ℝ) / 1000) ≤
        (padicValNat 2 n.factorial : ℝ) * Real.log 2 := by nlinarith
    have ht3 : ((13 : ℝ) / 27 * (n : ℝ) - 3) * ((1039 : ℝ) / 1000) ≤
        (padicValNat 3 n.factorial : ℝ) * Real.log 3 := by nlinarith
    have ht7 : ((8 : ℝ) / 49 * (n : ℝ) - 2) * ((1940 : ℝ) / 1000) ≤
        (padicValNat 7 n.factorial : ℝ) * Real.log 7 := by nlinarith
    have ht13 : ((1 : ℝ) / 13 * (n : ℝ) - 1) * ((2564 : ℝ) / 1000) ≤
        (padicValNat 13 n.factorial : ℝ) * Real.log 13 := by nlinarith
    have ht17 : ((1 : ℝ) / 17 * (n : ℝ) - 1) * ((2772 : ℝ) / 1000) ≤
        (padicValNat 17 n.factorial : ℝ) * Real.log 17 := by nlinarith
    nlinarith

/-! ### Closing `e = 3` (Analytic `n ≥ 850`, Linear `120 ≤ n < 850`, Binary-Tree `9 ≤ n < 120`) -/

private def vpFactLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, n => if n < p then 0 else n / p + vpFactLoop fuel p (n / p)

private lemma vpFactLoop_le (fuel p n : ℕ) (hp : p.Prime) :
    vpFactLoop fuel p n ≤ padicValNat p n.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction fuel generalizing n with
  | zero => simp [vpFactLoop]
  | succ f ih =>
    unfold vpFactLoop
    split_ifs with hlt
    · exact Nat.zero_le _
    · have hrec : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
        rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
        have hpos : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using Nat.not_lt.mp hlt)
        rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p (n / p))), Nat.log_div_base p n]
        have hsplit : Finset.Ico 1 (Nat.log p n + 1) =
            insert 1 (Finset.Ico 2 (Nat.log p n + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_one]
        congr 1
        refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          dsimp only at hab; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
          refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), ?_⟩
          dsimp only; omega
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          have : i = (i - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hrec]
      exact Nat.add_le_add_left (ih (n / p)) (n / p)

private def smallPrimes3 : List ℕ := [2, 5, 11, 17, 23]

private lemma smallPrimes3_props :
    ∀ q ∈ smallPrimes3.toFinset, q.Prime ∧ q ≠ 3 ∧ q % 6 ≠ 1 := by decide

private def lhsSmallE3 (n : ℕ) : ℕ :=
  smallPrimes3.foldl (fun acc q => acc + vpFactLoop 8 q n * Nat.log 2 (q ^ 6)) 0

private def factLogHi6 (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => acc + (Nat.log 2 ((i + 1) ^ 6) + 1)) 0

private lemma factLogHi6_succ (k : ℕ) :
    factLogHi6 (k + 1) = factLogHi6 k + (Nat.log 2 ((k + 1) ^ 6) + 1) := by
  unfold factLogHi6
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma factLogHi6_ge (n : ℕ) :
    6 * Real.log (n.factorial : ℝ) ≤ (factLogHi6 n : ℝ) * Real.log 2 := by
  induction n with
  | zero => simp [factLogHi6]
  | succ k ih =>
    have hfac : Real.log ((k + 1).factorial : ℝ) = Real.log (k.factorial : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
    have hstep : 6 * Real.log ((k + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 ((k + 1) ^ 6) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hlt : (k + 1) ^ 6 < 2 ^ (Nat.log 2 ((k + 1) ^ 6) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have := log_le_of_le_pow (q := k + 1) (a := Nat.log 2 ((k + 1) ^ 6) + 1) (b := 6)
        (by omega) (by decide) hlt.le
      linarith
    rw [hfac, factLogHi6_succ]
    push_cast at hstep ⊢
    linarith

private lemma lhsSmallE3_le (n : ℕ) :
    (lhsSmallE3 n : ℝ) * Real.log 2 ≤ 6 * sumLogNotCong1 n 3 := by
  have hfold : (lhsSmallE3 n : ℝ) * Real.log 2 =
      ∑ q ∈ smallPrimes3.toFinset, ((vpFactLoop 8 q n * Nat.log 2 (q ^ 6) : ℕ) : ℝ) * Real.log 2 := by
    unfold lhsSmallE3
    have hnd : smallPrimes3.Nodup := by decide
    rw [foldl_add_init, zero_add]
    have hfin : ∑ q ∈ smallPrimes3.toFinset, (vpFactLoop 8 q n * Nat.log 2 (q ^ 6)) =
        (smallPrimes3.map (fun q => vpFactLoop 8 q n * Nat.log 2 (q ^ 6))).sum := by
      rw [Finset.sum, List.toFinset_val, hnd.dedup, Multiset.map_coe, Multiset.sum_coe]
    rw [← hfin, Nat.cast_sum, Finset.sum_mul]
  rw [hfold]
  have hterm : ∀ q ∈ smallPrimes3.toFinset,
      ((vpFactLoop 8 q n * Nat.log 2 (q ^ 6) : ℕ) : ℝ) * Real.log 2 ≤
        6 * ((padicValNat q n.factorial : ℝ) * Real.log q) := by
    intro q hq
    have hqp : q.Prime := (smallPrimes3_props q hq).1
    have hv : (vpFactLoop 8 q n : ℝ) ≤ (padicValNat q n.factorial : ℝ) := by
      exact_mod_cast vpFactLoop_le 8 q n hqp
    have hlog : (Nat.log 2 (q ^ 6) : ℝ) * Real.log 2 ≤ 6 * Real.log (q : ℝ) := by
      have hle : 2 ^ Nat.log 2 (q ^ 6) ≤ q ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero 6 hqp.ne_zero)
      have := log_ge_of_pow_le (q := q) (a := Nat.log 2 (q ^ 6)) (b := 6) (by decide) hle
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    push_cast
    calc (vpFactLoop 8 q n : ℝ) * (Nat.log 2 (q ^ 6) : ℝ) * Real.log 2
        = (vpFactLoop 8 q n : ℝ) * ((Nat.log 2 (q ^ 6) : ℝ) * Real.log 2) := by ring
      _ ≤ (padicValNat q n.factorial : ℝ) * (6 * Real.log (q : ℝ)) :=
          mul_le_mul hv hlog (mul_nonneg (Nat.cast_nonneg _) hlog2_nn) (Nat.cast_nonneg _)
      _ = 6 * ((padicValNat q n.factorial : ℝ) * Real.log (q : ℝ)) := by ring
  calc ∑ q ∈ smallPrimes3.toFinset, ((vpFactLoop 8 q n * Nat.log 2 (q ^ 6) : ℕ) : ℝ) * Real.log 2
      ≤ ∑ q ∈ smallPrimes3.toFinset, 6 * ((padicValNat q n.factorial : ℝ) * Real.log q) :=
        Finset.sum_le_sum hterm
    _ = 6 * ∑ q ∈ smallPrimes3.toFinset, (padicValNat q n.factorial : ℝ) * Real.log q := by
        rw [Finset.mul_sum]
    _ ≤ 6 * sumLogNotCong1 n 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact sumLogNotCong1_ge_finset n 3 smallPrimes3.toFinset smallPrimes3_props

private lemma checkSmallE3_120 :
    checkRange (fun n => decide (factLogHi6 n + 2 * (Nat.log 2 (n ^ 6) + 1) ≤ 3 * lhsSmallE3 n)) 7 9 120 = true := by
  decide

private lemma no_power_shift_e3_mid {n c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ 3 < n)
    (heq : n.factorial = c ^ 3 * (d ^ 3 - 1)) (hlo : 120 ≤ n) (hhi : n ≤ 300) : False := by
  have hB := power_shift_upper_B (by decide : Nat.Prime 3) (by decide) hc hd hcn heq
  have hfac := log_factorial_le n (by omega)
  have hlog_n_le : Real.log (n : ℝ) ≤ (572 : ℝ) / 100 := by
    have h1 : (n : ℝ) ≤ 300 := by exact_mod_cast hhi
    have h2 : Real.log (n : ℝ) ≤ Real.log (300 : ℝ) := Real.log_le_log (by positivity) h1
    have h3 := log_le_of_le_pow (q := 300) (a := 33) (b := 4) (by decide) (by decide) (by decide)
    linarith [Real.log_two_lt_d9]
  have hS : ∑ q ∈ ({2, 5, 11, 17, 23, 29, 41, 47} : Finset ℕ),
      (padicValNat q n.factorial : ℝ) * Real.log q ≤ sumLogNotCong1 n 3 := by
    apply sumLogNotCong1_ge_finset n 3 {2, 5, 11, 17, 23, 29, 41, 47}
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hS_exp : ∑ q ∈ ({2, 5, 11, 17, 23, 29, 41, 47} : Finset ℕ),
      (padicValNat q n.factorial : ℝ) * Real.log q =
      (padicValNat 2 n.factorial : ℝ) * Real.log 2 +
      (padicValNat 5 n.factorial : ℝ) * Real.log 5 +
      (padicValNat 11 n.factorial : ℝ) * Real.log 11 +
      (padicValNat 17 n.factorial : ℝ) * Real.log 17 +
      (padicValNat 23 n.factorial : ℝ) * Real.log 23 +
      (padicValNat 29 n.factorial : ℝ) * Real.log 29 +
      (padicValNat 41 n.factorial : ℝ) * Real.log 41 +
      (padicValNat 47 n.factorial : ℝ) * Real.log 47 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hS_exp] at hS
  have hv2 := padicValNat_factorial_geom_lb 2 n 6 (by decide)
  have hv5 := padicValNat_factorial_geom_lb 5 n 3 (by decide)
  have hv11 := padicValNat_factorial_geom_lb 11 n 2 (by decide)
  have hv17 := padicValNat_factorial_geom_lb 17 n 1 (by decide)
  have hv23 := padicValNat_factorial_geom_lb 23 n 1 (by decide)
  have hv29 := padicValNat_factorial_geom_lb 29 n 1 (by decide)
  have hv41 := padicValNat_factorial_geom_lb 41 n 1 (by decide)
  have hv47 := padicValNat_factorial_geom_lb 47 n 1 (by decide)
  have hl2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl5 : (1594 : ℝ) / 1000 ≤ Real.log 5 := by
    have := log_ge_of_pow_le (q := 5) (a := 23) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl11 : (2356 : ℝ) / 1000 ≤ Real.log 11 := by
    have := log_ge_of_pow_le (q := 11) (a := 34) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl17 : (2772 : ℝ) / 1000 ≤ Real.log 17 := by
    have := log_ge_of_pow_le (q := 17) (a := 40) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl23 : (3119 : ℝ) / 1000 ≤ Real.log 23 := by
    have := log_ge_of_pow_le (q := 23) (a := 45) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl29 : (3327 : ℝ) / 1000 ≤ Real.log 29 := by
    have := log_ge_of_pow_le (q := 29) (a := 48) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl41 : (3673 : ℝ) / 1000 ≤ Real.log 41 := by
    have := log_ge_of_pow_le (q := 41) (a := 53) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl47 : (3812 : ℝ) / 1000 ≤ Real.log 47 := by
    have := log_ge_of_pow_le (q := 47) (a := 55) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  norm_num at hv2 hv5 hv11 hv17 hv23 hv29 hv41 hv47 hB
  have hnr : (120 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hfac_lin : Real.log (n.factorial : ℝ) ≤ (572 : ℝ) / 100 * (n : ℝ) - (n : ℝ) + 1 + (572 : ℝ) / 100 := by
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((572 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hlog_n_le (by linarith)
    linarith
  have ht2 : ((63 : ℝ) / 64 * (n : ℝ) - 6) * ((693 : ℝ) / 1000) ≤
      (padicValNat 2 n.factorial : ℝ) * Real.log 2 :=
    mul_le_mul (by linarith) hl2 (by norm_num) (Nat.cast_nonneg _)
  have ht5 : ((31 : ℝ) / 125 * (n : ℝ) - 3) * ((1594 : ℝ) / 1000) ≤
      (padicValNat 5 n.factorial : ℝ) * Real.log 5 :=
    mul_le_mul (by linarith) hl5 (by norm_num) (Nat.cast_nonneg _)
  have ht11 : ((12 : ℝ) / 121 * (n : ℝ) - 2) * ((2356 : ℝ) / 1000) ≤
      (padicValNat 11 n.factorial : ℝ) * Real.log 11 :=
    mul_le_mul (by linarith) hl11 (by norm_num) (Nat.cast_nonneg _)
  have ht17 : ((1 : ℝ) / 17 * (n : ℝ) - 1) * ((2772 : ℝ) / 1000) ≤
      (padicValNat 17 n.factorial : ℝ) * Real.log 17 :=
    mul_le_mul (by linarith) hl17 (by norm_num) (Nat.cast_nonneg _)
  have ht23 : ((1 : ℝ) / 23 * (n : ℝ) - 1) * ((3119 : ℝ) / 1000) ≤
      (padicValNat 23 n.factorial : ℝ) * Real.log 23 :=
    mul_le_mul (by linarith) hl23 (by norm_num) (Nat.cast_nonneg _)
  have ht29 : ((1 : ℝ) / 29 * (n : ℝ) - 1) * ((3327 : ℝ) / 1000) ≤
      (padicValNat 29 n.factorial : ℝ) * Real.log 29 :=
    mul_le_mul (by linarith) hl29 (by norm_num) (Nat.cast_nonneg _)
  have ht41 : ((1 : ℝ) / 41 * (n : ℝ) - 1) * ((3673 : ℝ) / 1000) ≤
      (padicValNat 41 n.factorial : ℝ) * Real.log 41 :=
    mul_le_mul (by linarith) hl41 (by norm_num) (Nat.cast_nonneg _)
  have ht47 : ((1 : ℝ) / 47 * (n : ℝ) - 1) * ((3812 : ℝ) / 1000) ≤
      (padicValNat 47 n.factorial : ℝ) * Real.log 47 :=
    mul_le_mul (by linarith) hl47 (by norm_num) (Nat.cast_nonneg _)
  linarith

private lemma no_power_shift_e3_hi {n c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ 3 < n)
    (heq : n.factorial = c ^ 3 * (d ^ 3 - 1)) (hlo : 300 ≤ n) (hhi : n ≤ 850) : False := by
  have hB := power_shift_upper_B (by decide : Nat.Prime 3) (by decide) hc hd hcn heq
  have hfac := log_factorial_le n (by omega)
  have hlog_n_le : Real.log (n : ℝ) ≤ (676 : ℝ) / 100 := by
    have h1 : (n : ℝ) ≤ 850 := by exact_mod_cast hhi
    have h2 : Real.log (n : ℝ) ≤ Real.log (850 : ℝ) := Real.log_le_log (by positivity) h1
    have h3 := log_le_of_le_pow (q := 850) (a := 39) (b := 4) (by decide) (by decide) (by decide)
    linarith [Real.log_two_lt_d9]
  have hS : ∑ q ∈ ({2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71} : Finset ℕ),
      (padicValNat q n.factorial : ℝ) * Real.log q ≤ sumLogNotCong1 n 3 := by
    apply sumLogNotCong1_ge_finset n 3 {2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71}
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  have hS_exp : ∑ q ∈ ({2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71} : Finset ℕ),
      (padicValNat q n.factorial : ℝ) * Real.log q =
      (padicValNat 2 n.factorial : ℝ) * Real.log 2 +
      (padicValNat 5 n.factorial : ℝ) * Real.log 5 +
      (padicValNat 11 n.factorial : ℝ) * Real.log 11 +
      (padicValNat 17 n.factorial : ℝ) * Real.log 17 +
      (padicValNat 23 n.factorial : ℝ) * Real.log 23 +
      (padicValNat 29 n.factorial : ℝ) * Real.log 29 +
      (padicValNat 41 n.factorial : ℝ) * Real.log 41 +
      (padicValNat 47 n.factorial : ℝ) * Real.log 47 +
      (padicValNat 53 n.factorial : ℝ) * Real.log 53 +
      (padicValNat 59 n.factorial : ℝ) * Real.log 59 +
      (padicValNat 71 n.factorial : ℝ) * Real.log 71 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hS_exp] at hS
  have hv2 := padicValNat_factorial_geom_lb 2 n 7 (by decide)
  have hv5 := padicValNat_factorial_geom_lb 5 n 3 (by decide)
  have hv11 := padicValNat_factorial_geom_lb 11 n 2 (by decide)
  have hv17 := padicValNat_factorial_geom_lb 17 n 1 (by decide)
  have hv23 := padicValNat_factorial_geom_lb 23 n 1 (by decide)
  have hv29 := padicValNat_factorial_geom_lb 29 n 1 (by decide)
  have hv41 := padicValNat_factorial_geom_lb 41 n 1 (by decide)
  have hv47 := padicValNat_factorial_geom_lb 47 n 1 (by decide)
  have hv53 := padicValNat_factorial_geom_lb 53 n 1 (by decide)
  have hv59 := padicValNat_factorial_geom_lb 59 n 1 (by decide)
  have hv71 := padicValNat_factorial_geom_lb 71 n 1 (by decide)
  have hl2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl5 : (1594 : ℝ) / 1000 ≤ Real.log 5 := by
    have := log_ge_of_pow_le (q := 5) (a := 23) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl11 : (2356 : ℝ) / 1000 ≤ Real.log 11 := by
    have := log_ge_of_pow_le (q := 11) (a := 34) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl17 : (2772 : ℝ) / 1000 ≤ Real.log 17 := by
    have := log_ge_of_pow_le (q := 17) (a := 40) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl23 : (3119 : ℝ) / 1000 ≤ Real.log 23 := by
    have := log_ge_of_pow_le (q := 23) (a := 45) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl29 : (3327 : ℝ) / 1000 ≤ Real.log 29 := by
    have := log_ge_of_pow_le (q := 29) (a := 48) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl41 : (3673 : ℝ) / 1000 ≤ Real.log 41 := by
    have := log_ge_of_pow_le (q := 41) (a := 53) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl47 : (3812 : ℝ) / 1000 ≤ Real.log 47 := by
    have := log_ge_of_pow_le (q := 47) (a := 55) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl53 : (3950 : ℝ) / 1000 ≤ Real.log 53 := by
    have := log_ge_of_pow_le (q := 53) (a := 57) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl59 : (4020 : ℝ) / 1000 ≤ Real.log 59 := by
    have := log_ge_of_pow_le (q := 59) (a := 58) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl71 : (4228 : ℝ) / 1000 ≤ Real.log 71 := by
    have := log_ge_of_pow_le (q := 71) (a := 61) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  norm_num at hv2 hv5 hv11 hv17 hv23 hv29 hv41 hv47 hv53 hv59 hv71 hB
  have hnr : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hfac_lin : Real.log (n.factorial : ℝ) ≤ (676 : ℝ) / 100 * (n : ℝ) - (n : ℝ) + 1 + (676 : ℝ) / 100 := by
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((676 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hlog_n_le (by linarith)
    linarith
  have ht2 : ((127 : ℝ) / 128 * (n : ℝ) - 7) * ((693 : ℝ) / 1000) ≤
      (padicValNat 2 n.factorial : ℝ) * Real.log 2 :=
    mul_le_mul (by linarith) hl2 (by norm_num) (Nat.cast_nonneg _)
  have ht5 : ((31 : ℝ) / 125 * (n : ℝ) - 3) * ((1594 : ℝ) / 1000) ≤
      (padicValNat 5 n.factorial : ℝ) * Real.log 5 :=
    mul_le_mul (by linarith) hl5 (by norm_num) (Nat.cast_nonneg _)
  have ht11 : ((12 : ℝ) / 121 * (n : ℝ) - 2) * ((2356 : ℝ) / 1000) ≤
      (padicValNat 11 n.factorial : ℝ) * Real.log 11 :=
    mul_le_mul (by linarith) hl11 (by norm_num) (Nat.cast_nonneg _)
  have ht17 : ((1 : ℝ) / 17 * (n : ℝ) - 1) * ((2772 : ℝ) / 1000) ≤
      (padicValNat 17 n.factorial : ℝ) * Real.log 17 :=
    mul_le_mul (by linarith) hl17 (by norm_num) (Nat.cast_nonneg _)
  have ht23 : ((1 : ℝ) / 23 * (n : ℝ) - 1) * ((3119 : ℝ) / 1000) ≤
      (padicValNat 23 n.factorial : ℝ) * Real.log 23 :=
    mul_le_mul (by linarith) hl23 (by norm_num) (Nat.cast_nonneg _)
  have ht29 : ((1 : ℝ) / 29 * (n : ℝ) - 1) * ((3327 : ℝ) / 1000) ≤
      (padicValNat 29 n.factorial : ℝ) * Real.log 29 :=
    mul_le_mul (by linarith) hl29 (by norm_num) (Nat.cast_nonneg _)
  have ht41 : ((1 : ℝ) / 41 * (n : ℝ) - 1) * ((3673 : ℝ) / 1000) ≤
      (padicValNat 41 n.factorial : ℝ) * Real.log 41 :=
    mul_le_mul (by linarith) hl41 (by norm_num) (Nat.cast_nonneg _)
  have ht47 : ((1 : ℝ) / 47 * (n : ℝ) - 1) * ((3812 : ℝ) / 1000) ≤
      (padicValNat 47 n.factorial : ℝ) * Real.log 47 :=
    mul_le_mul (by linarith) hl47 (by norm_num) (Nat.cast_nonneg _)
  have ht53 : ((1 : ℝ) / 53 * (n : ℝ) - 1) * ((3950 : ℝ) / 1000) ≤
      (padicValNat 53 n.factorial : ℝ) * Real.log 53 :=
    mul_le_mul (by linarith) hl53 (by norm_num) (Nat.cast_nonneg _)
  have ht59 : ((1 : ℝ) / 59 * (n : ℝ) - 1) * ((4020 : ℝ) / 1000) ≤
      (padicValNat 59 n.factorial : ℝ) * Real.log 59 :=
    mul_le_mul (by linarith) hl59 (by norm_num) (Nat.cast_nonneg _)
  have ht71 : ((1 : ℝ) / 71 * (n : ℝ) - 1) * ((4228 : ℝ) / 1000) ≤
      (padicValNat 71 n.factorial : ℝ) * Real.log 71 :=
    mul_le_mul (by linarith) hl71 (by norm_num) (Nat.cast_nonneg _)
  linarith

theorem no_power_shift_e3 {n c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ 3 < n)
    (heq : n.factorial = c ^ 3 * (d ^ 3 - 1)) : False := by
  have hn9 : 9 ≤ n := by
    have : 8 ≤ c ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
    omega
  by_cases hbig : 850 ≤ n
  · have hA := power_shift_lower_A (by decide : Nat.Prime 3) (by decide) hd hcn heq
    have hA_hi := char3.sumLogCong1_le_of_chi (n := n) (e := 3) (c_low := 1 / 2) (by omega)
      (by norm_num)
      (fun q _ hmod => by
        simp only [char3, chi3Fun]
        have : q % 3 = 1 := by omega
        simp [this]) R3_lower
    have hS36 : char3.S 36 = 0 := by decide
    have hneg : ((Finset.Icc 1 36).filter (fun a => char3.χ a = -1)).card = 12 := by decide
    have hR_hi := char3.R_upper_hyperbola 36 n 1 (by decide) hS36 (fun t => (S3_bounds t).2)
    rw [hneg] at hR_hi
    have hsum3 := sum_chi3_36_lt
    have hlog_fac := log_factorial_ge n (by omega)
    have hlog_n_ge : (665 : ℝ) / 100 ≤ Real.log (n : ℝ) := by
      have h1 : (800 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 800 ≤ n by omega)
      have h2 : Real.log (800 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
      have h3 := log_ge_of_pow_le (q := 800) (a := 48) (b := 5) (by decide) (by decide)
      linarith [Real.log_two_gt_d9]
    have hlog3_le : Real.log (3 : ℝ) ≤ 12 / 10 := by
      have := log_le_of_le_pow (q := 3) (a := 16) (b := 10) (by decide) (by decide) (by decide)
      linarith [Real.log_two_lt_d9]
    have hnr : (850 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
    have hlog_n_pos : 0 ≤ Real.log (n : ℝ) := by linarith
    have hR_hi' : (char3.R n : ℝ) ≤ (623 : ℝ) / 1000 * (n : ℝ) + 12 := by
      norm_num at hR_hi
      nlinarith
    have hR_mul : (char3.R n : ℝ) * Real.log (n : ℝ) ≤
        ((623 : ℝ) / 1000 * (n : ℝ) + 12) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hR_hi' hlog_n_pos
    norm_num at hA hA_hi
    nlinarith
  · by_cases hhi : 300 ≤ n
    · exact no_power_shift_e3_hi hc hd hcn heq hhi (by omega)
    · by_cases hmid : 120 ≤ n
      · exact no_power_shift_e3_mid hc hd hcn heq hmid (by omega)
      · have hspec := checkRange_spec _ 7 9 120 (by decide) checkSmallE3_120 n hn9 (by omega)
        rw [decide_eq_true_eq] at hspec
        have hB := power_shift_upper_B (by decide : Nat.Prime 3) (by decide) hc hd hcn heq
        have hfac_hi := factLogHi6_ge n
        have hlhs_le := lhsSmallE3_le n
        have hlog_n_hi : 6 * Real.log (n : ℝ) ≤ ((Nat.log 2 (n ^ 6) + 1 : ℕ) : ℝ) * Real.log 2 := by
          have hlt : n ^ 6 < 2 ^ (Nat.log 2 (n ^ 6) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) _
          have := log_le_of_le_pow (q := n) (a := Nat.log 2 (n ^ 6) + 1) (b := 6) (by omega) (by decide) hlt.le
          linarith
        have hreal : ((factLogHi6 n : ℝ) + 2 * ((Nat.log 2 (n ^ 6) + 1 : ℕ) : ℝ)) * Real.log 2 ≤
            3 * ((lhsSmallE3 n : ℝ) * Real.log 2) := by
          have h1 : (factLogHi6 n : ℝ) + 2 * ((Nat.log 2 (n ^ 6) + 1 : ℕ) : ℝ) ≤ 3 * (lhsSmallE3 n : ℝ) := by
            exact_mod_cast hspec
          have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        norm_num at hB
        linarith

end MSE3587363_P2

namespace MSE3587363_P2B

/-! ### Elementary Selberg Upper-Bound Sieve & Discrete Abel Summation for `e ≥ 11` -/

/-! #### 1. Basic Harmonic, Log, and Totient Helpers -/

lemma harmonic_sub_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hlt : m < a
    · have hempty : Finset.Icc (a + 1) (m + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have heq : m + 1 = a := by omega
      rw [hempty, Finset.sum_empty, heq, sub_self]
    · have ham : a ≤ m := by omega
      have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have ih' := ih ham
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        have hsub : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rwa [hsub] at h1
      linarith

lemma harmonic_ge_log_succ (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hm2pos.ne' hm1pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm2pos hm1pos)
      have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      rwa [hsub] at h1
    linarith

lemma harmonic_sub_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hlt : m < a
    · have hempty : Finset.Icc (a + 1) (m + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have heq : m + 1 = a := by omega
      rw [hempty, Finset.sum_empty, heq, sub_self]
    · have ham : a ≤ m := by omega
      have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have ih' := ih ham
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2pos.ne' hm1pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm2pos hm1pos)
        have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        rwa [hsub] at h1
      linarith

lemma harmonic_le_one_add_log' (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hsub := harmonic_sub_le_log (a := 1) (b := n) (le_refl 1) hn
  simp only [Nat.cast_one, div_one, Real.log_one, sub_zero] at hsub ⊢
  linarith

lemma log_le_div_exp {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_le_rpow_tenth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (37 : ℝ) / 10 * x ^ ((1 : ℝ) / 10) := by
  have hpow : Real.log (x ^ ((1 : ℝ) / 10)) = ((1 : ℝ) / 10) * Real.log x := Real.log_rpow hx _
  have hle := log_le_div_exp (Real.rpow_pos_of_pos hx ((1 : ℝ) / 10))
  rw [hpow] at hle
  have hexp : (271 : ℝ) / 100 ≤ Real.exp 1 := by
    have h1 := Real.exp_one_gt_d9
    linarith
  have hxpos : 0 < x ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hx _
  have hdiv : x ^ ((1 : ℝ) / 10) / Real.exp 1 ≤ x ^ ((1 : ℝ) / 10) / ((271 : ℝ) / 100) := by
    exact div_le_div_of_nonneg_left hxpos.le (by norm_num) hexp
  linarith

/-! #### 2. Multiplicative Helpers for Squarefree Numbers and `1 / φ` -/

lemma coprime_of_squarefree_mul {d m : ℕ} (hsq : Squarefree (d * m)) : Nat.Coprime d m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpd1 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left d m)
  have hpd2 : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_right d m)
  have hunit := hsq p (mul_dvd_mul hpd1 hpd2)
  exact hp.ne_one (Nat.isUnit_iff.mp hunit)

lemma totient_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.totient n :=
  Nat.totient_pos.mpr hn

lemma inv_totient_sum_divisors_of_squarefree {d : ℕ} (hsq : Squarefree d) :
    ∑ k ∈ d.divisors, (1 : ℝ) / (Nat.totient k : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd_ne0 : d ≠ 0 := hsq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    obtain ⟨m, rfl⟩ := hpd
    have hcop : Nat.Coprime p m := coprime_of_squarefree_mul hsq
    have hsq_m : Squarefree m := hsq.of_mul_right
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hsq_m.ne_zero
    have hm_lt : m < p * m := by nlinarith [hp.two_le]
    have ihm := ih m hm_lt hsq_m
    have hdiv_split : (p * m).divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
      ext x
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxd, _⟩
        by_cases hpx : p ∣ x
        · obtain ⟨k, rfl⟩ := hpx
          right
          exact ⟨k, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hxd, hm_pos.ne'⟩, rfl⟩
        · left
          have hcop_px : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
          exact ⟨hcop_px.dvd_of_dvd_mul_left hxd, hm_pos.ne'⟩
      · rintro (⟨hxm, _⟩ | ⟨k, ⟨hkm, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hxm p, mul_ne_zero hp.ne_zero hm_pos.ne'⟩
        · exact ⟨mul_dvd_mul_left p hkm, mul_ne_zero hp.ne_zero hm_pos.ne'⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Nat.mem_divisors, Finset.mem_image] at hx1 hx2
      obtain ⟨k, _, rfl⟩ := hx2
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) hx1.1
      exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl p) hpm)
    rw [hdiv_split, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hterm : ∀ k ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * k) : ℝ) =
        (1 / (Nat.totient p : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
      intro k hk
      have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
      have hcop_pk : Nat.Coprime p k := Nat.Coprime.coprime_dvd_right hkm hcop
      rw [Nat.totient_mul hcop_pk, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← one_add_mul, ihm]
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul]
    have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by have := hp.two_le; omega
      exact_mod_cast this
    have htm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast totient_pos_of_pos hm_pos
    have hpsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hpsub] at hp1 ⊢
    field_simp
    ring

lemma card_coprime_mod_ap (X D e : ℕ) (hcop : Nat.Coprime D (2 * e)) (hD : 0 < D) :
    ((Finset.Icc 1 X).filter (fun m => D ∣ 2 * e * m + 1)).card ≤ X / D + 1 := by
  by_cases hX : X = 0
  · subst hX; simp
  have : NeZero D := ⟨hD.ne'⟩
  have hunit : IsUnit ((2 * e : ℕ) : ZMod D) := (ZMod.isUnit_iff_coprime (2 * e) D).mpr hcop.symm
  obtain ⟨u, hu⟩ := hunit
  have huniq : ∀ m₁ m₂ : ℕ, D ∣ 2 * e * m₁ + 1 → D ∣ 2 * e * m₂ + 1 → m₁ % D = m₂ % D := by
    intro m₁ m₂ h1 h2
    have hz1 : ((2 * e * m₁ + 1 : ℕ) : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    have hz2 : ((2 * e * m₂ + 1 : ℕ) : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    push_cast at hz1 hz2 hu
    rw [← hu] at hz1 hz2
    have hmul : (u : ZMod D) * (m₁ : ZMod D) = (u : ZMod D) * (m₂ : ZMod D) := by
      linear_combination hz1 - hz2
    have heq : (m₁ : ZMod D) = (m₂ : ZMod D) := by
      have := congrArg (fun x : ZMod D => ((u⁻¹ : (ZMod D)ˣ) : ZMod D) * x) hmul
      simpa [← mul_assoc] using this
    have hv := congrArg ZMod.val heq
    simpa [ZMod.val_natCast] using hv
  by_cases hempty : ((Finset.Icc 1 X).filter (fun m => D ∣ 2 * e * m + 1)) = ∅
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hm₀_dvd : D ∣ 2 * e * m₀ + 1 := (Finset.mem_filter.mp hm₀).2
  set r := m₀ % D
  have hsub : ((Finset.Icc 1 X).filter (fun m => D ∣ 2 * e * m + 1)) ⊆
      (Finset.range (X / D + 1)).image (fun q => q * D + r) := by
    intro m hm
    obtain ⟨hmI, hmdvd⟩ := Finset.mem_filter.mp hm
    have hmod : m % D = r := huniq m m₀ hmdvd hm₀_dvd
    refine Finset.mem_image.mpr ⟨m / D, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2)
    · have := Nat.div_add_mod m D
      linarith
  calc ((Finset.Icc 1 X).filter (fun m => D ∣ 2 * e * m + 1)).card
      ≤ ((Finset.range (X / D + 1)).image (fun q => q * D + r)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (X / D + 1)).card := Finset.card_image_le
    _ = X / D + 1 := Finset.card_range _

/-! #### 3. Elementary Selberg Upper-Bound Sieve on `{2em + 1 : 1 ≤ m ≤ X}` -/

def ESet (z e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * e))

noncomputable def GSum (z e : ℕ) : ℝ :=
  ∑ d ∈ ESet z e, (1 : ℝ) / (Nat.totient d : ℝ)

lemma one_mem_ESet {z e : ℕ} (hz : 1 ≤ z) : 1 ∈ ESet z e := by
  simp [ESet, hz]

lemma GSum_pos {z e : ℕ} (hz : 1 ≤ z) : 0 < GSum z e := by
  unfold GSum
  have hmem := one_mem_ESet (e := e) hz
  have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ ∑ d ∈ ESet z e, (1 : ℝ) / (Nat.totient d : ℝ) :=
    Finset.single_le_sum (f := fun d => (1 : ℝ) / (Nat.totient d : ℝ)) (fun _ _ => by positivity) hmem
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
  linarith

noncomputable def selbergLam (z e d : ℕ) : ℝ :=
  if d ∈ ESet z e then
    ((d : ℝ) / GSum z e) *
      ∑ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Squarefree (d * m) ∧ Nat.Coprime (d * m) (2 * e)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
        ((ArithmeticFunction.moebius (d * m) : ℤ) : ℝ) / (Nat.totient (d * m) : ℝ)
  else 0

lemma moebius_mul_self_of_squarefree {d : ℕ} (hsq : Squarefree d) :
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma selbergLam_one {z e : ℕ} (hz : 1 ≤ z) : selbergLam z e 1 = 1 := by
  unfold selbergLam
  rw [if_pos (one_mem_ESet hz)]
  simp only [Nat.cast_one, Nat.div_one, one_mul]
  have hfilt : (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m (2 * e)) = ESet z e := rfl
  rw [hfilt]
  have hterm : ∀ m ∈ ESet z e,
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) * ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (Nat.totient m : ℝ) =
      (1 : ℝ) / (Nat.totient m : ℝ) := by
    intro m hm
    have hsq := (Finset.mem_filter.mp hm).2.1
    rw [← sq, moebius_mul_self_of_squarefree hsq]
  rw [Finset.sum_congr rfl hterm]
  change (1 / GSum z e) * GSum z e = 1
  exact one_div_mul_cancel (GSum_pos hz).ne'

lemma selbergLam_abs_le_one {z e d : ℕ} (hz : 1 ≤ z) : |selbergLam z e d| ≤ 1 := by
  unfold selbergLam
  split_ifs with hd
  · obtain ⟨hdI, hsq_d, hcop_d⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
    have hG_pos : 0 < GSum z e := GSum_pos hz
    have hterm : ∀ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Squarefree (d * m) ∧ Nat.Coprime (d * m) (2 * e)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (d * m) : ℤ) : ℝ) / (Nat.totient (d * m) : ℝ) =
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient d : ℝ) *
          ((1 : ℝ) / (Nat.totient m : ℝ)) := by
      intro m hm
      obtain ⟨_, hsq_dm, _⟩ := Finset.mem_filter.mp hm
      have hcop_dm : Nat.Coprime d m := coprime_of_squarefree_mul hsq_dm
      have hsq_m : Squarefree m := hsq_dm.of_mul_right
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dm,
        Nat.totient_mul hcop_dm]
      push_cast
      have hmsq : ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 = 1 := moebius_mul_self_of_squarefree hsq_m
      calc ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((ArithmeticFunction.moebius m : ℤ) : ℝ)) /
            ((Nat.totient d : ℝ) * (Nat.totient m : ℝ))
          = ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2) /
            ((Nat.totient d : ℝ) * (Nat.totient m : ℝ)) := by ring
        _ = ((ArithmeticFunction.moebius d : ℤ) : ℝ) * 1 /
            ((Nat.totient d : ℝ) * (Nat.totient m : ℝ)) := by rw [hmsq]
        _ = ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient d : ℝ) *
            ((1 : ℝ) / (Nat.totient m : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    set Mset := (Finset.Icc 1 (z / d)).filter (fun m => Squarefree (d * m) ∧ Nat.Coprime (d * m) (2 * e))
    have hmu_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
      have h1 := moebius_mul_self_of_squarefree hsq_d
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℝ)]
    have hsum_nn : 0 ≤ ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hdt_nn : 0 ≤ (d : ℝ) / (Nat.totient d : ℝ) := by positivity
    have habs : |((d : ℝ) / GSum z e) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient d : ℝ) *
        ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ))| =
        ((d : ℝ) / (Nat.totient d : ℝ) * ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ)) / GSum z e := by
      have hrearr : ((d : ℝ) / GSum z e) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient d : ℝ) *
          ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ)) =
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          (((d : ℝ) / (Nat.totient d : ℝ) * ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ)) / GSum z e) := by ring
      rw [hrearr, abs_mul, hmu_abs, one_mul, abs_of_nonneg (div_nonneg (mul_nonneg hdt_nn hsum_nn) hG_pos.le)]
    rw [habs, div_le_one hG_pos, ← inv_totient_sum_divisors_of_squarefree hsq_d, Finset.sum_mul]
    have hprod : (∑ k ∈ d.divisors, (1 : ℝ) / (Nat.totient k : ℝ) * ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ)) =
        ∑ p ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hkd : k ∣ d := (Nat.mem_divisors.mp hk).1
      have hcop_dm : Nat.Coprime d m := coprime_of_squarefree_mul (Finset.mem_filter.mp hm).2.1
      have hcop_km : Nat.Coprime k m := Nat.Coprime.coprime_dvd_left hkd hcop_dm
      rw [Nat.totient_mul hcop_km, Nat.cast_mul]; ring
    rw [hprod]
    unfold GSum
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Mset, Finset.mem_filter, Finset.mem_Icc] at hp hq
      dsimp only at hpq
      have hcop1 : Nat.Coprime p.1 q.2 := Nat.Coprime.coprime_dvd_left hp.1.1 (coprime_of_squarefree_mul hq.2.2.1)
      have hcop2 : Nat.Coprime q.1 p.2 := Nat.Coprime.coprime_dvd_left hq.1.1 (coprime_of_squarefree_mul hp.2.2.1)
      have h1 : p.1 ∣ q.1 := hcop1.dvd_of_dvd_mul_right ⟨p.2, hpq.symm⟩
      have h2 : q.1 ∣ p.1 := hcop2.dvd_of_dvd_mul_right ⟨q.2, hpq⟩
      have heq1 : p.1 = q.1 := Nat.dvd_antisymm h1 h2
      have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hd_pos
      have heq2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rwa [← heq1] at hpq)
      exact Prod.ext heq1 heq2
    have hsub : (d.divisors ×ˢ Mset).image (fun p => p.1 * p.2) ⊆ ESet z e := by
      intro r hr
      simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Mset, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨k, m⟩, ⟨⟨hkd, _⟩, ⟨⟨hm1, hmz⟩, hsq_dm, hcop_dm⟩⟩, rfl⟩ := hr
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd hd_pos
      have hkle : k ≤ d := Nat.le_of_dvd hd_pos hkd
      have hdm_le : d * m ≤ z := by
        have := (Nat.le_div_iff_mul_le hd_pos).mp hmz; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hm1, by nlinarith⟩, ?_, ?_⟩
      · exact Squarefree.squarefree_of_dvd (mul_dvd_mul_right hkd m) hsq_dm
      · exact Nat.Coprime.coprime_dvd_left (mul_dvd_mul_right hkd m) hcop_dm
    calc ∑ p ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
        = ∑ r ∈ (d.divisors ×ˢ Mset).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
          (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) hinj).symm
      _ ≤ ∑ r ∈ ESet z e, (1 : ℝ) / (Nat.totient r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  · simp

lemma selberg_diag_sum {z e r : ℕ} (_hz : 1 ≤ z) (hr : r ∈ ESet z e) :
    ∑ d ∈ (ESet z e).filter (fun d => r ∣ d), selbergLam z e d / (d : ℝ) =
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) / ((Nat.totient r : ℝ) * GSum z e) := by
  have hterm : ∀ d ∈ (ESet z e).filter (fun d => r ∣ d),
      selbergLam z e d / (d : ℝ) =
      ∑ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Squarefree (d * m) ∧ Nat.Coprime (d * m) (2 * e)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
        ((ArithmeticFunction.moebius (d * m) : ℤ) : ℝ) / ((Nat.totient (d * m) : ℝ) * GSum z e) := by
    intro d hd
    have hdE : d ∈ ESet z e := (Finset.mem_filter.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hdE).1).1
    unfold selbergLam
    rw [if_pos hdE]
    rw [div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  rw [Finset.sum_congr rfl hterm]
  -- Change variables `(d, m) ↦ (u = d * m, k = d / r)` so `u ∈ ESet z e` with `r ∣ u` and `k ∣ u / r`!
  set U := (ESet z e).filter (fun u => r ∣ u)
  have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hreidx : ∑ d ∈ (ESet z e).filter (fun d => r ∣ d),
        ∑ m ∈ (Finset.Icc 1 (z / d)).filter (fun m => Squarefree (d * m) ∧ Nat.Coprime (d * m) (2 * e)),
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (d * m) : ℤ) : ℝ) / ((Nat.totient (d * m) : ℝ) * GSum z e) =
      ∑ u ∈ U, (((ArithmeticFunction.moebius u : ℤ) : ℝ) / ((Nat.totient u : ℝ) * GSum z e)) *
        ∑ m ∈ (u / r).divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) := by
    rw [Finset.sum_sigma']
    have hrhs : ∑ u ∈ U, (((ArithmeticFunction.moebius u : ℤ) : ℝ) / ((Nat.totient u : ℝ) * GSum z e)) *
          ∑ m ∈ (u / r).divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) =
        ∑ s ∈ U.sigma (fun u => (u / r).divisors),
          ((ArithmeticFunction.moebius s.2 : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius s.1 : ℤ) : ℝ) / ((Nat.totient s.1 : ℝ) * GSum z e) := by
      have h1 : ∀ u ∈ U, (((ArithmeticFunction.moebius u : ℤ) : ℝ) / ((Nat.totient u : ℝ) * GSum z e)) *
            ∑ m ∈ (u / r).divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) =
          ∑ m ∈ (u / r).divisors,
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius u : ℤ) : ℝ) / ((Nat.totient u : ℝ) * GSum z e) := by
        intro u _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    rw [hrhs]
    refine Finset.sum_nbij (fun s => ⟨s.1 * s.2, s.2⟩) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_filter, ESet, Finset.mem_Icc, U, Nat.mem_divisors] at hs ⊢
      obtain ⟨⟨⟨⟨hd1, hdz⟩, hsq_d, hcop_d⟩, hrd⟩, ⟨⟨hm1, hmz⟩, hsq_dm, hcop_dm⟩⟩ := hs
      have hdm_le : s.1 * s.2 ≤ z := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < s.1)).mp hmz; linarith
      obtain ⟨t, ht⟩ := hrd
      refine ⟨⟨⟨⟨Nat.mul_pos hd1 hm1, hdm_le⟩, hsq_dm, hcop_dm⟩, ⟨t * s.2, by rw [ht]; ring⟩⟩, ?_, ?_⟩
      · have hdiv : s.1 * s.2 / r = t * s.2 := by
          rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hr_pos]
        rw [hdiv]; exact dvd_mul_left s.2 t
      · have hdiv : s.1 * s.2 / r = t * s.2 := by
          rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hr_pos]
        rw [hdiv]
        have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; omega
        exact mul_ne_zero ht0 (by omega)
    · intro a ha b hb hab
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
      obtain ⟨hmul, hm⟩ := hab
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at ha hb
      have hm_pos : 0 < a.2 := ha.2.1.1
      have hd_eq : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right hm_pos (by rwa [← hm] at hmul)
      cases a; cases b; simp only at hd_eq hm; subst hd_eq; subst hm; rfl
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sigma, U, Finset.mem_filter, ESet, Finset.mem_Icc, Nat.mem_divisors] at hs
      obtain ⟨⟨⟨⟨hu1, huz⟩, hsq_u, hcop_u⟩, hru⟩, ⟨hm_dvd, hdiv_ne0⟩⟩ := hs
      obtain ⟨q, hq⟩ := hru
      have hdiv_eq : s.1 / r = q := by rw [hq, Nat.mul_div_cancel_left _ hr_pos]
      rw [hdiv_eq] at hm_dvd hdiv_ne0
      obtain ⟨t, ht⟩ := hm_dvd
      have hm_pos : 0 < s.2 := by
        rcases Nat.eq_zero_or_pos s.2 with h0 | hp
        · rw [h0, zero_mul] at ht; exact (hdiv_ne0 ht).elim
        · exact hp
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | hp
        · rw [h0, mul_zero] at ht; exact (hdiv_ne0 ht).elim
        · exact hp
      let d := r * t
      have hdm : d * s.2 = s.1 := by dsimp only [d]; rw [hq, ht]; ring
      refine ⟨⟨d, s.2⟩, ?_, by simp [hdm]⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, ESet, Finset.mem_Icc]
      refine ⟨⟨⟨⟨Nat.mul_pos hr_pos ht_pos, le_trans (Nat.le_mul_of_pos_right d hm_pos) (hdm.le.trans huz)⟩,
        hsq_u.squarefree_of_dvd ⟨s.2, hdm.symm⟩,
        Nat.Coprime.coprime_dvd_left ⟨s.2, hdm.symm⟩ hcop_u⟩, ⟨t, rfl⟩⟩,
        ⟨hm_pos, (Nat.le_div_iff_mul_le (Nat.mul_pos hr_pos ht_pos)).mpr (by dsimp only [d] at hdm; linarith)⟩,
        by rwa [hdm], by rwa [hdm]⟩
    · intro _ _; rfl
  rw [hreidx]
  rw [Finset.sum_eq_single r]
  · rw [Nat.div_self hr_pos]; simp
  · intro u hu hne
    have hru : r ∣ u := (Finset.mem_filter.mp hu).2
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have hdiv_ne1 : u / r ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := hru
      rw [ht, Nat.mul_div_cancel_left _ hr_pos] at h1
      rw [h1, mul_one] at ht
      exact hne ht
    have hmu0 : ∑ m ∈ (u / r).divisors, (ArithmeticFunction.moebius m : ℤ) = 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f (u / r)) h
      rw [ArithmeticFunction.mul_apply] at hval
      have h1 : (1 : ArithmeticFunction ℤ) (u / r) = 0 := by
        simp [hdiv_ne1]
      rw [h1] at hval
      rw [← hval, Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdiv_pos : 0 < u / r := by
        obtain ⟨t, ht⟩ := hru
        rw [ht, Nat.mul_div_cancel_left _ hr_pos]
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simp at ht; omega
        · exact ht0
      have hq_ne0 : u / r / m ≠ 0 := by
        have hm_dvd := (Nat.mem_divisors.mp hm).1
        have hm_le := Nat.le_of_dvd hdiv_pos hm_dvd
        have hm_pos := Nat.pos_of_dvd_of_pos hm_dvd hdiv_pos
        exact (Nat.div_pos hm_le hm_pos).ne'
      simp [ArithmeticFunction.zeta_apply, hq_ne0]
    have hmu0r : ∑ m ∈ (u / r).divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) = 0 := by
      exact_mod_cast hmu0
    rw [hmu0r, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩)).elim

lemma selberg_quad_form {z e : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
      selbergLam z e d₁ * selbergLam z e d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / GSum z e := by
  have hlcm : ∀ d₁ ∈ ESet z e, ∀ d₂ ∈ ESet z e,
      (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ r ∈ (ESet z e).filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
        (Nat.totient r : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hsq1 : Squarefree d₁ := (Finset.mem_filter.mp hd₁).2.1
    have hcop1 : Nat.Coprime d₁ (2 * e) := (Finset.mem_filter.mp hd₁).2.2
    have hd1_le : d₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
    have hfilt : (ESet z e).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext r
      simp only [Finset.mem_filter, ESet, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨Nat.dvd_gcd hr1 hr2, (Nat.gcd_pos_of_pos_left d₂ hd1_pos).ne'⟩
      · rintro ⟨hrg, _⟩
        have hr1 : r ∣ d₁ := dvd_trans hrg (Nat.gcd_dvd_left d₁ d₂)
        have hr2 : r ∣ d₂ := dvd_trans hrg (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 hd1_pos, (Nat.le_of_dvd hd1_pos hr1).trans hd1_le⟩,
          hsq1.squarefree_of_dvd hr1, Nat.Coprime.coprime_dvd_left hr1 hcop1⟩, hr1, hr2⟩
    rw [hfilt, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
    have hgl : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hglr : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hgl
    have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast Nat.lcm_pos hd1_pos hd2_pos
    have hd12_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by positivity
    rw [div_eq_div_iff hlcm_pos.ne' hd12_pos.ne']
    linarith
  have h1 : ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
        selbergLam z e d₁ * selbergLam z e d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ r ∈ ESet z e, (Nat.totient r : ℝ) *
        (∑ d ∈ (ESet z e).filter (fun d => r ∣ d), selbergLam z e d / (d : ℝ)) ^ 2 := by
    have hexp : ∀ d₁ ∈ ESet z e, ∀ d₂ ∈ ESet z e,
        selbergLam z e d₁ * selbergLam z e d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ r ∈ ESet z e, if r ∣ d₁ ∧ r ∣ d₂ then
          (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      rw [div_eq_mul_one_div, hlcm d₁ hd₁ d₂ hd₂, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by ring
    calc ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
          selbergLam z e d₁ * selbergLam z e d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, ∑ r ∈ ESet z e,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hexp d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ ESet z e, ∑ r ∈ ESet z e, ∑ d₂ ∈ ESet z e,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ ESet z e, ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ ESet z e, (Nat.totient r : ℝ) *
            (∑ d ∈ (ESet z e).filter (fun d => r ∣ d), selbergLam z e d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          have h2 : ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) else 0) =
              ∑ d₁ ∈ (ESet z e).filter (fun d => r ∣ d),
                ∑ d₂ ∈ (ESet z e).filter (fun d => r ∣ d),
                  (Nat.totient r : ℝ) * (selbergLam z e d₁ / (d₁ : ℝ)) * (selbergLam z e d₂ / (d₂ : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : r ∣ d₁
            · rw [if_pos h1, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => by simp [h1]
            · rw [if_neg h1]
              simp [h1]
          rw [h2]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by ring
  rw [h1]
  have h2 : ∑ r ∈ ESet z e, (Nat.totient r : ℝ) *
        (∑ d ∈ (ESet z e).filter (fun d => r ∣ d), selbergLam z e d / (d : ℝ)) ^ 2 =
      ∑ r ∈ ESet z e, (1 : ℝ) / ((Nat.totient r : ℝ) * (GSum z e) ^ 2) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [selberg_diag_sum hz hr]
    have hsq := (Finset.mem_filter.mp hr).2.1
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have ht_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast totient_pos_of_pos hr_pos
    have hmu2 := moebius_mul_self_of_squarefree hsq
    have hG_pos : 0 < GSum z e := GSum_pos hz
    field_simp
    nlinarith
  rw [h2]
  have h3 : ∑ r ∈ ESet z e, (1 : ℝ) / ((Nat.totient r : ℝ) * (GSum z e) ^ 2) =
      GSum z e / (GSum z e) ^ 2 := by
    unfold GSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h3]
  have hG_pos : 0 < GSum z e := GSum_pos hz
  field_simp

lemma selberg_sieve_ap {e t z : ℕ} (_he : 1 ≤ e) (hz : 1 ≤ z) :
    (((Finset.Icc 1 t).filter (fun q => q.Prime ∧ q % (2 * e) = 1)).card : ℝ) ≤
      (z : ℝ) + ((t / (2 * e) : ℕ) : ℝ) / GSum z e + (z : ℝ) ^ 2 := by
  set X := t / (2 * e)
  set P := (Finset.Icc 1 t).filter (fun q => q.Prime ∧ q % (2 * e) = 1)
  have hsplit : P.card ≤ z + ((Finset.Icc 1 X).filter (fun m =>
      ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1)).card := by
    set Psmall := P.filter (fun q => q ≤ z)
    set Pbig := P.filter (fun q => z < q)
    have hpart : P.card = Psmall.card + Pbig.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; simp only [Psmall, Pbig, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hq
          by_cases h : q ≤ z
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr ⟨hq, by omega⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Psmall, Pbig, Finset.mem_filter] at h1 h2; omega
    rw [hpart]
    refine Nat.add_le_add ?_ ?_
    · have hsub : Psmall ⊆ Finset.Icc 1 z := by
        intro q hq; simp only [Psmall, P, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨hq.1.1.1, hq.2⟩
      calc Psmall.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
        _ = z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    · have hinj : Set.InjOn (fun q => q / (2 * e)) (Pbig : Set ℕ) := by
        intro q₁ h1 q₂ h2 heq
        simp only [Finset.mem_coe, Pbig, P, Finset.mem_filter] at h1 h2
        dsimp only at heq
        have d1 := Nat.div_add_mod q₁ (2 * e)
        have d2 := Nat.div_add_mod q₂ (2 * e)
        rw [h1.1.2.2] at d1; rw [h2.1.2.2] at d2
        rw [heq] at d1; linarith
      have hsub : Pbig.image (fun q => q / (2 * e)) ⊆
          (Finset.Icc 1 X).filter (fun m => ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1) := by
        intro m hm
        simp only [Finset.mem_image, Pbig, P, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨q, ⟨⟨⟨_, hqt⟩, hqp, hqmod⟩, hqz⟩, rfl⟩ := hm
        have hqeq : 2 * e * (q / (2 * e)) + 1 = q := by
          have := Nat.div_add_mod q (2 * e); rw [hqmod] at this; exact this
        have hm1 : 1 ≤ q / (2 * e) := by
          rcases Nat.eq_zero_or_pos (q / (2 * e)) with h0 | hp
          · rw [h0, mul_zero, zero_add] at hqeq
            exact (hqp.ne_one hqeq.symm).elim
          · exact hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hqt⟩, ?_⟩
        intro d hd hdiv
        rw [hqeq] at hdiv
        have hdz : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        rcases hqp.eq_one_or_self_of_dvd d hdiv with h1 | hself
        · exact h1
        · omega
      calc Pbig.card = (Pbig.image (fun q => q / (2 * e))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hsieve : (((Finset.Icc 1 X).filter (fun m =>
      ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1)).card : ℝ) ≤
      (X : ℝ) / GSum z e + (z : ℝ) ^ 2 := by
    have h1 : (((Finset.Icc 1 X).filter (fun m =>
        ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1)).card : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 X,
          (∑ d ∈ (ESet z e).filter (fun d => d ∣ 2 * e * m + 1), selbergLam z e d) ^ 2 := by
      have hcard : (((Finset.Icc 1 X).filter (fun m =>
          ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1)).card : ℝ) =
          ∑ m ∈ Finset.Icc 1 X, if (∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1) then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hall
      · have hfilt : (ESet z e).filter (fun d => d ∣ 2 * e * m + 1) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hdvd⟩; exact hall d hd hdvd
          · rintro rfl; exact ⟨one_mem_ESet hz, one_dvd _⟩
        rw [hfilt, Finset.sum_singleton, selbergLam_one hz, one_pow]
      · exact sq_nonneg _
    have h2 : ∑ m ∈ Finset.Icc 1 X,
          (∑ d ∈ (ESet z e).filter (fun d => d ∣ 2 * e * m + 1), selbergLam z e d) ^ 2 =
        ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, selbergLam z e d₁ * selbergLam z e d₂ *
          (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) := by
      have hexp : ∀ m ∈ Finset.Icc 1 X,
          (∑ d ∈ (ESet z e).filter (fun d => d ∣ 2 * e * m + 1), selbergLam z e d) ^ 2 =
          ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
            if Nat.lcm d₁ d₂ ∣ 2 * e * m + 1 then selbergLam z e d₁ * selbergLam z e d₂ else 0 := by
        intro m _
        rw [sq, Finset.sum_mul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        split_ifs with h1
        · rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h2 : d₂ ∣ 2 * e * m + 1
          · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
          · rw [if_neg h2, if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl))]
        · symm
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          rw [if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl))]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, selbergLam z e d₁ * selbergLam z e d₂ *
          (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) ≤
        (X : ℝ) * (∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e,
          selbergLam z e d₁ * selbergLam z e d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, |selbergLam z e d₁ * selbergLam z e d₂| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d₁ hd₁ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d₂ hd₂ => ?_
      have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
      have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      have hcop1 : Nat.Coprime d₁ (2 * e) := (Finset.mem_filter.mp hd₁).2.2
      have hcop2 : Nat.Coprime d₂ (2 * e) := (Finset.mem_filter.mp hd₂).2.2
      have hcop_lcm : Nat.Coprime (Nat.lcm d₁ d₂) (2 * e) :=
        Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂) (hcop1.mul_left hcop2)
      have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd1_pos hd2_pos
      have hcard_le := card_coprime_mod_ap X (Nat.lcm d₁ d₂) e hcop_lcm hlcm_pos
      have hcard_r : (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) ≤
          (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) + 1 := by
        have h1 : (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) ≤
            ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        have h2 : ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hlcm_pos)]
          exact_mod_cast Nat.div_mul_le_self X (Nat.lcm d₁ d₂)
        linarith
      have hcard_ge : (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) - 1 ≤
          (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) := by
        -- Wait: we only need |card - X/D| <= 1, i.e., card >= X/D - 1!
        -- Prove card >= X / D (even stronger? No, card >= X / D - 1 because every block of D has 1 solution!).
        -- Actually, let's prove `X / D ≤ card + 1`!
        have hD_pos : 0 < Nat.lcm d₁ d₂ := hlcm_pos
        have : NeZero (Nat.lcm d₁ d₂) := ⟨hD_pos.ne'⟩
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (2 * e) (Nat.lcm d₁ d₂)).mpr hcop_lcm.symm
        let r := ((-u⁻¹ : (ZMod (Nat.lcm d₁ d₂))ˣ) : ZMod (Nat.lcm d₁ d₂)).val
        have hr_lt : r < Nat.lcm d₁ d₂ := ZMod.val_lt _
        have hr_dvd : ∀ q : ℕ, Nat.lcm d₁ d₂ ∣ 2 * e * (q * Nat.lcm d₁ d₂ + r) + 1 := by
          intro q
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast at hu ⊢
          rw [ZMod.natCast_self, mul_zero, zero_add, ← hu]
          have hr_cast : (r : ZMod (Nat.lcm d₁ d₂)) = -((u⁻¹ : (ZMod (Nat.lcm d₁ d₂))ˣ) : ZMod (Nat.lcm d₁ d₂)) := by
            simp [r]
          rw [hr_cast]
          simp
        by_cases hX0 : X / Nat.lcm d₁ d₂ = 0
        · have hlt : X < Nat.lcm d₁ d₂ := (Nat.div_eq_zero_iff_lt hD_pos).mp hX0
          have hdiv_lt : (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hD_pos)]; exact_mod_cast hlt.le
          have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) :=
            Nat.cast_nonneg _
          linarith
        · have hinj : Function.Injective (fun q => q * Nat.lcm d₁ d₂ + r) := by
            intro a b hab
            dsimp only at hab
            have : a * Nat.lcm d₁ d₂ = b * Nat.lcm d₁ d₂ := by omega
            exact Nat.eq_of_mul_eq_mul_right hD_pos this
          by_cases hr0 : r = 0
          · have hsub0 : (Finset.Icc 1 (X / Nat.lcm d₁ d₂)).image (fun q => q * Nat.lcm d₁ d₂ + r) ⊆
                (Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1) := by
              intro m hm
              simp only [Finset.mem_image, Finset.mem_Icc] at hm
              obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, hr_dvd q⟩
              rw [hr0, add_zero]
              exact le_trans (Nat.mul_le_mul_right _ hq2) (Nat.div_mul_le_self X (Nat.lcm d₁ d₂))
            have hge0 : X / Nat.lcm d₁ d₂ ≤
                ((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card := by
              calc X / Nat.lcm d₁ d₂
                  = (Finset.Icc 1 (X / Nat.lcm d₁ d₂)).card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
                _ = ((Finset.Icc 1 (X / Nat.lcm d₁ d₂)).image (fun q => q * Nat.lcm d₁ d₂ + r)).card :=
                    (Finset.card_image_of_injective _ hinj).symm
                _ ≤ _ := Finset.card_le_card hsub0
            have hdiv_ge : (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) - 1 ≤ ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hD_pos)]
              have hlt : X < Nat.lcm d₁ d₂ * (X / Nat.lcm d₁ d₂ + 1) := by
                have := Nat.div_add_mod X (Nat.lcm d₁ d₂)
                have := Nat.mod_lt X hD_pos
                nlinarith
              have : (X : ℝ) < (Nat.lcm d₁ d₂ : ℝ) * (((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
              linarith
            have hge0r : ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
                (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) := by
              exact_mod_cast hge0
            linarith
          · have hsub1 : (Finset.range (X / Nat.lcm d₁ d₂)).image (fun q => q * Nat.lcm d₁ d₂ + r) ⊆
                (Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1) := by
              intro m hm
              simp only [Finset.mem_image, Finset.mem_range] at hm
              obtain ⟨q, hq, rfl⟩ := hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hr_dvd q⟩
              have h1 : (q + 1) * Nat.lcm d₁ d₂ ≤ X :=
                le_trans (Nat.mul_le_mul_right _ hq) (Nat.div_mul_le_self X (Nat.lcm d₁ d₂))
              nlinarith
            have hge1 : X / Nat.lcm d₁ d₂ ≤
                ((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card := by
              calc X / Nat.lcm d₁ d₂
                  = (Finset.range (X / Nat.lcm d₁ d₂)).card := (Finset.card_range _).symm
                _ = ((Finset.range (X / Nat.lcm d₁ d₂)).image (fun q => q * Nat.lcm d₁ d₂ + r)).card :=
                    (Finset.card_image_of_injective _ hinj).symm
                _ ≤ _ := Finset.card_le_card hsub1
            have hdiv_ge : (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ) - 1 ≤ ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hD_pos)]
              have hlt : X < Nat.lcm d₁ d₂ * (X / Nat.lcm d₁ d₂ + 1) := by
                have := Nat.div_add_mod X (Nat.lcm d₁ d₂)
                have := Nat.mod_lt X hD_pos
                nlinarith
              have : (X : ℝ) < (Nat.lcm d₁ d₂ : ℝ) * (((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
              linarith
            have hge1r : ((X / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
                (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ) := by
              exact_mod_cast hge1
            linarith
      set L := selbergLam z e d₁ * selbergLam z e d₂
      set C := (((Finset.Icc 1 X).filter (fun m => Nat.lcm d₁ d₂ ∣ 2 * e * m + 1)).card : ℝ)
      have hdiff : |C - (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hbd : L * (C - (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤ |L| := by
        calc L * (C - (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
            ≤ |L * (C - (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| := le_abs_self _
          _ = |L| * |C - (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| := abs_mul _ _
          _ ≤ |L| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = |L| := mul_one _
      have heq : (X : ℝ) * (L / (Nat.lcm d₁ d₂ : ℝ)) = L * ((X : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      linarith
    have h4 : ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, |selbergLam z e d₁ * selbergLam z e d₂| ≤ (z : ℝ) ^ 2 := by
      have hcard : ((ESet z e).card : ℝ) ≤ (z : ℝ) := by
        have hle : (ESet z e).card ≤ z := by
          calc (ESet z e).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact_mod_cast hle
      calc ∑ d₁ ∈ ESet z e, ∑ d₂ ∈ ESet z e, |selbergLam z e d₁ * selbergLam z e d₂|
          ≤ ∑ _d₁ ∈ ESet z e, ∑ _d₂ ∈ ESet z e, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
            rw [abs_mul]
            exact mul_le_one₀ (selbergLam_abs_le_one hz) (abs_nonneg _) (selbergLam_abs_le_one hz)
        _ = ((ESet z e).card : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
        _ ≤ (z : ℝ) ^ 2 := by nlinarith
    rw [h2] at h1
    rw [selberg_quad_form hz] at h3
    have hmul : (X : ℝ) * (1 / GSum z e) = (X : ℝ) / GSum z e := by ring
    linarith
  have hsplit_r : (P.card : ℝ) ≤ (z : ℝ) +
      (((Finset.Icc 1 X).filter (fun m => ∀ d ∈ ESet z e, d ∣ 2 * e * m + 1 → d = 1)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-! #### 4. Lower Bound on `GSum z e`: `GSum z e ≥ ((e - 1)/(2e)) * Real.log z - 1 / 2` -/

lemma inv_totient_ge_sum_rad {d z : ℕ} (hsq : Squarefree d) (hd : 1 ≤ d) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = d.primeFactors), (1 : ℝ) / (k : ℝ) ≤
      (1 : ℝ) / (Nat.totient d : ℝ) := by
  -- Proof by strong induction on `d` (peeling off prime factors of `d`)!
  induction d using Nat.strong_induction_on generalizing z with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have hsub : (Finset.Icc 1 z).filter (fun k => k.primeFactors = (1 : ℕ).primeFactors) ⊆ {1} := by
        intro k hk
        obtain ⟨hkI, hpf⟩ := Finset.mem_filter.mp hk
        rw [Nat.primeFactors_one] at hpf
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
        by_contra hne
        obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (Finset.mem_singleton.not.mp hne)
        have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
        rw [hpf] at hmem; exact Finset.notMem_empty p hmem
      calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = (1 : ℕ).primeFactors), (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 1 / (Nat.totient 1 : ℝ) := by simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨m, rfl⟩ := hpd
      have hcop : Nat.Coprime p m := coprime_of_squarefree_mul hsq
      have hsq_m : Squarefree m := hsq.of_mul_right
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hsq_m.ne_zero
      have hm_lt : m < p * m := by nlinarith [hp.two_le]
      have hpf_pm : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors]
        ext x; simp
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        have hpm := Nat.dvd_of_mem_primeFactors hmem
        exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl p) hpm)
      -- Partition `k ∈ Icc 1 z` with `k.primeFactors = (p*m).primeFactors` by `a = padicValNat p k ≥ 1`!
      set S := (Finset.Icc 1 z).filter (fun k => k.primeFactors = (p * m).primeFactors)
      have hS_split : ∑ k ∈ S, (1 : ℝ) / (k : ℝ) ≤
          ∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) *
            ∑ j ∈ (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors),
              (1 : ℝ) / (j : ℝ) := by
        have hpart : ∀ k ∈ S, ∃ a ∈ Finset.Icc 1 (Nat.log p z), ∃ j ∈
            (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors), k = p ^ a * j := by
          intro k hk
          obtain ⟨hkI, hpf⟩ := Finset.mem_filter.mp hk
          have hk_pos : 0 < k := (Finset.mem_Icc.mp hkI).1
          have hk_le : k ≤ z := (Finset.mem_Icc.mp hkI).2
          have : Fact p.Prime := ⟨hp⟩
          have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (by rw [hpf, hpf_pm]; exact Finset.mem_insert_self _ _)
          set a := padicValNat p k
          have ha1 : 1 ≤ a := one_le_padicValNat_of_dvd hk_pos.ne' hpk
          have hpa_dvd : p ^ a ∣ k := pow_padicValNat_dvd
          have ha_le : a ≤ Nat.log p z :=
            Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hk_pos hpa_dvd).trans hk_le)
          obtain ⟨j, hj⟩ := hpa_dvd
          have hj_pos : 0 < j := by
            rcases Nat.eq_zero_or_pos j with rfl | h
            · simp at hj; omega
            · exact h
          have hp_nd_j : ¬ p ∣ j := by
            intro hpj
            have hle := (padicValNat_dvd_iff_le hk_pos.ne').mp
              (by rw [hj, pow_succ]; exact mul_dvd_mul_left _ hpj)
            omega
          have hpf_j : j.primeFactors = m.primeFactors := by
            have h1 : k.primeFactors = insert p j.primeFactors := by
              rw [hj, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hj_pos.ne',
                Nat.primeFactors_pow p (by omega), hp.primeFactors]
              ext x; simp
            rw [h1, hpf_pm] at hpf
            ext x
            by_cases hxp : x = p
            · subst hxp
              have hnotj : x ∉ j.primeFactors := fun h => hp_nd_j (Nat.dvd_of_mem_primeFactors h)
              simp [hnotj, hp_not_m]
            · have := Finset.ext_iff.mp hpf x
              simpa [hxp] using this
          refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha_le⟩, j, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj_pos, (Nat.le_div_iff_mul_le (pow_pos hp.pos a)).mpr (by linarith)⟩, hpf_j⟩, hj⟩
        have hrhs : ∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) *
              ∑ j ∈ (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors),
                (1 : ℝ) / (j : ℝ) =
            ∑ s ∈ (Finset.Icc 1 (Nat.log p z)).sigma (fun a =>
              (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors)),
              (1 : ℝ) / ((p ^ s.1 * s.2 : ℕ) : ℝ) := by
          have h1 : ∀ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) *
                ∑ j ∈ (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors),
                  (1 : ℝ) / (j : ℝ) =
              ∑ j ∈ (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors),
                (1 : ℝ) / ((p ^ a * j : ℕ) : ℝ) := by
            intro a _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
        rw [hrhs]
        set T := (Finset.Icc 1 (Nat.log p z)).sigma (fun a =>
          (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors))
        have hinj : Set.InjOn (fun s : Σ _a : ℕ, ℕ => p ^ s.1 * s.2) (T : Set (Σ _a : ℕ, ℕ)) := by
          intro s₁ h₁ s₂ h₂ heq
          simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h₁ h₂
          dsimp only at heq
          have : Fact p.Prime := ⟨hp⟩
          have hnd1 : ¬ p ∣ s₁.2 := fun h => hp_not_m (by rw [← h₁.2.2]; exact Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
          have hnd2 : ¬ p ∣ s₂.2 := fun h => hp_not_m (by rw [← h₂.2.2]; exact Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
          have hv1 : padicValNat p (p ^ s₁.1 * s₁.2) = s₁.1 := by
            rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by omega),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd1, add_zero]
          have hv2 : padicValNat p (p ^ s₂.1 * s₂.2) = s₂.1 := by
            rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by omega),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd2, add_zero]
          have ha_eq : s₁.1 = s₂.1 := by rw [← hv1, ← hv2, heq]
          have hj_eq : s₁.2 = s₂.2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s₁.1) (by rwa [← ha_eq] at heq)
          cases s₁; cases s₂; simp only at ha_eq hj_eq; subst ha_eq; subst hj_eq; rfl
        have hsub : S ⊆ T.image (fun s : Σ _a : ℕ, ℕ => p ^ s.1 * s.2) := by
          intro k hk
          obtain ⟨a, ha, j, hj, rfl⟩ := hpart k hk
          exact Finset.mem_image.mpr ⟨⟨a, j⟩, Finset.mem_sigma.mpr ⟨ha, hj⟩, rfl⟩
        calc ∑ k ∈ S, (1 : ℝ) / (k : ℝ)
            ≤ ∑ k ∈ T.image (fun s : Σ _a : ℕ, ℕ => p ^ s.1 * s.2), (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ s ∈ T, (1 : ℝ) / ((p ^ s.1 * s.2 : ℕ) : ℝ) :=
              Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj
      have hgeom : ∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) ≤
          (1 : ℝ) / (Nat.totient p : ℝ) := by
        rw [Nat.totient_prime hp]
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hp_ne0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        rw [hsub]
        have hval : ∀ D : ℕ, ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ a =
            (1 - (1 : ℝ) / (p : ℝ) ^ D) / ((p : ℝ) - 1) := by
          intro D
          induction D with
          | zero => simp
          | succ k ihk =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ihk]
            have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
        rw [hval]
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) ^ Nat.log p z := by positivity
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      calc ∑ k ∈ S, (1 : ℝ) / (k : ℝ)
          ≤ ∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) *
              ∑ j ∈ (Finset.Icc 1 (z / p ^ a)).filter (fun j => j.primeFactors = m.primeFactors),
                (1 : ℝ) / (j : ℝ) := hS_split
        _ ≤ ∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a) *
              ((1 : ℝ) / (Nat.totient m : ℝ)) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (ih m hm_lt hsq_m hm_pos (z := z / p ^ a)) (by positivity)
        _ = (∑ a ∈ Finset.Icc 1 (Nat.log p z), (1 : ℝ) / ((p : ℝ) ^ a)) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((1 : ℝ) / (Nat.totient p : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = (1 : ℝ) / (Nat.totient (p * m) : ℝ) := by
            rw [Nat.totient_mul hcop, Nat.cast_mul]; ring

lemma GSum_ge_sum_coprime (z e : ℕ) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) ≤ GSum z e := by
  let rad : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors, p
  have hrad_mem : ∀ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e)), rad k ∈ ESet z e := by
    intro k hk
    obtain ⟨hkI, hcop⟩ := Finset.mem_filter.mp hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hkI).1
    have hk_le : k ≤ z := (Finset.mem_Icc.mp hkI).2
    have hrad_dvd : rad k ∣ k := Nat.prod_primeFactors_dvd k
    have hrad_pos : 0 < rad k := Nat.pos_of_dvd_of_pos hrad_dvd hk_pos
    have hrad_sq : Squarefree (rad k) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hp_mem : p ∈ k.primeFactors := by
        have hpk : p ∣ k := dvd_trans (dvd_trans (dvd_mul_left p p) hpp) hrad_dvd
        exact Nat.mem_primeFactors.mpr ⟨hp, hpk, hk_pos.ne'⟩
      have hmul : rad k = p * ∏ q ∈ k.primeFactors.erase p, q :=
        (Finset.mul_prod_erase k.primeFactors id hp_mem).symm
      rw [hmul] at hpp
      have hp_dvd_rest : p ∣ ∏ q ∈ k.primeFactors.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
      obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_rest
      have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_mem).1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
      exact hq_ne ((hqp.dvd_iff_eq hp.ne_one).mp hq_dvd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, (Nat.le_of_dvd hk_pos hrad_dvd).trans hk_le⟩,
      hrad_sq, Nat.Coprime.coprime_dvd_left hrad_dvd hcop⟩
  have hrad_pf : ∀ k : ℕ, 1 ≤ k → (rad k).primeFactors = k.primeFactors := by
    intro k _
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, _⟩
      obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hpd
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hpeq : q = p := (hq_pr.dvd_iff_eq hp.ne_one).mp hqp
      subst hpeq
      exact Nat.mem_primeFactors.mp hq
    · intro hp_mem
      have hpr : p.Prime := hp_mem.1
      have hrad_ne0 : rad k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
      exact ⟨hpr, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr hp_mem), hrad_ne0⟩
  have hfiber : ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) =
      ∑ d ∈ ESet z e,
        ∑ k ∈ ((Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e))).filter (fun k => rad k = d),
          (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to hrad_mem]
  rw [hfiber]
  unfold GSum
  refine Finset.sum_le_sum fun d hd => ?_
  have hsq := (Finset.mem_filter.mp hd).2.1
  have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hsub : ((Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e))).filter (fun k => rad k = d) ⊆
      (Finset.Icc 1 z).filter (fun k => k.primeFactors = d.primeFactors) := by
    intro k hk
    obtain ⟨hk1, hrad_eq⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkI, _⟩ := Finset.mem_filter.mp hk1
    refine Finset.mem_filter.mpr ⟨hkI, ?_⟩
    rw [← hrad_eq, hrad_pf k (Finset.mem_Icc.mp hkI).1]
  calc ∑ k ∈ ((Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e))).filter (fun k => rad k = d),
          (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = d.primeFactors), (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 : ℝ) / (Nat.totient d : ℝ) := inv_totient_ge_sum_rad hsq hd1

lemma GSum_lower_bound {e z : ℕ} (he : e.Prime) (h11 : 11 ≤ e) (hz : 2 * e ≤ z) :
    ((e - 1 : ℝ) / (2 * (e : ℝ))) * Real.log (z : ℝ) - 1 / 2 ≤ GSum z e := by
  refine le_trans ?_ (GSum_ge_sum_coprime z e)
  set B := z / (2 * e)
  have hB1 : 1 ≤ B := Nat.div_pos hz (by omega)
  have he_odd : e % 2 = 1 := by
    obtain ⟨k, hk⟩ := he.odd_of_ne_two (by omega); omega
  have hcop2e : Nat.Coprime 2 e := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  -- Block 0: `1 ≤ k ≤ 2e`, coprime to `2e`
  have hblk0 : Real.log ((2 * e + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) * (1 + Real.log (e : ℝ)) - 1 / (e : ℝ) ≤
      ∑ k ∈ (Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) := by
    have hsplit_all : ∑ k ∈ Finset.Icc 1 (2 * e), (1 : ℝ) / (k : ℝ) =
        ∑ k ∈ (Finset.Icc 1 (2 * e)).filter (fun k => 2 ∣ k), (1 : ℝ) / (k : ℝ) +
        ∑ k ∈ (Finset.Icc 1 (2 * e)).filter (fun k => ¬ 2 ∣ k), (1 : ℝ) / (k : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have heven : ∑ k ∈ (Finset.Icc 1 (2 * e)).filter (fun k => 2 ∣ k), (1 : ℝ) / (k : ℝ) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 e, (1 : ℝ) / (j : ℝ) := by
      have hbij : (Finset.Icc 1 (2 * e)).filter (fun k => 2 ∣ k) =
          (Finset.Icc 1 e).image (fun j => 2 * j) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hk2⟩, ⟨j, rfl⟩⟩; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hodd_split : (Finset.Icc 1 (2 * e)).filter (fun k => ¬ 2 ∣ k) =
        insert e ((Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hnd2⟩
        by_cases hke : k = e
        · exact Or.inl hke
        · right
          refine ⟨⟨hk1, hk2⟩, Nat.Coprime.mul_right ?_ ?_⟩
          · exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
          · refine (he.coprime_iff_not_dvd.mpr ?_).symm
            intro hek
            obtain ⟨t, rfl⟩ := hek
            have ht : t = 1 ∨ t = 2 := by
              have ht1 : 1 ≤ t := by
                rcases Nat.eq_zero_or_pos t with rfl | h
                · simp at hk1
                · exact h
              have ht2 : t ≤ 2 := by nlinarith
              omega
            rcases ht with rfl | rfl
            · exact hke (by ring)
            · exact hnd2 ⟨e, by ring⟩
      · rintro (rfl | ⟨⟨hk1, hk2⟩, hcop⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · refine ⟨⟨hk1, hk2⟩, ?_⟩
          intro h2k
          have h1 : 2 ∣ 1 := by
            rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2k (dvd_mul_right 2 e)
          omega
    have he_not_mem : e ∉ (Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e)) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      intro ⟨_, hcop⟩
      have h1 : e ∣ 1 := by
        rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl e) (dvd_mul_left e 2)
      have := Nat.le_of_dvd one_pos h1; omega
    rw [hodd_split, Finset.sum_insert he_not_mem] at hsplit_all
    have hH2e := harmonic_ge_log_succ (2 * e)
    have hHe := harmonic_le_one_add_log' e he.one_le
    linarith
  -- Blocks `b = 1 .. B - 1`: `2*e*b + 1 ≤ k ≤ 2*e*(b+1)`
  have hblks : ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (2 : ℝ)) ≤
      ∑ k ∈ (Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) := by
    have hcard_blk : ∀ b : ℕ, ((Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter
        (fun k => Nat.Coprime k (2 * e))).card = e - 1 := by
      intro b
      have hbij : (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e)) =
          ((Finset.Icc 1 (2 * e)).filter (fun r => Nat.Coprime r (2 * e))).image (fun r => 2 * e * b + r) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hk2⟩, hcop⟩
          have hk2' : 2 * e * (b + 1) = 2 * e * b + 2 * e := by ring
          refine ⟨k - 2 * e * b, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have hadd : k = (k - 2 * e * b) + 2 * e * b := by omega
          rw [hadd] at hcop
          simpa [Nat.coprime_add_mul_right_left] using hcop
        · rintro ⟨r, ⟨⟨hr1, hr2⟩, hcop⟩, rfl⟩
          refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          rw [add_comm]
          simpa [Nat.coprime_add_mul_right_left] using hcop
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      have htot : ((Finset.Icc 1 (2 * e)).filter (fun r => Nat.Coprime r (2 * e))).card = Nat.totient (2 * e) := by
        rw [Nat.totient_eq_card_coprime]
        have hEq : (Finset.Icc 1 (2 * e)).filter (fun r => Nat.Coprime r (2 * e)) =
            (Finset.range (2 * e)).filter (fun r => Nat.Coprime (2 * e) r) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          constructor
          · rintro ⟨⟨hr1, hr2⟩, hcop⟩
            have hlt : r < 2 * e := by
              by_contra! hge
              have rEq : r = 2 * e := by omega
              subst rEq
              have : 2 * e ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) (dvd_refl _)
              have := Nat.le_of_dvd one_pos this; omega
            exact ⟨hlt, hcop.symm⟩
          · rintro ⟨hlt, hcop⟩
            have hr1 : 1 ≤ r := by
              by_contra! h0
              have rEq : r = 0 := by omega
              subst rEq
              simp [Nat.coprime_zero_right] at hcop
            exact ⟨⟨hr1, hlt.le⟩, hcop.symm⟩
        rw [hEq]
      rw [htot, Nat.totient_mul hcop2e, Nat.totient_prime Nat.prime_two, Nat.totient_prime he]
      simp
    have hdisj_blks : Set.PairwiseDisjoint (Finset.Icc 1 (B - 1) : Set ℕ)
        (fun b => (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e))) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hsub_blks : (Finset.Icc 1 (B - 1)).biUnion (fun b =>
        (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e))) ⊆
        (Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e)) := by
      intro k hk
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨b, ⟨hb1, hb2⟩, ⟨hk1, hk2⟩, hcop⟩ := hk
      have hb_le : 2 * e * (b + 1) ≤ z := by
        have h1 : b + 1 ≤ B := by omega
        calc 2 * e * (b + 1) ≤ 2 * e * B := Nat.mul_le_mul_left _ h1
          _ ≤ z := Nat.mul_div_le z (2 * e)
      exact ⟨⟨by nlinarith, hk2.trans hb_le⟩, hcop⟩
    have hsum_ge : ∑ b ∈ Finset.Icc 1 (B - 1), ((e - 1 : ℝ) / (2 * (e : ℝ))) * (1 / ((b + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ (Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) := by
      calc ∑ b ∈ Finset.Icc 1 (B - 1), ((e - 1 : ℝ) / (2 * (e : ℝ))) * (1 / ((b + 1 : ℕ) : ℝ))
          ≤ ∑ b ∈ Finset.Icc 1 (B - 1),
              ∑ k ∈ (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e)),
                (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hterm : ∀ k ∈ (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e)),
                (1 : ℝ) / ((2 * e * (b + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
              intro k hk
              have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
              have hk2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
              exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hk2)
            calc ((e - 1 : ℝ) / (2 * (e : ℝ))) * (1 / ((b + 1 : ℕ) : ℝ))
                = ((e - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((2 * e * (b + 1) : ℕ) : ℝ)) := by
                  rw [Nat.cast_sub he.one_le, Nat.cast_one]; push_cast; field_simp
              _ = ∑ _k ∈ (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e)),
                    (1 : ℝ) / ((2 * e * (b + 1) : ℕ) : ℝ) := by
                  rw [Finset.sum_const, hcard_blk b, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum hterm
        _ = ∑ k ∈ (Finset.Icc 1 (B - 1)).biUnion (fun b =>
              (Finset.Icc (2 * e * b + 1) (2 * e * (b + 1))).filter (fun k => Nat.Coprime k (2 * e))),
              (1 : ℝ) / (k : ℝ) := (Finset.sum_biUnion hdisj_blks).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_blks fun _ _ _ => by positivity
    rw [← Finset.mul_sum] at hsum_ge
    have hshift : ∑ b ∈ Finset.Icc 1 (B - 1), (1 : ℝ) / ((b + 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 2 B, (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_nbij (fun b => b + 1) ?_ ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    rw [hshift] at hsum_ge
    have hharm := harmonic_sub_ge_log (a := 1) (b := B) (le_refl 1) hB1
    have hcoeff_nn : 0 ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) := by
      have : (1 : ℝ) ≤ e := by exact_mod_cast he.one_le
      exact div_nonneg (by linarith) (by positivity)
    calc ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (2 : ℝ))
        ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) * ∑ m ∈ Finset.Icc 2 B, (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa using hharm) hcoeff_nn
      _ ≤ _ := hsum_ge
  -- Combine block 0 and blocks 1..B-1
  have hsplit_z : ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) =
      ∑ k ∈ (Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) +
      ∑ k ∈ (Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e)), (1 : ℝ) / (k : ℝ) := by
    have hu : (Finset.Icc 1 z).filter (fun k => Nat.Coprime k (2 * e)) =
        (Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e)) ∪
        (Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hd : Disjoint ((Finset.Icc 1 (2 * e)).filter (fun k => Nat.Coprime k (2 * e)))
        ((Finset.Icc (2 * e + 1) z).filter (fun k => Nat.Coprime k (2 * e))) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  rw [hsplit_z]
  have hlog_B : Real.log (z : ℝ) - Real.log (2 : ℝ) - Real.log (e : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) := by
    have hlt : z < (2 * e) * (B + 1) := by
      have hdm := Nat.div_add_mod z (2 * e)
      have hml := Nat.mod_lt z (by omega : 0 < 2 * e)
      dsimp only [B]
      nlinarith
    have hltr : (z : ℝ) ≤ (2 : ℝ) * (e : ℝ) * ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hltr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
    linarith
  have hlog_2e : Real.log (2 : ℝ) + Real.log (e : ℝ) ≤ Real.log ((2 * e + 1 : ℕ) : ℝ) := by
    have hle : (2 : ℝ) * (e : ℝ) ≤ ((2 * e + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := Real.log_le_log (by positivity) hle
    rwa [Real.log_mul (by positivity) (by positivity)] at h1
  have hlog_e_ge : (2 : ℝ) ≤ Real.log (e : ℝ) := by
    have h1 : (8 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (show 8 ≤ e by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h2
    norm_num at h2
    linarith [Real.log_two_gt_d9]
  have hlog2_pos : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he.pos
  have hcoeff_nn : 0 ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he.one_le
    exact div_nonneg (by linarith) (by positivity)
  have hblk_comb : ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log (z : ℝ) - 2 * Real.log 2 - Real.log (e : ℝ)) ≤
      ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log ((B + 1 : ℕ) : ℝ) - Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
  have hrem : (0 : ℝ) ≤ (Real.log (e : ℝ) + 2 * Real.log 2 - 2) / (2 * (e : ℝ)) := by
    exact div_nonneg (by linarith) (by positivity)
  have halg : Real.log 2 + Real.log (e : ℝ) - 1 / 2 * (1 + Real.log (e : ℝ)) - 1 / (e : ℝ) +
      (e - 1 : ℝ) / (2 * (e : ℝ)) * (Real.log (z : ℝ) - 2 * Real.log 2 - Real.log (e : ℝ)) =
      (e - 1 : ℝ) / (2 * (e : ℝ)) * Real.log (z : ℝ) - 1 / 2 +
      (Real.log (e : ℝ) + 2 * Real.log 2 - 2) / (2 * (e : ℝ)) := by
    field_simp; ring
  linarith

/-! #### 5. Clean `π(t; 2e, 1)` Bound for `t ≥ (2e) ^ 4` -/

lemma selberg_pi_ap_bound {e t : ℕ} (he : e.Prime) (h11 : 11 ≤ e) (ht : (2 * e) ^ 4 ≤ t) :
    (((Finset.Icc 1 t).filter (fun q => q.Prime ∧ q % (2 * e) = 1)).card : ℝ) ≤
      (t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) +
      2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) := by
  set X := t / (2 * e)
  have h2e_pos : 0 < 2 * e := by omega
  have h2e_ge22 : 22 ≤ 2 * e := by omega
  have hX_ge : (2 * e) ^ 3 ≤ X := by
    refine (Nat.le_div_iff_mul_le h2e_pos).mpr ?_
    calc (2 * e) ^ 3 * (2 * e) = (2 * e) ^ 4 := by ring
      _ ≤ t := ht
  have hX_ge_num : 10648 ≤ X := by
    calc 10648 = 22 ^ 3 := by decide
      _ ≤ (2 * e) ^ 3 := Nat.pow_le_pow_left h2e_ge22 3
      _ ≤ X := hX_ge
  let z := Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 5))
  have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h2er_pos : (0 : ℝ) < 2 * (e : ℝ) := by exact_mod_cast h2e_pos
  have h2er_ge22 : (22 : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast h2e_ge22
  have hz_rpow_ge : (2 * (e : ℝ)) + 1 ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 : ((2 * (e : ℝ)) ^ (3 : ℝ)) ≤ (X : ℝ) := by
      have hcast : ((2 * (e : ℝ)) ^ (3 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX_ge
      rwa [← Real.rpow_natCast] at hcast
    have h2 : ((2 * (e : ℝ)) ^ (3 : ℝ)) ^ ((2 : ℝ) / 5) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul h2er_pos.le] at h2
    have h3 : (2 * (e : ℝ)) ^ ((6 : ℝ) / 5) = (2 * (e : ℝ)) * (2 * (e : ℝ)) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_one_add' h2er_pos.le (by norm_num)]; norm_num
    have hpow5 : (185 : ℝ) / 100 ≤ (2 * (e : ℝ)) ^ ((1 : ℝ) / 5) := by
      have h185 : ((185 : ℝ) / 100) ^ (5 : ℝ) ≤ 2 * (e : ℝ) := by
        have : ((185 : ℝ) / 100) ^ (5 : ℕ) ≤ 22 := by norm_num
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith
      have hle := Real.rpow_le_rpow (by positivity) h185 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_mul (by norm_num)] at hle
      norm_num at hle
      linarith
    have h65 : (3 : ℝ) * ((2 : ℝ) / 5) = (6 : ℝ) / 5 := by norm_num
    rw [h65, h3] at h2
    nlinarith
  have hz_ge_2e : 2 * e ≤ z := by
    have h1 : ((2 * e : ℕ) : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := by push_cast; linarith
    exact Nat.le_floor h1
  have hz_ge_40 : 40 ≤ z := by
    have h40 : (40 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 : ((40 : ℝ) ^ (5 : ℕ)) ≤ (X : ℝ) ^ (2 : ℕ) := by
        have hnat : 40 ^ 5 ≤ X ^ 2 := by
          calc 40 ^ 5 = 102400000 := by decide
            _ ≤ 10648 ^ 2 := by decide
            _ ≤ X ^ 2 := Nat.pow_le_pow_left hX_ge_num 2
        exact_mod_cast hnat
      have h1' : (40 : ℝ) ^ (5 : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        exact h1
      have h2 := Real.rpow_le_rpow (by positivity) h1' (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hXr_pos.le] at h2
      norm_num at h2
      exact h2
    exact Nat.le_floor h40
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hz_ge_sub : (X : ℝ) ^ ((2 : ℝ) / 5) - 1 ≤ (z : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ ((2 : ℝ) / 5)); linarith
  have hz_ratio : (39 : ℝ) / 40 * (X : ℝ) ^ ((2 : ℝ) / 5) ≤ (z : ℝ) := by
    have h40r : (40 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge_40
    linarith
  have hX_le : (X : ℝ) ≤ (t : ℝ) / (2 * (e : ℝ)) := by
    rw [le_div_iff₀ h2er_pos]; exact_mod_cast Nat.div_mul_le_self t (2 * e)
  have hX_ge_sub : (t : ℝ) / (2 * (e : ℝ)) - 1 ≤ (X : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ h2er_pos]
    have hlt : t < (2 * e) * (X + 1) := by
      have hdm := Nat.div_add_mod t (2 * e)
      have hml := Nat.mod_lt t h2e_pos
      dsimp only [X]
      nlinarith
    have : (t : ℝ) < 2 * (e : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hlt
    linarith
  have hX_ratio : (10647 : ℝ) / 10648 * ((t : ℝ) / (2 * (e : ℝ))) ≤ (X : ℝ) := by
    have hXr : (10648 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_num
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := lt_of_lt_of_le (pow_pos h2e_pos 4) ht
    exact_mod_cast this
  have hlog_z : (2 / 5 : ℝ) * (Real.log (t : ℝ) - Real.log (2 * (e : ℝ))) - 3 / 100 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz_ratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXr_pos] at h1
    have h2 := Real.log_le_log (by positivity) hX_ratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div ht_pos.ne' h2er_pos.ne'] at h2
    have hl39 : (-1 : ℝ) / 39 ≤ Real.log ((39 : ℝ) / 40) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 39 / 40)
      norm_num at this; linarith
    have hl10647 : (-1 : ℝ) / 10647 ≤ Real.log ((10647 : ℝ) / 10648) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10647 / 10648)
      norm_num at this; linarith
    linarith
  have hlog_2e_ge : (3 : ℝ) ≤ Real.log (2 * (e : ℝ)) := by
    have h1 := Real.log_le_log (by norm_num) h2er_ge22
    have h2 : (2 : ℝ) ^ (22 : ℕ) ≤ (22 : ℝ) ^ (5 : ℕ) := by norm_num
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3
    norm_num at h3
    linarith [Real.log_two_gt_d9]
  have hlog_t_ge : 4 * Real.log (2 * (e : ℝ)) ≤ Real.log (t : ℝ) := by
    have h1 : (2 * (e : ℝ)) ^ (4 : ℕ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have he1_pos : (0 : ℝ) < (e : ℝ) - 1 := by
    have : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
    linarith
  have hG_lb : ((e - 1 : ℝ) / (2 * (e : ℝ))) * ((1 / 5 : ℝ) * Real.log (t : ℝ)) ≤ GSum z e := by
    have hG := GSum_lower_bound he h11 hz_ge_2e
    have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
    have hhalf : (1 / 2 : ℝ) ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) * ((11 : ℝ) / 10) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hcoeff_nn : 0 ≤ (e - 1 : ℝ) / (2 * (e : ℝ)) := div_nonneg he1_pos.le (by positivity)
    have hlog_in : (1 / 5 : ℝ) * Real.log (t : ℝ) ≤ Real.log (z : ℝ) - (11 : ℝ) / 10 := by
      linarith
    calc ((e - 1 : ℝ) / (2 * (e : ℝ))) * ((1 / 5 : ℝ) * Real.log (t : ℝ))
        ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log (z : ℝ) - (11 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hlog_in hcoeff_nn
      _ ≤ ((e - 1 : ℝ) / (2 * (e : ℝ))) * Real.log (z : ℝ) - 1 / 2 := by
          have : ((e - 1 : ℝ) / (2 * (e : ℝ))) * (Real.log (z : ℝ) - (11 : ℝ) / 10) =
              ((e - 1 : ℝ) / (2 * (e : ℝ))) * Real.log (z : ℝ) - ((e - 1 : ℝ) / (2 * (e : ℝ))) * ((11 : ℝ) / 10) := by ring
          linarith
      _ ≤ GSum z e := hG
  have hsieve := selberg_sieve_ap (e := e) (t := t) (z := z) he.one_le (by omega)
  have hmain : (X : ℝ) / GSum z e ≤ (t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) := by
    have hlogt_pos : (0 : ℝ) < Real.log (t : ℝ) := by linarith
    have hden_pos : 0 < ((e - 1 : ℝ) / (2 * (e : ℝ))) * ((1 / 5 : ℝ) * Real.log (t : ℝ)) :=
      mul_pos (div_pos he1_pos (by positivity)) (by positivity)
    calc (X : ℝ) / GSum z e
        ≤ ((t : ℝ) / (2 * (e : ℝ))) / (((e - 1 : ℝ) / (2 * (e : ℝ))) * ((1 / 5 : ℝ) * Real.log (t : ℝ))) := by
          exact div_le_div₀ (by positivity) hX_le hden_pos hG_lb
      _ = (t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) := by
          have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he.pos
          field_simp
  have herr : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have hz2 : (z : ℝ) ^ 2 ≤ ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) := by
      have h1 : (z : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((2 : ℝ) / 5)) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [hz_le]
      rw [← Real.rpow_mul hXr_pos.le] at h1
      have h2 : (X : ℝ) ^ ((4 : ℝ) / 5) ≤ ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow hXr_pos.le hX_le (by norm_num)
      norm_num at h1
      linarith
    nlinarith
  linarith

/-! #### 6. Discrete Abel Summation and Closing All `e ≥ 11` -/

private lemma rpow_neg_eleven_tenths_sum {M n : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n) :
    ∑ t ∈ Finset.Icc (M + 1) n, ((t : ℝ)) ^ ((-11 : ℝ) / 10) ≤ 11 * ((M : ℝ)) ^ ((-1 : ℝ) / 10) := by
  have hstep : ∀ t : ℕ, 2 ≤ t →
      ((t : ℝ)) ^ ((-11 : ℝ) / 10) ≤
        11 * ((((t - 1 : ℕ) : ℝ)) ^ ((-1 : ℝ) / 10) - ((t : ℝ)) ^ ((-1 : ℝ) / 10)) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
    have hsub_t : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (1 + 1 / (11 * (t : ℝ))) ^ (10 : ℕ) ≤ Real.exp (10 / (11 * (t : ℝ))) := by
      have hexp := Real.add_one_le_exp (1 / (11 * (t : ℝ)))
      have hpow := pow_le_pow_left₀ (by positivity) (by linarith : 1 + 1 / (11 * (t : ℝ)) ≤ Real.exp (1 / (11 * (t : ℝ)))) 10
      rw [← Real.exp_nat_mul] at hpow
      have heq : (10 : ℕ) * (1 / (11 * (t : ℝ))) = 10 / (11 * (t : ℝ)) := by push_cast; ring
      rwa [heq] at hpow
    have h2 : Real.exp (10 / (11 * (t : ℝ))) ≤ (t : ℝ) / ((t - 1 : ℕ) : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / (t : ℝ)))
      have hpos : (0 : ℝ) < 1 - 1 / (t : ℝ) := by
        rw [sub_pos, div_lt_one ht_pos]; exact_mod_cast ht
      have hinv : Real.exp (1 / (t : ℝ)) ≤ (1 - 1 / (t : ℝ))⁻¹ := by
        have h3 : (1 - 1 / (t : ℝ)) * Real.exp (1 / (t : ℝ)) ≤ 1 := by
          calc (1 - 1 / (t : ℝ)) * Real.exp (1 / (t : ℝ))
              ≤ Real.exp (-(1 / (t : ℝ))) * Real.exp (1 / (t : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = Real.exp (-(1 / (t : ℝ)) + 1 / (t : ℝ)) := (Real.exp_add _ _).symm
            _ = 1 := by simp
        rw [← one_div, le_div_iff₀' hpos]
        exact h3
      have hfrac : (1 - 1 / (t : ℝ))⁻¹ = (t : ℝ) / ((t - 1 : ℕ) : ℝ) := by
        rw [hsub_t]; field_simp
      have hmon : Real.exp (10 / (11 * (t : ℝ))) ≤ Real.exp (1 / (t : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : 10 / (11 * (t : ℝ)) ≤ 11 / (11 * (t : ℝ)) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h11 : 11 / (11 * (t : ℝ)) = 1 / (t : ℝ) := by field_simp
        linarith
      linarith
    have h3 : (1 + 1 / (11 * (t : ℝ))) ≤ ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 10) := by
      have h12 : (1 + 1 / (11 * (t : ℝ))) ^ (10 : ℝ) ≤ (t : ℝ) / ((t - 1 : ℕ) : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h1.trans h2
      have hr := Real.rpow_le_rpow (by positivity) h12 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity)] at hr
      have h10 : (10 : ℝ) * ((1 : ℝ) / 10) = 1 := by norm_num
      rw [h10, Real.rpow_one] at hr
      exact hr
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos ht_pos ((-1 : ℝ) / 10)).le
    have hrhs_eq : ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 10) * (t : ℝ) ^ ((-1 : ℝ) / 10) =
        ((t - 1 : ℕ) : ℝ) ^ ((-1 : ℝ) / 10) := by
      rw [Real.div_rpow ht_pos.le ht1_pos.le, div_mul_eq_mul_div,
        ← Real.rpow_add ht_pos, show ((1 : ℝ) / 10) + ((-1 : ℝ) / 10) = 0 by norm_num,
        Real.rpow_zero, one_div, ← Real.rpow_neg ht1_pos.le]
      ring_nf
    have hlhs_eq : (1 + 1 / (11 * (t : ℝ))) * (t : ℝ) ^ ((-1 : ℝ) / 10) =
        (t : ℝ) ^ ((-1 : ℝ) / 10) + (1 / 11 : ℝ) * (t : ℝ) ^ ((-11 : ℝ) / 10) := by
      have hpow : (1 / (t : ℝ)) * (t : ℝ) ^ ((-1 : ℝ) / 10) = (t : ℝ) ^ ((-11 : ℝ) / 10) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
        norm_num
      calc (1 + 1 / (11 * (t : ℝ))) * (t : ℝ) ^ ((-1 : ℝ) / 10)
          = (t : ℝ) ^ ((-1 : ℝ) / 10) + (1 / 11 : ℝ) * ((1 / (t : ℝ)) * (t : ℝ) ^ ((-1 : ℝ) / 10)) := by ring
        _ = (t : ℝ) ^ ((-1 : ℝ) / 10) + (1 / 11 : ℝ) * (t : ℝ) ^ ((-11 : ℝ) / 10) := by rw [hpow]
    rw [hrhs_eq, hlhs_eq] at hmul
    linarith
  have htel : ∑ t ∈ Finset.Icc (M + 1) n,
      ((((t - 1 : ℕ) : ℝ)) ^ ((-1 : ℝ) / 10) - ((t : ℝ)) ^ ((-1 : ℝ) / 10)) =
      ((M : ℝ)) ^ ((-1 : ℝ) / 10) - ((n : ℝ)) ^ ((-1 : ℝ) / 10) := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < M
      · have hempty : Finset.Icc (M + 1) (k + 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        have heq : k + 1 = M := by omega
        rw [hempty, Finset.sum_empty, heq, sub_self]
      · have hsplit : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]; ring
  calc ∑ t ∈ Finset.Icc (M + 1) n, ((t : ℝ)) ^ ((-11 : ℝ) / 10)
      ≤ ∑ t ∈ Finset.Icc (M + 1) n,
          11 * ((((t - 1 : ℕ) : ℝ)) ^ ((-1 : ℝ) / 10) - ((t : ℝ)) ^ ((-1 : ℝ) / 10)) :=
        Finset.sum_le_sum fun t ht => hstep t (by have := (Finset.mem_Icc.mp ht).1; omega)
    _ = 11 * (((M : ℝ)) ^ ((-1 : ℝ) / 10) - ((n : ℝ)) ^ ((-1 : ℝ) / 10)) := by
        rw [← Finset.mul_sum, htel]
    _ ≤ 11 * ((M : ℝ)) ^ ((-1 : ℝ) / 10) := by
        have hnn : 0 ≤ ((n : ℝ)) ^ ((-1 : ℝ) / 10) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith

private lemma sum_inv_mul_sqrt_le_three (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 3 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : (1 : ℝ) / ((1 : ℕ) * Real.sqrt (1 : ℕ)) = 1 := by simp
  rw [h1]
  have hstep : ∀ m : ℕ, 2 ≤ m →
      (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq_diff : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      have : (Real.sqrt (m : ℝ)) ^ 2 - (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, hsub]; ring
      linarith
    have hle_sum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by rw [hsub]; linarith)
      linarith
    have hdiff_ge : 1 / (2 * Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsm1_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hsub]; linarith)
    have hprod_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      calc Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
          ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsm1_le hsm.le
        _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hfrac : 2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
      field_simp
    rw [hfrac]
    have hnum : 1 / Real.sqrt (m : ℝ) ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have : 2 * (1 / (2 * Real.sqrt (m : ℝ))) = 1 / Real.sqrt (m : ℝ) := by field_simp
      linarith
    calc (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
        = (1 / Real.sqrt (m : ℝ)) / (m : ℝ) := by ring
      _ ≤ (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) :=
          div_le_div₀ (by linarith) hnum (by positivity) hprod_le
  have htel : ∑ m ∈ Finset.Icc 2 N,
      (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
      1 - 1 / Real.sqrt (N : ℝ) := by
    clear hsplit
    induction N with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hsplit2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hk]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]; ring
  have h2 : ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 := by
    calc ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 N, 2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun m hm => hstep m (Finset.mem_Icc.mp hm).1
      _ = 2 * (1 - 1 / Real.sqrt (N : ℝ)) := by rw [← Finset.mul_sum, htel]
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
          linarith
  linarith

private lemma sumLogCong1_higher_ge11 {n e : ℕ} (h11 : 11 ≤ e) :
    ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ (1 : ℝ) / 10 := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
  set S := (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1)
  have hinj : Set.InjOn (fun q => q / (2 * e)) (S : Set ℕ) := by
    intro q₁ h1 q₂ h2 heq
    simp only [Finset.mem_coe, S, Finset.mem_filter] at h1 h2
    dsimp only at heq
    have d1 := Nat.div_add_mod q₁ (2 * e)
    have d2 := Nat.div_add_mod q₂ (2 * e)
    rw [h1.2.2] at d1; rw [h2.2.2] at d2; rw [heq] at d1; linarith
  have hsub : S.image (fun q => q / (2 * e)) ⊆ Finset.Icc 1 n := by
    intro m hm
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨q, ⟨⟨_, hqn⟩, hqp, hqmod⟩, rfl⟩ := hm
    have hqeq : 2 * e * (q / (2 * e)) + 1 = q := by
      have := Nat.div_add_mod q (2 * e); rw [hqmod] at this; exact this
    have hm1 : 1 ≤ q / (2 * e) := by
      rcases Nat.eq_zero_or_pos (q / (2 * e)) with h0 | hp
      · rw [h0, mul_zero, zero_add] at hqeq; exact (hqp.ne_one hqeq.symm).elim
      · exact hp
    exact Finset.mem_Icc.mpr ⟨hm1, (Nat.div_le_self q (2 * e)).trans hqn⟩
  have hterm : ∀ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      (1 : ℝ) / 30 * ((1 : ℝ) / (((q / (2 * e) : ℕ) : ℝ) * Real.sqrt ((q / (2 * e) : ℕ) : ℝ))) := by
    intro q hq
    obtain ⟨_, hqp, hqmod⟩ := Finset.mem_filter.mp hq
    set m := q / (2 * e)
    have hqeq : 2 * e * m + 1 = q := by
      have := Nat.div_add_mod q (2 * e); rw [hqmod] at this; exact this
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | hp
      · rw [h0, mul_zero, zero_add] at hqeq; exact (hqp.ne_one hqeq.symm).elim
      · exact hp
    have hq_cast : (q : ℝ) = 2 * (e : ℝ) * (m : ℝ) + 1 := by exact_mod_cast hqeq.symm
    have hmr1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hq_le_3 : (q : ℝ) ≤ 3 * (e : ℝ) * (m : ℝ) := by nlinarith
    have hlog_q : Real.log (q : ℝ) ≤ 2 * Real.sqrt (3 * (e : ℝ) * (m : ℝ)) := by
      have h1 : Real.log (q : ℝ) ≤ Real.log (3 * (e : ℝ) * (m : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hqp.pos) hq_le_3
      have h2 : Real.log (3 * (e : ℝ) * (m : ℝ)) = 2 * Real.log (Real.sqrt (3 * (e : ℝ) * (m : ℝ))) := by
        have hsq : (Real.sqrt (3 * (e : ℝ) * (m : ℝ))) ^ (2 : ℕ) = 3 * (e : ℝ) * (m : ℝ) :=
          Real.sq_sqrt (by positivity)
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; norm_num
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * (e : ℝ) * (m : ℝ)))
      linarith
    have hden_ge : (2 * (e : ℝ) * (m : ℝ)) ^ 2 ≤ (q : ℝ) * ((q : ℝ) - 1) := by
      rw [hq_cast]; nlinarith
    have hsqrt3 : Real.sqrt (3 * (e : ℝ) * (m : ℝ)) = Real.sqrt 3 * Real.sqrt (e : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hs3_le : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hse_ge : 3 ≤ Real.sqrt (e : ℝ) := by
      rw [Real.le_sqrt (by norm_num) he_pos.le]; linarith
    have hnum_le : 2 * Real.sqrt (3 * (e : ℝ) * (m : ℝ)) ≤ 4 * Real.sqrt (e : ℝ) * Real.sqrt (m : ℝ) := by
      rw [hsqrt3]
      have hnn : 0 ≤ Real.sqrt (e : ℝ) * Real.sqrt (m : ℝ) := by positivity
      nlinarith
    have h1 : Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        (4 * Real.sqrt (e : ℝ) * Real.sqrt (m : ℝ)) / (2 * (e : ℝ) * (m : ℝ)) ^ 2 :=
      div_le_div₀ (by positivity) (hlog_q.trans hnum_le) (by positivity) hden_ge
    have h2 : (4 * Real.sqrt (e : ℝ) * Real.sqrt (m : ℝ)) / (2 * (e : ℝ) * (m : ℝ)) ^ 2 =
        (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
      have hse : Real.sqrt (e : ℝ) ≠ 0 := (Real.sqrt_pos.mpr he_pos).ne'
      have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hsqe : Real.sqrt (e : ℝ) ^ 2 = (e : ℝ) := Real.sq_sqrt he_pos.le
      have hsqm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      field_simp
      nlinarith [hsqe, hsqm]
    have h3 : (1 : ℝ) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤ (1 : ℝ) / 30 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  calc ∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
      ≤ ∑ q ∈ S, (1 : ℝ) / 30 * ((1 : ℝ) / (((q / (2 * e) : ℕ) : ℝ) * Real.sqrt ((q / (2 * e) : ℕ) : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (1 : ℝ) / 30 * ∑ q ∈ S, (1 : ℝ) / (((q / (2 * e) : ℕ) : ℝ) * Real.sqrt ((q / (2 * e) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (1 : ℝ) / 30 * ∑ m ∈ S.image (fun q => q / (2 * e)), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) hinj]
    _ ≤ (1 : ℝ) / 30 * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    _ ≤ (1 : ℝ) / 30 * 3 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three n) (by norm_num)
    _ = (1 : ℝ) / 10 := by norm_num

private lemma sumLogCong1_small_ge11 {e : ℕ} (h11 : 11 ≤ e) :
    ∑ q ∈ (Finset.Icc 1 ((2 * e) ^ 4)).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      Real.log (q : ℝ) / (q : ℝ) ≤
    (9 * (Real.log (2 * (e : ℝ))) ^ 2 + 3 * Real.log (2 * (e : ℝ)) + 1) / (2 * (e : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have h2er_pos : (0 : ℝ) < 2 * (e : ℝ) := by positivity
  set L := Real.log (2 * (e : ℝ))
  have hL_ge3 : (3 : ℝ) ≤ L := by
    have h22 : (22 : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast (show 22 ≤ 2 * e by omega)
    have h1 := Real.log_le_log (by norm_num) h22
    have h2 : (2 : ℝ) ^ (22 : ℕ) ≤ (22 : ℝ) ^ (5 : ℕ) := by norm_num
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3; norm_num at h3; linarith [Real.log_two_gt_d9]
  set M := (2 * e) ^ 4
  set S := (Finset.Icc 1 M).filter (fun q => q.Prime ∧ q % (2 * e) = 1)
  have hinj : Set.InjOn (fun q => q / (2 * e)) (S : Set ℕ) := by
    intro q₁ h1 q₂ h2 heq
    simp only [Finset.mem_coe, S, Finset.mem_filter] at h1 h2
    dsimp only at heq
    have d1 := Nat.div_add_mod q₁ (2 * e); have d2 := Nat.div_add_mod q₂ (2 * e)
    rw [h1.2.2] at d1; rw [h2.2.2] at d2; rw [heq] at d1; linarith
  have hsub : S.image (fun q => q / (2 * e)) ⊆ Finset.Icc 1 ((2 * e) ^ 3) := by
    intro m hm
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨q, ⟨⟨_, hqM⟩, hqp, hqmod⟩, rfl⟩ := hm
    have hqeq : 2 * e * (q / (2 * e)) + 1 = q := by
      have := Nat.div_add_mod q (2 * e); rw [hqmod] at this; exact this
    have hm1 : 1 ≤ q / (2 * e) := by
      rcases Nat.eq_zero_or_pos (q / (2 * e)) with h0 | hp
      · rw [h0, mul_zero, zero_add] at hqeq; exact (hqp.ne_one hqeq.symm).elim
      · exact hp
    have hm_le : q / (2 * e) ≤ (2 * e) ^ 3 := by
      have : M / (2 * e) = (2 * e) ^ 3 := by
        rw [show M = (2 * e) * (2 * e) ^ 3 by ring, Nat.mul_div_cancel_left _ (by omega)]
      rw [← this]; exact Nat.div_le_div_right hqM
    exact Finset.mem_Icc.mpr ⟨hm1, hm_le⟩
  have hterm_m : ∀ q ∈ S, Real.log (q : ℝ) / (q : ℝ) ≤
      Real.log ((2 * e * (q / (2 * e)) + 1 : ℕ) : ℝ) / (2 * (e : ℝ) * ((q / (2 * e) : ℕ) : ℝ)) := by
    intro q hq
    obtain ⟨_, hqp, hqmod⟩ := Finset.mem_filter.mp hq
    have hqeq : 2 * e * (q / (2 * e)) + 1 = q := by
      have := Nat.div_add_mod q (2 * e); rw [hqmod] at this; exact this
    have hm1 : 1 ≤ q / (2 * e) := by
      rcases Nat.eq_zero_or_pos (q / (2 * e)) with h0 | hp
      · rw [h0, mul_zero, zero_add] at hqeq; exact (hqp.ne_one hqeq.symm).elim
      · exact hp
    rw [hqeq]
    refine div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hqp.one_le))
      (by exact_mod_cast (show 0 < 2 * e * (q / (2 * e)) by positivity)) ?_
    have : 2 * e * (q / (2 * e)) ≤ q := by omega
    exact_mod_cast this
  have hsum_m : ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ) ≤
      (1 / (2 * (e : ℝ))) * ∑ m ∈ Finset.Icc 1 ((2 * e) ^ 3),
        Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    calc ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ S, Real.log ((2 * e * (q / (2 * e)) + 1 : ℕ) : ℝ) / (2 * (e : ℝ) * ((q / (2 * e) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm_m
      _ = ∑ m ∈ S.image (fun q => q / (2 * e)),
            Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (2 * (e : ℝ) * (m : ℝ)) :=
          (Finset.sum_image (f := fun m => Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (2 * (e : ℝ) * (m : ℝ))) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 ((2 * e) ^ 3),
            Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (2 * (e : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by
            have hm1 := (Finset.mem_Icc.mp hm).1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * e * m + 1 by omega))) (by positivity)
      _ = (1 / (2 * (e : ℝ))) * ∑ m ∈ Finset.Icc 1 ((2 * e) ^ 3),
            Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have h2e_ge1 : 1 ≤ 2 * e := by omega
  have h2e_sq : 2 * e ≤ (2 * e) ^ 2 := by nlinarith
  have h2e_cu : (2 * e) ^ 2 ≤ (2 * e) ^ 3 := by nlinarith
  have h3split : ∑ m ∈ Finset.Icc 1 ((2 * e) ^ 3), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 (2 * e), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) +
      ∑ m ∈ Finset.Icc (2 * e + 1) ((2 * e) ^ 2), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) +
      ∑ m ∈ Finset.Icc ((2 * e) ^ 2 + 1) ((2 * e) ^ 3), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hu1 : Finset.Icc 1 ((2 * e) ^ 3) = Finset.Icc 1 ((2 * e) ^ 2) ∪ Finset.Icc ((2 * e) ^ 2 + 1) ((2 * e) ^ 3) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 ((2 * e) ^ 2)) (Finset.Icc ((2 * e) ^ 2 + 1) ((2 * e) ^ 3)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc 1 ((2 * e) ^ 2) = Finset.Icc 1 (2 * e) ∪ Finset.Icc (2 * e + 1) ((2 * e) ^ 2) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd2 : Disjoint (Finset.Icc 1 (2 * e)) (Finset.Icc (2 * e + 1) ((2 * e) ^ 2)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_union hd2]
  have hlog_add1 : ∀ k : ℕ, 2 ≤ k → Real.log ((2 * (e : ℝ)) ^ k + 1) ≤ (k : ℝ) * L + 1 / 10 := by
    intro k hk
    have hle : (2 * (e : ℝ)) ^ k + 1 ≤ (2 * (e : ℝ)) ^ k * (1 + 1 / 10) := by
      have h22k : (22 : ℝ) ≤ (2 * (e : ℝ)) ^ k := by
        have h1 : 22 ≤ (2 * e) ^ k :=
          calc 22 ≤ 2 * e := by omega
            _ = (2 * e) ^ 1 := (pow_one _).symm
            _ ≤ (2 * e) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h1
      nlinarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
    have h11 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 10)
    linarith
  have hb1 : ∑ m ∈ Finset.Icc 1 (2 * e), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      (2 * L + 1 / 10) * (1 + L) := by
    calc ∑ m ∈ Finset.Icc 1 (2 * e), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (2 * e), (2 * L + 1 / 10) * (1 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hm2 := (Finset.mem_Icc.mp hm).2
          have hle : ((2 * e * m + 1 : ℕ) : ℝ) ≤ (2 * (e : ℝ)) ^ 2 + 1 := by
            have : 2 * e * m + 1 ≤ (2 * e) ^ 2 + 1 := by nlinarith
            exact_mod_cast this
          have hl : Real.log ((2 * e * m + 1 : ℕ) : ℝ) ≤ 2 * L + 1 / 10 := by
            have h1 := Real.log_le_log (by positivity) hle
            have h2 := hlog_add1 2 (le_refl 2)
            norm_num at h2
            linarith
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg m)
      _ = (2 * L + 1 / 10) * ∑ m ∈ Finset.Icc 1 (2 * e), (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (2 * L + 1 / 10) * (1 + L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          simpa [L] using harmonic_le_one_add_log' (2 * e) h2e_ge1
  have hb2 : ∑ m ∈ Finset.Icc (2 * e + 1) ((2 * e) ^ 2), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      (3 * L + 1 / 10) * L := by
    calc ∑ m ∈ Finset.Icc (2 * e + 1) ((2 * e) ^ 2), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc (2 * e + 1) ((2 * e) ^ 2), (3 * L + 1 / 10) * (1 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hm2 := (Finset.mem_Icc.mp hm).2
          have hle : ((2 * e * m + 1 : ℕ) : ℝ) ≤ (2 * (e : ℝ)) ^ 3 + 1 := by
            have : 2 * e * m + 1 ≤ (2 * e) ^ 3 + 1 := by nlinarith
            exact_mod_cast this
          have hl : Real.log ((2 * e * m + 1 : ℕ) : ℝ) ≤ 3 * L + 1 / 10 := by
            have h1 := Real.log_le_log (by positivity) hle
            have h2 := hlog_add1 3 (by decide)
            norm_num at h2
            linarith
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg m)
      _ = (3 * L + 1 / 10) * ∑ m ∈ Finset.Icc (2 * e + 1) ((2 * e) ^ 2), (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * L + 1 / 10) * L := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hh := harmonic_sub_le_log h2e_ge1 h2e_sq
          have hlog2 : Real.log (((2 * e) ^ 2 : ℕ) : ℝ) = 2 * L := by
            push_cast; rw [Real.log_pow]; simp [L]
          have hlog1 : Real.log ((2 * e : ℕ) : ℝ) = L := by push_cast; rfl
          linarith
  have hb3 : ∑ m ∈ Finset.Icc ((2 * e) ^ 2 + 1) ((2 * e) ^ 3), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      (4 * L + 1 / 10) * L := by
    let I3 : Finset ℕ := Finset.Icc ((2 * e) ^ 2 + 1) ((2 * e) ^ 3)
    change ∑ m ∈ I3, Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (4 * L + 1 / 10) * L
    calc ∑ m ∈ I3, Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ I3, (4 * L + 1 / 10) * (1 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hm2 := (Finset.mem_Icc.mp hm).2
          have hle : ((2 * e * m + 1 : ℕ) : ℝ) ≤ (2 * (e : ℝ)) ^ 4 + 1 := by
            have : 2 * e * m + 1 ≤ (2 * e) ^ 4 + 1 := by nlinarith
            exact_mod_cast this
          have hl : Real.log ((2 * e * m + 1 : ℕ) : ℝ) ≤ 4 * L + 1 / 10 := by
            have h1 := Real.log_le_log (by positivity) hle
            have h2 := hlog_add1 4 (by decide)
            norm_num at h2
            linarith
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg m)
      _ = (4 * L + 1 / 10) * ∑ m ∈ I3, (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * L + 1 / 10) * L := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hh := harmonic_sub_le_log (by nlinarith) h2e_cu
          have hlog3 : Real.log (((2 * e) ^ 3 : ℕ) : ℝ) = 3 * L := by
            push_cast; rw [Real.log_pow]; simp [L]
          have hlog2 : Real.log (((2 * e) ^ 2 : ℕ) : ℝ) = 2 * L := by
            push_cast; rw [Real.log_pow]; simp [L]
          linarith
  have hsum_3 : ∑ m ∈ Finset.Icc 1 ((2 * e) ^ 3), Real.log ((2 * e * m + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      9 * L ^ 2 + 3 * L + 1 := by
    rw [h3split]; nlinarith
  calc ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ)
      ≤ (1 / (2 * (e : ℝ))) * (9 * L ^ 2 + 3 * L + 1) :=
        hsum_m.trans (mul_le_mul_of_nonneg_left hsum_3 (by positivity))
    _ = (9 * L ^ 2 + 3 * L + 1) / (2 * (e : ℝ)) := by ring

private lemma sumLogCong1_large_ge11 {n e : ℕ} (he : e.Prime) (h11 : 11 ≤ e)
    (hM_lt_n : (2 * e) ^ 4 < n) (hln_ge : (209 : ℝ) / 10 ≤ Real.log (n : ℝ)) :
    ∑ q ∈ (Finset.Icc ((2 * e) ^ 4 + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      Real.log (q : ℝ) / (q : ℝ) ≤
    (5 / ((e : ℝ) - 1)) * (Real.log (n : ℝ) - 4 * Real.log (2 * (e : ℝ)) + 1) + 21 / 10 := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he.pos
  have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
  have h2er_pos : (0 : ℝ) < 2 * (e : ℝ) := by positivity
  set L := Real.log (2 * (e : ℝ))
  set M := (2 * e) ^ 4
  have hM_pos : 0 < M := pow_pos (by omega) 4
  have hn_pos : 0 < n := lt_trans hM_pos hM_lt_n
  let pi : ℕ → ℝ := fun t => (((Finset.Icc 1 t).filter (fun q => q.Prime ∧ q % (2 * e) = 1)).card : ℝ)
  let f : ℕ → ℝ := fun t => Real.log (t : ℝ) / (t : ℝ)
  have hab : ∑ q ∈ (Finset.Icc (M + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), f q =
      pi n * f n - pi M * f (M + 1) + ∑ t ∈ Finset.Icc (M + 1) (n - 1), pi t * (f t - f (t + 1)) := by
    have hind : ∀ N : ℕ, M + 1 ≤ N →
        ∑ q ∈ (Finset.Icc (M + 1) N).filter (fun q => q.Prime ∧ q % (2 * e) = 1), f q =
        pi N * f N - pi M * f (M + 1) + ∑ t ∈ Finset.Icc (M + 1) (N - 1), pi t * (f t - f (t + 1)) := by
      intro N hMN
      induction N with
      | zero => omega
      | succ k ih =>
        by_cases hbase : k = M
        · subst hbase
          have h1 : Finset.Icc (M + 1) (M + 1) = {M + 1} := Finset.Icc_self (M + 1)
          have h2 : Finset.Icc (M + 1) M = ∅ := by
            ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          have hpi : pi (M + 1) - pi M = if (M + 1).Prime ∧ (M + 1) % (2 * e) = 1 then 1 else 0 := by
            dsimp only [pi]
            have hu : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.filter_insert]
            split_ifs with hp
            · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
              push_cast; ring
            · ring
          rw [h1, show M + 1 - 1 = M by omega, h2, Finset.sum_empty, add_zero, Finset.filter_singleton]
          split_ifs with hp
          · rw [Finset.sum_singleton]; rw [if_pos hp] at hpi; linear_combination -f (M + 1) * hpi
          · rw [Finset.sum_empty]; rw [if_neg hp] at hpi; linear_combination -f (M + 1) * hpi
        · have ih' := ih (by omega)
          have hu1 : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hu2 : Finset.Icc (M + 1) k = insert k (Finset.Icc (M + 1) (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hpi : pi (k + 1) - pi k = if (k + 1).Prime ∧ (k + 1) % (2 * e) = 1 then 1 else 0 := by
            dsimp only [pi]
            have hu : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.filter_insert]
            split_ifs with hp
            · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
              push_cast; ring
            · ring
          rw [hu1, Finset.filter_insert]
          split_ifs with hp
          · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), ih',
              show k + 1 - 1 = k by omega, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            rw [if_pos hp] at hpi; linear_combination -f (k + 1) * hpi
          · rw [ih', show k + 1 - 1 = k by omega, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            rw [if_neg hp] at hpi; linear_combination -f (k + 1) * hpi
    exact hind n (by omega)
  change ∑ q ∈ (Finset.Icc (M + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), f q ≤ _
  rw [hab]
  have hpiM_nn : 0 ≤ pi M * f (M + 1) := by
    dsimp only [pi, f]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 1 by omega))) (by positivity))
  have hf_diff : ∀ t : ℕ, 1 ≤ t → f t - f (t + 1) ≤ Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
    intro t ht
    dsimp only [f]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (t : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
      Real.log_le_log ht_pos (by push_cast; linarith)
    have hsub : Real.log (t : ℝ) / (t : ℝ) - Real.log ((t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) =
        (((t + 1 : ℕ) : ℝ) * Real.log (t : ℝ) - (t : ℝ) * Real.log ((t + 1 : ℕ) : ℝ)) /
          ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) := by field_simp
    rw [hsub]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at hlog_le ⊢; nlinarith
  have hsum_bd : ∑ t ∈ Finset.Icc (M + 1) (n - 1), pi t * (f t - f (t + 1)) ≤
      (5 / ((e : ℝ) - 1)) * (Real.log (n : ℝ) - 4 * L) + 2 := by
    have hterm : ∀ t ∈ Finset.Icc (M + 1) (n - 1),
        pi t * (f t - f (t + 1)) ≤
        (5 / ((e : ℝ) - 1)) * (1 / ((t + 1 : ℕ) : ℝ)) +
        (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (t : ℝ) ^ ((-11 : ℝ) / 10) := by
      intro t ht
      have htM : M ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
      have ht1 : 1 ≤ t := le_trans hM_pos htM
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hpi_bd : pi t ≤ (t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) +
          2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) := selberg_pi_ap_bound he h11 htM
      have hdiff_nn : 0 ≤ Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast ht1)) (by positivity)
      have hstep1 : pi t * (f t - f (t + 1)) ≤
          ((t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) +
            2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5)) *
            (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) := by
        calc pi t * (f t - f (t + 1))
            ≤ pi t * (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (hf_diff t ht1) (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hpi_bd hdiff_nn
      have hlogt_pos : 0 < Real.log (t : ℝ) := by
        have h2 : (2 : ℝ) ≤ (t : ℝ) := by
          have h2M : 2 ≤ M := by
            calc 2 ≤ 22 := by decide
              _ ≤ 2 * e := by omega
              _ = (2 * e) ^ 1 := (pow_one _).symm
              _ ≤ (2 * e) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          exact_mod_cast (h2M.trans htM)
        have := Real.log_le_log (by norm_num) h2
        linarith [Real.log_two_gt_d9]
      have hpart1 : (t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)) *
          (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) =
          (5 / ((e : ℝ) - 1)) * (1 / ((t + 1 : ℕ) : ℝ)) := by
        have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      have hpart2 : 2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) *
          (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) ≤
          (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (t : ℝ) ^ ((-11 : ℝ) / 10) := by
        rw [Real.div_rpow ht_pos.le h2er_pos.le]
        have hlt_sq : (t : ℝ) * (t : ℝ) ≤ (t : ℝ) * ((t + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        have hlog_bd := log_le_rpow_tenth ht_pos
        have hnum : 2 * (t : ℝ) ^ ((4 : ℝ) / 5) * Real.log (t : ℝ) ≤
            (74 : ℝ) / 10 * (t : ℝ) ^ ((9 : ℝ) / 10) := by
          have hpow : (t : ℝ) ^ ((4 : ℝ) / 5) * (t : ℝ) ^ ((1 : ℝ) / 10) = (t : ℝ) ^ ((9 : ℝ) / 10) := by
            rw [← Real.rpow_add ht_pos]; norm_num
          have h1 := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ 2 * (t : ℝ) ^ ((4 : ℝ) / 5))
          linarith [show 2 * (t : ℝ) ^ ((4 : ℝ) / 5) * ((37 : ℝ) / 10 * (t : ℝ) ^ ((1 : ℝ) / 10)) =
            (74 : ℝ) / 10 * ((t : ℝ) ^ ((4 : ℝ) / 5) * (t : ℝ) ^ ((1 : ℝ) / 10)) by ring]
        have hstep2 : (2 * ((t : ℝ) ^ ((4 : ℝ) / 5) / (2 * (e : ℝ)) ^ ((4 : ℝ) / 5))) *
            (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) ≤
            ((74 : ℝ) / 10 * (t : ℝ) ^ ((9 : ℝ) / 10)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * ((t : ℝ) * (t : ℝ))) := by
          have heq_l : (2 * ((t : ℝ) ^ ((4 : ℝ) / 5) / (2 * (e : ℝ)) ^ ((4 : ℝ) / 5))) *
              (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) =
              (2 * (t : ℝ) ^ ((4 : ℝ) / 5) * Real.log (t : ℝ)) /
                ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * ((t : ℝ) * ((t + 1 : ℕ) : ℝ))) := by ring
          rw [heq_l]
          exact div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_left hlt_sq (by positivity))
        have hrhs_eq : ((74 : ℝ) / 10 * (t : ℝ) ^ ((9 : ℝ) / 10)) /
            ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * ((t : ℝ) * (t : ℝ))) =
            (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (t : ℝ) ^ ((-11 : ℝ) / 10) := by
          have hpow : (t : ℝ) ^ ((9 : ℝ) / 10) / ((t : ℝ) * (t : ℝ)) = (t : ℝ) ^ ((-11 : ℝ) / 10) := by
            rw [show (t : ℝ) * (t : ℝ) = (t : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two, sq],
              ← Real.rpow_sub ht_pos]
            norm_num
          calc ((74 : ℝ) / 10 * (t : ℝ) ^ ((9 : ℝ) / 10)) /
                ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * ((t : ℝ) * (t : ℝ)))
              = (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) *
                ((t : ℝ) ^ ((9 : ℝ) / 10) / ((t : ℝ) * (t : ℝ))) := by ring
            _ = _ := by rw [hpow]
        linarith
      linarith [add_mul ((t : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (t : ℝ)))
        (2 * ((t : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5))
        (Real.log (t : ℝ) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)))]
    calc ∑ t ∈ Finset.Icc (M + 1) (n - 1), pi t * (f t - f (t + 1))
        ≤ ∑ t ∈ Finset.Icc (M + 1) (n - 1),
            ((5 / ((e : ℝ) - 1)) * (1 / ((t + 1 : ℕ) : ℝ)) +
            (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (t : ℝ) ^ ((-11 : ℝ) / 10)) :=
          Finset.sum_le_sum hterm
      _ = (5 / ((e : ℝ) - 1)) * ∑ t ∈ Finset.Icc (M + 1) (n - 1), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) +
          (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) *
            ∑ t ∈ Finset.Icc (M + 1) (n - 1), (t : ℝ) ^ ((-11 : ℝ) / 10) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (5 / ((e : ℝ) - 1)) * (Real.log (n : ℝ) - 4 * L) + 2 := by
          have hsum1 : ∑ t ∈ Finset.Icc (M + 1) (n - 1), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤
              Real.log (n : ℝ) - 4 * L := by
            have hshift : ∑ t ∈ Finset.Icc (M + 1) (n - 1), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) =
                ∑ k ∈ Finset.Icc (M + 2) n, (1 : ℝ) / (k : ℝ) := by
              refine Finset.sum_nbij (fun t => t + 1) ?_ ?_ ?_ ?_
              · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
              · intro a _ b _ hab; dsimp only at hab; omega
              · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
                refine ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
                dsimp only; omega
              · intro _ _; rfl
            rw [hshift]
            have hsub : Finset.Icc (M + 2) n ⊆ Finset.Icc (M + 1) n := Finset.Icc_subset_Icc_left (by omega)
            have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hsub (fun _ _ _ => by positivity)
            have hh := harmonic_sub_le_log (a := M) (b := n) hM_pos hM_lt_n.le
            have hlogM : Real.log (M : ℝ) = 4 * L := by
              have hcast : (M : ℝ) = (2 * (e : ℝ)) ^ (4 : ℕ) := by push_cast [M]; ring
              rw [hcast, Real.log_pow]; simp [L]
            linarith
          have hsum2 : (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) *
              ∑ t ∈ Finset.Icc (M + 1) (n - 1), (t : ℝ) ^ ((-11 : ℝ) / 10) ≤ 2 := by
            have hM2 : 2 ≤ M := by
              have h22 : 22 ≤ 2 * e := by omega
              have : 22 ^ 4 ≤ M := Nat.pow_le_pow_left h22 4
              omega
            have hrpow := rpow_neg_eleven_tenths_sum hM2 (show M ≤ n - 1 by omega)
            have hmul : (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (11 * (M : ℝ) ^ ((-1 : ℝ) / 10)) =
                (814 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((6 : ℝ) / 5)) := by
              have hMcast : (M : ℝ) = (2 * (e : ℝ)) ^ (4 : ℝ) := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast [M]; ring
              rw [hMcast, ← Real.rpow_mul h2er_pos.le]
              have h410 : (4 : ℝ) * ((-1 : ℝ) / 10) = -((2 : ℝ) / 5) := by norm_num
              rw [h410, Real.rpow_neg h2er_pos.le]
              have h65 : (2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (2 * (e : ℝ)) ^ ((2 : ℝ) / 5) =
                  (2 * (e : ℝ)) ^ ((6 : ℝ) / 5) := by
                rw [← Real.rpow_add h2er_pos]; norm_num
              field_simp
              rw [h65]; ring
            have hden_ge : (407 : ℝ) / 10 ≤ (2 * (e : ℝ)) ^ ((6 : ℝ) / 5) := by
              have h3 : (2 * (e : ℝ)) ^ ((6 : ℝ) / 5) = (2 * (e : ℝ)) * (2 * (e : ℝ)) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_one_add' h2er_pos.le (by norm_num)]; norm_num
              have hpow5 : (185 : ℝ) / 100 ≤ (2 * (e : ℝ)) ^ ((1 : ℝ) / 5) := by
                have h185 : ((185 : ℝ) / 100) ^ (5 : ℝ) ≤ 2 * (e : ℝ) := by
                  have : ((185 : ℝ) / 100) ^ (5 : ℕ) ≤ 22 := by norm_num
                  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
                have hle := Real.rpow_le_rpow (by positivity) h185 (by norm_num : (0 : ℝ) ≤ 1 / 5)
                rw [← Real.rpow_mul (by norm_num)] at hle; norm_num at hle; linarith
              rw [h3]; nlinarith
            have hle2 : (814 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((6 : ℝ) / 5)) ≤ 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            calc (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) *
                  ∑ t ∈ Finset.Icc (M + 1) (n - 1), (t : ℝ) ^ ((-11 : ℝ) / 10)
                ≤ (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (11 * (M : ℝ) ^ ((-1 : ℝ) / 10)) :=
                  mul_le_mul_of_nonneg_left hrpow (by positivity)
              _ = (814 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((6 : ℝ) / 5)) := hmul
              _ ≤ 2 := hle2
          have h5_nn : 0 ≤ 5 / ((e : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
          linarith [mul_le_mul_of_nonneg_left hsum1 h5_nn]
  have hbdy : pi n * f n ≤ 5 / ((e : ℝ) - 1) + 1 / 10 := by
    have hpin := selberg_pi_ap_bound he h11 hM_lt_n.le
    have hfn_nn : 0 ≤ f n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn_pos)) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hpin hfn_nn
    dsimp only [f] at hmul ⊢
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
    have hp1 : (n : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)) =
        5 / ((e : ℝ) - 1) := by
      have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hp2 : 2 * ((n : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 10 := by
      rw [Real.div_rpow hnr_pos.le h2er_pos.le]
      have hlog_bd := log_le_rpow_tenth hnr_pos
      have hnum : 2 * (n : ℝ) ^ ((4 : ℝ) / 5) * Real.log (n : ℝ) ≤ (74 : ℝ) / 10 * (n : ℝ) ^ ((9 : ℝ) / 10) := by
        have hpow : (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [← Real.rpow_add hnr_pos]; norm_num
        have h1 := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 5))
        linarith [show 2 * (n : ℝ) ^ ((4 : ℝ) / 5) * ((37 : ℝ) / 10 * (n : ℝ) ^ ((1 : ℝ) / 10)) =
          (74 : ℝ) / 10 * ((n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10)) by ring]
      have heq1 : 2 * ((n : ℝ) ^ ((4 : ℝ) / 5) / (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * (Real.log (n : ℝ) / (n : ℝ)) =
          (2 * (n : ℝ) ^ ((4 : ℝ) / 5) * Real.log (n : ℝ)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ)) := by ring
      have heq2 : ((74 : ℝ) / 10 * (n : ℝ) ^ ((9 : ℝ) / 10)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ)) =
          (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by
        have hpow : (n : ℝ) ^ ((9 : ℝ) / 10) / (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 10))⁻¹ := by
          rw [← Real.rpow_neg hnr_pos.le]
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hnr_pos]
          congr 1; norm_num
        calc ((74 : ℝ) / 10 * (n : ℝ) ^ ((9 : ℝ) / 10)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ))
            = (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * ((n : ℝ) ^ ((9 : ℝ) / 10) / (n : ℝ)) := by ring
          _ = (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5)) * ((n : ℝ) ^ ((1 : ℝ) / 10))⁻¹ := by rw [hpow]
          _ = _ := by ring
      have hn10 : (79 : ℝ) / 10 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 : Real.log ((79 : ℝ) / 10) ≤ (209 : ℝ) / 100 := by
          have h79 : ((79 : ℝ) / 10) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          have hl := Real.log_le_log (by norm_num) h79
          rw [Real.log_pow] at hl; norm_num at hl; linarith [Real.log_two_lt_d9]
        have h2 : Real.log ((79 : ℝ) / 10) ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 10)) := by
          rw [Real.log_rpow hnr_pos]; linarith
        exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp h2
      have h22_45 : (11 : ℝ) ≤ (2 * (e : ℝ)) ^ ((4 : ℝ) / 5) := by
        have h1 : (11 : ℝ) ^ (5 : ℝ) ≤ (2 * (e : ℝ)) ^ (4 : ℝ) := by
          have : (11 : ℝ) ^ (5 : ℕ) ≤ (22 : ℝ) ^ (4 : ℕ) := by norm_num
          have h2 : (22 : ℝ) ^ (4 : ℕ) ≤ (2 * (e : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul h2er_pos.le] at h2
        norm_num at h2; exact h2
      have h74_le : (74 : ℝ) / (10 * (2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hst : (2 * (n : ℝ) ^ ((4 : ℝ) / 5) * Real.log (n : ℝ)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ)) ≤
          ((74 : ℝ) / 10 * (n : ℝ) ^ ((9 : ℝ) / 10)) / ((2 * (e : ℝ)) ^ ((4 : ℝ) / 5) * (n : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      linarith
    linarith [add_mul ((n : ℝ) / ((1 / 5 : ℝ) * ((e : ℝ) - 1) * Real.log (n : ℝ)))
      (2 * ((n : ℝ) / (2 * (e : ℝ))) ^ ((4 : ℝ) / 5)) (Real.log (n : ℝ) / (n : ℝ))]
  linarith

theorem sumLogCong1_upper_ge11 {n e : ℕ} (he : e.Prime) (h11 : 11 ≤ e)
    (hln : (19 : ℝ) / 10 * (e : ℝ) < Real.log (n : ℝ)) :
    ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      (padicValNat q n.factorial : ℝ) * Real.log (q : ℝ) ≤
    ((e - 1 : ℝ) / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - Real.log (n : ℝ)) - Real.log (e : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he.pos
  have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
  have h2er_pos : (0 : ℝ) < 2 * (e : ℝ) := by positivity
  have hln_ge : (209 : ℝ) / 10 ≤ Real.log (n : ℝ) := by nlinarith
  have hn_pos : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst this; simp at hln_ge; norm_num at hln_ge
  have hn_ge_1000 : 1000 ≤ n := by
    by_contra! hlt
    have h1 : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by omega)
    have h2 := Real.log_le_log (by exact_mod_cast hn_pos) h1
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow] at h2
    norm_num at h2
    linarith [Real.log_two_lt_d9]
  set L := Real.log (2 * (e : ℝ))
  have hL_ge3 : (3 : ℝ) ≤ L := by
    have h22 : (22 : ℝ) ≤ 2 * (e : ℝ) := by linarith
    have h1 := Real.log_le_log (by norm_num) h22
    have h2 : (2 : ℝ) ^ (22 : ℕ) ≤ (22 : ℝ) ^ (5 : ℕ) := by norm_num
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3; norm_num at h3; linarith [Real.log_two_gt_d9]
  have hL_le : L ≤ (284 : ℝ) / 1000 * (e : ℝ) := by
    have hdiv : L = Real.log (22 : ℝ) + Real.log ((e : ℝ) / 11) := by
      have : 2 * (e : ℝ) = 22 * ((e : ℝ) / 11) := by ring
      rw [show L = Real.log (2 * (e : ℝ)) from rfl, this, Real.log_mul (by norm_num) (by positivity)]
    have h22 : Real.log (22 : ℝ) ≤ (312 : ℝ) / 100 := by
      have h1 : (22 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (45 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2; norm_num at h2; linarith [Real.log_two_lt_d9]
    have he11 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) / 11)
    linarith
  set M := (2 * e) ^ 4
  have hM_lt_n : M < n := by
    have hlogM : Real.log (M : ℝ) = 4 * L := by
      have hcast : (M : ℝ) = (2 * (e : ℝ)) ^ (4 : ℕ) := by push_cast [M]; ring
      rw [hcast, Real.log_pow]; simp [L]
    have hlt : Real.log (M : ℝ) < Real.log (n : ℝ) := by linarith
    have hMr_lt : (M : ℝ) < (n : ℝ) := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hn_pos)).mp hlt
    exact_mod_cast hMr_lt
  have hv_le : ∀ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      (padicValNat q n.factorial : ℝ) ≤ (n : ℝ) / (q : ℝ) + (n : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have : Fact q.Prime := ⟨hqp⟩
    rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log q n))]
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.one_lt
    have h1 : ((∑ i ∈ Finset.Ico 1 (Nat.log q n + 1), n / q ^ i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log q n + 1), (n : ℝ) / (q : ℝ) ^ i := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (q ^ i)
    have hgeom : ∑ i ∈ Finset.Ico 1 (Nat.log q n + 1), (n : ℝ) / (q : ℝ) ^ i ≤
        (n : ℝ) / ((q : ℝ) - 1) := by
      have hEq : Finset.Ico 1 (Nat.log q n + 1) = Finset.Icc 1 (Nat.log q n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hEq]
      have hsum : ∀ D : ℕ, ∑ i ∈ Finset.Icc 1 D, (n : ℝ) / (q : ℝ) ^ i =
          (n : ℝ) * ((1 - (1 : ℝ) / (q : ℝ) ^ D) / ((q : ℝ) - 1)) := by
        intro D
        induction D with
        | zero => simp
        | succ d ih =>
          have hsp : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ih]
          have hne0 : (q : ℝ) ≠ 0 := by linarith
          have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
      rw [hsum]
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) ^ Nat.log q n := by positivity
      have hle1 : (1 - (1 : ℝ) / (q : ℝ) ^ Nat.log q n) / ((q : ℝ) - 1) ≤ 1 / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * (1 / ((q : ℝ) - 1)) = (n : ℝ) / ((q : ℝ) - 1) by ring]
    have hident : (n : ℝ) / ((q : ℝ) - 1) = (n : ℝ) / (q : ℝ) + (n : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      have hne0 : (q : ℝ) ≠ 0 := by linarith
      have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hmain_split : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1),
      (padicValNat q n.factorial : ℝ) * Real.log (q : ℝ) ≤
      (n : ℝ) * (∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / (q : ℝ) +
        ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hl : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
    have hmul := mul_le_mul_of_nonneg_right (hv_le q hq) hl
    linarith [show ((n : ℝ) / (q : ℝ) + (n : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) * Real.log (q : ℝ) =
      (n : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) + (n : ℝ) * (Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) by ring]
  have hhigher := sumLogCong1_higher_ge11 (n := n) h11
  have hj1_split : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / (q : ℝ) =
      ∑ q ∈ (Finset.Icc 1 M).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / (q : ℝ) +
      ∑ q ∈ (Finset.Icc (M + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / (q : ℝ) := by
    have hu : (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1) =
        (Finset.Icc 1 M).filter (fun q => q.Prime ∧ q % (2 * e) = 1) ∪
        (Finset.Icc (M + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hM : q ≤ M
        · exact Or.inl ⟨⟨h1, hM⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hM_lt_n.le⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hd : Disjoint ((Finset.Icc 1 M).filter (fun q => q.Prime ∧ q % (2 * e) = 1))
        ((Finset.Icc (M + 1) n).filter (fun q => q.Prime ∧ q % (2 * e) = 1)) := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hsmall := sumLogCong1_small_ge11 h11
  have hlarge := sumLogCong1_large_ge11 he h11 hM_lt_n hln_ge
  have hsmall_bd : (9 * L ^ 2 + 3 * L + 1) / (2 * (e : ℝ)) ≤ (195 : ℝ) / 1000 * Real.log (n : ℝ) + 1 / 2 := by
    have hnum : 9 * L ^ 2 + 3 * L + 1 ≤ 2 * (e : ℝ) * ((195 : ℝ) / 1000 * Real.log (n : ℝ) + 1 / 2) := by
      have hL2 : L ^ 2 ≤ ((284 : ℝ) / 1000 * (e : ℝ)) ^ 2 := by nlinarith
      nlinarith
    exact (div_le_iff₀ h2er_pos).mpr (by linarith)
  have hlarge_bd : (5 / ((e : ℝ) - 1)) * (Real.log (n : ℝ) - 4 * L + 1) + 21 / 10 ≤
      (1 / 2 : ℝ) * Real.log (n : ℝ) + 26 / 10 := by
    have h5e : 5 / ((e : ℝ) - 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpos_in : 0 ≤ Real.log (n : ℝ) - 4 * L + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h5e hpos_in
    linarith
  have htot_per_n : ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / (q : ℝ) +
      ∑ q ∈ (Finset.Icc 1 n).filter (fun q => q.Prime ∧ q % (2 * e) = 1), Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      (695 : ℝ) / 1000 * Real.log (n : ℝ) + 32 / 10 := by
    rw [hj1_split]; linarith
  have hrhs_lb : ((695 : ℝ) / 1000 * Real.log (n : ℝ) + 32 / 10) * (n : ℝ) ≤
      ((e - 1 : ℝ) / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - Real.log (n : ℝ)) - Real.log (e : ℝ) := by
    have he_ratio : (10 : ℝ) / 11 ≤ ((e : ℝ) - 1) / (e : ℝ) := by rw [le_div_iff₀ he_pos]; linarith
    have hnr : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1000
    have hlog_n_le_n : Real.log (n : ℝ) ≤ (n : ℝ) / 100 := by
      have hsq_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have h20 : (1000000 : ℝ) ≤ (n : ℝ) := by
          have h1 : Real.log (1000000 : ℝ) ≤ 14 := by
            have hlt : (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
            have hl := Real.log_le_log (by norm_num) hlt
            rw [Real.log_pow] at hl; norm_num at hl; linarith [Real.log_two_lt_d9]
          have h2 : Real.log (1000000 : ℝ) ≤ Real.log (n : ℝ) := by linarith
          exact (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hn_pos)).mp h2
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; linarith
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq : (Real.sqrt (n : ℝ)) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ)))
        linarith
      have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      nlinarith
    have hlog_e_le : Real.log (e : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.log (e : ℝ) ≤ L := Real.log_le_log he_pos (by linarith)
      linarith
    have hpos_fac : 0 ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - Real.log (n : ℝ) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right he_ratio hpos_fac
    nlinarith
  have hcomb := hmain_split.trans (mul_le_mul_of_nonneg_left htot_per_n (Nat.cast_nonneg n))
  linarith

end MSE3587363_P2B

namespace MSE3587363_P3

/-! ### Part 3: Cubic separation (`n! + p ≠ m^3` for `n ≥ 8`, `p` prime, `n/2 < p < n`) -/

/-- Eisenstein integers `a + b * ω` where `ω^2 + ω + 1 = 0`. -/
structure E where
  re : ℤ
  im : ℤ
  deriving DecidableEq

lemma E.ext {z w : E} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

namespace E

def omega : E := ⟨0, 1⟩
def conj (z : E) : E := ⟨z.re - z.im, -z.im⟩
def norm (z : E) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

instance : Zero E := ⟨⟨0, 0⟩⟩
instance : One E := ⟨⟨1, 0⟩⟩
instance : Add E := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg E := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub E := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul E := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩
instance : NatCast E := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast E := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : E).re = 0 := rfl
@[simp] lemma zero_im : (0 : E).im = 0 := rfl
@[simp] lemma one_re : (1 : E).re = 1 := rfl
@[simp] lemma one_im : (1 : E).im = 0 := rfl
@[simp] lemma add_re (z w : E) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : E) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : E) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : E) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : E) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : E) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : E) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : E) : (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : E).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : E).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : E).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : E).im = 0 := rfl

instance : CommRing E where
  add_assoc a b c := by apply E.ext <;> simp <;> ring
  zero_add a := by apply E.ext <;> simp
  add_zero a := by apply E.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply E.ext <;> simp
  add_comm a b := by apply E.ext <;> simp <;> ring
  mul_assoc a b c := by apply E.ext <;> simp <;> ring
  one_mul a := by apply E.ext <;> simp
  mul_one a := by apply E.ext <;> simp
  left_distrib a b c := by apply E.ext <;> simp <;> ring
  right_distrib a b c := by apply E.ext <;> simp <;> ring
  zero_mul a := by apply E.ext <;> simp
  mul_zero a := by apply E.ext <;> simp
  mul_comm a b := by apply E.ext <;> simp <;> ring
  natCast_zero := by apply E.ext <;> simp
  natCast_succ n := by apply E.ext <;> simp
  intCast_ofNat n := by apply E.ext <;> simp
  intCast_negSucc n := by apply E.ext <;> simp [Int.negSucc_eq]
  sub_eq_add_neg a b := by apply E.ext <;> simp [sub_eq_add_neg]

lemma omega_sq : omega ^ 2 = -1 - omega := by
  rw [sq]; apply E.ext <;> simp [omega]

lemma omega_cube : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq]; apply E.ext <;> simp [omega]

lemma conj_add (z w : E) : conj (z + w) = conj z + conj w := by
  apply E.ext <;> simp [conj] <;> ring

lemma conj_mul (z w : E) : conj (z * w) = conj z * conj w := by
  apply E.ext <;> simp [conj] <;> ring

lemma conj_zero : conj 0 = 0 := by apply E.ext <;> simp [conj]
lemma conj_one : conj 1 = 1 := by apply E.ext <;> simp [conj]
lemma conj_omega : conj omega = omega ^ 2 := by rw [omega_sq]; apply E.ext <;> simp [conj, omega]
lemma conj_omega_sq : conj (omega ^ 2) = omega := by rw [omega_sq]; apply E.ext <;> simp [conj, omega]
lemma conj_conj (z : E) : conj (conj z) = z := by apply E.ext <;> simp [conj]

def conjHom : E →+* E where
  toFun := conj
  map_one' := conj_one
  map_mul' := conj_mul
  map_zero' := conj_zero
  map_add' := conj_add

lemma mul_conj (z : E) : z * conj z = (norm z : E) := by
  apply E.ext
  · simp only [mul_re, conj, intCast_re, norm]; ring
  · simp only [mul_im, conj, intCast_im]; ring

lemma norm_mul (z w : E) : norm (z * w) = norm z * norm w := by
  simp only [norm, mul_re, mul_im]; ring

lemma norm_conj (z : E) : norm (conj z) = norm z := by
  simp only [norm, conj]; ring

lemma norm_intCast (n : ℤ) : norm (n : E) = n ^ 2 := by
  simp [norm]

lemma norm_nonneg (z : E) : 0 ≤ norm z := by
  unfold norm
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma norm_eq_zero_iff (z : E) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by linarith
    have him : z.im = 0 := by nlinarith
    have hre : z.re = 0 := by nlinarith
    apply E.ext <;> simp [hre, him]
  · rintro rfl; simp [norm]

lemma norm_eq_one_cases {z : E} (h : norm z = 1) :
    z = 1 ∨ z = -1 ∨ z = omega ∨ z = -omega ∨ z = omega ^ 2 ∨ z = -omega ^ 2 := by
  unfold norm at h
  have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by linarith
  have him_bnd : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * z.re - z.im)]
  have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases him_cases with hi | hi | hi
  · have hre_bnd : -1 ≤ z.re ∧ z.re ≤ 0 := by
      rw [hi] at h4; constructor <;> nlinarith
    have hre : z.re = -1 ∨ z.re = 0 := by omega
    rcases hre with hr | hr
    · right; right; right; right; left; rw [omega_sq]; apply E.ext <;> simp [omega, hr, hi]
    · right; right; right; left; apply E.ext <;> simp [omega, hr, hi]
  · have hre_bnd : -1 ≤ z.re ∧ z.re ≤ 1 := by
      rw [hi] at h4; constructor <;> nlinarith
    have hre_nz : z.re ≠ 0 := by rw [hi] at h4; intro h0; rw [h0] at h4; omega
    have hre : z.re = -1 ∨ z.re = 1 := by omega
    rcases hre with hr | hr
    · right; left; apply E.ext <;> simp [hr, hi]
    · left; apply E.ext <;> simp [hr, hi]
  · have hre_bnd : 0 ≤ z.re ∧ z.re ≤ 1 := by
      rw [hi] at h4; constructor <;> nlinarith
    have hre : z.re = 0 ∨ z.re = 1 := by omega
    rcases hre with hr | hr
    · right; right; left; apply E.ext <;> simp [omega, hr, hi]
    · right; right; right; right; right; rw [omega_sq]; apply E.ext <;> simp [omega, hr, hi]

lemma div_by_one_sub_omega {z : E} (h3 : (3 : ℤ) ∣ norm z) :
    ∃ w : E, z = w * (1 - omega) ∧ norm w * 3 = norm z := by
  have hab : (3 : ℤ) ∣ z.re + z.im := by
    have hsq : (z.re + z.im) ^ 2 = norm z + 3 * z.re * z.im := by unfold norm; ring
    have hd : (3 : ℤ) ∣ (z.re + z.im) ^ 2 := by
      rw [hsq]; exact dvd_add h3 ⟨z.re * z.im, by ring⟩
    exact Int.prime_three.dvd_of_dvd_pow hd
  have h2a : (3 : ℤ) ∣ 2 * z.re - z.im := by
    have : 2 * z.re - z.im = 3 * z.re - (z.re + z.im) := by ring
    rw [this]
    exact dvd_sub ⟨z.re, by ring⟩ hab
  obtain ⟨u, hu⟩ := h2a
  obtain ⟨v, hv⟩ := hab
  have hmul : z = ⟨u, v⟩ * (1 - omega) := by
    apply E.ext
    · simp only [mul_re, sub_re, one_re, sub_im, one_im, omega]; linarith
    · simp only [mul_im, sub_re, one_re, sub_im, one_im, omega]; linarith
  have h1 : norm (1 - omega) = 3 := by simp [norm, omega]
  refine ⟨⟨u, v⟩, hmul, ?_⟩
  rw [← h1, ← norm_mul, ← hmul]

lemma one_sub_omega_sq : (1 - omega) ^ 2 = ((-3 : ℤ) : E) * omega := by
  rw [sq]; apply E.ext <;> simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im,
    intCast_re, intCast_im, omega] <;> norm_num

end E

/-- Eisenstein integers modulo `p`: `ZMod p[ω]`. -/
structure Ep (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

lemma Ep.ext {p : ℕ} {z w : Ep p} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

namespace Ep

variable {p : ℕ}

def omega : Ep p := ⟨0, 1⟩

instance : Zero (Ep p) := ⟨⟨0, 0⟩⟩
instance : One (Ep p) := ⟨⟨1, 0⟩⟩
instance : Add (Ep p) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Ep p) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Ep p) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (Ep p) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩
instance : NatCast (Ep p) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Ep p) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : Ep p).re = 0 := rfl
@[simp] lemma zero_im : (0 : Ep p).im = 0 := rfl
@[simp] lemma one_re : (1 : Ep p).re = 1 := rfl
@[simp] lemma one_im : (1 : Ep p).im = 0 := rfl
@[simp] lemma add_re (z w : Ep p) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Ep p) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : Ep p) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Ep p) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : Ep p) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Ep p) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : Ep p) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : Ep p) : (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Ep p).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Ep p).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Ep p).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Ep p).im = 0 := rfl

instance : CommRing (Ep p) where
  add_assoc a b c := by apply Ep.ext <;> simp <;> ring
  zero_add a := by apply Ep.ext <;> simp
  add_zero a := by apply Ep.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Ep.ext <;> simp
  add_comm a b := by apply Ep.ext <;> simp <;> ring
  mul_assoc a b c := by apply Ep.ext <;> simp <;> ring
  one_mul a := by apply Ep.ext <;> simp
  mul_one a := by apply Ep.ext <;> simp
  left_distrib a b c := by apply Ep.ext <;> simp <;> ring
  right_distrib a b c := by apply Ep.ext <;> simp <;> ring
  zero_mul a := by apply Ep.ext <;> simp
  mul_zero a := by apply Ep.ext <;> simp
  mul_comm a b := by apply Ep.ext <;> simp <;> ring
  natCast_zero := by apply Ep.ext <;> simp
  natCast_succ n := by apply Ep.ext <;> simp
  intCast_ofNat n := by apply Ep.ext <;> simp
  intCast_negSucc n := by apply Ep.ext <;> simp [Int.negSucc_eq]
  sub_eq_add_neg a b := by apply Ep.ext <;> simp [sub_eq_add_neg]

def equivProd (p : ℕ) : Ep p ≃ ZMod p × ZMod p where
  toFun z := (z.re, z.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Fintype (Ep p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (equivProd p).symm

lemma card_ep [NeZero p] : Fintype.card (Ep p) = p ^ 2 := by
  rw [Fintype.card_congr (equivProd p), Fintype.card_prod, ZMod.card, sq]

instance charP_ep (p : ℕ) [NeZero p] : CharP (Ep p) p := by
  constructor
  intro n
  constructor
  · intro h
    have hre : (n : ZMod p) = 0 := congrArg Ep.re h
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro h
    apply Ep.ext
    · exact (ZMod.natCast_eq_zero_iff n p).mpr h
    · simp

def toEp (p : ℕ) : E →+* Ep p where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by apply Ep.ext <;> simp
  map_mul' a b := by apply Ep.ext <;> simp
  map_zero' := by apply Ep.ext <;> simp
  map_add' a b := by apply Ep.ext <;> simp

lemma omega_sq : (omega : Ep p) ^ 2 = -1 - omega := by
  rw [sq]; apply Ep.ext <;> simp [omega]

lemma omega_cube : (omega : Ep p) ^ 3 = 1 := by
  rw [pow_succ, omega_sq]; apply Ep.ext <;> simp [omega]

lemma toEp_omega (p : ℕ) : toEp p E.omega = Ep.omega := by
  apply Ep.ext <;> simp [toEp, E.omega, Ep.omega]

lemma omega_pow_mod_three (k : ℕ) : (omega : Ep p) ^ k = omega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega_cube, one_pow, one_mul]

lemma zmod_pow_eq (a : ZMod p) (n : ℕ) : (⟨a, 0⟩ : Ep p) ^ n = ⟨a ^ n, 0⟩ := by
  induction n with
  | zero => apply Ep.ext <;> simp
  | succ k ih => rw [pow_succ, ih]; apply Ep.ext <;> simp [pow_succ]

lemma zmod_pow_card_sub_one {a : ZMod p} [Fact p.Prime] (ha : a ≠ 0) :
    (⟨a, 0⟩ : Ep p) ^ (p - 1) = 1 := by
  rw [zmod_pow_eq, ZMod.pow_card_sub_one_eq_one ha]
  rfl

lemma toEp_intCast (p : ℕ) (n : ℤ) : toEp p (n : E) = ⟨(n : ZMod p), 0⟩ := by
  apply Ep.ext <;> simp [toEp]

lemma toEp_natCast (p : ℕ) (n : ℕ) : toEp p (n : E) = ⟨(n : ZMod p), 0⟩ := by
  apply Ep.ext <;> simp [toEp]

private lemma zmod3_two_not_sq : ∀ y : ZMod 3, ((2 : ℤ) : ZMod 3) ≠ y * y := by decide

lemma legendre_neg_three_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p % 3 = 2) (hp_odd : p ≠ 2) :
    legendreSym p (-3) = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_ne3 : p ≠ 3 := by omega
  have hrec := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp_odd (by decide) hp_ne3
  have hneg1 := legendreSym.at_neg_one (p := p) hp_odd
  have hchi4 : ZMod.χ₄ (p : ZMod 4) = (-1 : ℤ) ^ (p / 2) := by
    have hodd : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp_odd
      omega
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h | h
    · have hcast : (p : ZMod 4) = 1 := by
        rw [← Nat.div_add_mod p 4, h]; push_cast
        rw [show (4 : ZMod 4) = 0 by decide]; simp
      have heven : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [hcast, heven.neg_one_pow]; decide
    · have hcast : (p : ZMod 4) = 3 := by
        rw [← Nat.div_add_mod p 4, h]; push_cast
        rw [show (4 : ZMod 4) = 0 by decide]; simp
      have hodd2 : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hcast, hodd2.neg_one_pow]; decide
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hmod : (p : ℤ) % (3 : ℕ) = 2 := by omega
    rw [hmod, legendreSym.eq_neg_one_iff]
    rintro ⟨x, hx⟩
    exact zmod3_two_not_sq x hx
  rw [h3p, show (3 : ℕ) / 2 = 1 by decide, mul_one] at hrec
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    rw [show (-3 : ℤ) = (-1) * 3 by ring, legendreSym.mul]
  rw [hmul, hneg1, hchi4]
  have hsq : ((-1 : ℤ) ^ (p / 2)) * ((-1 : ℤ) ^ (p / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  have h3_eq : legendreSym p (3 : ℤ) = -((-1 : ℤ) ^ (p / 2)) := by
    have hrec' : -1 * legendreSym p (3 : ℤ) = (-1 : ℤ) ^ (p / 2) := by simpa using hrec
    linear_combination -hrec'
  rw [h3_eq]
  linear_combination -hsq

lemma norm_mod_p_eq_zero_of_inert {p : ℕ} [Fact p.Prime] (hp2 : p % 3 = 2)
    (hp_odd : p ≠ 2) {a b : ZMod p} (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have h4 : (2 * a - b) ^ 2 = (-3 : ZMod p) * b ^ 2 := by linear_combination 4 * h
    have hsq : IsSquare (-3 : ZMod p) := by
      refine ⟨(2 * a - b) * b⁻¹, ?_⟩
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have : ((2 * a - b) * b⁻¹) ^ 2 = (2 * a - b) ^ 2 * (b ^ 2)⁻¹ := by ring
      rw [← sq, this, h4, mul_assoc, mul_inv_cancel₀ hb2, mul_one]
    have hleg_neg := legendre_neg_three_eq_neg_one (p := p) hp2 hp_odd
    have hleg_pos : legendreSym p (-3) = 1 := by
      rw [legendreSym.eq_one_iff]
      · simpa using hsq
      · intro h0
        have : (p : ℤ) ∣ (-3 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) p).mp (by simpa using h0)
        have h3 : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp this)
        have := Nat.le_of_dvd (by decide) h3
        omega
    omega

lemma inert_dvd_of_dvd_norm {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) {z : E}
    (hd : (q : ℤ) ∣ E.norm z) : (q : ℤ) ∣ z.re ∧ (q : ℤ) ∣ z.im := by
  by_cases h2 : q = 2
  · subst h2
    unfold E.norm at hd
    have hmod : (z.re ^ 2 - z.re * z.im + z.im ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have hmod_red : (z.re ^ 2 - z.re * z.im + z.im ^ 2) % 2 =
        ((z.re % 2) ^ 2 - (z.re % 2) * (z.im % 2) + (z.im % 2) ^ 2) % 2 := by
      simp only [sq, Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod]
    rw [hmod_red] at hmod
    have hcases : z.re % 2 = 0 ∧ z.im % 2 = 0 := by
      have hr : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
      have hi : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
      rcases hr with hr | hr <;> rcases hi with hi | hi
      · exact ⟨hr, hi⟩
      · rw [hr, hi] at hmod; norm_num at hmod
      · rw [hr, hi] at hmod; norm_num at hmod
      · rw [hr, hi] at hmod; norm_num at hmod
    exact ⟨Int.dvd_of_emod_eq_zero hcases.1, Int.dvd_of_emod_eq_zero hcases.2⟩
  · have : Fact q.Prime := ⟨hq⟩
    have hz : ((z.re : ZMod q)) ^ 2 - (z.re : ZMod q) * (z.im : ZMod q) + (z.im : ZMod q) ^ 2 = 0 := by
      have h0 : ((E.norm z : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      simpa [E.norm] using h0
    obtain ⟨ha, hb⟩ := norm_mod_p_eq_zero_of_inert hq2 h2 hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb⟩

lemma isDomain_of_inert {p : ℕ} [Fact p.Prime] (hp2 : p % 3 = 2) (hp_odd : p ≠ 2) :
    IsDomain (Ep p) := by
  have : Nontrivial (Ep p) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Ep.re h)⟩⟩
  have hnd : NoZeroDivisors (Ep p) := by
    constructor
    intro z w hzw
    have hnorm : (z.re ^ 2 - z.re * z.im + z.im ^ 2) * (w.re ^ 2 - w.re * w.im + w.im ^ 2) = 0 := by
      have hre : z.re * w.re - z.im * w.im = 0 := congrArg Ep.re hzw
      have him : z.re * w.im + z.im * w.re - z.im * w.im = 0 := congrArg Ep.im hzw
      have hid : (z.re ^ 2 - z.re * z.im + z.im ^ 2) * (w.re ^ 2 - w.re * w.im + w.im ^ 2) =
          (z.re * w.re - z.im * w.im) ^ 2 -
          (z.re * w.re - z.im * w.im) * (z.re * w.im + z.im * w.re - z.im * w.im) +
          (z.re * w.im + z.im * w.re - z.im * w.im) ^ 2 := by ring
      rw [hid, hre, him]; ring
    rcases mul_eq_zero.mp hnorm with hz | hw
    · left
      obtain ⟨h1, h2⟩ := norm_mod_p_eq_zero_of_inert hp2 hp_odd hz
      apply Ep.ext <;> simp [h1, h2]
    · right
      obtain ⟨h1, h2⟩ := norm_mod_p_eq_zero_of_inert hp2 hp_odd hw
      apply Ep.ext <;> simp [h1, h2]
  exact NoZeroDivisors.to_isDomain _

end Ep

/-! ### Lightweight Convolution Ring `Conv R q := ZMod q → R` -/

structure Conv (R : Type*) (q : ℕ) where
  coeff : ZMod q → R

lemma Conv.ext {R : Type*} {q : ℕ} {f g : Conv R q} (h : f.coeff = g.coeff) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

namespace Conv

variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

def single (t : ZMod q) (c : R) : Conv R q :=
  ⟨fun u => if u = t then c else 0⟩

instance : Zero (Conv R q) := ⟨⟨fun _ => 0⟩⟩
instance : One (Conv R q) := ⟨single 0 1⟩
instance : Add (Conv R q) := ⟨fun f g => ⟨fun u => f.coeff u + g.coeff u⟩⟩
instance : Neg (Conv R q) := ⟨fun f => ⟨fun u => -f.coeff u⟩⟩
instance : Sub (Conv R q) := ⟨fun f g => ⟨fun u => f.coeff u - g.coeff u⟩⟩
instance : Mul (Conv R q) := ⟨fun f g => ⟨fun u => ∑ b : ZMod q, f.coeff (u - b) * g.coeff b⟩⟩
instance : NatCast (Conv R q) := ⟨fun n => single 0 n⟩
instance : IntCast (Conv R q) := ⟨fun n => single 0 n⟩

omit [NeZero q] in
@[simp] lemma zero_coeff (u : ZMod q) : (0 : Conv R q).coeff u = 0 := rfl
omit [NeZero q] in
@[simp] lemma add_coeff (f g : Conv R q) (u : ZMod q) : (f + g).coeff u = f.coeff u + g.coeff u := rfl
omit [NeZero q] in
@[simp] lemma neg_coeff (f : Conv R q) (u : ZMod q) : (-f).coeff u = -f.coeff u := rfl
omit [NeZero q] in
@[simp] lemma sub_coeff (f g : Conv R q) (u : ZMod q) : (f - g).coeff u = f.coeff u - g.coeff u := rfl
@[simp] lemma mul_coeff (f g : Conv R q) (u : ZMod q) :
    (f * g).coeff u = ∑ b : ZMod q, f.coeff (u - b) * g.coeff b := rfl
omit [NeZero q] in
@[simp] lemma single_coeff (t : ZMod q) (c : R) (u : ZMod q) :
    (single t c).coeff u = if u = t then c else 0 := rfl
omit [NeZero q] in
@[simp] lemma one_coeff (u : ZMod q) : (1 : Conv R q).coeff u = if u = 0 then 1 else 0 := rfl

lemma single_mul_single (a b : ZMod q) (c d : R) :
    single a c * single b d = single (a + b) (c * d) := by
  apply Conv.ext; funext u
  simp only [mul_coeff, single_coeff]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (by linear_combination h1)).elim
    · exact (h1 (by linear_combination h2)).elim
    · simp
  · intro x _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma single_zero_mul (c : R) (f : Conv R q) (u : ZMod q) :
    (single 0 c * f).coeff u = c * f.coeff u := by
  simp only [mul_coeff, single_coeff]
  rw [Finset.sum_eq_single u]
  · simp
  · intro x _ hne
    rw [if_neg (sub_ne_zero.mpr hne.symm), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

instance : CommRing (Conv R q) where
  add_assoc a b c := by apply Conv.ext; funext u; simp [add_assoc]
  zero_add a := by apply Conv.ext; funext u; simp
  add_zero a := by apply Conv.ext; funext u; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Conv.ext; funext u; simp
  add_comm a b := by apply Conv.ext; funext u; simp [add_comm]
  mul_assoc a b c := by
    apply Conv.ext; funext u
    simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addRight x)
      (fun y => a.coeff (u - x - y) * b.coeff y * c.coeff x)
      (fun z => a.coeff (u - z) * (b.coeff (z - x) * c.coeff x))]
    intro y
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show u - (y + x) = u - x - y by ring]
    ring
  one_mul a := by apply Conv.ext; funext u; change (single 0 1 * a).coeff u = a.coeff u; rw [single_zero_mul, one_mul]
  mul_one a := by
    apply Conv.ext; funext u
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  left_distrib a b c := by apply Conv.ext; funext u; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by apply Conv.ext; funext u; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by apply Conv.ext; funext u; simp
  mul_zero a := by apply Conv.ext; funext u; simp
  mul_comm a b := by
    apply Conv.ext; funext u
    simp only [mul_coeff]
    rw [← Fintype.sum_equiv (Equiv.subLeft u)
      (fun x => a.coeff (u - x) * b.coeff x)
      (fun x => b.coeff (u - x) * a.coeff x)]
    intro x
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  natCast_zero := by
    apply Conv.ext; funext u
    change (single (0 : ZMod q) ((0 : ℕ) : R)).coeff u = 0
    simp
  natCast_succ n := by
    apply Conv.ext; funext u
    change (single (0 : ZMod q) ((n + 1 : ℕ) : R)).coeff u =
      (single (0 : ZMod q) (n : R) + single (0 : ZMod q) 1).coeff u
    simp only [add_coeff, single_coeff, Nat.cast_succ]
    split_ifs <;> simp
  intCast_ofNat n := by
    apply Conv.ext; funext u
    change (single (0 : ZMod q) (((n : ℤ) : R))).coeff u = (single (0 : ZMod q) (n : R)).coeff u
    simp
  intCast_negSucc n := by
    apply Conv.ext; funext u
    change (single (0 : ZMod q) ((Int.negSucc n : ℤ) : R)).coeff u =
      (-(single (0 : ZMod q) ((n + 1 : ℕ) : R))).coeff u
    simp only [neg_coeff, single_coeff, Int.cast_negSucc]
    split_ifs <;> simp
  sub_eq_add_neg a b := by apply Conv.ext; funext u; simp [sub_eq_add_neg]

lemma single_pow (t : ZMod q) (c : R) (n : ℕ) :
    single t c ^ n = single ((n : ZMod q) * t) (c ^ n) := by
  induction n with
  | zero => apply Conv.ext; funext u; simp [one_coeff, single_coeff]
  | succ k ih =>
    rw [pow_succ, ih, single_mul_single, pow_succ]
    congr 1
    push_cast; ring

lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Conv R q) (u : ZMod q) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

def mapHom {S : Type*} [CommRing S] (φ : R →+* S) : Conv R q →+* Conv S q where
  toFun f := ⟨fun u => φ (f.coeff u)⟩
  map_one' := by
    apply Conv.ext; funext u; simp only [one_coeff]; split_ifs <;> simp
  map_mul' f g := by
    apply Conv.ext; funext u; simp only [mul_coeff, map_sum, map_mul]
  map_zero' := by apply Conv.ext; funext u; simp
  map_add' f g := by apply Conv.ext; funext u; simp

instance charP_conv {p : ℕ} [CharP R p] : CharP (Conv R q) p := by
  constructor
  intro n
  constructor
  · intro h
    have h0 : (n : Conv R q).coeff 0 = 0 := congrArg (fun f => f.coeff 0) h
    have hc : (n : Conv R q).coeff 0 = (n : R) := by
      change (single (0 : ZMod q) (n : R)).coeff 0 = (n : R)
      simp
    rw [hc] at h0
    exact (CharP.cast_eq_zero_iff R p n).mp h0
  · intro h
    have h0 : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr h
    apply Conv.ext; funext u
    change (single (0 : ZMod q) (n : R)).coeff u = 0
    simp [h0]

lemma sum_pow_char {ι : Type*} {p : ℕ} [Fact p.Prime] [CharP R p]
    (s : Finset ι) (f : ι → Conv R q) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

end Conv

/-! ### Gauss and Jacobi sums in `Conv E q` for `q ≡ 1 (mod 3)` -/

private lemma exists_cbrt_one_zmod (q : ℕ) [Fact q.Prime] (hq : q % 3 = 1) :
    ∃ r : ZMod q, r ≠ 1 ∧ r ^ 3 = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hdiv : 3 * ((q - 1) / 3) = q - 1 := by omega
  have hq3 : 3 < q := by have := (Fact.out : q.Prime).two_le; omega
  let u : (ZMod q)ˣ := g ^ ((q - 1) / 3)
  refine ⟨(u : ZMod q), ?_, ?_⟩
  · intro h1
    have hu1 : u = 1 := Units.ext h1
    have hdvd : orderOf g ∣ (q - 1) / 3 := orderOf_dvd_of_pow_eq_one hu1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hu3 : u ^ 3 = 1 := by
      dsimp only [u]
      rw [← pow_mul, mul_comm, hdiv, ← hord, pow_orderOf_eq_one]
    simpa using congrArg Units.val hu3

private lemma cbrt_eq_sq_add_add {q : ℕ} [Fact q.Prime] {r : ZMod q}
    (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) : r ^ 2 + r + 1 = 0 := by
  have h : (r - 1) * (r ^ 2 + r + 1) = 0 := by linear_combination hr3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr1)

private lemma cbrt_roots {q : ℕ} [Fact q.Prime] {r x : ZMod q}
    (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) (hx3 : x ^ 3 = 1) :
    x = 1 ∨ x = r ∨ x = r ^ 2 := by
  have hsum := cbrt_eq_sq_add_add hr1 hr3
  have h1 : (x - r) * (x - r ^ 2) = x ^ 2 + x + 1 := by
    linear_combination -(x * hsum) + hr3
  have hfac : (x - 1) * ((x - r) * (x - r ^ 2)) = 0 := by
    rw [h1]; linear_combination hx3
  rcases mul_eq_zero.mp hfac with h0 | h23
  · exact Or.inl (sub_eq_zero.mp h0)
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

section Jacobi

variable {q : ℕ} [Fact q.Prime]

private def phiQ (r : ZMod q) (hr : r ^ 2 + r + 1 = 0) : E →+* ZMod q where
  toFun z := (z.re : ZMod q) + (z.im : ZMod q) * r
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [E.mul_re, E.mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    linear_combination -(a.im : ZMod q) * (b.im : ZMod q) * hr

private def chiQ (r : ZMod q) (x : ZMod q) : E :=
  if x = 0 then 0
  else if x ^ ((q - 1) / 3) = 1 then 1
  else if x ^ ((q - 1) / 3) = r then E.omega
  else E.omega ^ 2

private lemma phiQ_chiQ {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    (x : ZMod q) :
    phiQ r (cbrt_eq_sq_add_add hr1 hr3) (chiQ r x) = if x = 0 then 0 else x ^ ((q - 1) / 3) := by
  have hsum := cbrt_eq_sq_add_add hr1 hr3
  unfold chiQ
  split_ifs with hx h1 h2
  · simp [phiQ]
  · simp [phiQ, h1]
  · simp [phiQ, E.omega, h2]
  · have h3 : (x ^ ((q - 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, show (q - 1) / 3 * 3 = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hcases := cbrt_roots hr1 hr3 h3
    have hr2 : x ^ ((q - 1) / 3) = r ^ 2 := by
      rcases hcases with hc | hc | hc
      · exact (h1 hc).elim
      · exact (h2 hc).elim
      · exact hc
    rw [hr2, E.omega_sq]
    simp only [map_sub, map_neg, map_one, phiQ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      E.omega, Int.cast_zero, Int.cast_one, zero_add, one_mul]
    linear_combination -hsum

private lemma chiQ_values {r : ZMod q} (x : ZMod q) (hx : x ≠ 0) :
    chiQ r x = 1 ∨ chiQ r x = E.omega ∨ chiQ r x = E.omega ^ 2 := by
  unfold chiQ
  rw [if_neg hx]
  split_ifs <;> simp

private lemma phiQ_inj_cube_roots {r : ZMod q} (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) {a b : E}
    (ha : a = 1 ∨ a = E.omega ∨ a = E.omega ^ 2)
    (hb : b = 1 ∨ b = E.omega ∨ b = E.omega ^ 2)
    (heq : phiQ r (cbrt_eq_sq_add_add hr1 hr3) a = phiQ r (cbrt_eq_sq_add_add hr1 hr3) b) :
    a = b := by
  have hsum := cbrt_eq_sq_add_add hr1 hr3
  have h1 : phiQ r hsum 1 = 1 := map_one _
  have hw : phiQ r hsum E.omega = r := by simp [phiQ, E.omega]
  have hw2 : phiQ r hsum (E.omega ^ 2) = r ^ 2 := by rw [map_pow, hw]
  have hr2_ne1 : r ^ 2 ≠ 1 := by
    intro h; exact hr1 (by linear_combination hr3 - r * h)
  have hr_ne_r2 : r ≠ r ^ 2 := by
    intro h
    have : r * (r - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with hr0 | hr1'
    · rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hr3; exact zero_ne_one hr3
    · exact hr1 (sub_eq_zero.mp hr1')
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [h1, hw, hw2] at heq
  · rfl
  · exact (hr1 heq.symm).elim
  · exact (hr2_ne1 heq.symm).elim
  · exact (hr1 heq).elim
  · rfl
  · exact (hr_ne_r2 heq).elim
  · exact (hr2_ne1 heq).elim
  · exact (hr_ne_r2 heq.symm).elim
  · rfl

private lemma chiQ_zero (r : ZMod q) : chiQ r 0 = 0 := by simp [chiQ]
private lemma chiQ_one {r : ZMod q} : chiQ r 1 = 1 := by simp [chiQ]

private lemma chiQ_mul {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    (x y : ZMod q) : chiQ r (x * y) = chiQ r x * chiQ r y := by
  by_cases hx : x = 0
  · simp [hx, chiQ_zero]
  by_cases hy : y = 0
  · simp [hy, chiQ_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hval_xy := chiQ_values (r := r) (x * y) hxy
  have hval_mul : chiQ r x * chiQ r y = 1 ∨ chiQ r x * chiQ r y = E.omega ∨
      chiQ r x * chiQ r y = E.omega ^ 2 := by
    rcases chiQ_values (r := r) x hx with h1 | h1 | h1 <;>
      rcases chiQ_values (r := r) y hy with h2 | h2 | h2 <;>
      rw [h1, h2]
    · left; ring
    · right; left; ring
    · right; right; ring
    · right; left; ring
    · right; right; ring
    · left; calc E.omega * E.omega ^ 2 = E.omega ^ 3 := by ring
        _ = 1 := E.omega_cube
    · right; right; ring
    · left; calc E.omega ^ 2 * E.omega = E.omega ^ 3 := by ring
        _ = 1 := E.omega_cube
    · right; left; calc E.omega ^ 2 * E.omega ^ 2 = E.omega ^ 3 * E.omega := by ring
        _ = E.omega := by rw [E.omega_cube, one_mul]
  apply phiQ_inj_cube_roots hr1 hr3 hval_xy hval_mul
  rw [map_mul, phiQ_chiQ hq hr1 hr3, phiQ_chiQ hq hr1 hr3, phiQ_chiQ hq hr1 hr3,
    if_neg hxy, if_neg hx, if_neg hy, mul_pow]

private lemma chiQ_cube {r : ZMod q} {x : ZMod q} (hx : x ≠ 0) : chiQ r x ^ 3 = 1 := by
  rcases chiQ_values (r := r) x hx with h | h | h <;> rw [h]
  · ring
  · exact E.omega_cube
  · rw [← pow_mul, mul_comm, pow_mul, E.omega_cube, one_pow]

private lemma chiQ_conj {r : ZMod q} (x : ZMod q) : E.conj (chiQ r x) = chiQ r x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, chiQ_zero, E.conj_zero]
  rcases chiQ_values (r := r) x hx with h | h | h <;> rw [h]
  · simp [E.conj_one]
  · exact E.conj_omega
  · rw [E.conj_omega_sq]
    calc E.omega = E.omega ^ 3 * E.omega := by rw [E.omega_cube, one_mul]
      _ = (E.omega ^ 2) ^ 2 := by ring

private lemma chiQ_neg_one {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    chiQ r (-1) = 1 := by
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have heven : Even ((q - 1) / 3) := by
    obtain ⟨k, hk⟩ := hq_odd
    refine ⟨(q - 1) / 6, ?_⟩
    omega
  have hne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  apply phiQ_inj_cube_roots hr1 hr3 (chiQ_values (-1) hne) (Or.inl rfl)
  rw [phiQ_chiQ hq hr1 hr3, if_neg hne, map_one]
  exact heven.neg_one_pow

private lemma sum_chiQ_eq_zero {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    ∑ x : ZMod q, chiQ r x = 0 := by
  have hq3 : 3 < q := by have := (Fact.out : q.Prime).two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hg_ne0 : (g : ZMod q) ≠ 0 := g.ne_zero
  have hchi_g_ne1 : chiQ r (g : ZMod q) ≠ 1 := by
    intro h1
    have hphi := congrArg (phiQ r (cbrt_eq_sq_add_add hr1 hr3)) h1
    rw [phiQ_chiQ hq hr1 hr3, if_neg hg_ne0, map_one] at hphi
    have hu1 : g ^ ((q - 1) / 3) = 1 := Units.ext (by simpa using hphi)
    have hdvd := orderOf_dvd_of_pow_eq_one hu1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hshift : chiQ r (g : ZMod q) * (∑ x : ZMod q, chiQ r x) = ∑ x : ZMod q, chiQ r x := by
    rw [Finset.mul_sum]
    simp_rw [← chiQ_mul hq hr1 hr3]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod q) hg_ne0) _ _ (fun _ => rfl)
  have hsub : (chiQ r (g : ZMod q) - 1) * (∑ x : ZMod q, chiQ r x) = 0 := by
    linear_combination hshift
  rcases chiQ_values (r := r) (g : ZMod q) hg_ne0 with h | h | h
  · exact (hchi_g_ne1 h).elim
  · rw [h] at hsub
    have hnorm : E.norm (E.omega - 1) = 3 := by simp [E.norm, E.omega]
    have hmul : E.norm ((E.omega - 1) * ∑ x : ZMod q, chiQ r x) = 0 := by rw [hsub]; simp [E.norm]
    rw [E.norm_mul, hnorm] at hmul
    exact (E.norm_eq_zero_iff _).mp (by omega)
  · rw [h] at hsub
    have hnorm : E.norm (E.omega ^ 2 - 1) = 3 := by rw [E.omega_sq]; simp [E.norm, E.omega]
    have hmul : E.norm ((E.omega ^ 2 - 1) * ∑ x : ZMod q, chiQ r x) = 0 := by rw [hsub]; simp [E.norm]
    rw [E.norm_mul, hnorm] at hmul
    exact (E.norm_eq_zero_iff _).mp (by omega)

private lemma sum_chiQ_sq_eq_zero {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    ∑ x : ZMod q, chiQ r x ^ 2 = 0 := by
  have h : ∑ x : ZMod q, chiQ r x ^ 2 = E.conjHom (∑ x : ZMod q, chiQ r x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => (chiQ_conj x).symm
  rw [h, sum_chiQ_eq_zero hq hr1 hr3, map_zero]

private def jacobiQ (r : ZMod q) : E :=
  ∑ x : ZMod q, chiQ r x * chiQ r (1 - x)

private lemma phiQ_jacobiQ_eq_zero {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    phiQ r (cbrt_eq_sq_add_add hr1 hr3) (jacobiQ r) = 0 := by
  have hq3 : 3 < q := by have := (Fact.out : q.Prime).two_le; omega
  have hsum := cbrt_eq_sq_add_add hr1 hr3
  unfold jacobiQ
  rw [map_sum]
  have hterm : ∀ x : ZMod q,
      phiQ r hsum (chiQ r x * chiQ r (1 - x)) = x ^ ((q - 1) / 3) * (1 - x) ^ ((q - 1) / 3) := by
    intro x
    rw [map_mul, phiQ_chiQ hq hr1 hr3, phiQ_chiQ hq hr1 hr3]
    have hpos : (q - 1) / 3 ≠ 0 := by omega
    by_cases hx0 : x = 0
    · simp [hx0, zero_pow hpos]
    · by_cases hx1 : 1 - x = 0
      · simp [hx0, hx1, zero_pow hpos]
      · simp [hx0, hx1]
  simp_rw [hterm]
  set k := (q - 1) / 3
  have hk_pos : 0 < k := by omega
  have h2k_lt : 2 * k < q - 1 := by omega
  have hexp : ∀ x : ZMod q, x ^ k * (1 - x) ^ k =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ZMod q) ^ j * (k.choose j : ZMod q)) * x ^ (k + j) := by
    intro x
    rw [show (1 - x : ZMod q) = (-x) + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum]
  have hpow_zero : ∑ x : ZMod q, x ^ (k + j) = 0 := by
    have hj_le : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hdeg_pos : 0 < k + j := by omega
    have hdeg_lt : k + j < q - 1 := by omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    have hord : orderOf g = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
    have hg_pow_ne1 : (g : ZMod q) ^ (k + j) ≠ 1 := by
      intro h1
      have hu1 : g ^ (k + j) = 1 := Units.ext (by simpa using h1)
      have hdvd := orderOf_dvd_of_pow_eq_one hu1
      have hle := Nat.le_of_dvd hdeg_pos hdvd
      omega
    have hshift : (g : ZMod q) ^ (k + j) * ∑ x : ZMod q, x ^ (k + j) =
        ∑ x : ZMod q, x ^ (k + j) := by
      rw [Finset.mul_sum]
      simp_rw [← mul_pow]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) _ _ (fun _ => rfl)
    have hsub : ((g : ZMod q) ^ (k + j) - 1) * ∑ x : ZMod q, x ^ (k + j) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg_pow_ne1)
  rw [hpow_zero, mul_zero]

private def gaussQ (r : ZMod q) : Conv E q := ⟨fun t => chiQ r t⟩
private def gaussQ2 (r : ZMod q) : Conv E q := ⟨fun t => chiQ r t ^ 2⟩
private def allSumQ : Conv E q := ⟨fun _ => 1⟩

private lemma gaussQ_eq_sum (r : ZMod q) :
    gaussQ r = ∑ t : ZMod q, Conv.single t (chiQ r t) := by
  apply Conv.ext; funext u
  rw [Conv.finset_sum_coeff]
  simp [gaussQ]

private lemma gaussQ2_eq_sum (r : ZMod q) :
    gaussQ2 r = ∑ t : ZMod q, Conv.single t (chiQ r t ^ 2) := by
  apply Conv.ext; funext u
  rw [Conv.finset_sum_coeff]
  simp [gaussQ2]

private lemma gaussQ_sq {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    gaussQ r * gaussQ r = Conv.single 0 (jacobiQ r) * gaussQ2 r := by
  apply Conv.ext; funext u
  rw [Conv.mul_coeff, Conv.single_zero_mul]
  dsimp only [gaussQ, gaussQ2]
  by_cases hu : u = 0
  · subst hu
    simp only [chiQ_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub]
    have hneg : ∀ b : ZMod q, chiQ r (-b) * chiQ r b = chiQ r b ^ 2 := fun b => by
      rw [show -b = (-1) * b by ring, chiQ_mul hq hr1 hr3, chiQ_neg_one hq hr1 hr3, one_mul, sq]
    simp_rw [hneg]
    exact sum_chiQ_sq_eq_zero hq hr1 hr3
  · unfold jacobiQ
    rw [Finset.sum_mul]
    rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
      (fun v => chiQ r v * chiQ r (1 - v) * chiQ r u ^ 2)
      (fun b => chiQ r (u - b) * chiQ r b)]
    intro v
    simp only [Equiv.mulLeft₀_apply]
    rw [show u - u * v = u * (1 - v) by ring, chiQ_mul hq hr1 hr3, chiQ_mul hq hr1 hr3]
    ring

private lemma gaussQ2_sq {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    gaussQ2 r * gaussQ2 r = Conv.single 0 (E.conj (jacobiQ r)) * gaussQ r := by
  apply Conv.ext; funext u
  rw [Conv.mul_coeff, Conv.single_zero_mul]
  dsimp only [gaussQ, gaussQ2]
  have hconj_j : E.conj (jacobiQ r) = ∑ x : ZMod q, chiQ r x ^ 2 * chiQ r (1 - x) ^ 2 := by
    unfold jacobiQ
    change E.conjHom (∑ x : ZMod q, chiQ r x * chiQ r (1 - x)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (chiQ_conj x) (chiQ_conj (1 - x))
  rw [hconj_j]
  by_cases hu : u = 0
  · subst hu
    simp only [chiQ_zero, mul_zero, zero_sub]
    have hneg : ∀ b : ZMod q, chiQ r (-b) ^ 2 * chiQ r b ^ 2 = chiQ r b := fun b => by
      by_cases hb : b = 0
      · simp [hb, chiQ_zero]
      rw [show -b = (-1) * b by ring, chiQ_mul hq hr1 hr3, chiQ_neg_one hq hr1 hr3, one_mul]
      calc chiQ r b ^ 2 * chiQ r b ^ 2 = chiQ r b ^ 3 * chiQ r b := by ring
        _ = chiQ r b := by rw [chiQ_cube hb, one_mul]
    simp_rw [hneg]
    exact sum_chiQ_eq_zero hq hr1 hr3
  · rw [Finset.sum_mul]
    rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
      (fun v => chiQ r v ^ 2 * chiQ r (1 - v) ^ 2 * chiQ r u)
      (fun b => chiQ r (u - b) ^ 2 * chiQ r b ^ 2)]
    intro v
    simp only [Equiv.mulLeft₀_apply]
    rw [show u - u * v = u * (1 - v) by ring, chiQ_mul hq hr1 hr3, chiQ_mul hq hr1 hr3]
    have h4 : chiQ r u ^ 2 * chiQ r u ^ 2 = chiQ r u := by
      calc chiQ r u ^ 2 * chiQ r u ^ 2 = chiQ r u ^ 3 * chiQ r u := by ring
        _ = chiQ r u := by rw [chiQ_cube hu, one_mul]
    calc chiQ r v ^ 2 * chiQ r (1 - v) ^ 2 * chiQ r u
        = chiQ r v ^ 2 * chiQ r (1 - v) ^ 2 * (chiQ r u ^ 2 * chiQ r u ^ 2) := by rw [h4]
      _ = (chiQ r u * chiQ r (1 - v)) ^ 2 * (chiQ r u * chiQ r v) ^ 2 := by ring

private lemma gaussQ_mul_gaussQ2 {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    gaussQ r * gaussQ2 r = Conv.single 0 (q : E) - allSumQ := by
  apply Conv.ext; funext u
  rw [Conv.mul_coeff, Conv.sub_coeff, Conv.single_coeff]
  dsimp only [gaussQ, gaussQ2, allSumQ]
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, zero_sub]
    have hsum : ∑ b : ZMod q, chiQ r (-b) * chiQ r b ^ 2 = ∑ b : ZMod q, if b = 0 then (0 : E) else 1 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = 0
      · simp [hb, chiQ_zero]
      · rw [if_neg hb, show -b = (-1) * b by ring, chiQ_mul hq hr1 hr3,
          chiQ_neg_one hq hr1 hr3, one_mul, ← pow_succ', chiQ_cube hb]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun b : ZMod q => ¬ b = 0)).card = q - 1 := by
      have h1 : (Finset.univ.filter (fun b : ZMod q => ¬ b = 0)) = Finset.univ.erase (0 : ZMod q) := by
        ext x; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hcard]
    have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
    rw [Nat.cast_sub hq1, Nat.cast_one]
  · rw [if_neg hu, zero_sub]
    have h1 : ∑ b : ZMod q, chiQ r (u - b) * chiQ r b ^ 2 =
        ∑ v : ZMod q, chiQ r (1 - v) * chiQ r v ^ 2 := by
      rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
        (fun v => chiQ r (1 - v) * chiQ r v ^ 2)
        (fun b => chiQ r (u - b) * chiQ r b ^ 2)]
      intro v
      simp only [Equiv.mulLeft₀_apply]
      rw [show u - u * v = u * (1 - v) by ring, chiQ_mul hq hr1 hr3, chiQ_mul hq hr1 hr3]
      calc chiQ r (1 - v) * chiQ r v ^ 2
          = chiQ r u ^ 3 * (chiQ r (1 - v) * chiQ r v ^ 2) := by rw [chiQ_cube hu, one_mul]
        _ = chiQ r u * chiQ r (1 - v) * (chiQ r u * chiQ r v) ^ 2 := by ring
    rw [h1]
    have hterm : ∀ v : ZMod q, chiQ r (1 - v) * chiQ r v ^ 2 =
        if v = 0 then 0 else chiQ r (v⁻¹ - 1) := by
      intro v
      by_cases hv : v = 0
      · simp [hv, chiQ_zero]
      · rw [if_neg hv]
        have hmul : chiQ r (v⁻¹ - 1) * chiQ r v = chiQ r (1 - v) := by
          rw [← chiQ_mul hq hr1 hr3]
          congr 1
          rw [sub_mul, inv_mul_cancel₀ hv, one_mul]
        calc chiQ r (1 - v) * chiQ r v ^ 2
            = chiQ r (v⁻¹ - 1) * chiQ r v * chiQ r v ^ 2 := by rw [hmul]
          _ = chiQ r (v⁻¹ - 1) * chiQ r v ^ 3 := by ring
          _ = chiQ r (v⁻¹ - 1) := by rw [chiQ_cube hv, mul_one]
    simp_rw [hterm]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte, add_zero]
    have hbij : ∑ v ∈ Finset.univ.erase (0 : ZMod q), (if v = 0 then (0 : E) else chiQ r (v⁻¹ - 1)) =
        ∑ w ∈ Finset.univ.erase (-1 : ZMod q), chiQ r w := by
      refine Finset.sum_nbij (fun v => v⁻¹ - 1) ?_ ?_ ?_ ?_
      · intro v hv
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hv)).1
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
        intro heq
        have : v⁻¹ = 0 := by linear_combination heq
        exact inv_ne_zero hv0 this
      · intro a _ b _ hab
        have hinv : a⁻¹ = b⁻¹ := by linear_combination hab
        simpa using congrArg Inv.inv hinv
      · intro w hw
        have hw1 : w + 1 ≠ 0 := by
          intro h; exact (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1 (by linear_combination h)
        refine ⟨(w + 1)⁻¹, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨inv_ne_zero hw1, Finset.mem_univ _⟩), ?_⟩
        simp
      · intro v hv
        rw [if_neg (Finset.mem_erase.mp hv).1]
    rw [hbij]
    have htot := sum_chiQ_eq_zero hq hr1 hr3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod q)), chiQ_neg_one hq hr1 hr3] at htot
    linear_combination htot

private lemma allSumQ_mul_gaussQ {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    allSumQ * gaussQ r = 0 := by
  apply Conv.ext; funext u
  rw [Conv.mul_coeff, Conv.zero_coeff]
  dsimp only [allSumQ, gaussQ]
  simp only [one_mul]
  exact sum_chiQ_eq_zero hq hr1 hr3

private lemma allSumQ_sq : (allSumQ (q := q)) * allSumQ = Conv.single 0 (q : E) * allSumQ := by
  apply Conv.ext; funext u
  rw [Conv.mul_coeff, Conv.single_zero_mul]
  dsimp only [allSumQ]
  simp [ZMod.card]

private lemma norm_jacobiQ {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1) :
    E.norm (jacobiQ r) = q := by
  have h1 : (gaussQ r * gaussQ r) * (gaussQ2 r * gaussQ2 r) =
      Conv.single 0 (jacobiQ r * E.conj (jacobiQ r)) * (gaussQ r * gaussQ2 r) := by
    rw [gaussQ_sq hq hr1 hr3, gaussQ2_sq hq hr1 hr3]
    have hs : Conv.single (0 : ZMod q) (jacobiQ r) *
        Conv.single 0 (E.conj (jacobiQ r)) =
        Conv.single 0 (jacobiQ r * E.conj (jacobiQ r)) := by
      rw [Conv.single_mul_single, zero_add]
    calc Conv.single 0 (jacobiQ r) * gaussQ2 r *
          (Conv.single 0 (E.conj (jacobiQ r)) * gaussQ r)
        = (Conv.single 0 (jacobiQ r) * Conv.single 0 (E.conj (jacobiQ r))) *
          (gaussQ r * gaussQ2 r) := by ring
      _ = Conv.single 0 (jacobiQ r * E.conj (jacobiQ r)) * (gaussQ r * gaussQ2 r) := by rw [hs]
  have h2 : (gaussQ r * gaussQ r) * (gaussQ2 r * gaussQ2 r) =
      Conv.single 0 (q : E) * (gaussQ r * gaussQ2 r) := by
    calc (gaussQ r * gaussQ r) * (gaussQ2 r * gaussQ2 r)
        = (gaussQ r * gaussQ2 r) * (gaussQ r * gaussQ2 r) := by ring
      _ = (Conv.single 0 (q : E) - allSumQ) * (Conv.single 0 (q : E) - allSumQ) := by
          rw [gaussQ_mul_gaussQ2 hq hr1 hr3]
      _ = Conv.single 0 (q : E) * Conv.single 0 (q : E) -
          2 * (Conv.single 0 (q : E) * allSumQ) + allSumQ * allSumQ := by ring
      _ = Conv.single 0 (q : E) * (Conv.single 0 (q : E) - allSumQ) := by
          rw [allSumQ_sq]; ring
      _ = Conv.single 0 (q : E) * (gaussQ r * gaussQ2 r) := by
          rw [gaussQ_mul_gaussQ2 hq hr1 hr3]
  have heq := h1.symm.trans h2
  have hat1 := congrArg (fun f : Conv E q => f.coeff 1) heq
  rw [Conv.single_zero_mul, Conv.single_zero_mul, gaussQ_mul_gaussQ2 hq hr1 hr3,
    Conv.sub_coeff, Conv.single_coeff, if_neg (one_ne_zero (α := ZMod q))] at hat1
  change jacobiQ r * E.conj (jacobiQ r) * (0 - 1) = (q : E) * (0 - 1) at hat1
  rw [zero_sub, mul_neg_one, mul_neg_one, neg_inj, E.mul_conj] at hat1
  have hre := congrArg E.re hat1
  simpa using hre

private lemma jacobiQ_dvd_of_phiQ_eq_zero {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    {z : E} (hz : phiQ r (cbrt_eq_sq_add_add hr1 hr3) z = 0) :
    ∃ w : E, z = w * jacobiQ r ∧ E.norm w * q = E.norm z := by
  have hsum := cbrt_eq_sq_add_add hr1 hr3
  set J := jacobiQ r
  have hJ : phiQ r hsum J = 0 := phiQ_jacobiQ_eq_zero hq hr1 hr3
  have hnormJ : E.norm J = q := norm_jacobiQ hq hr1 hr3
  have hre_z : (z.re : ZMod q) = -(z.im : ZMod q) * r := by
    have : (z.re : ZMod q) + (z.im : ZMod q) * r = 0 := hz
    linear_combination this
  have hre_J : (J.re : ZMod q) = -(J.im : ZMod q) * r := by
    have : (J.re : ZMod q) + (J.im : ZMod q) * r = 0 := hJ
    linear_combination this
  have hprod_re : ((z * E.conj J).re : ZMod q) = 0 := by
    simp only [E.mul_re, E.conj, Int.cast_sub, Int.cast_mul, Int.cast_neg]
    rw [hre_z, hre_J]
    linear_combination (z.im : ZMod q) * (J.im : ZMod q) * hsum
  have hprod_im : ((z * E.conj J).im : ZMod q) = 0 := by
    simp only [E.mul_im, E.conj, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
    rw [hre_z, hre_J]
    ring
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hprod_re
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hprod_im
  have hmul : z * E.conj J = (q : E) * ⟨u, v⟩ := by
    apply E.ext
    · simp only [E.mul_re, E.natCast_re, E.natCast_im, zero_mul, sub_zero]; exact hu
    · simp only [E.mul_im, E.natCast_re, E.natCast_im, zero_mul, add_zero, sub_zero]; exact hv
  have hq_mul : (q : E) * z = (q : E) * (⟨u, v⟩ * J) := by
    calc (q : E) * z = z * (E.norm J : E) := by rw [hnormJ, mul_comm]; rfl
      _ = z * (J * E.conj J) := by rw [E.mul_conj]
      _ = (z * E.conj J) * J := by ring
      _ = (q : E) * ⟨u, v⟩ * J := by rw [hmul]
      _ = (q : E) * (⟨u, v⟩ * J) := by ring
  have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hz_eq : z = ⟨u, v⟩ * J := by
    apply E.ext
    · have h1 := congrArg E.re hq_mul
      simp only [E.mul_re, E.natCast_re, E.natCast_im, zero_mul, sub_zero] at h1
      exact mul_left_cancel₀ hq_ne h1
    · have h1 := congrArg E.im hq_mul
      simp only [E.mul_im, E.natCast_re, E.natCast_im, zero_mul, add_zero, sub_zero] at h1
      exact mul_left_cancel₀ hq_ne h1
  refine ⟨⟨u, v⟩, hz_eq, ?_⟩
  rw [hz_eq, E.norm_mul, hnormJ]

private lemma gaussQ_pow_three_mul_add_one {r : ZMod q} (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    (k : ℕ) :
    gaussQ r ^ (3 * k + 1) =
      Conv.single 0 (((q : E) * jacobiQ r) ^ k) * gaussQ r := by
  induction k with
  | zero =>
    apply Conv.ext; funext u
    simp only [mul_zero, zero_add, pow_one, pow_zero, Conv.single_zero_mul, one_mul]
  | succ k ih =>
    have h4 : gaussQ r ^ 4 = Conv.single 0 ((q : E) * jacobiQ r) * gaussQ r := by
      calc gaussQ r ^ 4 = (gaussQ r * gaussQ r) * gaussQ r * gaussQ r := by ring
        _ = Conv.single 0 (jacobiQ r) * (gaussQ r * gaussQ2 r) * gaussQ r := by
            rw [gaussQ_sq hq hr1 hr3]; ring
        _ = Conv.single 0 (jacobiQ r) *
            (Conv.single 0 (q : E) - allSumQ) * gaussQ r := by
            rw [gaussQ_mul_gaussQ2 hq hr1 hr3]
        _ = (Conv.single 0 (jacobiQ r) * Conv.single 0 (q : E)) * gaussQ r -
            Conv.single 0 (jacobiQ r) * (allSumQ * gaussQ r) := by ring
        _ = Conv.single 0 ((q : E) * jacobiQ r) * gaussQ r := by
            rw [allSumQ_mul_gaussQ hq hr1 hr3, mul_zero, sub_zero,
              Conv.single_mul_single, zero_add, mul_comm (jacobiQ r)]
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add, ih]
    calc Conv.single 0 (((q : E) * jacobiQ r) ^ k) * gaussQ r * gaussQ r ^ 3
        = Conv.single 0 (((q : E) * jacobiQ r) ^ k) * gaussQ r ^ 4 := by ring
      _ = Conv.single 0 (((q : E) * jacobiQ r) ^ k) *
          (Conv.single 0 ((q : E) * jacobiQ r) * gaussQ r) := by rw [h4]
      _ = (Conv.single 0 (((q : E) * jacobiQ r) ^ k) *
           Conv.single 0 ((q : E) * jacobiQ r)) * gaussQ r := by ring
      _ = Conv.single 0 (((q : E) * jacobiQ r) ^ (k + 1)) * gaussQ r := by
          rw [Conv.single_mul_single, zero_add, pow_succ]

/-! ### Frobenius reduction modulo `p` -/

private lemma frobenius_gauss_split {p : ℕ} [Fact p.Prime] {r : ZMod q}
    (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    (hp1 : p % 3 = 1) (hpq : p ≠ q) :
    Ep.toEp p (((q : E) * jacobiQ r) ^ ((p - 1) / 3)) =
      Ep.toEp p (chiQ r (p : ZMod q) ^ 2) := by
  let G : Conv (Ep p) q := Conv.mapHom (Ep.toEp p) (gaussQ r)
  have hG_sum : G = ∑ t : ZMod q, Conv.single t (Ep.toEp p (chiQ r t)) := by
    apply Conv.ext; funext u
    rw [Conv.finset_sum_coeff]
    simp [G, Conv.mapHom, gaussQ]
  have hGp_frob : G ^ p = ∑ t : ZMod q, Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t)) := by
    rw [hG_sum, Conv.sum_pow_char]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Conv.single_pow]
    congr 1
    by_cases ht : t = 0
    · simp [ht, chiQ_zero, zero_pow (Fact.out : p.Prime).ne_zero]
    · rcases chiQ_values (r := r) t ht with h | h | h <;> rw [h]
      · simp
      · rw [Ep.toEp_omega, Ep.omega_pow_mod_three, hp1, pow_one]
      · rw [map_pow, Ep.toEp_omega, ← pow_mul, Ep.omega_pow_mod_three,
          show 2 * p % 3 = 2 by omega]
  have hp_ne0 : (p : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    exact hpq ((Fact.out : p.Prime).dvd_iff_eq (Fact.out : q.Prime).ne_one |>.mp hdvd)
  have hGp_shift : G ^ p = Conv.single 0 (Ep.toEp p (chiQ r (p : ZMod q) ^ 2)) * G := by
    rw [hGp_frob]
    apply Conv.ext; funext u
    rw [Conv.finset_sum_coeff, Conv.single_zero_mul]
    have hlhs : (∑ t : ZMod q, (Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t))).coeff u) =
        Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u)) := by
      rw [Finset.sum_eq_single ((p : ZMod q)⁻¹ * u)]
      · rw [← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul, Conv.single_coeff, if_pos rfl]
      · intro t _ hne
        rw [Conv.single_coeff, if_neg]
        intro h
        exact hne (by rw [h, ← mul_assoc, inv_mul_cancel₀ hp_ne0, one_mul])
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs]
    change Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u)) =
      Ep.toEp p (chiQ r (p : ZMod q) ^ 2) * Ep.toEp p (chiQ r u)
    rw [← map_mul]
    congr 1
    have hmul : chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u) = chiQ r u := by
      rw [← chiQ_mul hq hr1 hr3, ← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul]
    calc chiQ r ((p : ZMod q)⁻¹ * u)
        = chiQ r (p : ZMod q) ^ 3 * chiQ r ((p : ZMod q)⁻¹ * u) := by rw [chiQ_cube hp_ne0, one_mul]
      _ = chiQ r (p : ZMod q) ^ 2 * (chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u)) := by ring
      _ = chiQ r (p : ZMod q) ^ 2 * chiQ r u := by rw [hmul]
  have hGp_alg : G ^ p =
      Conv.single 0 (Ep.toEp p (((q : E) * jacobiQ r) ^ ((p - 1) / 3))) * G := by
    have hpow := gaussQ_pow_three_mul_add_one hq hr1 hr3 ((p - 1) / 3)
    rw [show 3 * ((p - 1) / 3) + 1 = p by omega] at hpow
    have hmap_pow := congrArg (Conv.mapHom (Ep.toEp p)) hpow
    rw [map_pow, map_mul] at hmap_pow
    have hsingle : Conv.mapHom (Ep.toEp p) (Conv.single (0 : ZMod q) (((q : E) * jacobiQ r) ^ ((p - 1) / 3))) =
        Conv.single 0 (Ep.toEp p (((q : E) * jacobiQ r) ^ ((p - 1) / 3))) := by
      apply Conv.ext; funext u
      simp only [Conv.mapHom, Conv.single_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs <;> simp
    rw [hsingle] at hmap_pow
    exact hmap_pow
  have h1 := congrArg (fun f : Conv (Ep p) q => f.coeff 1) (hGp_alg.symm.trans hGp_shift)
  rw [Conv.single_zero_mul, Conv.single_zero_mul] at h1
  have hG1 : G.coeff 1 = 1 := by simp [G, Conv.mapHom, gaussQ, chiQ_one]
  simpa [hG1] using h1

private lemma frobenius_gauss_inert {p : ℕ} [Fact p.Prime] {r : ZMod q}
    (hq : q % 3 = 1) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1)
    (hp2 : p % 3 = 2) (hpq : p ≠ q) :
    Ep.toEp p (jacobiQ r) ^ ((p ^ 2 - 1) / 3) = Ep.toEp p (chiQ r (p : ZMod q)) := by
  let G : Conv (Ep p) q := Conv.mapHom (Ep.toEp p) (gaussQ r)
  let G2 : Conv (Ep p) q := Conv.mapHom (Ep.toEp p) (gaussQ2 r)
  have hG_sum : G = ∑ t : ZMod q, Conv.single t (Ep.toEp p (chiQ r t)) := by
    apply Conv.ext; funext u; rw [Conv.finset_sum_coeff]; simp [G, Conv.mapHom, gaussQ]
  have hG2_sum : G2 = ∑ t : ZMod q, Conv.single t (Ep.toEp p (chiQ r t ^ 2)) := by
    apply Conv.ext; funext u; rw [Conv.finset_sum_coeff]; simp [G2, Conv.mapHom, gaussQ2]
  have hp_ne0 : (p : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    exact hpq ((Fact.out : p.Prime).dvd_iff_eq (Fact.out : q.Prime).ne_one |>.mp hdvd)
  have hGp_frob : G ^ p = ∑ t : ZMod q, Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t ^ 2)) := by
    rw [hG_sum, Conv.sum_pow_char]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Conv.single_pow]
    congr 1
    by_cases ht : t = 0
    · simp [ht, chiQ_zero, zero_pow (Fact.out : p.Prime).ne_zero]
    · rcases chiQ_values (r := r) t ht with h | h | h <;> rw [h]
      · simp
      · rw [map_pow, Ep.toEp_omega, Ep.omega_pow_mod_three, hp2]
      · simp only [map_pow, Ep.toEp_omega, ← pow_mul]
        rw [Ep.omega_pow_mod_three (2 * p), Ep.omega_pow_mod_three (2 * 2),
          show 2 * p % 3 = 1 by omega, show 2 * 2 % 3 = 1 by omega]
  have hG2p_frob : G2 ^ p = ∑ t : ZMod q, Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t)) := by
    rw [hG2_sum, Conv.sum_pow_char]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Conv.single_pow]
    congr 1
    by_cases ht : t = 0
    · simp [ht, chiQ_zero, zero_pow (Fact.out : p.Prime).ne_zero]
    · rcases chiQ_values (r := r) t ht with h | h | h <;> rw [h]
      · simp
      · rw [map_pow, Ep.toEp_omega, ← pow_mul, Ep.omega_pow_mod_three,
          show 2 * p % 3 = 1 by omega, pow_one]
      · simp only [map_pow, Ep.toEp_omega, ← pow_mul]
        rw [Ep.omega_pow_mod_three, show 2 * 2 * p % 3 = 2 by omega]
  have hGp_shift : G ^ p = Conv.single 0 (Ep.toEp p (chiQ r (p : ZMod q))) * G2 := by
    rw [hGp_frob]
    apply Conv.ext; funext u
    rw [Conv.finset_sum_coeff, Conv.single_zero_mul]
    have hlhs : (∑ t : ZMod q, (Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t ^ 2))).coeff u) =
        Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u) ^ 2) := by
      rw [Finset.sum_eq_single ((p : ZMod q)⁻¹ * u)]
      · rw [← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul, Conv.single_coeff, if_pos rfl]
      · intro t _ hne
        rw [Conv.single_coeff, if_neg]
        intro h; exact hne (by rw [h, ← mul_assoc, inv_mul_cancel₀ hp_ne0, one_mul])
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs]
    change Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u) ^ 2) =
      Ep.toEp p (chiQ r (p : ZMod q)) * Ep.toEp p (chiQ r u ^ 2)
    rw [← map_mul]
    congr 1
    have hmul : chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u) = chiQ r u := by
      rw [← chiQ_mul hq hr1 hr3, ← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul]
    calc chiQ r ((p : ZMod q)⁻¹ * u) ^ 2
        = chiQ r (p : ZMod q) ^ 3 * chiQ r ((p : ZMod q)⁻¹ * u) ^ 2 := by rw [chiQ_cube hp_ne0, one_mul]
      _ = chiQ r (p : ZMod q) * (chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u)) ^ 2 := by ring
      _ = chiQ r (p : ZMod q) * chiQ r u ^ 2 := by rw [hmul]
  have hG2p_shift : G2 ^ p = Conv.single 0 (Ep.toEp p (chiQ r (p : ZMod q) ^ 2)) * G := by
    rw [hG2p_frob]
    apply Conv.ext; funext u
    rw [Conv.finset_sum_coeff, Conv.single_zero_mul]
    have hlhs : (∑ t : ZMod q, (Conv.single ((p : ZMod q) * t) (Ep.toEp p (chiQ r t))).coeff u) =
        Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u)) := by
      rw [Finset.sum_eq_single ((p : ZMod q)⁻¹ * u)]
      · rw [← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul, Conv.single_coeff, if_pos rfl]
      · intro t _ hne
        rw [Conv.single_coeff, if_neg]
        intro h; exact hne (by rw [h, ← mul_assoc, inv_mul_cancel₀ hp_ne0, one_mul])
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs]
    change Ep.toEp p (chiQ r ((p : ZMod q)⁻¹ * u)) =
      Ep.toEp p (chiQ r (p : ZMod q) ^ 2) * Ep.toEp p (chiQ r u)
    rw [← map_mul]
    congr 1
    have hmul : chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u) = chiQ r u := by
      rw [← chiQ_mul hq hr1 hr3, ← mul_assoc, mul_inv_cancel₀ hp_ne0, one_mul]
    calc chiQ r ((p : ZMod q)⁻¹ * u)
        = chiQ r (p : ZMod q) ^ 3 * chiQ r ((p : ZMod q)⁻¹ * u) := by rw [chiQ_cube hp_ne0, one_mul]
      _ = chiQ r (p : ZMod q) ^ 2 * (chiQ r (p : ZMod q) * chiQ r ((p : ZMod q)⁻¹ * u)) := by ring
      _ = chiQ r (p : ZMod q) ^ 2 * chiQ r u := by rw [hmul]
  have hchi_p_pow : Ep.toEp p (chiQ r (p : ZMod q)) ^ p = Ep.toEp p (chiQ r (p : ZMod q) ^ 2) := by
    rcases chiQ_values (r := r) (p : ZMod q) hp_ne0 with h | h | h <;> rw [h]
    · simp
    · rw [map_pow, Ep.toEp_omega, Ep.omega_pow_mod_three, hp2]
    · simp only [map_pow, Ep.toEp_omega, ← pow_mul]
      rw [Ep.omega_pow_mod_three (2 * p), Ep.omega_pow_mod_three (2 * 2),
        show 2 * p % 3 = 1 by omega, show 2 * 2 % 3 = 1 by omega]
  have hGp2_shift : G ^ (p ^ 2) = Conv.single 0 (Ep.toEp p (chiQ r (p : ZMod q))) * G := by
    rw [sq, pow_mul, hGp_shift, mul_pow, Conv.single_pow, mul_zero, hchi_p_pow,
      hG2p_shift, ← mul_assoc, Conv.single_mul_single, zero_add, ← map_mul]
    congr 2
    apply congrArg (Ep.toEp p)
    calc chiQ r (p : ZMod q) ^ 2 * chiQ r (p : ZMod q) ^ 2
        = chiQ r (p : ZMod q) ^ 3 * chiQ r (p : ZMod q) := by ring
      _ = chiQ r (p : ZMod q) := by rw [chiQ_cube hp_ne0, one_mul]
  have hGp2_alg : G ^ (p ^ 2) =
      Conv.single 0 (Ep.toEp p (((q : E) * jacobiQ r) ^ ((p ^ 2 - 1) / 3))) * G := by
    have hdiv3 : 3 * ((p ^ 2 - 1) / 3) + 1 = p ^ 2 := by
      have hp2_mod : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp2]
      have hp1 : 1 ≤ p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
      omega
    have hpow := gaussQ_pow_three_mul_add_one hq hr1 hr3 ((p ^ 2 - 1) / 3)
    rw [hdiv3] at hpow
    have hmap_pow := congrArg (Conv.mapHom (Ep.toEp p)) hpow
    rw [map_pow, map_mul] at hmap_pow
    have hsingle : Conv.mapHom (Ep.toEp p) (Conv.single (0 : ZMod q) (((q : E) * jacobiQ r) ^ ((p ^ 2 - 1) / 3))) =
        Conv.single 0 (Ep.toEp p (((q : E) * jacobiQ r) ^ ((p ^ 2 - 1) / 3))) := by
      apply Conv.ext; funext u
      simp only [Conv.mapHom, Conv.single_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs <;> simp
    rw [hsingle] at hmap_pow
    exact hmap_pow
  have h1 := congrArg (fun f : Conv (Ep p) q => f.coeff 1) (hGp2_alg.symm.trans hGp2_shift)
  rw [Conv.single_zero_mul, Conv.single_zero_mul] at h1
  have hG1 : G.coeff 1 = 1 := by simp [G, Conv.mapHom, gaussQ, chiQ_one]
  rw [hG1, mul_one, mul_one, map_pow, map_mul, mul_pow] at h1
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    exact hpq ((Fact.out : q.Prime).dvd_iff_eq (Fact.out : p.Prime).ne_one |>.mp hdvd).symm
  have hq_pow : Ep.toEp p (q : E) ^ ((p ^ 2 - 1) / 3) = 1 := by
    have hdiv : (p - 1) * ((p + 1) / 3) = (p ^ 2 - 1) / 3 := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      have h3 : 3 * ((p + 1) / 3) = p + 1 := by omega
      have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
        zify [hp1, show 1 ≤ p ^ 2 by nlinarith]; ring
      have : 3 * ((p - 1) * ((p + 1) / 3)) = p ^ 2 - 1 := by
        calc 3 * ((p - 1) * ((p + 1) / 3)) = (p - 1) * (3 * ((p + 1) / 3)) := by ring
          _ = (p - 1) * (p + 1) := by rw [h3]
          _ = p ^ 2 - 1 := hmul
      omega
    rw [Ep.toEp_natCast, ← hdiv, pow_mul, Ep.zmod_pow_card_sub_one hq_ne0, one_pow]
  rwa [hq_pow, one_mul] at h1

end Jacobi

/-! ### Gauss 2D lattice reduction in `E` -/

private lemma gauss_lattice_short_vector {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (p : ℤ) ∣ (x - t * y) ∧ E.norm ⟨x, y⟩ ≤ p := by
  let t' : ℤ := if t % (p : ℤ) ≤ (p : ℤ) / 2 then t % (p : ℤ) else t % (p : ℤ) - (p : ℤ)
  have ht_mod : (p : ℤ) ∣ (t - t') := by
    dsimp only [t']
    split_ifs
    · exact ⟨t / (p : ℤ), by have := Int.mul_ediv_add_emod t (p : ℤ); linarith⟩
    · exact ⟨t / (p : ℤ) + 1, by have := Int.mul_ediv_add_emod t (p : ℤ); linarith⟩
  have ht'_abs : |t'| ≤ (p : ℤ) / 2 := by
    have h0 : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (by omega)
    have hlt : t % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos t (by omega)
    dsimp only [t']
    split_ifs <;> rw [abs_le] <;> omega
  have hnorm_t' : E.norm ⟨t', 1⟩ < (p : ℤ) ^ 2 := by
    unfold E.norm; dsimp only
    have hle : t' ^ 2 ≤ ((p : ℤ) / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht'_abs 2
    have habs : -t' ≤ (p : ℤ) / 2 := by linarith [(abs_le.mp ht'_abs).1]
    have hp2 : (2 : ℤ) * ((p : ℤ) / 2) ≤ (p : ℤ) := by omega
    have hp2_nn : (0 : ℤ) ≤ (p : ℤ) / 2 := by omega
    have hp2_sq : 4 * ((p : ℤ) / 2) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith
    have hp5z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    nlinarith
  let P : ℕ → Prop := fun N =>
    0 < N ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (p : ℤ) ∣ (x - t' * y) ∧ E.norm ⟨x, y⟩ = N
  have hex : ∃ N : ℕ, P N := by
    have hpos : 0 < E.norm ⟨t', 1⟩ := by
      have hne : (⟨t', 1⟩ : E) ≠ 0 := fun h => by have := congrArg E.im h; simp at this
      have hge := E.norm_nonneg ⟨t', 1⟩
      have hnz : E.norm ⟨t', 1⟩ ≠ 0 := mt (E.norm_eq_zero_iff _).mp hne
      omega
    refine ⟨(E.norm ⟨t', 1⟩).toNat, by omega, t', 1, Or.inr one_ne_zero, ⟨0, by ring⟩, ?_⟩
    exact (Int.toNat_of_nonneg hpos.le).symm
  classical
  let N₁ := Nat.find hex
  have hN₁ : P N₁ := Nat.find_spec hex
  have hmin : ∀ N < N₁, ¬ P N := fun N hlt => Nat.find_min hex hlt
  obtain ⟨hN₁_pos, x₁, y₁, hnz₁, hdvd₁, hnorm₁⟩ := hN₁
  have hN₁_lt_p2 : (N₁ : ℤ) < (p : ℤ) ^ 2 := by
    have hle : N₁ ≤ (E.norm ⟨t', 1⟩).toNat := by
      by_contra! hgt
      have hpos : 0 < E.norm ⟨t', 1⟩ := by
        have hne : (⟨t', 1⟩ : E) ≠ 0 := fun h => by have := congrArg E.im h; simp at this
        have hge := E.norm_nonneg ⟨t', 1⟩
        have hnz : E.norm ⟨t', 1⟩ ≠ 0 := mt (E.norm_eq_zero_iff _).mp hne
        omega
      exact hmin _ hgt ⟨by omega, t', 1, Or.inr one_ne_zero, ⟨0, by ring⟩,
        (Int.toNat_of_nonneg hpos.le).symm⟩
    have hpos : 0 ≤ E.norm ⟨t', 1⟩ := E.norm_nonneg _
    omega
  have hgcd1 : Int.gcd x₁ y₁ = 1 := by
    set d := Int.gcd x₁ y₁
    have hd_pos : 0 < d := by
      have : d ≠ 0 := by
        intro h0
        have hx0 := Int.gcd_eq_zero_iff.mp h0
        rcases hnz₁ with h | h <;> exact h (by tauto)
      omega
    by_contra hd_ne1
    have hd2 : 2 ≤ d := by omega
    obtain ⟨u, hu⟩ : (d : ℤ) ∣ x₁ := Int.gcd_dvd_left (a := x₁) (b := y₁)
    obtain ⟨v, hv⟩ : (d : ℤ) ∣ y₁ := Int.gcd_dvd_right (a := x₁) (b := y₁)
    have hnorm_d : E.norm ⟨x₁, y₁⟩ = (d : ℤ) ^ 2 * E.norm ⟨u, v⟩ := by
      unfold E.norm; dsimp only; rw [hu, hv]; ring
    have hnuv_pos : 0 < E.norm ⟨u, v⟩ := by
      have hne : (⟨u, v⟩ : E) ≠ 0 := by
        intro h0
        have hu0 : u = 0 := congrArg E.re h0
        have hv0 : v = 0 := congrArg E.im h0
        rw [hu0, mul_zero] at hu; rw [hv0, mul_zero] at hv
        rcases hnz₁ with h | h
        · exact h hu
        · exact h hv
      have hge0 := E.norm_nonneg ⟨u, v⟩
      have hnz0 : E.norm ⟨u, v⟩ ≠ 0 := mt (E.norm_eq_zero_iff _).mp hne
      omega
    have hnd_p : ¬ (p : ℤ) ∣ (d : ℤ) := by
      intro hpd
      have hle : (p : ℤ) ≤ (d : ℤ) := Int.le_of_dvd (by omega) hpd
      have hge : (p : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hcop : IsCoprime (p : ℤ) (d : ℤ) := by
      have hcop_nat : Nat.Coprime p d := by
        rw [hp.coprime_iff_not_dvd]
        intro h; exact hnd_p (Int.natCast_dvd_natCast.mpr h)
      exact Nat.isCoprime_iff_coprime.mpr hcop_nat
    have hdvd_uv : (p : ℤ) ∣ (u - t' * v) := by
      have hmul : (p : ℤ) ∣ (d : ℤ) * (u - t' * v) := by
        have : (d : ℤ) * (u - t' * v) = x₁ - t' * y₁ := by rw [hu, hv]; ring
        rw [this]; exact hdvd₁
      exact hcop.dvd_of_dvd_mul_left hmul
    have hlt : (E.norm ⟨u, v⟩).toNat < N₁ := by
      have hd4 : (4 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
      have hltz : E.norm ⟨u, v⟩ < (N₁ : ℤ) := by nlinarith
      omega
    have hnz_uv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      rw [h.1, mul_zero] at hu; rw [h.2, mul_zero] at hv
      rcases hnz₁ with h1 | h1
      · exact h1 hu
      · exact h1 hv
    exact hmin _ hlt ⟨by omega, u, v, hnz_uv, hdvd_uv, (Int.toNat_of_nonneg hnuv_pos.le).symm⟩
  obtain ⟨m, hm⟩ := hdvd₁
  have hgcd_my : Int.gcd m y₁ = 1 := by
    set d := Int.gcd m y₁
    have h1 : (d : ℤ) ∣ m := Int.gcd_dvd_left (a := m) (b := y₁)
    have h2 : (d : ℤ) ∣ y₁ := Int.gcd_dvd_right (a := m) (b := y₁)
    have hd_dvd_x1 : (d : ℤ) ∣ x₁ := by
      have hx : x₁ = t' * y₁ + (p : ℤ) * m := by linarith
      rw [hx]; exact dvd_add (dvd_mul_of_dvd_right h2 t') (dvd_mul_of_dvd_right h1 (p : ℤ))
    have hd_dvd_1 : d ∣ Int.gcd x₁ y₁ := Int.dvd_gcd hd_dvd_x1 h2
    rw [hgcd1] at hd_dvd_1
    exact Nat.eq_one_of_dvd_one hd_dvd_1
  have hbez := Int.gcd_eq_gcd_ab m y₁
  rw [hgcd_my, Nat.cast_one] at hbez
  let y₂₀ : ℤ := Int.gcdA m y₁
  let r₀ : ℤ := -Int.gcdB m y₁
  have hdet0 : m * y₂₀ - r₀ * y₁ = 1 := by
    dsimp only [y₂₀, r₀]; linarith
  let x₂₀ : ℤ := t' * y₂₀ + (p : ℤ) * r₀
  let B₀ : ℤ := 2 * x₁ * x₂₀ - x₁ * y₂₀ - y₁ * x₂₀ + 2 * y₁ * y₂₀
  let q_int : ℤ := (B₀ + (N₁ : ℤ)) / (2 * (N₁ : ℤ))
  let x₂ : ℤ := x₂₀ - q_int * x₁
  let y₂ : ℤ := y₂₀ - q_int * y₁
  have hB_eq : 2 * x₁ * x₂ - x₁ * y₂ - y₁ * x₂ + 2 * y₁ * y₂ = B₀ - 2 * q_int * (N₁ : ℤ) := by
    dsimp only [x₂, y₂, B₀]
    rw [← hnorm₁]; unfold E.norm; ring
  have hB_bound : |2 * x₁ * x₂ - x₁ * y₂ - y₁ * x₂ + 2 * y₁ * y₂| ≤ (N₁ : ℤ) := by
    rw [hB_eq, abs_le]
    have h2N : 0 < 2 * (N₁ : ℤ) := by omega
    have hmod := Int.mul_ediv_add_emod (B₀ + (N₁ : ℤ)) (2 * (N₁ : ℤ))
    have h0 := Int.emod_nonneg (B₀ + (N₁ : ℤ)) h2N.ne'
    have hlt := Int.emod_lt_of_pos (B₀ + (N₁ : ℤ)) h2N
    dsimp only [q_int] at hmod ⊢
    constructor <;> linarith
  have hdet : x₁ * y₂ - y₁ * x₂ = (p : ℤ) := by
    dsimp only [x₂, y₂, x₂₀]
    calc x₁ * (y₂₀ - q_int * y₁) - y₁ * (t' * y₂₀ + (p : ℤ) * r₀ - q_int * x₁)
        = (x₁ - t' * y₁) * y₂₀ - (p : ℤ) * r₀ * y₁ := by ring
      _ = (p : ℤ) * m * y₂₀ - (p : ℤ) * r₀ * y₁ := by rw [hm]
      _ = (p : ℤ) * (m * y₂₀ - r₀ * y₁) := by ring
      _ = (p : ℤ) := by rw [hdet0, mul_one]
  have hdvd₂ : (p : ℤ) ∣ (x₂ - t' * y₂) := by
    refine ⟨r₀ - q_int * m, ?_⟩
    dsimp only [x₂, y₂, x₂₀]
    linear_combination -q_int * hm
  have hnz₂ : x₂ ≠ 0 ∨ y₂ ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at hdet; simp at hdet; omega
  have hnorm₂_pos : 0 < E.norm ⟨x₂, y₂⟩ := by
    have hne : (⟨x₂, y₂⟩ : E) ≠ 0 := by
      intro h0; rcases hnz₂ with h | h
      · exact h (congrArg E.re h0)
      · exact h (congrArg E.im h0)
    have hge0 := E.norm_nonneg ⟨x₂, y₂⟩
    have hnz0 : E.norm ⟨x₂, y₂⟩ ≠ 0 := mt (E.norm_eq_zero_iff _).mp hne
    omega
  have hN₁_le_N₂ : (N₁ : ℤ) ≤ E.norm ⟨x₂, y₂⟩ := by
    by_contra! hlt
    exact hmin (E.norm ⟨x₂, y₂⟩).toNat (by omega)
      ⟨by omega, x₂, y₂, hnz₂, hdvd₂, (Int.toNat_of_nonneg hnorm₂_pos.le).symm⟩
  have hlag : 4 * (N₁ : ℤ) * E.norm ⟨x₂, y₂⟩ - (2 * x₁ * x₂ - x₁ * y₂ - y₁ * x₂ + 2 * y₁ * y₂) ^ 2 =
      3 * (x₁ * y₂ - y₁ * x₂) ^ 2 := by
    rw [← hnorm₁]; unfold E.norm; ring
  rw [hdet] at hlag
  have hB2 : (2 * x₁ * x₂ - x₁ * y₂ - y₁ * x₂ + 2 * y₁ * y₂) ^ 2 ≤ (N₁ : ℤ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB_bound 2
  have hN₁_le_p : (N₁ : ℤ) ≤ (p : ℤ) := by
    have hsq : (N₁ : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith
    nlinarith
  have hdvd_orig : (p : ℤ) ∣ (x₁ - t * y₁) := by
    have : x₁ - t * y₁ = (x₁ - t' * y₁) - (t - t') * y₁ := by ring
    rw [this]
    exact dvd_sub ⟨m, hm⟩ (dvd_mul_of_dvd_left ht_mod y₁)
  exact ⟨x₁, y₁, hnz₁, hdvd_orig, by rw [hnorm₁]; exact hN₁_le_p⟩

/-! ### Main cubic separation theorem (`e ≠ 3`) -/

private lemma exists_noncube_zmod (p : ℕ) [Fact p.Prime] (hp1 : p % 3 = 1) :
    ∃ g : ZMod p, g ≠ 0 ∧ g ^ ((p - 1) / 3) ≠ 1 := by
  have hp3 : 3 < p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  refine ⟨(g : ZMod p), g.ne_zero, ?_⟩
  intro h1
  have hu1 : g ^ ((p - 1) / 3) = 1 := Units.ext (by simpa using h1)
  have hdvd := orderOf_dvd_of_pow_eq_one hu1
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma exists_noncube_ep_inert (p : ℕ) [Fact p.Prime] (hp2 : p % 3 = 2) (hp_odd : p ≠ 2) :
    ∃ t : ZMod p, (⟨t, 1⟩ : Ep p) ^ ((p ^ 2 - 1) / 3) ≠ 1 := by
  have : IsDomain (Ep p) := Ep.isDomain_of_inert hp2 hp_odd
  let _ : Field (Ep p) := Fintype.fieldOfDomain (Ep p)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Ep p)ˣ)
  have hcard : Nat.card (Ep p)ˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Ep.card_ep]
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hne1 : (g : Ep p) ^ ((p ^ 2 - 1) / 3) ≠ 1 := by
    intro h1
    have hu1 : g ^ ((p ^ 2 - 1) / 3) = 1 := Units.ext (by simpa using h1)
    have hdvd := orderOf_dvd_of_pow_eq_one hu1
    have hp2_ge : 4 ≤ p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdiv : (p - 1) * ((p + 1) / 3) = (p ^ 2 - 1) / 3 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have h3 : 3 * ((p + 1) / 3) = p + 1 := by omega
    have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      zify [hp1, show 1 ≤ p ^ 2 by nlinarith]; ring
    have : 3 * ((p - 1) * ((p + 1) / 3)) = p ^ 2 - 1 := by
      calc 3 * ((p - 1) * ((p + 1) / 3)) = (p - 1) * (3 * ((p + 1) / 3)) := by ring
        _ = (p - 1) * (p + 1) := by rw [h3]
        _ = p ^ 2 - 1 := hmul
    omega
  have him_ne0 : (g : Ep p).im ≠ 0 := by
    intro him0
    have hre_ne0 : (g : Ep p).re ≠ 0 := by
      intro hre0
      apply g.ne_zero
      apply Ep.ext <;> simp [hre0, him0]
    have hg_eq : (g : Ep p) = ⟨(g : Ep p).re, 0⟩ := by apply Ep.ext <;> simp [him0]
    apply hne1
    rw [hg_eq, ← hdiv, pow_mul, Ep.zmod_pow_card_sub_one hre_ne0, one_pow]
  refine ⟨(g : Ep p).re * (g : Ep p).im⁻¹, ?_⟩
  have hrel : (⟨(g : Ep p).re * (g : Ep p).im⁻¹, 1⟩ : Ep p) * ⟨(g : Ep p).im, 0⟩ = (g : Ep p) := by
    apply Ep.ext
    · simp [mul_assoc, inv_mul_cancel₀ him_ne0]
    · simp
  intro h1
  have hmul := congrArg (fun x : Ep p => x ^ ((p ^ 2 - 1) / 3)) hrel
  rw [mul_pow, h1, one_mul, ← hdiv, pow_mul, Ep.zmod_pow_card_sub_one him_ne0, one_pow, hdiv] at hmul
  exact hne1 hmul.symm

private lemma mod_cube_9 (m : ℕ) : m ^ 3 % 9 = 0 ∨ m ^ 3 % 9 = 1 ∨ m ^ 3 % 9 = 8 := by
  have h : ∀ r : Fin 9, r.val ^ 3 % 9 = 0 ∨ r.val ^ 3 % 9 = 1 ∨ r.val ^ 3 % 9 = 8 := by decide
  rw [Nat.pow_mod]
  exact h ⟨m % 9, Nat.mod_lt _ (by decide)⟩

private lemma no_cube_n8 {p m : ℕ} (hp : p.Prime) (hp8 : p < 8) (h2p : 8 < 2 * p)
    (heq : Nat.factorial 8 + p = m ^ 3) : False := by
  have hp5 : 5 ≤ p := by omega
  have hcases : p = 5 ∨ p = 7 := by
    interval_cases p
    · exact Or.inl rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
    · exact Or.inr rfl
  have h8 : Nat.factorial 8 = 40320 := by decide
  rw [h8] at heq
  rcases hcases with rfl | rfl
  · have hm34 : 34 < m := by by_contra! h; have : m ^ 3 ≤ 34 ^ 3 := Nat.pow_le_pow_left h 3; omega
    have hm35 : m < 35 := by by_contra! h; have : 35 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h 3; omega
    omega
  · have hm34 : 34 < m := by by_contra! h; have : m ^ 3 ≤ 34 ^ 3 := Nat.pow_le_pow_left h 3; omega
    have hm35 : m < 35 := by by_contra! h; have : 35 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h 3; omega
    omega

private lemma no_cube_prime_shift_mod9_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp_mod9_1 : p % 9 = 1)
    (hchi_one : ∀ (q : ℕ) [Fact q.Prime], q % 3 = 1 → q < p →
      ∀ (r : ZMod q), r ≠ 1 → r ^ 3 = 1 → chiQ r (p : ZMod q) = 1) : False := by
  have hp : p.Prime := Fact.out
  have hp1 : p % 3 = 1 := by omega
  obtain ⟨rP, hrP1, hrP3⟩ := exists_cbrt_one_zmod p hp1
  have hrP_sum := cbrt_eq_sq_add_add hrP1 hrP3
  have hrP2_sum : (rP ^ 2) ^ 2 + rP ^ 2 + 1 = 0 := by
    calc (rP ^ 2) ^ 2 + rP ^ 2 + 1 = rP ^ 3 * rP + rP ^ 2 + 1 := by ring
      _ = rP ^ 2 + rP + 1 := by rw [hrP3]; ring
      _ = 0 := hrP_sum
  let f1 : Ep p →+* ZMod p :=
    { toFun := fun z => z.re + z.im * rP
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b => by simp; ring
      map_mul' := fun a b => by simp; linear_combination -a.im * b.im * hrP_sum }
  let f2 : Ep p →+* ZMod p :=
    { toFun := fun z => z.re + z.im * rP ^ 2
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b => by simp; ring
      map_mul' := fun a b => by simp; linear_combination -a.im * b.im * hrP2_sum }
  let charS : E → ZMod p := fun z =>
    (f1 (Ep.toEp p z)) ^ ((p - 1) / 3) * (f2 (Ep.toEp p z)) ^ (2 * ((p - 1) / 3))
  have hcharS_mul : ∀ z w : E, charS (z * w) = charS z * charS w := by
    intro z w
    dsimp only [charS]
    rw [map_mul, map_mul, map_mul, mul_pow, mul_pow]
    ring
  have hcharS_int : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → charS (a : E) = 1 := by
    intro a ha
    have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    dsimp only [charS, f1, f2]
    simp only [Ep.toEp_intCast, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, add_zero]
    rw [← pow_add, show (p - 1) / 3 + 2 * ((p - 1) / 3) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hcharS_omega : charS E.omega = 1 := by
    dsimp only [charS, f1, f2]
    simp only [Ep.toEp_omega, Ep.omega, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      zero_add, one_mul]
    have hdiv9 : 3 * ((p - 1) / 9) = (p - 1) / 3 := by omega
    rw [← hdiv9, pow_mul, hrP3, one_pow, one_mul,
      show 2 * (3 * ((p - 1) / 9)) = 3 * (2 * ((p - 1) / 9)) by ring,
      ← pow_mul, show 2 * (3 * (2 * ((p - 1) / 9))) = 3 * (4 * ((p - 1) / 9)) by ring,
      pow_mul, hrP3, one_pow]
  have hcharS_one_sub_omega : charS (1 - E.omega) = 1 := by
    have hsq : charS (1 - E.omega) ^ 2 = 1 := by
      rw [sq, ← hcharS_mul, ← sq, E.one_sub_omega_sq, hcharS_mul]
      have h3 : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
        intro h
        have : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp h)
        have := Nat.le_of_dvd (by decide) this; omega
      rw [hcharS_int (-3) h3, hcharS_omega, one_mul]
    have hcalc3 : f1 (Ep.toEp p (1 - E.omega)) * f2 (Ep.toEp p (1 - E.omega)) = (3 : ZMod p) := by
      dsimp only [f1, f2, Ep.toEp, E.omega]
      simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, E.sub_re, E.one_re,
        E.sub_im, E.one_im, sub_zero, zero_sub, Int.cast_one, Int.cast_neg, neg_one_mul]
      linear_combination -hrP_sum + hrP3
    have h3_ne0 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      have := Nat.le_of_dvd (by decide) this; omega
    have hne1 : f1 (Ep.toEp p (1 - E.omega)) ≠ 0 := fun h0 => h3_ne0 (by rw [← hcalc3, h0, zero_mul])
    have hne2 : f2 (Ep.toEp p (1 - E.omega)) ≠ 0 := fun h0 => h3_ne0 (by rw [← hcalc3, h0, mul_zero])
    have hcube : charS (1 - E.omega) ^ 3 = 1 := by
      dsimp only [charS]
      rw [mul_pow, ← pow_mul, ← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega,
        show 2 * ((p - 1) / 3) * 3 = (p - 1) * 2 by omega, pow_mul,
        ZMod.pow_card_sub_one_eq_one hne1, ZMod.pow_card_sub_one_eq_one hne2, one_pow, one_mul]
    calc charS (1 - E.omega) = charS (1 - E.omega) * 1 := (mul_one _).symm
      _ = charS (1 - E.omega) * charS (1 - E.omega) ^ 2 := by rw [hsq]
      _ = charS (1 - E.omega) ^ 3 := by ring
      _ = 1 := hcube
  have hcharS_neg1 : charS ((-1 : ℤ) : E) = 1 :=
    hcharS_int (-1) (by intro h; have := Int.le_of_dvd one_pos (dvd_neg.mp h); omega)
  have hall_one : ∀ N : ℕ, 0 < N → N < p → ∀ z : E, E.norm z = N → charS z = 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hNpos hNp z hznorm
      by_cases hN1 : N = 1
      · subst hN1
        rcases E.norm_eq_one_cases (by simpa using hznorm) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hcharS_int 1 (by intro h; have := Int.le_of_dvd one_pos h; omega)
        · simpa using hcharS_neg1
        · exact hcharS_omega
        · rw [show -E.omega = ((-1 : ℤ) : E) * E.omega by simp, hcharS_mul, hcharS_neg1, hcharS_omega, one_mul]
        · rw [sq, hcharS_mul, hcharS_omega, one_mul]
        · rw [show -(E.omega ^ 2) = ((-1 : ℤ) : E) * (E.omega * E.omega) by simp [sq],
            hcharS_mul, hcharS_mul, hcharS_neg1, hcharS_omega, one_mul, one_mul]
      · obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        have hqle : q ≤ N := Nat.le_of_dvd hNpos hqN
        have hqp : q < p := hqle.trans_lt hNp
        have hq_norm : (q : ℤ) ∣ E.norm z := by rw [hznorm]; exact Int.natCast_dvd_natCast.mpr hqN
        by_cases hq3 : q = 3
        · subst hq3
          obtain ⟨w, rfl, hwnorm⟩ := E.div_by_one_sub_omega hq_norm
          rw [hcharS_mul, hcharS_one_sub_omega, mul_one]
          have hw_lt : (E.norm w).toNat < N := by omega
          have hw_pos : 0 < (E.norm w).toNat := by have := E.norm_nonneg w; omega
          exact ih _ hw_lt hw_pos (hw_lt.trans hNp) w (Int.toNat_of_nonneg (E.norm_nonneg w)).symm
        · have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
            have := hq.two_le
            have hnd : ¬ 3 ∣ q := fun h => hq3 ((hq.dvd_iff_eq (by decide)).mp h)
            omega
          rcases hmod3 with hq1 | hq2
          · have : Fact q.Prime := ⟨hq⟩
            obtain ⟨rQ, hrQ1, hrQ3⟩ := exists_cbrt_one_zmod q hq1
            have hsumQ := cbrt_eq_sq_add_add hrQ1 hrQ3
            have hphi_prod : phiQ rQ hsumQ z * phiQ rQ hsumQ (E.conj z) = 0 := by
              rw [← map_mul, E.mul_conj]
              simpa [phiQ] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_norm
            have hJ_char : charS (jacobiQ rQ) = 1 := by
              have hfrob := frobenius_gauss_split hq1 hrQ1 hrQ3 hp1 (by omega)
              rw [hchi_one q hq1 hqp rQ hrQ1 hrQ3, one_pow, map_one, map_pow, map_mul, mul_pow] at hfrob
              have h1 := congrArg f1 hfrob
              have h2 := congrArg f2 hfrob
              rw [map_mul, map_pow, map_pow, map_one] at h1 h2
              have hf12 : f1 (Ep.toEp p (q : E)) = (q : ZMod p) ∧ f2 (Ep.toEp p (q : E)) = (q : ZMod p) := by
                simp [f1, f2]
              rw [hf12.1] at h1; rw [hf12.2] at h2
              have hq_ne0 : (q : ZMod p) ≠ 0 := by
                intro h0
                have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp h0
                have := Nat.le_of_dvd hq.pos hdvd; omega
              have hmul12 : ((q : ZMod p) ^ ((p - 1) / 3) * f1 (Ep.toEp p (jacobiQ rQ)) ^ ((p - 1) / 3)) *
                  ((q : ZMod p) ^ ((p - 1) / 3) * f2 (Ep.toEp p (jacobiQ rQ)) ^ ((p - 1) / 3)) ^ 2 = 1 := by
                rw [h1, h2, one_pow, one_mul]
              dsimp only [charS]
              have hq3_one : (q : ZMod p) ^ ((p - 1) / 3) * ((q : ZMod p) ^ ((p - 1) / 3)) ^ 2 = 1 := by
                rw [← pow_mul, ← pow_add, show (p - 1) / 3 + (p - 1) / 3 * 2 = p - 1 by omega]
                exact ZMod.pow_card_sub_one_eq_one hq_ne0
              have hrearr :
                  (q : ZMod p) ^ ((p - 1) / 3) * ((q : ZMod p) ^ ((p - 1) / 3)) ^ 2 *
                  (f1 (Ep.toEp p (jacobiQ rQ)) ^ ((p - 1) / 3) *
                   f2 (Ep.toEp p (jacobiQ rQ)) ^ (2 * ((p - 1) / 3))) = 1 := by
                rw [show 2 * ((p - 1) / 3) = (p - 1) / 3 * 2 by ring, pow_mul]
                linear_combination hmul12
              rwa [hq3_one, one_mul] at hrearr
            have hJconj_char : charS (E.conj (jacobiQ rQ)) = 1 := by
              have hmulJ : charS (jacobiQ rQ) * charS (E.conj (jacobiQ rQ)) = charS (q : E) := by
                rw [← hcharS_mul, E.mul_conj, norm_jacobiQ hq1 hrQ1 hrQ3]; rfl
              rw [hJ_char, one_mul] at hmulJ
              rw [hmulJ]
              exact hcharS_int (q : ℤ) (by
                intro hd
                have : p ∣ q := Int.natCast_dvd_natCast.mp hd
                have := Nat.le_of_dvd hq.pos this; omega)
            rcases mul_eq_zero.mp hphi_prod with hfz | hfcz
            · obtain ⟨w, rfl, hwnorm⟩ := jacobiQ_dvd_of_phiQ_eq_zero hq1 hrQ1 hrQ3 hfz
              rw [hcharS_mul, hJ_char, mul_one]
              have hw_posz : 0 < E.norm w := by nlinarith [E.norm_nonneg w, hq.two_le]
              have hw_ltz : E.norm w < N := by nlinarith [hq.two_le]
              have hw_pos : 0 < (E.norm w).toNat := by omega
              have hw_lt : (E.norm w).toNat < N := by omega
              exact ih _ hw_lt hw_pos (hw_lt.trans hNp) w (Int.toNat_of_nonneg hw_posz.le).symm
            · obtain ⟨w, hw_eq, hwnorm⟩ := jacobiQ_dvd_of_phiQ_eq_zero hq1 hrQ1 hrQ3 hfcz
              have hz_eq : z = E.conj w * E.conj (jacobiQ rQ) := by
                have := congrArg E.conj hw_eq
                rw [E.conj_conj, E.conj_mul] at this
                exact this
              rw [hz_eq, hcharS_mul, hJconj_char, mul_one]
              have hcw_norm : E.norm (E.conj w) * q = N := by
                rw [E.norm_conj, hwnorm, E.norm_conj, hznorm]
              have hw_posz : 0 < E.norm (E.conj w) := by nlinarith [E.norm_nonneg (E.conj w), hq.two_le]
              have hw_ltz : E.norm (E.conj w) < N := by nlinarith [hq.two_le]
              have hw_pos : 0 < (E.norm (E.conj w)).toNat := by omega
              have hw_lt : (E.norm (E.conj w)).toNat < N := by omega
              exact ih _ hw_lt hw_pos (hw_lt.trans hNp) (E.conj w)
                (Int.toNat_of_nonneg hw_posz.le).symm
          · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Ep.inert_dvd_of_dvd_norm hq hq2 hq_norm
            have hz_eq : z = (q : E) * ⟨u, v⟩ := by
              apply E.ext
              · simp only [E.mul_re, E.natCast_re, E.natCast_im, zero_mul, sub_zero]; exact hu
              · simp only [E.mul_im, E.natCast_re, E.natCast_im, zero_mul, add_zero, sub_zero]; exact hv
            rw [hz_eq, hcharS_mul]
            have hq_char : charS (q : E) = 1 := hcharS_int (q : ℤ) (by
              intro hd
              have : p ∣ q := Int.natCast_dvd_natCast.mp hd
              have := Nat.le_of_dvd hq.pos this; omega)
            rw [hq_char, one_mul]
            have hnorm_uv : (q : ℤ) ^ 2 * E.norm ⟨u, v⟩ = N := by
              rw [← hznorm, hz_eq, E.norm_mul, show E.norm (q : E) = (q : ℤ) ^ 2 by simp [E.norm]]
            have hq4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith [hq.two_le]
            have huv_posz : 0 < E.norm ⟨u, v⟩ := by nlinarith [E.norm_nonneg ⟨u, v⟩]
            have huv_ltz : E.norm ⟨u, v⟩ < N := by nlinarith
            have huv_pos : 0 < (E.norm ⟨u, v⟩).toNat := by omega
            have huv_lt : (E.norm ⟨u, v⟩).toNat < N := by omega
            exact ih _ huv_lt huv_pos (huv_lt.trans hNp) ⟨u, v⟩
              (Int.toNat_of_nonneg huv_posz.le).symm
  obtain ⟨g, hg0, hg_nc⟩ := exists_noncube_zmod p hp1
  have hdiff_ne0 : rP - rP ^ 2 ≠ 0 := by
    intro h
    have : rP * (rP - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with hr0 | hr1'
    · rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hrP3; exact zero_ne_one hrP3
    · exact hrP1 (sub_eq_zero.mp hr1')
  let b0 : ZMod p := (g - 1) * (rP - rP ^ 2)⁻¹
  let a0 : ZMod p := 1 - b0 * rP ^ 2
  have hb0_ne0 : b0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr fun h => hg_nc (by rw [h, one_pow])) (inv_ne_zero hdiff_ne0)
  have hf1_ab : f1 ⟨a0, b0⟩ = g := by
    dsimp only [f1, a0, b0]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have : (1 - (g - 1) * (rP - rP ^ 2)⁻¹ * rP ^ 2) + (g - 1) * (rP - rP ^ 2)⁻¹ * rP =
        1 + (g - 1) * ((rP - rP ^ 2)⁻¹ * (rP - rP ^ 2)) := by ring
    rw [this, inv_mul_cancel₀ hdiff_ne0, mul_one]; ring
  have hf2_ab : f2 ⟨a0, b0⟩ = 1 := by
    dsimp only [f2, a0]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  let tZ : ZMod p := a0 * b0⁻¹
  let tInt : ℤ := (tZ.val : ℤ)
  have htInt_cast : (tInt : ZMod p) = tZ := by simp [tInt]
  obtain ⟨x, y, hnz, hdvd_lat, hnorm_le⟩ := gauss_lattice_short_vector hp hp5 tInt
  have hxy_mod : (x : ZMod p) = tZ * (y : ZMod p) := by
    have h0 : ((x - tInt * y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_lat
    simp only [Int.cast_sub, Int.cast_mul, htInt_cast] at h0
    linear_combination h0
  have hnorm_pos : 0 < E.norm ⟨x, y⟩ := by
    have hne : (⟨x, y⟩ : E) ≠ 0 := by
      intro h0; rcases hnz with h | h
      · exact h (congrArg E.re h0)
      · exact h (congrArg E.im h0)
    have hge := E.norm_nonneg ⟨x, y⟩
    have hnz0 := mt (E.norm_eq_zero_iff _).mp hne
    omega
  have hy_ne0 : (y : ZMod p) ≠ 0 := by
    intro hy0
    have hx0 : (x : ZMod p) = 0 := by rw [hxy_mod, hy0, mul_zero]
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx0
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy0
    have hnorm_p2 : E.norm ⟨x, y⟩ = (p : ℤ) ^ 2 * E.norm ⟨u, v⟩ := by
      unfold E.norm; rw [hu, hv]; ring
    have huv_pos : 1 ≤ E.norm ⟨u, v⟩ := by
      have hne : (⟨u, v⟩ : E) ≠ 0 := by
        intro h0
        have hu0 : u = 0 := congrArg E.re h0
        have hv0 : v = 0 := congrArg E.im h0
        rw [hu0, mul_zero] at hu; rw [hv0, mul_zero] at hv
        rcases hnz with h | h
        · exact h hu
        · exact h hv
      have hge := E.norm_nonneg ⟨u, v⟩
      have hnz0 := mt (E.norm_eq_zero_iff _).mp hne
      omega
    nlinarith
  have hxy_ep : Ep.toEp p ⟨x, y⟩ = ⟨(y : ZMod p) * b0⁻¹, 0⟩ * ⟨a0, b0⟩ := by
    apply Ep.ext
    · simp only [Ep.toEp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Ep.mul_re,
        zero_mul, sub_zero, hxy_mod, tZ]; ring
    · simp only [Ep.toEp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Ep.mul_im,
        zero_mul, add_zero, sub_zero, mul_assoc, inv_mul_cancel₀ hb0_ne0, mul_one]
  have hnorm_lt : E.norm ⟨x, y⟩ < p := by
    by_contra! hge
    have heq_p : E.norm ⟨x, y⟩ = p := le_antisymm hnorm_le hge
    have hprod0 : f1 (Ep.toEp p ⟨x, y⟩) * f2 (Ep.toEp p ⟨x, y⟩) = 0 := by
      have hcalc : f1 (Ep.toEp p ⟨x, y⟩) * f2 (Ep.toEp p ⟨x, y⟩) = (E.norm ⟨x, y⟩ : ZMod p) := by
        dsimp only [f1, f2, Ep.toEp, E.norm]
        simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_sub, Int.cast_add,
          Int.cast_pow, Int.cast_mul]
        linear_combination (y : ZMod p) ^ 2 * hrP3 + (x : ZMod p) * (y : ZMod p) * hrP_sum
      rw [hcalc, heq_p, Int.cast_natCast, ZMod.natCast_self]
    rw [hxy_ep, map_mul, map_mul, hf1_ab, hf2_ab, mul_one] at hprod0
    have hsc_ne0 : f1 ⟨(y : ZMod p) * b0⁻¹, 0⟩ ≠ 0 := by
      simp [f1, mul_ne_zero hy_ne0 (inv_ne_zero hb0_ne0)]
    have hsc2_ne0 : f2 ⟨(y : ZMod p) * b0⁻¹, 0⟩ ≠ 0 := by
      simp [f2, mul_ne_zero hy_ne0 (inv_ne_zero hb0_ne0)]
    exact mul_ne_zero (mul_ne_zero hsc_ne0 hg0) hsc2_ne0 hprod0
  have h1 := hall_one (E.norm ⟨x, y⟩).toNat (by omega) (by omega) ⟨x, y⟩
    (Int.toNat_of_nonneg hnorm_pos.le).symm
  have h2 : charS ⟨x, y⟩ = g ^ ((p - 1) / 3) := by
    dsimp only [charS]
    rw [hxy_ep, map_mul, map_mul, hf1_ab, hf2_ab, mul_one, mul_pow]
    have hsc_eq : f1 ⟨(y : ZMod p) * b0⁻¹, 0⟩ = (y : ZMod p) * b0⁻¹ ∧
        f2 ⟨(y : ZMod p) * b0⁻¹, 0⟩ = (y : ZMod p) * b0⁻¹ := by simp [f1, f2]
    rw [hsc_eq.1, hsc_eq.2]
    have hsc_ne0 : (y : ZMod p) * b0⁻¹ ≠ 0 := mul_ne_zero hy_ne0 (inv_ne_zero hb0_ne0)
    calc ((y : ZMod p) * b0⁻¹) ^ ((p - 1) / 3) * g ^ ((p - 1) / 3) *
          ((y : ZMod p) * b0⁻¹) ^ (2 * ((p - 1) / 3))
        = ((y : ZMod p) * b0⁻¹) ^ ((p - 1) / 3 + 2 * ((p - 1) / 3)) * g ^ ((p - 1) / 3) := by
          rw [pow_add]; ring
      _ = ((y : ZMod p) * b0⁻¹) ^ (p - 1) * g ^ ((p - 1) / 3) := by
          rw [show (p - 1) / 3 + 2 * ((p - 1) / 3) = p - 1 by omega]
      _ = g ^ ((p - 1) / 3) := by rw [ZMod.pow_card_sub_one_eq_one hsc_ne0, one_mul]
  exact hg_nc (h2.symm.trans h1)

private lemma no_cube_prime_shift_mod9_eight {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp_mod9_8 : p % 9 = 8)
    (hchi_one : ∀ (q : ℕ) [Fact q.Prime], q % 3 = 1 → q < p →
      ∀ (r : ZMod q), r ≠ 1 → r ^ 3 = 1 → chiQ r (p : ZMod q) = 1) : False := by
  have hp : p.Prime := Fact.out
  have hp2 : p % 3 = 2 := by omega
  have hp_odd : p ≠ 2 := by omega
  have : IsDomain (Ep p) := Ep.isDomain_of_inert hp2 hp_odd
  let charI : E → Ep p := fun z => Ep.toEp p z ^ ((p ^ 2 - 1) / 3)
  have hcharI_mul : ∀ z w : E, charI (z * w) = charI z * charI w := fun z w => by
    dsimp only [charI]; rw [map_mul, mul_pow]
  have hdiv_p1 : (p - 1) * ((p + 1) / 3) = (p ^ 2 - 1) / 3 := by
    have hp1 : 1 ≤ p := hp.one_le
    have h3 : 3 * ((p + 1) / 3) = p + 1 := by omega
    have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      zify [hp1, show 1 ≤ p ^ 2 by nlinarith]; ring
    have : 3 * ((p - 1) * ((p + 1) / 3)) = p ^ 2 - 1 := by
      calc 3 * ((p - 1) * ((p + 1) / 3)) = (p - 1) * (3 * ((p + 1) / 3)) := by ring
        _ = (p - 1) * (p + 1) := by rw [h3]
        _ = p ^ 2 - 1 := hmul
    omega
  have hcharI_int : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → charI (a : E) = 1 := by
    intro a ha
    have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    dsimp only [charI]
    rw [Ep.toEp_intCast, ← hdiv_p1, pow_mul, Ep.zmod_pow_card_sub_one ha0, one_pow]
  have hcharI_omega : charI E.omega = 1 := by
    dsimp only [charI]
    have hdiv9 : 3 * ((p ^ 2 - 1) / 9) = (p ^ 2 - 1) / 3 := by
      have hp2_mod : p ^ 2 % 9 = 1 := by rw [Nat.pow_mod, hp_mod9_8]
      have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
      omega
    rw [Ep.toEp_omega, ← hdiv9, pow_mul, Ep.omega_cube, one_pow]
  have hcharI_one_sub_omega : charI (1 - E.omega) = 1 := by
    have hsq : charI (1 - E.omega) ^ 2 = 1 := by
      rw [sq, ← hcharI_mul, ← sq, E.one_sub_omega_sq, hcharI_mul]
      have h3 : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
        intro h
        have : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp h)
        have := Nat.le_of_dvd (by decide) this; omega
      rw [hcharI_int (-3) h3, hcharI_omega, one_mul]
    have hcube : charI (1 - E.omega) ^ 3 = 1 := by
      let _ : Field (Ep p) := Fintype.fieldOfDomain (Ep p)
      dsimp only [charI]
      rw [← pow_mul]
      have h3 : (p ^ 2 - 1) / 3 * 3 = p ^ 2 - 1 := by
        have hp2_mod : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp2]
        have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
        omega
      rw [h3]
      have hne : Ep.toEp p (1 - E.omega) ≠ 0 := by
        intro h0
        have hre := congrArg Ep.re h0
        simp [Ep.toEp, E.omega] at hre
      have hcard : Fintype.card (Ep p)ˣ = p ^ 2 - 1 := by
        rw [Fintype.card_units, Ep.card_ep]
      have hu := pow_card_eq_one (x := Units.mk0 (Ep.toEp p (1 - E.omega)) hne)
      rw [hcard] at hu
      exact congrArg Units.val hu
    calc charI (1 - E.omega) = charI (1 - E.omega) * 1 := (mul_one _).symm
      _ = charI (1 - E.omega) * charI (1 - E.omega) ^ 2 := by rw [hsq]
      _ = charI (1 - E.omega) ^ 3 := by ring
      _ = 1 := hcube
  have hcharI_neg1 : charI ((-1 : ℤ) : E) = 1 :=
    hcharI_int (-1) (by intro h; have := Int.le_of_dvd one_pos (dvd_neg.mp h); omega)
  have hall_one : ∀ N : ℕ, 0 < N → N < p → ∀ z : E, E.norm z = N → charI z = 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hNpos hNp z hznorm
      by_cases hN1 : N = 1
      · subst hN1
        rcases E.norm_eq_one_cases (by simpa using hznorm) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hcharI_int 1 (by intro h; have := Int.le_of_dvd one_pos h; omega)
        · simpa using hcharI_neg1
        · exact hcharI_omega
        · rw [show -E.omega = ((-1 : ℤ) : E) * E.omega by simp, hcharI_mul, hcharI_neg1, hcharI_omega, one_mul]
        · rw [sq, hcharI_mul, hcharI_omega, one_mul]
        · rw [show -(E.omega ^ 2) = ((-1 : ℤ) : E) * (E.omega * E.omega) by simp [sq],
            hcharI_mul, hcharI_mul, hcharI_neg1, hcharI_omega, one_mul, one_mul]
      · obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        have hqle : q ≤ N := Nat.le_of_dvd hNpos hqN
        have hqp : q < p := hqle.trans_lt hNp
        have hq_norm : (q : ℤ) ∣ E.norm z := by rw [hznorm]; exact Int.natCast_dvd_natCast.mpr hqN
        by_cases hq3 : q = 3
        · subst hq3
          obtain ⟨w, rfl, hwnorm⟩ := E.div_by_one_sub_omega hq_norm
          rw [hcharI_mul, hcharI_one_sub_omega, mul_one]
          have hw_lt : (E.norm w).toNat < N := by omega
          have hw_pos : 0 < (E.norm w).toNat := by have := E.norm_nonneg w; omega
          exact ih _ hw_lt hw_pos (hw_lt.trans hNp) w (Int.toNat_of_nonneg (E.norm_nonneg w)).symm
        · have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by
            have := hq.two_le
            have hnd : ¬ 3 ∣ q := fun h => hq3 ((hq.dvd_iff_eq (by decide)).mp h)
            omega
          rcases hmod3 with hq1 | hq2
          · have : Fact q.Prime := ⟨hq⟩
            obtain ⟨rQ, hrQ1, hrQ3⟩ := exists_cbrt_one_zmod q hq1
            have hsumQ := cbrt_eq_sq_add_add hrQ1 hrQ3
            have hphi_prod : phiQ rQ hsumQ z * phiQ rQ hsumQ (E.conj z) = 0 := by
              rw [← map_mul, E.mul_conj]
              simpa [phiQ] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_norm
            have hJ_char : charI (jacobiQ rQ) = 1 := by
              have hfrob := frobenius_gauss_inert hq1 hrQ1 hrQ3 hp2 (by omega)
              rw [hchi_one q hq1 hqp rQ hrQ1 hrQ3, map_one] at hfrob
              exact hfrob
            have hJconj_char : charI (E.conj (jacobiQ rQ)) = 1 := by
              have hmulJ : charI (jacobiQ rQ) * charI (E.conj (jacobiQ rQ)) = charI (q : E) := by
                rw [← hcharI_mul, E.mul_conj, norm_jacobiQ hq1 hrQ1 hrQ3]; rfl
              rw [hJ_char, one_mul] at hmulJ
              rw [hmulJ]
              exact hcharI_int (q : ℤ) (by
                intro hd
                have : p ∣ q := Int.natCast_dvd_natCast.mp hd
                have := Nat.le_of_dvd hq.pos this; omega)
            rcases mul_eq_zero.mp hphi_prod with hfz | hfcz
            · obtain ⟨w, rfl, hwnorm⟩ := jacobiQ_dvd_of_phiQ_eq_zero hq1 hrQ1 hrQ3 hfz
              rw [hcharI_mul, hJ_char, mul_one]
              have hw_posz : 0 < E.norm w := by nlinarith [E.norm_nonneg w, hq.two_le]
              have hw_ltz : E.norm w < N := by nlinarith [hq.two_le]
              have hw_pos : 0 < (E.norm w).toNat := by omega
              have hw_lt : (E.norm w).toNat < N := by omega
              exact ih _ hw_lt hw_pos (hw_lt.trans hNp) w (Int.toNat_of_nonneg hw_posz.le).symm
            · obtain ⟨w, hw_eq, hwnorm⟩ := jacobiQ_dvd_of_phiQ_eq_zero hq1 hrQ1 hrQ3 hfcz
              have hz_eq : z = E.conj w * E.conj (jacobiQ rQ) := by
                have := congrArg E.conj hw_eq
                rw [E.conj_conj, E.conj_mul] at this
                exact this
              rw [hz_eq, hcharI_mul, hJconj_char, mul_one]
              have hcw_norm : E.norm (E.conj w) * q = N := by
                rw [E.norm_conj, hwnorm, E.norm_conj, hznorm]
              have hw_posz : 0 < E.norm (E.conj w) := by nlinarith [E.norm_nonneg (E.conj w), hq.two_le]
              have hw_ltz : E.norm (E.conj w) < N := by nlinarith [hq.two_le]
              have hw_pos : 0 < (E.norm (E.conj w)).toNat := by omega
              have hw_lt : (E.norm (E.conj w)).toNat < N := by omega
              exact ih _ hw_lt hw_pos (hw_lt.trans hNp) (E.conj w)
                (Int.toNat_of_nonneg hw_posz.le).symm
          · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Ep.inert_dvd_of_dvd_norm hq hq2 hq_norm
            have hz_eq : z = (q : E) * ⟨u, v⟩ := by
              apply E.ext
              · simp only [E.mul_re, E.natCast_re, E.natCast_im, zero_mul, sub_zero]; exact hu
              · simp only [E.mul_im, E.natCast_re, E.natCast_im, zero_mul, add_zero, sub_zero]; exact hv
            rw [hz_eq, hcharI_mul]
            have hq_char : charI (q : E) = 1 := hcharI_int (q : ℤ) (by
              intro hd
              have : p ∣ q := Int.natCast_dvd_natCast.mp hd
              have := Nat.le_of_dvd hq.pos this; omega)
            rw [hq_char, one_mul]
            have hnorm_uv : (q : ℤ) ^ 2 * E.norm ⟨u, v⟩ = N := by
              rw [← hznorm, hz_eq, E.norm_mul, show E.norm (q : E) = (q : ℤ) ^ 2 by simp [E.norm]]
            have hq4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith [hq.two_le]
            have huv_posz : 0 < E.norm ⟨u, v⟩ := by nlinarith [E.norm_nonneg ⟨u, v⟩]
            have huv_ltz : E.norm ⟨u, v⟩ < N := by nlinarith
            have huv_pos : 0 < (E.norm ⟨u, v⟩).toNat := by omega
            have huv_lt : (E.norm ⟨u, v⟩).toNat < N := by omega
            exact ih _ huv_lt huv_pos (huv_lt.trans hNp) ⟨u, v⟩
              (Int.toNat_of_nonneg huv_posz.le).symm
  obtain ⟨tZ, htZ_nc⟩ := exists_noncube_ep_inert p hp2 hp_odd
  let tInt : ℤ := (tZ.val : ℤ)
  have htInt_cast : (tInt : ZMod p) = tZ := by simp [tInt]
  obtain ⟨x, y, hnz, hdvd_lat, hnorm_le⟩ := gauss_lattice_short_vector hp hp5 tInt
  have hxy_mod : (x : ZMod p) = tZ * (y : ZMod p) := by
    have h0 : ((x - tInt * y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_lat
    simp only [Int.cast_sub, Int.cast_mul, htInt_cast] at h0
    linear_combination h0
  have hnorm_pos : 0 < E.norm ⟨x, y⟩ := by
    have hne : (⟨x, y⟩ : E) ≠ 0 := by
      intro h0; rcases hnz with h | h
      · exact h (congrArg E.re h0)
      · exact h (congrArg E.im h0)
    have hge := E.norm_nonneg ⟨x, y⟩
    have hnz0 := mt (E.norm_eq_zero_iff _).mp hne
    omega
  have hy_ne0 : (y : ZMod p) ≠ 0 := by
    intro hy0
    have hx0 : (x : ZMod p) = 0 := by rw [hxy_mod, hy0, mul_zero]
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx0
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy0
    have hnorm_p2 : E.norm ⟨x, y⟩ = (p : ℤ) ^ 2 * E.norm ⟨u, v⟩ := by
      unfold E.norm; rw [hu, hv]; ring
    have huv_pos : 1 ≤ E.norm ⟨u, v⟩ := by
      have hne : (⟨u, v⟩ : E) ≠ 0 := by
        intro h0
        have hu0 : u = 0 := congrArg E.re h0
        have hv0 : v = 0 := congrArg E.im h0
        rw [hu0, mul_zero] at hu; rw [hv0, mul_zero] at hv
        rcases hnz with h | h
        · exact h hu
        · exact h hv
      have hge := E.norm_nonneg ⟨u, v⟩
      have hnz0 := mt (E.norm_eq_zero_iff _).mp hne
      omega
    nlinarith
  have hnorm_lt : E.norm ⟨x, y⟩ < p := by
    by_contra! hge
    have heq_p : E.norm ⟨x, y⟩ = p := le_antisymm hnorm_le hge
    have hdvd_p : (p : ℤ) ∣ E.norm ⟨x, y⟩ := ⟨1, by linarith⟩
    obtain ⟨_, hpy⟩ := Ep.inert_dvd_of_dvd_norm hp hp2 hdvd_p
    exact hy_ne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpy)
  have h1 := hall_one (E.norm ⟨x, y⟩).toNat (by omega) (by omega) ⟨x, y⟩
    (Int.toNat_of_nonneg hnorm_pos.le).symm
  have hxy_ep : Ep.toEp p ⟨x, y⟩ = ⟨(y : ZMod p), 0⟩ * ⟨tZ, 1⟩ := by
    apply Ep.ext
    · simp [Ep.toEp, hxy_mod, mul_comm]
    · simp [Ep.toEp]
  dsimp only [charI] at h1
  rw [hxy_ep, mul_pow, ← hdiv_p1, pow_mul, Ep.zmod_pow_card_sub_one hy_ne0, one_pow, one_mul, hdiv_p1] at h1
  exact htZ_nc h1


theorem no_cube_prime_shift {n p m : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (hpn : p < n) (h2p : n < 2 * p) (heq : n.factorial + p = m ^ 3) : False := by
  by_cases hn8 : n = 8
  · subst hn8; exact no_cube_n8 hp hpn h2p heq
  have hn9 : 9 ≤ n := by omega
  have hp5 : 5 ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have h9 : 9 ∣ n.factorial :=
    dvd_trans (by decide : 9 ∣ Nat.factorial 9) (Nat.factorial_dvd_factorial hn9)
  have hp9 : p % 9 = m ^ 3 % 9 := by
    rw [← heq]; obtain ⟨t, ht⟩ := h9; rw [ht, Nat.mul_add_mod]
  have hmod9 := mod_cube_9 m
  rw [← hp9] at hmod9
  have hp9_nz : p % 9 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := dvd_trans (by decide : 3 ∣ 9) (Nat.dvd_of_mod_eq_zero h0)
    have := (hp.dvd_iff_eq (by decide)).mp h3
    omega
  have hp_mod9 : p % 9 = 1 ∨ p % 9 = 8 := by
    rcases hmod9 with h | h | h
    · exact (hp9_nz h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hchi_one : ∀ (q : ℕ) [Fact q.Prime] (hq1 : q % 3 = 1) (hqp : q < p)
      (r : ZMod q) (hr1 : r ≠ 1) (hr3 : r ^ 3 = 1), chiQ r (p : ZMod q) = 1 := by
    intro q _ hq1 hqp r hr1 hr3
    have hqf : q ∣ n.factorial := Nat.dvd_factorial (Fact.out : q.Prime).pos (by omega)
    have hp_cube : (p : ZMod q) = (m : ZMod q) ^ 3 := by
      have h0 : ((n.factorial + p : ℕ) : ZMod q) = ((m ^ 3 : ℕ) : ZMod q) := by rw [heq]
      have hf0 : (n.factorial : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqf
      simpa [hf0] using h0
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have := hp.dvd_iff_eq (Fact.out : q.Prime).ne_one |>.mp hdvd
      omega
    have hm_ne0 : (m : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hp_cube; exact hp_ne0 hp_cube
    have hpow1 : (p : ZMod q) ^ ((q - 1) / 3) = 1 := by
      rw [hp_cube, ← pow_mul, show 3 * ((q - 1) / 3) = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hm_ne0
    unfold chiQ
    rw [if_neg hp_ne0, if_pos hpow1]
  rcases hp_mod9 with h1 | h8
  · exact no_cube_prime_shift_mod9_one hp5 h1 hchi_one
  · exact no_cube_prime_shift_mod9_eight hp5 h8 hchi_one

end MSE3587363_P3

namespace MSE3587363_Main

open MSE3587363_P2

private lemma no_power_shift_small_log_ge11 {n c d e : ℕ} (he : e.Prime) (h11 : 11 ≤ e)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ e < n)
    (heq : n.factorial = c ^ e * (d ^ e - 1))
    (hln_le : Real.log (n : ℝ) ≤ (19 : ℝ) / 10 * (e : ℝ)) : False := by
  have hn2049 : 2049 ≤ n := by
    have h1 : 2 ^ 11 ≤ c ^ 11 := Nat.pow_le_pow_left hc 11
    have h2 : c ^ 11 ≤ c ^ e := Nat.pow_le_pow_right (by omega) h11
    have h3 : 2 ^ 11 = 2048 := by decide
    omega
  have he2 : e ≠ 2 := by omega
  have hB := power_shift_upper_B he he2 hc hd hcn heq
  have hfac := log_factorial_le n (by omega)
  have hsub := sumLogNotCong1_ge_finset n e ({2, 3, 5, 7} : Finset ℕ) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by omega, ?_⟩ <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega)
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)),
    Finset.sum_singleton] at hsub
  have hv2 := padicValNat_factorial_geom_lb 2 n 10 (by decide)
  have hv3 := padicValNat_factorial_geom_lb 3 n 6 (by decide)
  have hv5 := padicValNat_factorial_geom_lb 5 n 4 (by decide)
  have hv7 := padicValNat_factorial_geom_lb 7 n 3 (by decide)
  have hl2 : (693 : ℝ) / 1000 ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hl3 : (1097 : ℝ) / 1000 ≤ Real.log (3 : ℝ) := by
    have := log_ge_of_pow_le (q := 3) (a := 19) (b := 12) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl5 : (1594 : ℝ) / 1000 ≤ Real.log (5 : ℝ) := by
    have := log_ge_of_pow_le (q := 5) (a := 23) (b := 10) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  have hl7 : (1940 : ℝ) / 1000 ≤ Real.log (7 : ℝ) := by
    have := log_ge_of_pow_le (q := 7) (a := 14) (b := 5) (by decide) (by decide)
    linarith [Real.log_two_gt_d9]
  norm_num at hv2 hv3 hv5 hv7
  have hnr : (2049 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2049
  have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
  have he_pos : (0 : ℝ) < (e : ℝ) := by linarith
  have ht2 : ((1023 : ℝ) / 1024 * (n : ℝ) - 10) * ((693 : ℝ) / 1000) ≤
      (padicValNat 2 n.factorial : ℝ) * Real.log (2 : ℝ) :=
    mul_le_mul (by linarith) hl2 (by norm_num) (Nat.cast_nonneg _)
  have ht3 : ((728 : ℝ) / 1458 * (n : ℝ) - 6) * ((1097 : ℝ) / 1000) ≤
      (padicValNat 3 n.factorial : ℝ) * Real.log (3 : ℝ) :=
    mul_le_mul (by linarith) hl3 (by norm_num) (Nat.cast_nonneg _)
  have ht5 : ((624 : ℝ) / 2500 * (n : ℝ) - 4) * ((1594 : ℝ) / 1000) ≤
      (padicValNat 5 n.factorial : ℝ) * Real.log (5 : ℝ) :=
    mul_le_mul (by linarith) hl5 (by norm_num) (Nat.cast_nonneg _)
  have ht7 : ((342 : ℝ) / 2058 * (n : ℝ) - 3) * ((1940 : ℝ) / 1000) ≤
      (padicValNat 7 n.factorial : ℝ) * Real.log (7 : ℝ) :=
    mul_le_mul (by linarith) hl7 (by norm_num) (Nat.cast_nonneg _)
  have hlog_n_le : Real.log (n : ℝ) ≤ 6 + (2 : ℝ) / 2025 * (n : ℝ) := by
    have hsq_ge : (45 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; linarith
    have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by linarith
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 45 := by
      have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      nlinarith
    have hlog45 : Real.log (45 : ℝ) ≤ 4 := by
      have h1 : (45 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2; norm_num at h2; linarith [Real.log_two_lt_d9]
    have hlog_sq : Real.log (n : ℝ) = 2 * (Real.log (45 : ℝ) + Real.log (Real.sqrt (n : ℝ) / 45)) := by
      have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        have hsq : (Real.sqrt (n : ℝ)) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; norm_num
      have h2 : Real.sqrt (n : ℝ) = 45 * (Real.sqrt (n : ℝ) / 45) := by ring
      rw [h1, h2, Real.log_mul (by norm_num) (by positivity)]
      ring
    have hsub1 := Real.log_le_sub_one_of_pos (div_pos hsq_pos (by norm_num : (0 : ℝ) < 45))
    linarith
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hfac_div : (1 / (e : ℝ)) * Real.log (n.factorial : ℝ) ≤
      (19 : ℝ) / 10 * (n : ℝ) + (1 : ℝ) / 11 + (1 : ℝ) / 11 * Real.log (n : ℝ) := by
    have h1 : (1 / (e : ℝ)) * Real.log (n.factorial : ℝ) ≤
        (1 / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) + 1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) ≤ (19 : ℝ) / 10 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hln_le (Nat.cast_nonneg n)
      have hdiv := div_le_div_of_nonneg_right hm he_pos.le
      have heq1 : (n : ℝ) * ((19 : ℝ) / 10 * (e : ℝ)) / (e : ℝ) = (19 : ℝ) / 10 * (n : ℝ) := by
        field_simp
      have heq2 : (1 / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) = (n : ℝ) * Real.log (n : ℝ) / (e : ℝ) := by ring
      linarith
    have hinv : (1 : ℝ) / (e : ℝ) ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) her
    have h3 : (1 / (e : ℝ)) * (1 + Real.log (n : ℝ)) ≤ (1 : ℝ) / 11 * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hinv (by linarith)
    linarith [show (1 / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) + 1 + Real.log (n : ℝ)) =
      (1 / (e : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) + (1 / (e : ℝ)) * (1 + Real.log (n : ℝ)) by ring]
  have hcoef_le : ((e - 1 : ℝ) / (e : ℝ)) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by
    have hle1 : ((e - 1 : ℝ) / (e : ℝ)) ≤ 1 := by rw [div_le_one he_pos]; linarith
    have := mul_le_mul_of_nonneg_right hle1 hlog_n_nn
    linarith
  norm_num at hsub
  linarith

theorem no_power_shift_ge11 {n c d e : ℕ} (he : e.Prime) (h11 : 11 ≤ e)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ e < n)
    (heq : n.factorial = c ^ e * (d ^ e - 1)) : False := by
  by_cases hln : (19 : ℝ) / 10 * (e : ℝ) < Real.log (n : ℝ)
  · have hn_ge1 : 1 ≤ n := by omega
    have hA := power_shift_lower_A he (by omega) hd hcn heq
    have hfac := log_factorial_ge n hn_ge1
    have hup := MSE3587363_P2B.sumLogCong1_upper_ge11 he h11 hln
    have her : (11 : ℝ) ≤ (e : ℝ) := by exact_mod_cast h11
    have hcoef_nn : (0 : ℝ) ≤ ((e : ℝ) - 1) / (e : ℝ) := div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - Real.log (n : ℝ) ≤
      Real.log (n.factorial : ℝ) - Real.log (n : ℝ) by linarith) hcoef_nn
    unfold sumLogCong1 at hA
    linarith
  · exact no_power_shift_small_log_ge11 he h11 hc hd hcn heq (not_lt.mp hln)

theorem no_power_shift {n c d e : ℕ} (he : e.Prime) (he2 : e ≠ 2)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcn : c ^ e < n)
    (heq : n.factorial = c ^ e * (d ^ e - 1)) : False := by
  by_cases h3 : e = 3
  · subst h3; exact no_power_shift_e3 hc hd hcn heq
  · by_cases h5 : e = 5
    · subst h5; exact no_power_shift_e5 hc hd hcn heq
    · by_cases h7 : e = 7
      · subst h7; exact no_power_shift_e7 hc hd hcn heq
      · have h11 : 11 ≤ e := by
          have hge2 := he.two_le
          have hne4 : e ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ he)
          have hne6 : e ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ he)
          have hne8 : e ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ he)
          have hne9 : e ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ he)
          have hne10 : e ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ he)
          omega
        exact no_power_shift_ge11 he h11 hc hd hcn heq

end MSE3587363_Main

theorem OMA.solution : OMA.R_mse_3587363_R2.H2 := by
  intro n k m e hn he he2 hk3 hkn heq
  rcases MSE3587363_P145.dichotomy hn he he2 hk3 hkn heq with
    ⟨hkp, h2k⟩ | ⟨c, d, hc, hd, hkc, _, hfac⟩
  · have he_ne3 : e ≠ 3 := by
      intro h3
      subst h3
      exact MSE3587363_P3.no_cube_prime_shift hn hkp hkn h2k heq
    have he5 : 5 ≤ e := by
      have h2 := he.two_le
      have hne4 : e ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ he)
      omega
    refine ⟨he5, hkp, h2k, ?_, MSE3587363_P145.large_prime_factor hn he hkp hk3 hkn h2k heq⟩
    intro h5
    subst h5
    by_contra! h1100
    exact MSE3587363_P145.fifth_power_bound hn h1100 hkp hkn h2k heq
  · exact (MSE3587363_Main.no_power_shift he he2 hc hd (hkc ▸ hkn) hfac).elim
