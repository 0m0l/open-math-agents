import OMAReductions.R_mo_461219_R2_H1_R1

/-!
# Primality of `2^(k+1) - 1` from the 2-adic valuation of neighboring divisor sums

We prove `OMA.R_mo_461219_R2_H1_R1.H2`: for any `k ≥ 2`, if
`2 * k ≤ v_2(σ(2^(k+1) - 1)) + v_2(σ(2^(k+1) + 1))`, then `2^(k+1) - 1` is prime.

Proof outline:
1. For any odd prime power `p^e`, compute `v_2(σ(p^e))`: it is `0` when `e` is even,
   and `v_2(p + 1) + (v_2(e + 1) - 1)` when `e` is odd.
2. Call `(p, e)` Mersenne if `e = 1` and `p = 2^a - 1`. Every non-Mersenne odd prime
   power satisfies `2^(v_2(σ(p^e))) / p^e ≤ 2 / 5`, and `≤ 4 / 11` whenever `p ≠ 5`.
3. For any finite set of Mersenne primes, telescoping `(2^a)/(2^a - 1)` via
   `(1 + 3/2^a)/(1 + 3/2^(a+1))` for `a ≥ 7` (together with `a ∈ {2, 3, 5}`) yields
   `∏ (p + 1)/p ≤ 1048 / 651`.
4. Working in `ZMod (2^(a_0 + 1))` where `a_0` is the minimal exponent, neither
   `2^t + 1` nor a composite `2^t - 1` (`t ≥ 3`) can be a product of distinct
   Mersenne primes.
5. Hence if `N_1 = 2^(k+1) - 1` is composite, the coprime product `N = N_1 * N_2 = 2^(2k+2) - 1`
   has at least two distinct non-Mersenne prime powers (so at least one is `≠ 5`), giving
   `1/4 < 2^(2k) / N ≤ 2^(v_2(σ(N))) / N ≤ (1048 / 651) * (2 / 5) * (4 / 11) = 8384 / 35805 < 1/4`.
-/

open Finset ArithmeticFunction

namespace Mo461219R2H1R1H2

private def geomSum (p m : ℕ) : ℕ :=
  ∑ i ∈ range m, p ^ i

private lemma geomSum_pos (p : ℕ) {m : ℕ} (hm : 0 < m) : 0 < geomSum p m := by
  dsimp [geomSum]
  have h0 : 0 ∈ range m := mem_range.mpr hm
  have hle : p ^ 0 ≤ ∑ i ∈ range m, p ^ i := single_le_sum (fun _ _ => Nat.zero_le _) h0
  simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hle

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = geomSum p (e + 1) := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, sum_map]
  rfl

private lemma odd_geomSum_of_odd {p m : ℕ} (hp : Odd p) (hm : Odd m) : Odd (geomSum p m) := by
  obtain ⟨t, rfl⟩ := hm
  induction t with
  | zero =>
    simp [geomSum]
  | succ t ih =>
    have hstep : geomSum p (2 * (t + 1) + 1) =
        geomSum p (2 * t + 1) + p ^ (2 * t + 1) + p ^ (2 * t + 2) := by
      dsimp [geomSum]
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
    rw [hstep]
    have h1 : Odd (p ^ (2 * t + 1)) := hp.pow
    have h2 : Odd (p ^ (2 * t + 2)) := hp.pow
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h1
    obtain ⟨c, hc⟩ := h2
    exact ⟨a + b + c + 1, by omega⟩

private lemma geomSum_two_mul (p m : ℕ) :
    geomSum p (2 * m) = (1 + p ^ m) * geomSum p m := by
  dsimp [geomSum]
  rw [two_mul, sum_range_add]
  have hshift : (∑ x ∈ range m, p ^ (m + x)) = p ^ m * ∑ x ∈ range m, p ^ x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [pow_add]
  rw [hshift]
  ring

private lemma geomSum_mul_two (p u : ℕ) :
    geomSum p (2 * u) = (1 + p) * geomSum (p ^ 2) u := by
  induction u with
  | zero => simp [geomSum]
  | succ u ih =>
    have h1 : geomSum p (2 * (u + 1)) = geomSum p (2 * u) + p ^ (2 * u) + p ^ (2 * u + 1) := by
      dsimp [geomSum]
      rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega, sum_range_succ, sum_range_succ]
    have h2 : geomSum (p ^ 2) (u + 1) = geomSum (p ^ 2) u + (p ^ 2) ^ u := by
      dsimp [geomSum]
      rw [sum_range_succ]
    rw [h1, ih, h2, ← pow_mul, pow_succ]
    ring

private lemma v2_one_add_pow_even {p t : ℕ} (hp : Odd p) (_ht : 0 < t) :
    (1 + p ^ (2 * t)).factorization 2 = 1 := by
  have hmod : p ^ (2 * t) % 4 = 1 := by
    rw [pow_mul]
    have hsq : p ^ 2 % 4 = 1 := by
      obtain ⟨a, rfl⟩ := hp
      have : (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a) + 1 := by ring
      omega
    clear _ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hne : 1 + p ^ (2 * t) ≠ 0 := by omega
  have hdvd2 : 2 ^ 1 ∣ 1 + p ^ (2 * t) := by omega
  have hndvd4 : ¬ (2 ^ 2 ∣ 1 + p ^ (2 * t)) := by omega
  have hge : 1 ≤ (1 + p ^ (2 * t)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd2
  have hlt : ¬ (2 ≤ (1 + p ^ (2 * t)).factorization 2) := fun h =>
    hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

private lemma v2_geomSum_pow_two_mul {p u : ℕ} (hp : Odd p) (hu : Odd u) :
    ∀ r : ℕ, 1 ≤ r →
      (geomSum p (2 ^ r * u)).factorization 2 = (p + 1).factorization 2 + (r - 1) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    by_cases hr : r = 0
    · subst hr
      simp only [zero_add, pow_one, Nat.sub_self, add_zero]
      rw [geomSum_mul_two]
      have hu_pos : 0 < u := by obtain ⟨a, rfl⟩ := hu; omega
      have h1ne : 1 + p ≠ 0 := by omega
      have h2ne : geomSum (p ^ 2) u ≠ 0 := (geomSum_pos (p ^ 2) hu_pos).ne'
      have hoddS : Odd (geomSum (p ^ 2) u) := odd_geomSum_of_odd hp.pow hu
      have hndvd : ¬ 2 ∣ geomSum (p ^ 2) u := by
        obtain ⟨a, ha⟩ := hoddS; omega
      have hfac0 : (geomSum (p ^ 2) u).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [Nat.factorization_mul h1ne h2ne, Finsupp.add_apply, hfac0, add_zero, add_comm]
    · have hr1 : 1 ≤ r := by omega
      have hu_pos : 0 < u := by obtain ⟨a, rfl⟩ := hu; omega
      have hsplit : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by rw [pow_succ']; ring
      rw [hsplit, geomSum_two_mul]
      have h1ne : 1 + p ^ (2 ^ r * u) ≠ 0 := by positivity
      have h2ne : geomSum p (2 ^ r * u) ≠ 0 :=
        (geomSum_pos p (Nat.mul_pos (pow_pos (by decide) r) hu_pos)).ne'
      have heven : 2 ^ r * u = 2 * (2 ^ (r - 1) * u) := by
        have : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1]
          rw [pow_succ']
        rw [this, mul_assoc]
      have ht_pos : 0 < 2 ^ (r - 1) * u := Nat.mul_pos (pow_pos (by decide) _) hu_pos
      have hv1 : (1 + p ^ (2 ^ r * u)).factorization 2 = 1 := by
        rw [heven]
        exact v2_one_add_pow_even hp ht_pos
      rw [Nat.factorization_mul h1ne h2ne, Finsupp.add_apply, hv1, ih hr1]
      omega

private lemma v2_sigma_prime_pow_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even e) :
    (sigma 1 (p ^ e)).factorization 2 = 0 := by
  rw [sigma_one_prime_pow hp e]
  have hodd_sum : Odd (geomSum p (e + 1)) := odd_geomSum_of_odd hodd (he.add_one)
  have hndvd : ¬ 2 ∣ geomSum p (e + 1) := by obtain ⟨a, ha⟩ := hodd_sum; omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma two_pow_v2_sigma_prime_pow_odd {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Odd e) :
    2 * 2 ^ (sigma 1 (p ^ e)).factorization 2 ≤ (p + 1) * (e + 1) := by
  rw [sigma_one_prime_pow hp e]
  set r := (e + 1).factorization 2
  set u := (e + 1) / 2 ^ r
  have he1_ne : e + 1 ≠ 0 := by omega
  have hfac_eq : 2 ^ r * u = e + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (e + 1) 2)
  have hdvd2 : 2 ^ 1 ∣ e + 1 := by obtain ⟨a, rfl⟩ := he; exact ⟨a + 1, by omega⟩
  have hr1 : 1 ≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization he1_ne).mp hdvd2
  have hu_odd : Odd u := by
    have hndvd : ¬ 2 ∣ u := by
      intro hd
      obtain ⟨w, hw⟩ := hd
      have hdvd_next : 2 ^ (r + 1) ∣ e + 1 := by
        refine ⟨w, ?_⟩
        rw [← hfac_eq, hw, pow_succ]
        ring
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization he1_ne).mp hdvd_next
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hv : (geomSum p (e + 1)).factorization 2 = (p + 1).factorization 2 + (r - 1) := by
    rw [← hfac_eq]
    exact v2_geomSum_pow_two_mul hodd hu_odd r hr1
  rw [hv, pow_add]
  have hp_le : 2 ^ (p + 1).factorization 2 ≤ p + 1 := Nat.ordProj_le 2 (by omega)
  have hr_eq : 2 * 2 ^ (r - 1) = 2 ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr1]
    rw [pow_succ']
  have hr_le : 2 ^ r ≤ e + 1 := Nat.ordProj_le 2 he1_ne
  calc 2 * (2 ^ (p + 1).factorization 2 * 2 ^ (r - 1))
    _ = 2 ^ (p + 1).factorization 2 * (2 * 2 ^ (r - 1)) := by ring
    _ = 2 ^ (p + 1).factorization 2 * 2 ^ r := by rw [hr_eq]
    _ ≤ (p + 1) * (e + 1) := Nat.mul_le_mul hp_le hr_le

private lemma poly_bound_e_ge_three {p e : ℕ} (hp : 3 ≤ p) (he : 3 ≤ e) :
    11 * (p + 1) * (e + 1) ≤ 8 * p ^ e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction d with
  | zero =>
    simp only [add_zero]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
    have : 8 * (3 + t) ^ 3 = 11 * (3 + t + 1) * 4 + (8 * t ^ 3 + 72 * t ^ 2 + 172 * t + 40) := by ring
    omega
  | succ d ih =>
    have hpow : p ^ (3 + (d + 1)) = p * p ^ (3 + d) := by
      rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ']
    rw [hpow]
    have hstep : (3 + (d + 1) + 1) ≤ 3 * (3 + d + 1) := by omega
    calc 11 * (p + 1) * (3 + (d + 1) + 1)
      _ ≤ 11 * (p + 1) * (3 * (3 + d + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (11 * (p + 1) * (3 + d + 1)) := by ring
      _ ≤ 3 * (8 * p ^ (3 + d)) := Nat.mul_le_mul_left 3 ih
      _ ≤ p * (8 * p ^ (3 + d)) := Nat.mul_le_mul_right _ hp
      _ = 8 * (p * p ^ (3 + d)) := by ring

private def isMersennePP (p e : ℕ) : Prop :=
  e = 1 ∧ ∃ a : ℕ, p = 2 ^ a - 1

private noncomputable def ppRatio (p e : ℕ) : ℚ :=
  ((2 : ℚ) ^ (sigma 1 (p ^ e)).factorization 2) / ((p : ℚ) ^ e)

private lemma ppRatio_nonneg (p e : ℕ) : 0 ≤ ppRatio p e := by
  dsimp [ppRatio]
  positivity

private lemma ppRatio_nonMersenne_le_two_fifths {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 1 ≤ e) (hnm : ¬ isMersennePP p e) :
    ppRatio p e ≤ 2 / 5 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨a, ha⟩ := hodd
    omega
  dsimp [ppRatio]
  rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ e) (by norm_num : (0 : ℚ) < 5)]
  have hnat : 2 ^ (sigma 1 (p ^ e)).factorization 2 * 5 ≤ 2 * p ^ e := by
    by_cases he1 : e = 1
    · subst he1
      have hnotm : ¬ ∃ a : ℕ, p = 2 ^ a - 1 := fun h => hnm ⟨rfl, h⟩
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp_eq : p = 3 := by obtain ⟨a, ha⟩ := hodd; omega
        exact hnotm ⟨2, by subst hp_eq; decide⟩
      have hsig : sigma 1 (p ^ 1) = p + 1 := by
        rw [pow_one, sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
        omega
      rw [hsig, pow_one]
      set v := (p + 1).factorization 2
      set u := (p + 1) / 2 ^ v
      have hmul : 2 ^ v * u = p + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (p + 1) 2)
      have hu_odd : Odd u := by
        have hndvd : ¬ 2 ∣ u := by
          intro hd
          obtain ⟨w, hw⟩ := hd
          have hdvd_next : 2 ^ (v + 1) ∣ p + 1 := ⟨w, by rw [← hmul, hw, pow_succ]; ring⟩
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd_next
          omega
        exact Nat.odd_iff.mpr (by omega)
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        rw [hu1, mul_one] at hmul
        exact hnotm ⟨v, by omega⟩
      have hu3 : 3 ≤ u := by obtain ⟨a, ha⟩ := hu_odd; omega
      have h3v : 3 * 2 ^ v ≤ p + 1 := by nlinarith
      omega
    · by_cases he2 : e = 2
      · subst he2
        rw [v2_sigma_prime_pow_even hp hodd (by decide : Even 2), pow_zero]
        nlinarith
      · have he3 : 3 ≤ e := by omega
        rcases Nat.even_or_odd e with hev | hod
        · rw [v2_sigma_prime_pow_even hp hodd hev, pow_zero]
          have : 3 ^ 3 ≤ p ^ e := le_trans (Nat.pow_le_pow_left hp3 3) (Nat.pow_le_pow_right (by omega) he3)
          omega
        · have h1 := two_pow_v2_sigma_prime_pow_odd hp hodd hod
          have h2 := poly_bound_e_ge_three hp3 he3
          have h3 : 11 * ((p + 1) * (e + 1)) ≤ 8 * p ^ e := by
            simpa [mul_assoc] using h2
          have h4 : 11 * (2 * 2 ^ (sigma 1 (p ^ e)).factorization 2) ≤ 8 * p ^ e :=
            le_trans (Nat.mul_le_mul_left 11 h1) h3
          omega
  exact_mod_cast hnat

private lemma ppRatio_nonMersenne_ne5_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 1 ≤ e) (hp5 : p ≠ 5) (hnm : ¬ isMersennePP p e) :
    ppRatio p e ≤ 4 / 11 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨a, ha⟩ := hodd
    omega
  dsimp [ppRatio]
  rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ e) (by norm_num : (0 : ℚ) < 11)]
  have hnat : 2 ^ (sigma 1 (p ^ e)).factorization 2 * 11 ≤ 4 * p ^ e := by
    by_cases he1 : e = 1
    · subst he1
      have hnotm : ¬ ∃ a : ℕ, p = 2 ^ a - 1 := fun h => hnm ⟨rfl, h⟩
      have hp11 : 11 ≤ p := by
        by_contra hlt
        have hsmall : p = 3 ∨ p = 7 ∨ p = 9 := by
          obtain ⟨a, ha⟩ := hodd; omega
        rcases hsmall with rfl | rfl | rfl
        · exact hnotm ⟨2, by decide⟩
        · exact hnotm ⟨3, by decide⟩
        · exact (by norm_num : ¬ Nat.Prime 9) hp
      have hsig : sigma 1 (p ^ 1) = p + 1 := by
        rw [pow_one, sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
        omega
      rw [hsig, pow_one]
      set v := (p + 1).factorization 2
      set u := (p + 1) / 2 ^ v
      have hmul : 2 ^ v * u = p + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (p + 1) 2)
      have hu_odd : Odd u := by
        have hndvd : ¬ 2 ∣ u := by
          intro hd
          obtain ⟨w, hw⟩ := hd
          have hdvd_next : 2 ^ (v + 1) ∣ p + 1 := ⟨w, by rw [← hmul, hw, pow_succ]; ring⟩
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd_next
          omega
        exact Nat.odd_iff.mpr (by omega)
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        rw [hu1, mul_one] at hmul
        exact hnotm ⟨v, by omega⟩
      have hu3 : 3 ≤ u := by obtain ⟨a, ha⟩ := hu_odd; omega
      have h3v : 3 * 2 ^ v ≤ p + 1 := by nlinarith
      omega
    · by_cases he2 : e = 2
      · subst he2
        rw [v2_sigma_prime_pow_even hp hodd (by decide : Even 2), pow_zero]
        nlinarith
      · have he3 : 3 ≤ e := by omega
        rcases Nat.even_or_odd e with hev | hod
        · rw [v2_sigma_prime_pow_even hp hodd hev, pow_zero]
          have : 3 ^ 3 ≤ p ^ e := le_trans (Nat.pow_le_pow_left hp3 3) (Nat.pow_le_pow_right (by omega) he3)
          omega
        · have h1 := two_pow_v2_sigma_prime_pow_odd hp hodd hod
          have h2 := poly_bound_e_ge_three hp3 he3
          have h3 : 11 * ((p + 1) * (e + 1)) ≤ 8 * p ^ e := by
            simpa [mul_assoc] using h2
          have h4 : 11 * (2 * 2 ^ (sigma 1 (p ^ e)).factorization 2) ≤ 8 * p ^ e :=
            le_trans (Nat.mul_le_mul_left 11 h1) h3
          omega
  exact_mod_cast hnat

private def mFactor (a : ℕ) : ℚ :=
  ((2 : ℚ) ^ a) / ((2 : ℚ) ^ a - 1)

private def uSeq (a : ℕ) : ℚ :=
  1 + 3 / (2 : ℚ) ^ a

private lemma mFactor_ge_one {a : ℕ} (ha : 1 ≤ a) : 1 ≤ mFactor a := by
  dsimp [mFactor]
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ a := by
    have : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
    exact_mod_cast this
  rw [one_le_div (by linarith)]
  linarith

private lemma mFactor_le_uSeq_div {a : ℕ} (ha : 3 ≤ a) :
    mFactor a ≤ uSeq a / uSeq (a + 1) := by
  dsimp [mFactor, uSeq]
  have h2a : (8 : ℚ) ≤ (2 : ℚ) ^ a := by
    have : 8 ≤ 2 ^ a := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) ha)
    exact_mod_cast this
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ a - 1 := by linarith
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ a := by linarith
  have hpos3 : (0 : ℚ) < 1 + 3 / (2 : ℚ) ^ (a + 1) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos3]
  have heq : (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a := by rw [pow_succ]; ring
  rw [heq]
  field_simp [hpos2.ne']
  nlinarith

private lemma prod_Ico_seven_le (d : ℕ) :
    (∏ a ∈ Ico 7 (7 + d), mFactor a) ≤ 131 / 128 := by
  have htel : ∀ m : ℕ, (∏ a ∈ Ico 7 (7 + m), mFactor a) ≤ uSeq 7 / uSeq (7 + m) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Ico_self, prod_empty]
      dsimp [uSeq]
      norm_num
    | succ m ih =>
      rw [show 7 + (m + 1) = (7 + m) + 1 by omega,
        prod_Ico_succ_top (by omega : 7 ≤ 7 + m)]
      have hstep := mFactor_le_uSeq_div (by omega : 3 ≤ 7 + m)
      have hupos : 0 < uSeq (7 + m) := by dsimp [uSeq]; positivity
      have hupos' : 0 < uSeq (7 + m + 1) := by dsimp [uSeq]; positivity
      have hu7nn : 0 ≤ uSeq 7 / uSeq (7 + m) := div_nonneg (by dsimp [uSeq]; positivity) hupos.le
      calc (∏ a ∈ Ico 7 (7 + m), mFactor a) * mFactor (7 + m)
        _ ≤ (uSeq 7 / uSeq (7 + m)) * (uSeq (7 + m) / uSeq (7 + m + 1)) :=
            mul_le_mul ih hstep (zero_le_one.trans (mFactor_ge_one (by omega))) hu7nn
        _ = uSeq 7 / uSeq (7 + m + 1) := by field_simp [hupos.ne', hupos'.ne']
  have h1 := htel d
  have hu_ge : (1 : ℚ) ≤ uSeq (7 + d) := by dsimp [uSeq]; linarith [show (0 : ℚ) ≤ 3 / (2 : ℚ) ^ (7 + d) by positivity]
  have hu7 : uSeq 7 = 131 / 128 := by dsimp [uSeq]; norm_num
  have hu7_pos : (0 : ℚ) ≤ uSeq 7 := by rw [hu7]; norm_num
  calc (∏ a ∈ Ico 7 (7 + d), mFactor a)
    _ ≤ uSeq 7 / uSeq (7 + d) := h1
    _ ≤ uSeq 7 / 1 := div_le_div_of_nonneg_left hu7_pos zero_lt_one hu_ge
    _ = 131 / 128 := by rw [div_one, hu7]

private noncomputable def expOf (p : ℕ) : ℕ :=
  (p + 1).factorization 2

private lemma mersenne_exp_spec {p : ℕ} (hp : p.Prime) (hm : ∃ a : ℕ, p = 2 ^ a - 1) :
    p = 2 ^ expOf p - 1 ∧ (expOf p = 2 ∨ expOf p = 3 ∨ expOf p = 5 ∨ 7 ≤ expOf p) := by
  obtain ⟨a0, rfl⟩ := hm
  have ha0_ge2 : 2 ≤ a0 := by
    by_contra hlt
    have : a0 = 0 ∨ a0 = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hp
  have hpow_ge : 1 ≤ 2 ^ a0 := Nat.one_le_pow a0 2 (by decide)
  have hadd : (2 ^ a0 - 1) + 1 = 2 ^ a0 := Nat.sub_add_cancel hpow_ge
  have ha_eq : expOf (2 ^ a0 - 1) = a0 := by
    dsimp [expOf]
    rw [hadd, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  refine ⟨by rw [ha_eq], ?_⟩
  rw [ha_eq]
  by_contra hbad
  have h46 : a0 = 4 ∨ a0 = 6 := by omega
  rcases h46 with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 ^ 4 - 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 ^ 6 - 1)) hp

private lemma one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (mem_insert_of_mem hx)
    nlinarith

private lemma prod_le_prod_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ x ∈ s, f x := prod_nonneg fun x hx => zero_le_one.trans (hf x (hst hx))
  have hd_ge : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => hf x (mem_sdiff.mp hx).1
  calc (∏ x ∈ s, f x)
    _ = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd_ge hs_nn

private lemma mersenne_prod_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ a : ℕ, p = 2 ^ a - 1) :
    (∏ p ∈ S, ppRatio p 1) ≤ 1048 / 651 := by
  have hinj : Set.InjOn expOf (S : Set ℕ) := by
    intro p hp q hq heq
    have h1 := (mersenne_exp_spec (hS p hp).1 (hS p hp).2).1
    have h2 := (mersenne_exp_spec (hS q hq).1 (hS q hq).2).1
    rw [h1, h2, heq]
  have hterm : ∀ p ∈ S, ppRatio p 1 = mFactor (expOf p) := by
    intro p hp
    have hprime := (hS p hp).1
    have hspec := (mersenne_exp_spec hprime (hS p hp).2).1
    have hsig : sigma 1 (p ^ 1) = p + 1 := by
      rw [pow_one, sigma_one_apply, hprime.divisors, sum_pair hprime.ne_one.symm]
      omega
    have hpow_ge : 1 ≤ 2 ^ expOf p := Nat.one_le_pow _ 2 (by decide)
    have hcast : (p : ℚ) = (2 : ℚ) ^ expOf p - 1 := by
      have hp1 : p + 1 = 2 ^ expOf p := by omega
      have hq : (p : ℚ) + 1 = (2 : ℚ) ^ expOf p := by exact_mod_cast hp1
      linarith
    dsimp [ppRatio, mFactor]
    rw [hsig, pow_one, hcast]
    rfl
  rw [prod_congr rfl hterm, ← prod_image hinj]
  set A := S.image expOf
  have hA_spec : ∀ a ∈ A, a = 2 ∨ a = 3 ∨ a = 5 ∨ 7 ≤ a := by
    intro a ha
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp ha
    exact (mersenne_exp_spec (hS p hpS).1 (hS p hpS).2).2
  set A1 := A.filter (fun a => a < 7)
  set A2 := A.filter (fun a => ¬ a < 7)
  rw [← prod_filter_mul_prod_filter_not A (fun a => a < 7)]
  have hsub1 : A1 ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro a ha
    have ⟨haA, hlt⟩ := mem_filter.mp ha
    have hsp := hA_spec a haA
    simp only [mem_insert, mem_singleton]
    omega
  have hprod1 : (∏ a ∈ A1, mFactor a) ≤ 1024 / 651 := by
    have hle : (∏ a ∈ A1, mFactor a) ≤ ∏ a ∈ ({2, 3, 5} : Finset ℕ), mFactor a :=
      prod_le_prod_of_subset_one_le hsub1 fun a ha =>
        mFactor_ge_one (by simp only [mem_insert, mem_singleton] at ha; omega)
    have heval : (∏ a ∈ ({2, 3, 5} : Finset ℕ), mFactor a) = 1024 / 651 := by
      norm_num [mFactor]
    linarith
  set d := A2.sup id + 1
  have hsub2 : A2 ⊆ Ico 7 (7 + d) := by
    intro a ha
    have ⟨haA, hge⟩ := mem_filter.mp ha
    have hsp := hA_spec a haA
    have hle_sup : a ≤ A2.sup id := le_sup (f := id) ha
    rw [mem_Ico]
    omega
  have hprod2 : (∏ a ∈ A2, mFactor a) ≤ 131 / 128 := by
    have hle : (∏ a ∈ A2, mFactor a) ≤ ∏ a ∈ Ico 7 (7 + d), mFactor a :=
      prod_le_prod_of_subset_one_le hsub2 fun a ha =>
        mFactor_ge_one (by rw [mem_Ico] at ha; omega)
    exact hle.trans (prod_Ico_seven_le d)
  have h1nn : 0 ≤ ∏ a ∈ A1, mFactor a :=
    prod_nonneg fun a ha => zero_le_one.trans (mFactor_ge_one (by
      have := hsub1 ha; simp only [mem_insert, mem_singleton] at this; omega))
  have h2nn : 0 ≤ ∏ a ∈ A2, mFactor a :=
    prod_nonneg fun a ha => zero_le_one.trans (mFactor_ge_one (by
      have := hsub2 ha; rw [mem_Ico] at this; omega))
  calc (∏ a ∈ A1, mFactor a) * (∏ a ∈ A2, mFactor a)
    _ ≤ (1024 / 651) * (131 / 128) := mul_le_mul hprod1 hprod2 h2nn (by norm_num)
    _ = 1048 / 651 := by norm_num

private lemma not_prod_mersenne_pow_two_add_one {t : ℕ} (ht : 3 ≤ t) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ a : ℕ, p = 2 ^ a - 1) :
    (∏ p ∈ S, p) ≠ 2 ^ t + 1 := by
  intro hprod
  have hSne : S.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    rw [hem, prod_empty] at hprod
    have : 8 ≤ 2 ^ t := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) ht)
    omega
  obtain ⟨p0, hp0S, hp0min⟩ := S.exists_min_image expOf hSne
  set a0 := expOf p0
  have ha0_spec := mersenne_exp_spec (hS p0 hp0S).1 (hS p0 hp0S).2
  have hp0_eq : p0 = 2 ^ a0 - 1 := ha0_spec.1
  have ha0_ge2 : 2 ≤ a0 := by rcases ha0_spec.2 with h | h | h | h <;> omega
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hcard1 : S.card = 1 := by
      have := card_pos.mpr hSne; omega
    obtain ⟨q, rfl⟩ := card_eq_one.mp hcard1
    have hq_eq : p0 = q := mem_singleton.mp hp0S
    subst hq_eq
    rw [prod_singleton] at hprod
    have hmod1 : (2 ^ t + 1) % 4 = 1 := by
      have : 4 ∣ 2 ^ t := ⟨2 ^ (t - 2), by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t)]
        rw [pow_add]; ring⟩
      omega
    have hmod2 : p0 % 4 = 3 := by
      have : 4 ∣ 2 ^ a0 := ⟨2 ^ (a0 - 2), by
        conv_lhs => rw [← Nat.sub_add_cancel ha0_ge2]
        rw [pow_add]; ring⟩
      have : 4 ≤ 2 ^ a0 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0_ge2)
      omega
    omega
  set M := 2 ^ (a0 + 1)
  have hM_dvd_q : ∀ q ∈ S.erase p0, (q : ZMod M) = -1 := by
    intro q hq
    have ⟨hqne, hqS⟩ := mem_erase.mp hq
    have hq_spec := mersenne_exp_spec (hS q hqS).1 (hS q hqS).2
    have hge : a0 ≤ expOf q := hp0min q hqS
    have hneq : a0 ≠ expOf q := by
      intro heq
      apply hqne
      rw [hq_spec.1, hp0_eq, ← heq]
    have hgt : a0 + 1 ≤ expOf q := by omega
    have hpow_ge : 1 ≤ 2 ^ expOf q := Nat.one_le_pow _ 2 (by decide)
    have hq1 : q + 1 = 2 ^ expOf q := by have := hq_spec.1; omega
    have hdvd : M ∣ q + 1 := by
      rw [hq1]
      exact Nat.pow_dvd_pow 2 hgt
    have hz : ((q + 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff (q + 1) M).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hprod_zmod : ((∏ p ∈ S, p : ℕ) : ZMod M) = ((2 ^ a0 : ZMod M) - 1) * (-1 : ZMod M) ^ (S.erase p0).card := by
    rw [← mul_prod_erase S _ hp0S, Nat.cast_mul, Nat.cast_prod]
    have hp0_z : (p0 : ZMod M) = (2 ^ a0 : ZMod M) - 1 := by
      have hpow_ge : 1 ≤ 2 ^ a0 := Nat.one_le_pow _ 2 (by decide)
      have hp1 : p0 + 1 = 2 ^ a0 := by omega
      have hz : ((p0 + 1 : ℕ) : ZMod M) = ((2 ^ a0 : ℕ) : ZMod M) := congrArg Nat.cast hp1
      push_cast at hz
      exact eq_sub_of_add_eq hz
    rw [hp0_z, prod_congr rfl hM_dvd_q, prod_const]
  have h4M : 4 ∣ M := ⟨2 ^ (a0 - 1), by
    dsimp [M]
    have : a0 + 1 = 2 + (a0 - 1) := by omega
    rw [this, pow_add]; ring⟩
  have hodd_c : Odd (S.erase p0).card := by
    rcases Nat.even_or_odd (S.erase p0).card with hev | hod
    · exfalso
      rw [hev.neg_one_pow, mul_one, hprod] at hprod_zmod
      have hz : ((2 ^ t + 2 : ℕ) : ZMod M) = ((2 ^ a0 : ℕ) : ZMod M) := by
        push_cast at hprod_zmod ⊢
        linear_combination hprod_zmod
      have hmodM := (ZMod.natCast_eq_natCast_iff' (2 ^ t + 2) (2 ^ a0) M).mp hz
      have hmod4 : (2 ^ t + 2) % 4 = (2 ^ a0) % 4 := by
        rw [← Nat.mod_mod_of_dvd (2 ^ t + 2) h4M, hmodM, Nat.mod_mod_of_dvd (2 ^ a0) h4M]
      have h1 : (2 ^ t + 2) % 4 = 2 := by
        have : 4 ∣ 2 ^ t := ⟨2 ^ (t - 2), by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t)]
          rw [pow_add]; ring⟩
        omega
      have h2 : (2 ^ a0) % 4 = 0 := by
        have : 4 ∣ 2 ^ a0 := ⟨2 ^ (a0 - 2), by
          conv_lhs => rw [← Nat.sub_add_cancel ha0_ge2]
          rw [pow_add]; ring⟩
        omega
      omega
    · exact hod
  rw [hodd_c.neg_one_pow, hprod] at hprod_zmod
  have h2t_eq : ((2 ^ t : ℕ) : ZMod M) = ((2 ^ a0 : ℕ) : ZMod M) := by
    have h1 : ((2 ^ t : ℕ) : ZMod M) + 1 = -((2 ^ a0 : ℕ) : ZMod M) + 1 := by
      have h' : ((2 ^ t + 1 : ℕ) : ZMod M) = ((2 ^ a0 : ZMod M) - 1) * (-1 : ZMod M) := hprod_zmod
      push_cast at h' ⊢
      linear_combination h'
    have h2 : ((2 ^ t : ℕ) : ZMod M) = -((2 ^ a0 : ℕ) : ZMod M) := add_right_cancel h1
    have hM0 : (2 : ZMod M) * ((2 ^ a0 : ℕ) : ZMod M) = 0 := by
      have : ((2 * 2 ^ a0 : ℕ) : ZMod M) = 0 := by
        rw [show 2 * 2 ^ a0 = M by dsimp [M]; rw [pow_succ']]
        exact ZMod.natCast_self M
      simpa [Nat.cast_mul] using this
    linear_combination h2 - hM0
  have ht_le : t ≤ a0 := by
    by_contra hgt
    have hle : a0 + 1 ≤ t := by omega
    have hz : ((2 ^ t : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ t) M).mpr (Nat.pow_dvd_pow 2 hle)
    rw [hz] at h2t_eq
    have hdvd : M ∣ 2 ^ a0 := (ZMod.natCast_eq_zero_iff (2 ^ a0) M).mp h2t_eq.symm
    have hle' := Nat.le_of_dvd (pow_pos (by decide) a0) hdvd
    dsimp [M] at hle'
    rw [pow_succ'] at hle'
    have : 0 < 2 ^ a0 := pow_pos (by decide) a0
    omega
  have herase_ne : (S.erase p0).Nonempty := by
    rw [← card_pos, card_erase_of_mem hp0S]
    omega
  obtain ⟨q, hq⟩ := herase_ne
  have ⟨hqne, hqS⟩ := mem_erase.mp hq
  have hq_spec := mersenne_exp_spec (hS q hqS).1 (hS q hqS).2
  have hq_gt : a0 + 1 ≤ expOf q := by
    have hge := hp0min q hqS
    have hneq : a0 ≠ expOf q := fun heq => hqne (by rw [hq_spec.1, hp0_eq, ← heq])
    omega
  have hq7 : 7 ≤ q := by
    have : 8 ≤ 2 ^ expOf q := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have := hq_spec.1
    omega
  have hprod_ge : p0 * q ≤ ∏ p ∈ S, p := by
    rw [← mul_prod_erase S _ hp0S]
    refine Nat.mul_le_mul_left p0 ?_
    rw [← mul_prod_erase (S.erase p0) _ hq]
    have hpos : 1 ≤ ∏ p ∈ (S.erase p0).erase q, p :=
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun r hr =>
        (hS r (mem_of_mem_erase (mem_of_mem_erase hr))).1.ne_zero)
    exact Nat.le_mul_of_pos_right q hpos
  have h2t_le : 2 ^ t ≤ 2 ^ a0 := Nat.pow_le_pow_right (by decide) ht_le
  have h2a_ge : 4 ≤ 2 ^ a0 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0_ge2)
  rw [hprod, hp0_eq] at hprod_ge
  have h7 : (2 ^ a0 - 1) * 7 ≤ (2 ^ a0 - 1) * q := Nat.mul_le_mul_left _ hq7
  omega

private lemma not_prod_mersenne_pow_two_sub_one {t : ℕ} (ht : 3 ≤ t) (hcomp : ¬ (2 ^ t - 1).Prime)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ∃ a : ℕ, p = 2 ^ a - 1) :
    (∏ p ∈ S, p) ≠ 2 ^ t - 1 := by
  intro hprod
  have h2t_ge : 8 ≤ 2 ^ t := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) ht)
  have hSne : S.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    rw [hem, prod_empty] at hprod
    omega
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hcard1 : S.card = 1 := by have := card_pos.mpr hSne; omega
    obtain ⟨q, rfl⟩ := card_eq_one.mp hcard1
    rw [prod_singleton] at hprod
    exact hcomp (hprod ▸ (hS q (mem_singleton_self q)).1)
  obtain ⟨p0, hp0S, hp0min⟩ := S.exists_min_image expOf hSne
  set a0 := expOf p0
  have ha0_spec := mersenne_exp_spec (hS p0 hp0S).1 (hS p0 hp0S).2
  have hp0_eq : p0 = 2 ^ a0 - 1 := ha0_spec.1
  have ha0_ge2 : 2 ≤ a0 := by rcases ha0_spec.2 with h | h | h | h <;> omega
  set M := 2 ^ (a0 + 1)
  have hM_dvd_q : ∀ q ∈ S.erase p0, (q : ZMod M) = -1 := by
    intro q hq
    have ⟨hqne, hqS⟩ := mem_erase.mp hq
    have hq_spec := mersenne_exp_spec (hS q hqS).1 (hS q hqS).2
    have hge : a0 ≤ expOf q := hp0min q hqS
    have hneq : a0 ≠ expOf q := fun heq => hqne (by rw [hq_spec.1, hp0_eq, ← heq])
    have hgt : a0 + 1 ≤ expOf q := by omega
    have hpow_ge : 1 ≤ 2 ^ expOf q := Nat.one_le_pow _ 2 (by decide)
    have hq1 : q + 1 = 2 ^ expOf q := by have := hq_spec.1; omega
    have hdvd : M ∣ q + 1 := by rw [hq1]; exact Nat.pow_dvd_pow 2 hgt
    have hz : ((q + 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff (q + 1) M).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hprod_zmod : ((∏ p ∈ S, p : ℕ) : ZMod M) = ((2 ^ a0 : ZMod M) - 1) * (-1 : ZMod M) ^ (S.erase p0).card := by
    rw [← mul_prod_erase S _ hp0S, Nat.cast_mul, Nat.cast_prod]
    have hp0_z : (p0 : ZMod M) = (2 ^ a0 : ZMod M) - 1 := by
      have hpow_ge : 1 ≤ 2 ^ a0 := Nat.one_le_pow _ 2 (by decide)
      have hp1 : p0 + 1 = 2 ^ a0 := by omega
      have hz : ((p0 + 1 : ℕ) : ZMod M) = ((2 ^ a0 : ℕ) : ZMod M) := congrArg Nat.cast hp1
      push_cast at hz
      exact eq_sub_of_add_eq hz
    rw [hp0_z, prod_congr rfl hM_dvd_q, prod_const]
  have h4M : 4 ∣ M := ⟨2 ^ (a0 - 1), by
    dsimp [M]
    have : a0 + 1 = 2 + (a0 - 1) := by omega
    rw [this, pow_add]; ring⟩
  have heven_c : Even (S.erase p0).card := by
    rcases Nat.even_or_odd (S.erase p0).card with hev | hod
    · exact hev
    · exfalso
      rw [hod.neg_one_pow, hprod] at hprod_zmod
      have hz : ((2 ^ t - 1 + 2 ^ a0 : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
        push_cast at hprod_zmod ⊢
        linear_combination hprod_zmod
      have hmodM := (ZMod.natCast_eq_natCast_iff' (2 ^ t - 1 + 2 ^ a0) 1 M).mp hz
      have hmod4 : (2 ^ t - 1 + 2 ^ a0) % 4 = 1 % 4 := by
        rw [← Nat.mod_mod_of_dvd (2 ^ t - 1 + 2 ^ a0) h4M, hmodM, Nat.mod_mod_of_dvd 1 h4M]
      have h2t : (2 ^ t - 1) % 4 = 3 := by
        have : 4 ∣ 2 ^ t := ⟨2 ^ (t - 2), by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t)]
          rw [pow_add]; ring⟩
        omega
      have h2a : (2 ^ a0) % 4 = 0 := by
        have : 4 ∣ 2 ^ a0 := ⟨2 ^ (a0 - 2), by
          conv_lhs => rw [← Nat.sub_add_cancel ha0_ge2]
          rw [pow_add]; ring⟩
        omega
      omega
  rw [heven_c.neg_one_pow, mul_one, hprod] at hprod_zmod
  have h2t_eq : ((2 ^ t : ℕ) : ZMod M) = ((2 ^ a0 : ℕ) : ZMod M) := by
    have hadd : (2 ^ t - 1) + 1 = 2 ^ t := by omega
    have h1 : (((2 ^ t - 1 + 1 : ℕ) : ZMod M)) = ((2 ^ a0 : ℕ) : ZMod M) := by
      push_cast at hprod_zmod ⊢
      linear_combination hprod_zmod
    rwa [hadd] at h1
  have ht_le : t ≤ a0 := by
    by_contra hgt
    have hle : a0 + 1 ≤ t := by omega
    have hz : ((2 ^ t : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ t) M).mpr (Nat.pow_dvd_pow 2 hle)
    rw [hz] at h2t_eq
    have hdvd : M ∣ 2 ^ a0 := (ZMod.natCast_eq_zero_iff (2 ^ a0) M).mp h2t_eq.symm
    have hle' := Nat.le_of_dvd (pow_pos (by decide) a0) hdvd
    dsimp [M] at hle'
    rw [pow_succ'] at hle'
    have : 0 < 2 ^ a0 := pow_pos (by decide) a0
    omega
  have herase_ne : (S.erase p0).Nonempty := by
    rw [← card_pos, card_erase_of_mem hp0S]
    omega
  obtain ⟨q, hq⟩ := herase_ne
  have ⟨_, hqS⟩ := mem_erase.mp hq
  have hq3 : 3 ≤ q := by
    have hqp := (hS q hqS).1
    have hqspec := mersenne_exp_spec hqp (hS q hqS).2
    have hqa : 2 ≤ expOf q := by rcases hqspec.2 with h | h | h | h <;> omega
    have : 4 ≤ 2 ^ expOf q := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hqa)
    have := hqspec.1
    omega
  have hprod_ge : p0 * q ≤ ∏ p ∈ S, p := by
    rw [← mul_prod_erase S _ hp0S]
    refine Nat.mul_le_mul_left p0 ?_
    rw [← mul_prod_erase (S.erase p0) _ hq]
    have hpos : 1 ≤ ∏ p ∈ (S.erase p0).erase q, p :=
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun r hr =>
        (hS r (mem_of_mem_erase (mem_of_mem_erase hr))).1.ne_zero)
    exact Nat.le_mul_of_pos_right q hpos
  have h2t_le : 2 ^ t ≤ 2 ^ a0 := Nat.pow_le_pow_right (by decide) ht_le
  have h2a_ge : 4 ≤ 2 ^ a0 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0_ge2)
  rw [hprod, hp0_eq] at hprod_ge
  have h3 : (2 ^ a0 - 1) * 3 ≤ (2 ^ a0 - 1) * q := Nat.mul_le_mul_left _ hq3
  omega

private lemma prod_primeFactors_pow {N : ℕ} (hN : N ≠ 0) :
    (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N := by
  have h := Nat.prod_factorization_pow_eq_self hN
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma exists_nonMersenne_of_not_prod {N : ℕ} (hN : N ≠ 0)
    (hnot : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ∃ a : ℕ, p = 2 ^ a - 1) → (∏ p ∈ S, p) ≠ N) :
    ∃ p ∈ N.primeFactors, ¬ isMersennePP p (N.factorization p) := by
  by_contra hall
  push Not at hall
  have hS : ∀ p ∈ N.primeFactors, p.Prime ∧ ∃ a : ℕ, p = 2 ^ a - 1 := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, (hall p hp).2⟩
  have hprod : (∏ p ∈ N.primeFactors, p) = N := by
    calc (∏ p ∈ N.primeFactors, p)
      _ = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
          refine prod_congr rfl fun p hp => ?_
          rw [(hall p hp).1, pow_one]
      _ = N := prod_primeFactors_pow hN
  exact hnot N.primeFactors hS hprod

private lemma sigma_prod_coprime {s : Finset ℕ} (f : ℕ → ℕ)
    (hcop : Set.Pairwise (s : Set ℕ) fun a b => (f a).Coprime (f b)) :
    sigma 1 (∏ i ∈ s, f i) = ∏ i ∈ s, sigma 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hcop_a : (f a).Coprime (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (mem_insert_self a s) (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a]
    congr 1
    exact ih (hcop.mono (by intro x hx; exact mem_insert_of_mem hx))

private lemma sigma_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma 1 N = ∏ p ∈ N.primeFactors, sigma 1 (p ^ (N.factorization p)) := by
  conv_lhs => rw [← prod_primeFactors_pow hN]
  exact sigma_prod_coprime (fun p => p ^ (N.factorization p)) fun p hp q hq hpq =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private lemma factorization_prod_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)
    rw [Nat.factorization_mul ha0 hs0, Finsupp.add_apply, ih (fun i hi => hf i (mem_insert_of_mem hi))]

private lemma ratio_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    ((2 : ℚ) ^ (sigma 1 N).factorization 2) / (N : ℚ) =
      ∏ p ∈ N.primeFactors, ppRatio p (N.factorization p) := by
  have hsig := sigma_prod_primeFactors hN
  have hsig_ne : ∀ p ∈ N.primeFactors, sigma 1 (p ^ (N.factorization p)) ≠ 0 := fun p hp =>
    (sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hv : (sigma 1 N).factorization 2 =
      ∑ p ∈ N.primeFactors, (sigma 1 (p ^ (N.factorization p))).factorization 2 := by
    rw [hsig]
    exact factorization_prod_apply N.primeFactors (fun p => sigma 1 (p ^ (N.factorization p))) hsig_ne 2
  have hNprod : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p : ℚ) ^ (N.factorization p)) := by
    conv_lhs => rw [← prod_primeFactors_pow hN]
    push_cast
    rfl
  rw [hv, hNprod, ← Finset.prod_pow_eq_pow_sum]
  dsimp [ppRatio]
  rw [prod_div_distrib]

end Mo461219R2H1R1H2

theorem OMA.solution : OMA.R_mo_461219_R2_H1_R1.H2 := by
  classical
  intro k hk hv2
  by_contra hcomp
  set N1 := 2 ^ (k + 1) - 1
  set N2 := 2 ^ (k + 1) + 1
  set N := N1 * N2
  have hk3 : 3 ≤ k + 1 := by omega
  have h2k_ge : 8 ≤ 2 ^ (k + 1) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have hN1_pos : 0 < N1 := by dsimp [N1]; omega
  have hN2_pos : 0 < N2 := by dsimp [N2]; omega
  have hN_ne : N ≠ 0 := (Nat.mul_pos hN1_pos hN2_pos).ne'
  have hN1_odd : Odd N1 := by
    have hev : Even (2 ^ (k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨a, ha⟩ := hev
    exact ⟨a - 1, by dsimp [N1]; omega⟩
  have hN2_odd : Odd N2 := by
    have hev : Even (2 ^ (k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨a, ha⟩ := hev
    exact ⟨a, by dsimp [N2]; omega⟩
  have hcop : N1.Coprime N2 := by
    have heq : N2 = N1 + 2 := by dsimp [N1, N2]; omega
    rw [heq, Nat.coprime_self_add_right]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨a, ha⟩ := hN1_odd; omega)).symm
  have hN_eq : N = 2 ^ (2 * k + 2) - 1 := by
    have h1 : N1 + 1 = 2 ^ (k + 1) := by dsimp [N1]; omega
    have h2 : N + 1 = (2 ^ (k + 1)) ^ 2 := by
      dsimp [N, N1, N2]
      zify [show 1 ≤ 2 ^ (k + 1) by omega]
      ring
    have hpow : (2 ^ (k + 1)) ^ 2 = 2 ^ (2 * k + 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [hpow] at h2
    omega
  have hN_lt : N < 4 * 2 ^ (2 * k) := by
    rw [hN_eq, show 2 * k + 2 = 2 * k + 2 from rfl, pow_add]
    have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hsig_mul : sigma 1 N = sigma 1 N1 * sigma 1 N2 :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  have hv_N : 2 * k ≤ (sigma 1 N).factorization 2 := by
    rw [hsig_mul, Nat.factorization_mul (sigma_pos_iff.mpr hN1_pos).ne' (sigma_pos_iff.mpr hN2_pos).ne',
      Finsupp.add_apply]
    exact hv2
  have hlow : (1 : ℚ) / 4 < ((2 : ℚ) ^ (sigma 1 N).factorization 2) / (N : ℚ) := by
    have hN_pos_q : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (Nat.mul_pos hN1_pos hN2_pos)
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 4) hN_pos_q]
    have hpow_le : 2 ^ (2 * k) ≤ 2 ^ (sigma 1 N).factorization 2 :=
      Nat.pow_le_pow_right (by decide) hv_N
    have hnat : N < 4 * 2 ^ (sigma 1 N).factorization 2 := lt_of_lt_of_le hN_lt (Nat.mul_le_mul_left 4 hpow_le)
    have hq : (N : ℚ) < 4 * (2 : ℚ) ^ (sigma 1 N).factorization 2 := by exact_mod_cast hnat
    linarith
  obtain ⟨q1, hq1_mem, hq1_nm⟩ :=
    Mo461219R2H1R1H2.exists_nonMersenne_of_not_prod hN1_pos.ne'
      (fun S hS => Mo461219R2H1R1H2.not_prod_mersenne_pow_two_sub_one hk3 hcomp S hS)
  obtain ⟨q2, hq2_mem, hq2_nm⟩ :=
    Mo461219R2H1R1H2.exists_nonMersenne_of_not_prod hN2_pos.ne'
      (fun S hS => Mo461219R2H1R1H2.not_prod_mersenne_pow_two_add_one hk3 S hS)
  have hq1_ne_q2 : q1 ≠ q2 := by
    intro heq
    subst heq
    have hd1 := Nat.dvd_of_mem_primeFactors hq1_mem
    have hd2 := Nat.dvd_of_mem_primeFactors hq2_mem
    have h1 := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at h1
    exact (Nat.prime_of_mem_primeFactors hq1_mem).ne_one (Nat.dvd_one.mp h1)
  have hfac_q1 : N.factorization q1 = N1.factorization q1 := by
    dsimp [N]
    rw [Nat.factorization_mul hN1_pos.ne' hN2_pos.ne', Finsupp.add_apply]
    have hndvd : ¬ q1 ∣ N2 := fun hd => by
      have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1_mem) hd
      rw [hcop.gcd_eq_one] at h1
      exact (Nat.prime_of_mem_primeFactors hq1_mem).ne_one (Nat.dvd_one.mp h1)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hfac_q2 : N.factorization q2 = N2.factorization q2 := by
    dsimp [N]
    rw [Nat.factorization_mul hN1_pos.ne' hN2_pos.ne', Finsupp.add_apply]
    have hndvd : ¬ q2 ∣ N1 := fun hd => by
      have h1 := Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hq2_mem)
      rw [hcop.gcd_eq_one] at h1
      exact (Nat.prime_of_mem_primeFactors hq2_mem).ne_one (Nat.dvd_one.mp h1)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
  have hN_odd : Odd N := hN1_odd.mul hN2_odd
  have hodd_p : ∀ p ∈ N.primeFactors, Odd p := by
    intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_contra hne
    have h2p : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
    have h2N : 2 ∣ N := dvd_trans h2p hd
    obtain ⟨a, ha⟩ := hN_odd
    omega
  rw [Mo461219R2H1R1H2.ratio_eq_prod_primeFactors hN_ne,
    ← Finset.prod_filter_mul_prod_filter_not N.primeFactors
      (fun p => Mo461219R2H1R1H2.isMersennePP p (N.factorization p))] at hlow
  set Mset := N.primeFactors.filter (fun p => Mo461219R2H1R1H2.isMersennePP p (N.factorization p))
  set Bset := N.primeFactors.filter (fun p => ¬ Mo461219R2H1R1H2.isMersennePP p (N.factorization p))
  have hM_le : (∏ p ∈ Mset, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) ≤ 1048 / 651 := by
    have hcongr : (∏ p ∈ Mset, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) =
        ∏ p ∈ Mset, Mo461219R2H1R1H2.ppRatio p 1 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.1]
    rw [hcongr]
    exact Mo461219R2H1R1H2.mersenne_prod_bound Mset fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
  have hq1_B : q1 ∈ Bset := by
    refine Finset.mem_filter.mpr ⟨?_, by rw [hfac_q1]; exact hq1_nm⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq1_mem,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hq1_mem) N2, hN_ne⟩
  have hq2_B : q2 ∈ Bset := by
    refine Finset.mem_filter.mpr ⟨?_, by rw [hfac_q2]; exact hq2_nm⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq2_mem,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq2_mem) N1, hN_ne⟩
  have hex_pair : ∃ a b : ℕ, a ∈ Bset ∧ b ∈ Bset ∧ a ≠ b ∧ b ≠ 5 := by
    by_cases h5 : q2 = 5
    · exact ⟨q2, q1, hq2_B, hq1_B, hq1_ne_q2.symm, fun h => hq1_ne_q2 (h.trans h5.symm)⟩
    · exact ⟨q1, q2, hq1_B, hq2_B, hq1_ne_q2, h5⟩
  obtain ⟨a, b, haB, hbB, hab, hb5⟩ := hex_pair
  have hB_le : (∏ p ∈ Bset, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) ≤ 8 / 55 := by
    have hb_er : b ∈ Bset.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbB⟩
    rw [← Finset.mul_prod_erase Bset _ haB, ← Finset.mul_prod_erase (Bset.erase a) _ hb_er]
    have ha_le : Mo461219R2H1R1H2.ppRatio a (N.factorization a) ≤ 2 / 5 := by
      have ha_mem := (Finset.mem_filter.mp haB).1
      exact Mo461219R2H1R1H2.ppRatio_nonMersenne_le_two_fifths
        (Nat.prime_of_mem_primeFactors ha_mem) (hodd_p a ha_mem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ ha_mem)))
        (Finset.mem_filter.mp haB).2
    have hb_le : Mo461219R2H1R1H2.ppRatio b (N.factorization b) ≤ 4 / 11 := by
      have hb_mem := (Finset.mem_filter.mp hbB).1
      exact Mo461219R2H1R1H2.ppRatio_nonMersenne_ne5_le
        (Nat.prime_of_mem_primeFactors hb_mem) (hodd_p b hb_mem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hb_mem)))
        hb5 (Finset.mem_filter.mp hbB).2
    have hrest_le : (∏ p ∈ (Bset.erase a).erase b, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) ≤ 1 := by
      refine Finset.prod_le_one (fun p _ => Mo461219R2H1R1H2.ppRatio_nonneg p _) fun p hp => ?_
      have hpB : p ∈ Bset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hp_mem := (Finset.mem_filter.mp hpB).1
      have h25 := Mo461219R2H1R1H2.ppRatio_nonMersenne_le_two_fifths
        (Nat.prime_of_mem_primeFactors hp_mem) (hodd_p p hp_mem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp_mem)))
        (Finset.mem_filter.mp hpB).2
      linarith
    have hrest_nn : 0 ≤ ∏ p ∈ (Bset.erase a).erase b, Mo461219R2H1R1H2.ppRatio p (N.factorization p) :=
      Finset.prod_nonneg fun p _ => Mo461219R2H1R1H2.ppRatio_nonneg p _
    have hb_nn : 0 ≤ Mo461219R2H1R1H2.ppRatio b (N.factorization b) :=
      Mo461219R2H1R1H2.ppRatio_nonneg b _
    have hprod_b : Mo461219R2H1R1H2.ppRatio b (N.factorization b) *
        (∏ p ∈ (Bset.erase a).erase b, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) ≤ 4 / 11 := by
      calc Mo461219R2H1R1H2.ppRatio b (N.factorization b) *
            (∏ p ∈ (Bset.erase a).erase b, Mo461219R2H1R1H2.ppRatio p (N.factorization p))
        _ ≤ (4 / 11) * 1 := mul_le_mul hb_le hrest_le hrest_nn (by norm_num)
        _ = 4 / 11 := mul_one _
    calc Mo461219R2H1R1H2.ppRatio a (N.factorization a) *
          (Mo461219R2H1R1H2.ppRatio b (N.factorization b) *
            ∏ p ∈ (Bset.erase a).erase b, Mo461219R2H1R1H2.ppRatio p (N.factorization p))
      _ ≤ (2 / 5) * (4 / 11) := mul_le_mul ha_le hprod_b (mul_nonneg hb_nn hrest_nn) (by norm_num)
      _ = 8 / 55 := by norm_num
  have hB_nn : 0 ≤ ∏ p ∈ Bset, Mo461219R2H1R1H2.ppRatio p (N.factorization p) :=
    Finset.prod_nonneg fun p _ => Mo461219R2H1R1H2.ppRatio_nonneg p _
  have htot : (∏ p ∈ Mset, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) *
      (∏ p ∈ Bset, Mo461219R2H1R1H2.ppRatio p (N.factorization p)) ≤ (1048 / 651) * (8 / 55) :=
    mul_le_mul hM_le hB_le hB_nn (by norm_num)
  linarith
