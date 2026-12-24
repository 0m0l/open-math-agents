import OMAReductions.R_OeisA5258_conjecture_R2_H2_R2

open Polynomial

private lemma choose_add_q_mod {q : ℕ} [Fact q.Prime] {a b : ℕ} (ha : a < q) (hb : b < q) :
    ((q + a).choose b : ZMod q) = (a.choose b : ZMod q) ∧
    ((q + a).choose (q + b) : ZMod q) = (a.choose b : ZMod q) := by
  have hpoly : ((1 + X : (ZMod q)[X]) ^ (q + a)) = (1 + X ^ q) * (1 + X) ^ a := by
    rw [pow_add, add_pow_char, one_pow]
  have hcoeff (k : ℕ) : ((q + a).choose k : ZMod q) =
      ((1 + X : (ZMod q)[X]) ^ a).coeff k +
      if q ≤ k then ((1 + X : (ZMod q)[X]) ^ a).coeff (k - q) else 0 := by
    have h := congr_arg (fun p : (ZMod q)[X] => p.coeff k) hpoly
    rw [show (1 + X : (ZMod q)[X]) = X + 1 by ring] at h
    rw [coeff_X_add_one_pow] at h
    rw [h, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
    rw [show (X + 1 : (ZMod q)[X]) = 1 + X by ring]
  constructor
  · have h := hcoeff b
    rw [if_neg (not_le.mpr hb), add_zero] at h
    rw [h, show (1 + X : (ZMod q)[X]) = X + 1 by ring, coeff_X_add_one_pow]
  · have h := hcoeff (q + b)
    rw [if_pos (Nat.le_add_right q b), Nat.add_sub_cancel_left] at h
    have hzero : ((1 + X : (ZMod q)[X]) ^ a).coeff (q + b) = 0 := by
      rw [show (1 + X : (ZMod q)[X]) = X + 1 by ring, coeff_X_add_one_pow]
      rw [Nat.choose_eq_zero_of_lt (by omega : a < q + b), Nat.cast_zero]
    rw [h, hzero, zero_add, show (1 + X : (ZMod q)[X]) = X + 1 by ring, coeff_X_add_one_pow]

private lemma choose_two_q_add_mod {q : ℕ} [Fact q.Prime] {a b : ℕ} (ha : a < q) (hb : b < q) :
    ((2 * q + a).choose (q + b) : ZMod q) = 2 * (a.choose b : ZMod q) := by
  have hpoly : ((1 + X : (ZMod q)[X]) ^ (2 * q + a)) = (1 + 2 * X ^ q + X ^ (2 * q)) * (1 + X) ^ a := by
    rw [pow_add, show 2 * q = q + q by ring, pow_add, add_pow_char, one_pow]
    ring
  have h := congr_arg (fun p : (ZMod q)[X] => p.coeff (q + b)) hpoly
  rw [show (1 + X : (ZMod q)[X]) = X + 1 by ring, coeff_X_add_one_pow] at h
  rw [h, add_mul, add_mul, one_mul, coeff_add, coeff_add]
  have h1 : ((X + 1 : (ZMod q)[X]) ^ a).coeff (q + b) = 0 := by
    rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega : a < q + b), Nat.cast_zero]
  have h2 : (2 * X ^ q * (X + 1 : (ZMod q)[X]) ^ a).coeff (q + b) = 2 * (a.choose b : ZMod q) := by
    rw [mul_assoc, show (2 : (ZMod q)[X]) = C (2 : ZMod q) by rw [map_ofNat], coeff_C_mul,
      coeff_X_pow_mul', if_pos (Nat.le_add_right q b), Nat.add_sub_cancel_left, coeff_X_add_one_pow]
  have h3 : (X ^ (2 * q) * (X + 1 : (ZMod q)[X]) ^ a).coeff (q + b) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega : ¬ 2 * q ≤ q + b)]
  rw [h1, h2, h3, zero_add, add_zero]

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2_H2_R2.H1 := by
  intro n q hq hq2 hqn hm_lt
  haveI : Fact q.Prime := ⟨hq⟩
  let m := n - q
  have hn_eq : n = q + m := by omega
  let F (k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (k + 1),
    C ((k.choose i ^ 2 * (k + i).choose i : ℕ) : ℤ) * X ^ i
  let φ := Int.castRingHom (ZMod q)
  let a : ℤ := ((q - 1) / 2 : ℕ)
  have hF_coeff (k i : ℕ) : ((F k).map φ).coeff i =
      if i ≤ k then (k.choose i : ZMod q) ^ 2 * ((k + i).choose i : ZMod q) else 0 := by
    rw [coeff_map, show (F k).coeff i =
      if i ≤ k then ((k.choose i ^ 2 * (k + i).choose i : ℕ) : ℤ) else 0 from
      OMA.R_OeisA5258_conjecture_R2.coeff_apery_int k i]
    split_ifs <;> simp [φ]
  have hfac_lin : (X - C (φ a)) ^ q * C (2 : ZMod q) = 1 + C (2 : ZMod q) * X ^ q := by
    have hodd : 2 * ((q - 1) / 2) = q - 1 := by
      have : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
      omega
    have h2a : (2 : ZMod q) * φ a = -1 := by
      change (2 : ZMod q) * ((((q - 1) / 2 : ℕ) : ℤ) : ZMod q) = -1
      norm_cast
      rw [hodd]
      have : (q - 1 : ℕ) + 1 = q := by omega
      have hcast : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
        exact_mod_cast (by rw [this]; simp : (((q - 1 : ℕ) + 1 : ℕ) : ZMod q) = 0)
      simpa using eq_neg_of_add_eq_zero_left hcast
    calc
      (X - C (φ a)) ^ q * C (2 : ZMod q)
          = (X ^ q - C (φ a) ^ q) * C (2 : ZMod q) := by rw [sub_pow_char]
      _ = (X ^ q - C (φ a)) * C (2 : ZMod q) := by rw [← map_pow, ZMod.pow_card]
      _ = C (2 : ZMod q) * X ^ q - C ((2 : ZMod q) * φ a) := by
            rw [sub_mul, mul_comm (X ^ q), map_mul, mul_comm (C (φ a))]
      _ = C (2 : ZMod q) * X ^ q - C (-1 : ZMod q) := by rw [h2a]
      _ = 1 + C (2 : ZMod q) * X ^ q := by simp [add_comm]
  have hfac : (F n).map φ = (X - C (φ a)) ^ q * (C (2 : ZMod q) * (F m).map φ) := by
    rw [← mul_assoc, hfac_lin]
    ext i
    rw [hF_coeff n i, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h1 : i < q
    · rw [if_neg (not_le.mpr h1), mul_zero, add_zero]
      by_cases h2 : i ≤ m
      · rw [if_pos (by omega : i ≤ n), hF_coeff m i, if_pos h2]
        have hc1 := (choose_add_q_mod (by omega : m < q) h1).1
        have hc2 := (choose_add_q_mod (by omega : m + i < q) h1).1
        rw [hn_eq, show q + m + i = q + (m + i) by omega, hc1, hc2]
      · rw [hF_coeff m i, if_neg h2]
        by_cases h3 : i ≤ n
        · rw [if_pos h3]
          have hc1 := (choose_add_q_mod (by omega : m < q) h1).1
          rw [hn_eq, hc1, Nat.choose_eq_zero_of_lt (by omega : m < i), Nat.cast_zero,
            zero_pow (by decide), zero_mul]
        · rw [if_neg h3]
    · have hqi : q ≤ i := Nat.le_of_not_lt h1
      rw [if_pos hqi]
      set s := i - q
      have hi_eq : i = q + s := by omega
      by_cases hs : s ≤ m
      · rw [if_pos (by omega : i ≤ n), hF_coeff m s, if_pos hs]
        have hzero : ((F m).map φ).coeff i = 0 := by
          rw [hF_coeff m i, if_neg (by omega : ¬ i ≤ m)]
        rw [hzero, zero_add]
        have hc1 := (choose_add_q_mod (by omega : m < q) (by omega : s < q)).2
        have hc2 := choose_two_q_add_mod (by omega : m + s < q) (by omega : s < q)
        rw [hi_eq, hn_eq, show q + m + (q + s) = 2 * q + (m + s) by omega, hc1, hc2]
        ring
      · rw [if_neg (by omega : ¬ i ≤ n), hF_coeff m i, if_neg (by omega : ¬ i ≤ m),
          hF_coeff m s, if_neg hs, mul_zero, add_zero]
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hd
    omega
  refine ⟨?_, 2, h2_ne, hfac⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hF_coeff n i, if_neg (Nat.not_le.mpr hi)]
  · rw [hF_coeff n n, if_pos le_rfl, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
    rw [hn_eq, show q + m + (q + m) = 2 * q + (m + m) by omega]
    rw [choose_two_q_add_mod (by omega : m + m < q) (by omega : m < q)]
    apply mul_ne_zero h2_ne
    intro h
    have hd : q ∣ (m + m).choose m := (ZMod.natCast_eq_zero_iff _ q).mp h
    have hcop := hq.coprime_choose_of_lt (by omega : m + m < q) (by omega : m ≤ m + m)
    exact (hq.coprime_iff_not_dvd.mp hcop) hd
