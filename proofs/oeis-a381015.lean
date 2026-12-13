import OMAStatements.S_oeis_a381015
import Mathlib

namespace OMA.P_oeis_a381015

open OMA.S_oeis_a381015

theorem fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- 2-adic lifting the exponent when `x ≡ 1 mod 4`. -/
theorem lte2 {x m : ℕ} (hx1 : 1 < x) (h4 : 4 ∣ x - 1) (hm : m ≠ 0) :
    padicValNat 2 (x ^ m - 1) = padicValNat 2 (x - 1) + padicValNat 2 m := by
  have hxm : 1 < x ^ m := Nat.one_lt_pow hm hx1
  have h1 : x ^ m - 1 ≠ 0 := by omega
  have h2 : x - 1 ≠ 0 := by omega
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, padicValNat_eq_emultiplicity h1,
    padicValNat_eq_emultiplicity h2, padicValNat_eq_emultiplicity hm,
    ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
  have e1 : ((x ^ m - 1 : ℕ) : ℤ) = (x : ℤ) ^ m - 1 ^ m := by
    rw [Nat.cast_sub hxm.le]; push_cast; ring
  have e2 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by
    rw [Nat.cast_sub hx1.le]; push_cast; ring
  have h4' : (4 : ℤ) ∣ (x : ℤ) - 1 := by
    rw [← e2]; exact_mod_cast h4
  have hx2 : ¬ (2 : ℤ) ∣ (x : ℤ) := by
    intro h
    have h' : (2 : ℤ) ∣ (x : ℤ) - 1 := dvd_trans (by norm_num) h4'
    have h'' := dvd_sub h h'
    norm_num at h''
  rw [e1, e2]
  exact_mod_cast Int.two_pow_sub_pow' m h4' hx2

theorem v2_ten_pow (n : ℕ) : padicValNat 2 (10 ^ n) = n := by
  have e : (10 : ℕ) ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  rw [e, padicValNat.mul (a := 2 ^ n) (b := 5 ^ n) (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; omega), add_zero]

theorem v5_ten_pow (n : ℕ) : padicValNat 5 (10 ^ n) = n := by
  have := fact5
  have e : (10 : ℕ) ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  rw [e, padicValNat.mul (a := 2 ^ n) (b := 5 ^ n) (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (fun h => by
      have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h; omega), zero_add]

theorem tower_succ (a h : ℕ) : tower a (h + 1) = a ^ tower a h := rfl

theorem tower_lt (a : ℕ) (ha : 2 ≤ a) : ∀ h, tower a h < tower a (h + 1) := by
  intro h
  induction h with
  | zero => show 1 < a ^ 1; rw [pow_one]; omega
  | succ h ih =>
    rw [tower_succ a (h + 1), tower_succ a h]
    exact Nat.pow_lt_pow_right ha ih

theorem tower_odd (a : ℕ) (ha : Odd a) : ∀ h, Odd (tower a h) := by
  intro h
  induction h with
  | zero => exact odd_one
  | succ h ih => rw [tower_succ]; exact ha.pow

theorem val_diff (p a c x y : ℕ) [Fact p.Prime] (ha : 2 ≤ a) (hpa : ¬ p ∣ a) (hyx : y < x)
    (hstep : padicValNat p (a ^ (x - y) - 1) = c + padicValNat p (x - y)) :
    padicValNat p (a ^ x - a ^ y) = c + padicValNat p (x - y) := by
  have hx : a ^ x = a ^ y * a ^ (x - y) := by rw [← pow_add]; congr 1; omega
  have hpos : 1 < a ^ (x - y) := Nat.one_lt_pow (by omega) ha
  have e : a ^ y * a ^ (x - y) - a ^ y = a ^ y * (a ^ (x - y) - 1) := by
    rw [Nat.mul_sub_one]
  rw [hx, e, padicValNat.mul (a := a ^ y) (b := a ^ (x - y) - 1)
    (pow_pos (by omega : 0 < a) y).ne' (by omega), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hpa, hstep]
  ring

theorem val_tower (p a c : ℕ) [Fact p.Prime] (ha : 2 ≤ a) (hpa : ¬ p ∣ a) (hodd : Odd a)
    (hstep : ∀ m, m ≠ 0 → Even m → padicValNat p (a ^ m - 1) = c + padicValNat p m) :
    ∀ h, padicValNat p (tower a (h + 1) - tower a h) = padicValNat p (a - 1) + h * c := by
  intro h
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    have hlt := tower_lt a ha h
    have hev : Even (tower a (h + 1) - tower a h) :=
      Nat.Odd.sub_odd (tower_odd a hodd (h + 1)) (tower_odd a hodd h)
    show padicValNat p (a ^ tower a (h + 1) - a ^ tower a h) = _
    rw [val_diff p a c _ _ ha hpa hlt (hstep _ (by omega) hev), ih]
    ring

theorem agree_eq (a h : ℕ) : agreeingDigits a h =
    min (padicValNat 2 (tower a (h + 1) - tower a h))
      (padicValNat 5 (tower a (h + 1) - tower a h)) := by
  rw [show agreeingDigits a h = min ((tower a (h + 1) - tower a h).factorization 2)
      ((tower a (h + 1) - tower a h).factorization 5) from rfl,
    Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ (by norm_num : Nat.Prime 5)]

theorem tz_eq (n : ℕ) : trailingZeros n = min (padicValNat 2 n) (padicValNat 5 n) := by
  rw [show trailingZeros n = min (n.factorization 2) (n.factorization 5) from rfl,
    Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ (by norm_num : Nat.Prime 5)]

theorem key_min (h c2 c5 : ℕ) :
    min (c2 + (h + 1) * c2) (c5 + (h + 1) * c5) = min (c2 + h * c2) (c5 + h * c5) + min c2 c5 := by
  rcases le_total c2 c5 with hc | hc
  · rw [min_eq_left (Nat.add_le_add hc (Nat.mul_le_mul_left _ hc)),
      min_eq_left (Nat.add_le_add hc (Nat.mul_le_mul_left _ hc)), min_eq_left hc]
    ring
  · rw [min_eq_right (Nat.add_le_add hc (Nat.mul_le_mul_left _ hc)),
      min_eq_right (Nat.add_le_add hc (Nat.mul_le_mul_left _ hc)), min_eq_right hc]
    ring

theorem speed (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) := by
  have := fact5
  have hp10 : 10 ≤ 10 ^ n := by
    calc (10 : ℕ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have d2 : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
  have d5 : 5 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
  have hamod5 : (10 ^ n + 1) ^ n % 5 = 1 := by
    rw [Nat.pow_mod, show (10 ^ n + 1) % 5 = 1 by omega, one_pow]; norm_num
  have hamod2 : (10 ^ n + 1) ^ n % 2 = 1 := by
    rw [Nat.pow_mod, show (10 ^ n + 1) % 2 = 1 by omega, one_pow]; norm_num
  have ha2 : 2 ≤ (10 ^ n + 1) ^ n := by
    calc 2 ≤ 10 ^ n + 1 := by omega
      _ ≤ (10 ^ n + 1) ^ n := Nat.le_self_pow (by omega) _
  have hodd : Odd ((10 ^ n + 1) ^ n) := Nat.odd_iff.mpr hamod2
  have hn2 : ¬ 2 ∣ (10 ^ n + 1) ^ n := by omega
  have hn5 : ¬ 5 ∣ (10 ^ n + 1) ^ n := by omega
  have hstep5 : ∀ m, m ≠ 0 → Even m → padicValNat 5 (((10 ^ n + 1) ^ n) ^ m - 1) =
      padicValNat 5 ((10 ^ n + 1) ^ n - 1) + padicValNat 5 m := by
    intro m hm _
    have := padicValNat.pow_sub_pow (p := 5) (x := (10 ^ n + 1) ^ n) (y := 1) ⟨2, rfl⟩
      (by omega) (by omega) hn5 hm
    simpa using this
  have hc5 : padicValNat 5 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 5 n := by
    have := padicValNat.pow_sub_pow (p := 5) (x := 10 ^ n + 1) (y := 1) ⟨2, rfl⟩
      (by omega) (by simpa using d5) (by omega) (by omega : n ≠ 0)
    rw [one_pow, show 10 ^ n + 1 - 1 = 10 ^ n by omega, v5_ten_pow] at this
    exact this
  have vt5 := val_tower 5 _ _ ha2 hn5 hodd hstep5
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    subst h1
    have h10' : padicValNat 2 ((10 ^ 1 + 1) ^ 1 - 1) = 1 := by
      rw [show (10 ^ 1 + 1) ^ 1 - 1 = 10 ^ 1 by norm_num, v2_ten_pow]
    have hstep2 : ∀ m, m ≠ 0 → Even m → padicValNat 2 (((10 ^ 1 + 1) ^ 1) ^ m - 1) =
        2 + padicValNat 2 m := by
      intro m hm hev
      have := padicValNat.pow_two_sub_pow (x := (10 ^ 1 + 1) ^ 1) (y := 1) (by norm_num)
        (by norm_num) (by norm_num) hm hev
      have h12 : padicValNat 2 ((10 ^ 1 + 1) ^ 1 + 1) = 2 := by
        rw [show (10 ^ 1 + 1) ^ 1 + 1 = 2 ^ 2 * 3 by norm_num,
          padicValNat.mul (a := 2 ^ 2) (b := 3) (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      rw [one_pow, h12, h10'] at this
      omega
    have vt2 := val_tower 2 _ _ ha2 hn2 hodd hstep2
    refine ⟨0, fun h _ => ?_⟩
    rw [agree_eq, agree_eq, vt2, vt2, vt5, vt5, hc5, h10', tz_eq]
    simp only [padicValNat_one_right]
    omega
  · have d4 : 4 ∣ 10 ^ n := by
      have : 10 ^ n = 10 ^ 2 * 10 ^ (n - 2) := by rw [← pow_add]; congr 1; omega
      rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
    have hamod4 : (10 ^ n + 1) ^ n % 4 = 1 := by
      rw [Nat.pow_mod, show (10 ^ n + 1) % 4 = 1 by omega, one_pow]; norm_num
    have hstep2 : ∀ m, m ≠ 0 → Even m → padicValNat 2 (((10 ^ n + 1) ^ n) ^ m - 1) =
        padicValNat 2 ((10 ^ n + 1) ^ n - 1) + padicValNat 2 m :=
      fun m hm _ => lte2 (by omega) (by omega) hm
    have hc2 : padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 2 n := by
      have := lte2 (x := 10 ^ n + 1) (m := n) (by omega) (by simpa using d4) (by omega)
      rw [show 10 ^ n + 1 - 1 = 10 ^ n by omega, v2_ten_pow] at this
      exact this
    have vt2 := val_tower 2 _ _ ha2 hn2 hodd hstep2
    refine ⟨0, fun h _ => ?_⟩
    rw [agree_eq, agree_eq, vt2, vt2, vt5, vt5, hc2, hc5, tz_eq, key_min, min_add_add_left]

/-- `10^n + 1` is not a perfect power. -/
theorem not_pow (n : ℕ) (hn : 1 ≤ n) (c j : ℕ) (hj : 2 ≤ j) : 10 ^ n + 1 ≠ c ^ j := by
  intro hc
  have h9 : 10 ^ n % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h3 : 10 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | hodd
  · have hsq : (c ^ i) ^ 2 % 3 = 2 := by
      rw [← pow_mul, show i * 2 = j by omega, ← hc]; omega
    rw [Nat.pow_mod] at hsq
    have hr : c ^ i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize c ^ i % 3 = r at hsq hr
    interval_cases r <;> norm_num at hsq
  · rcases (show j = 3 ∨ 5 ≤ j by obtain ⟨t, ht⟩ := hodd; omega) with rfl | h5
    · have hcu : c ^ 3 % 9 = 2 := by rw [← hc]; omega
      rw [Nat.pow_mod] at hcu
      have hr : c % 9 < 9 := Nat.mod_lt _ (by norm_num)
      generalize c % 9 = r at hcu hr
      interval_cases r <;> norm_num at hcu
    · have hpow1 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
      have hy0 : 2 ≤ c := by
        rcases Nat.lt_or_ge c 2 with h | h
        · interval_cases c
          · rw [zero_pow (by omega)] at hc; omega
          · rw [one_pow] at hc; omega
        · exact h
      have hev10 : Even (10 ^ n) := Nat.even_pow.mpr ⟨by decide, by omega⟩
      have hodd10 : Odd (c ^ j) := by rw [← hc]; exact hev10.add_one
      have hyodd : Odd c := by
        have h1 := Nat.odd_iff.mp hodd10
        rw [Nat.pow_mod] at h1
        apply Nat.odd_iff.mpr
        rcases Nat.mod_two_eq_zero_or_one c with h0 | h0
        · rw [h0, zero_pow (by omega)] at h1; omega
        · exact h0
      obtain ⟨k, hk⟩ := hyodd
      have hxy : (2 : ℤ) ∣ (c : ℤ) - 1 := ⟨k, by rw [hk]; push_cast; ring⟩
      have hx : ¬ (2 : ℤ) ∣ (c : ℤ) := by
        rw [hk]; push_cast; intro h; omega
      have hjn : ¬ (2 : ℤ) ∣ ((j : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := hodd
        rw [ht]; push_cast; intro h; omega
      have key := emultiplicity_pow_sub_pow_of_prime Int.prime_two hxy hx hjn
      rw [one_pow] at key
      have hcz : (c : ℤ) ^ j = 10 ^ n + 1 := by exact_mod_cast hc.symm
      have hd : (2 : ℤ) ^ n ∣ (c : ℤ) ^ j - 1 :=
        ⟨5 ^ n, by rw [hcz, show (10 : ℤ) = 2 * 5 by norm_num, mul_pow]; ring⟩
      have hd' : (2 : ℤ) ^ n ∣ (c : ℤ) - 1 := by
        rw [pow_dvd_iff_le_emultiplicity] at hd ⊢
        rwa [← key]
      have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hy0
      have hpos : (0 : ℤ) < (c : ℤ) - 1 := by linarith
      have hle : (2 : ℤ) ^ n ≤ (c : ℤ) - 1 := Int.le_of_dvd hpos hd'
      have hle' : 2 ^ n + 1 ≤ c := by
        have : ((2 ^ n + 1 : ℕ) : ℤ) ≤ (c : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have h1 : (2 ^ n + 1) ^ 5 ≤ c ^ j :=
        calc (2 ^ n + 1) ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hle' 5
          _ ≤ c ^ j := Nat.pow_le_pow_right (by omega) h5
      have h2 : 32 ^ n < (2 ^ n + 1) ^ 5 := by
        calc 32 ^ n = (2 ^ 5) ^ n := by norm_num
          _ = (2 ^ n) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ n + 1) ^ 5 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have h3' : 10 ^ n < 32 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
      omega

theorem upper (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) (h : (10 ^ n + 1) ^ n = m ^ k) : k ≤ n := by
  by_contra hkn
  obtain ⟨c, hc, -⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : n ≠ 0)) h
  have hgpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n k
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right n k
  have hj : 2 ≤ k / Nat.gcd n k := by
    have hkdiv : k / Nat.gcd n k = k' := by
      exact Nat.div_eq_of_eq_mul_right hgpos hk'
    rw [hkdiv]
    have hn1 : 1 ≤ n' := by
      rcases Nat.eq_zero_or_pos n' with h0 | h0
      · rw [h0, mul_zero] at hn'; omega
      · exact h0
    have hlt : n' < k' := by
      by_contra hh
      have := Nat.mul_le_mul_left (Nat.gcd n k) (show k' ≤ n' by omega)
      omega
    omega
  exact not_pow n hn c (k / Nat.gcd n k) hj hc

theorem tz_zero (n : ℕ) (hn : 1 ≤ n) (h10 : ¬ 10 ∣ n) : trailingZeros n = 0 := by
  rw [show trailingZeros n = min (n.factorization 2) (n.factorization 5) from rfl]
  by_contra hne
  have h2 : 1 ≤ n.factorization 2 := by omega
  have h5 : 1 ≤ n.factorization 5 := by omega
  have d2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mpr h2
  have d5 : 5 ∣ n :=
    ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization (by omega)).mpr h5
  exact h10 (by omega)

end OMA.P_oeis_a381015

open OMA.P_oeis_a381015 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := by
  intro n hn
  have hs := speed n hn
  refine ⟨hs, fun h10 => ⟨⟨⟨10 ^ n + 1, rfl⟩, fun k hk => ?_⟩, ?_⟩⟩
  · obtain ⟨m, hm⟩ := hk
    exact upper n hn m k hm
  · rw [tz_zero n hn h10, add_zero] at hs
    exact hs
