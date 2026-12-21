import OMAReductions.R_oeis_a000043_R1_H2_R1

/-!
Reduction `oeis-a000043.R1.H2.R1.H1.R1` of step `H1` of `oeis-a000043.R1.H2.R1`:
  `∀ k > 1, (k - 1)^(2^k - 2) ≡ 1 [MOD (2^k - 1) * k^2] → (2^k - 1).Prime ∨ ∃ m, k = 2^(2^m) + 1`.

From the congruence modulo `k^2` via binomial expansion in `ZMod (k^2)`, any solution `k > 1`
satisfies `k ∣ 2^k - 2` (a base-2 Fermat pseudoprime or prime) and `Nat.Coprime (k - 1) (2^k - 1)`.
Moreover, any `k = 2^a + 1` with `k ∣ 2^k - 2` must have `a` a power of 2 (a Fermat number).
We discharge `k = 2` and all primes `p ≤ 31` (`2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31`),
and reduce the remainder cleanly into four strengthened hypotheses:
* `H1`: even `k > 2` reduces to even composite pseudoprimes `2 * r` (`r % 6 = 1`, `¬ r.Prime`,
  `r ∣ 2^(2*r - 1) - 1`, `Nat.Coprime (2*r - 1) (2^(2*r) - 1)`, `(2*r - 1)^(2^(2*r) - 2) ≡ 1 [MOD 2^(2*r) - 1]`).
* `H2`: odd primes `p > 31` not of the form `2^a + 1` satisfying `Nat.Coprime (p - 1) (2^p - 1)`
  and `(p - 1)^(2^p - 2) ≡ 1 [MOD 2^p - 1]`.
* `H3`: odd composite `k` divisible by `3` (hence `k % 7 ≠ 1`, `7 ∣ 2^k - 1`, `¬ ∃ a, k = 2^a + 1`,
  `k ∣ 2^k - 2`, and `Nat.Coprime (k - 1) (2^p - 1)` and `(k - 1)^(2^k - 2) ≡ 1 [MOD 2^p - 1]` for all `p ∣ k`).
* `H4`: odd composite `k` not divisible by `3`, with the same pseudoprime and prime-divisor Mersenne constraints.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R1

/-- Even `k > 2`: forced to be `2 * r` with `r % 6 = 1`, `r` composite, `r ∣ 2^(2*r - 1) - 1`. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 < r → r % 6 = 1 → ¬ r.Prime → r ∣ 2 ^ (2 * r - 1) - 1 →
    Nat.Coprime (2 * r - 1) (2 ^ (2 * r) - 1) →
    ¬ ((2 * r - 1) ^ (2 ^ (2 * r) - 2) ≡ 1 [MOD 2 ^ (2 * r) - 1])

/-- Odd primes `p > 31` not of the form `2^a + 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    Nat.Coprime (p - 1) (2 ^ p - 1) →
    (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → (2 ^ p - 1).Prime

/-- Odd composite `k` divisible by `3` (so `k % 7 ≠ 1` and `7 ∣ 2^k - 1`). -/
def H3 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → ¬ k.Prime → 3 ∣ k → k % 7 ≠ 1 →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

/-- Odd composite `k` not divisible by `3`. -/
def H4 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

section Helpers

private lemma one_sub_two_mul_pow {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) :
    ∀ t : ℕ, (1 - 2 * x) ^ t = 1 - 2 * (t : R) * x
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, one_sub_two_mul_pow x hx t]
    calc (1 - 2 * (t : R) * x) * (1 - 2 * x)
        = 1 - 2 * ((t : R) + 1) * x + 4 * (t : R) * x ^ 2 := by ring
      _ = 1 - 2 * ((t : R) + 1) * x := by rw [hx]; ring
      _ = 1 - 2 * ((↑(t + 1) : R)) * x := by push_cast; ring

private lemma k_dvd_two_pow_sub_two {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD k ^ 2]) : k ∣ 2 ^ k - 2 := by
  have hk0 : 0 < k := by omega
  have h2pow : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have heven : 2 ∣ 2 ^ k - 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ']
    omega
  obtain ⟨t, ht⟩ := heven
  have hz : ((k - 1 : ℕ) ^ (2 ^ k - 2) : ZMod (k ^ 2)) = 1 := by
    have hm := (ZMod.natCast_eq_natCast_iff ((k - 1) ^ (2 ^ k - 2)) 1 (k ^ 2)).mpr h
    simpa only [Nat.cast_pow, Nat.cast_one] using hm
  have hkx : ((k : ZMod (k ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hsub : ((k - 1 : ℕ) : ZMod (k ^ 2)) = (k : ZMod (k ^ 2)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hpow : (((k - 1 : ℕ) : ZMod (k ^ 2)) ^ (2 * t)) =
      1 - 2 * (t : ZMod (k ^ 2)) * (k : ZMod (k ^ 2)) := by
    rw [hsub, pow_mul, show ((k : ZMod (k ^ 2)) - 1) ^ 2 = 1 - 2 * (k : ZMod (k ^ 2)) + (k : ZMod (k ^ 2)) ^ 2 by ring,
      hkx, add_zero, one_sub_two_mul_pow _ hkx t]
  rw [ht] at hz
  change (((k - 1 : ℕ) : ZMod (k ^ 2)) ^ (2 * t)) = 1 at hz
  rw [hpow] at hz
  have hzero : (((2 * t * k : ℕ) : ZMod (k ^ 2))) = 0 := by
    push_cast
    linear_combination -hz
  rw [← ht] at hzero
  have hdvd2 : k ^ 2 ∣ (2 ^ k - 2) * k := (ZMod.natCast_eq_zero_iff ((2 ^ k - 2) * k) (k ^ 2)).mp hzero
  rw [sq] at hdvd2
  exact Nat.dvd_of_mul_dvd_mul_right hk0 hdvd2

private lemma coprime_sub_one_mersenne {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) :
    Nat.Coprime (k - 1) (2 ^ k - 1) := by
  have h2pow : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < 2 ^ k - 2 := by omega
  have h1le : 1 ≤ (k - 1) ^ (2 ^ k - 2) := Nat.one_le_pow _ _ (by omega)
  apply Nat.coprime_of_dvd'
  intro p hp hpk hpm
  have hpow : p ∣ (k - 1) ^ (2 ^ k - 2) := dvd_pow hpk (by omega)
  have hdvd : 2 ^ k - 1 ∣ (k - 1) ^ (2 ^ k - 2) - 1 := by
    exact (Nat.modEq_iff_dvd' h1le).mp h.symm
  have hsub : p ∣ (k - 1) ^ (2 ^ k - 2) - 1 := dvd_trans hpm hdvd
  have hone : p ∣ 1 := by
    have := Nat.dvd_sub hpow hsub
    rwa [Nat.sub_sub_self h1le] at this
  exact (hp.not_dvd_one hone).elim

private lemma sub_one_dvd_pow_sub_one (x m : ℕ) : x - 1 ∣ x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Nat.zero_pow (Nat.succ_pos m)]
    · have h1 : 1 ≤ x ^ m := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hx)
      have h2p : 1 ≤ x * x ^ m := Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hx) h1)
      have h2 : x ^ (m + 1) - 1 = x * (x ^ m - 1) + (x - 1) := by
        rw [pow_succ']
        zify [h1, Nat.pos_of_ne_zero hx, h2p]
        ring
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_refl _)

private lemma mersenne_dvd_mersenne {d k : ℕ} (hdk : d ∣ k) : 2 ^ d - 1 ∣ 2 ^ k - 1 := by
  obtain ⟨m, rfl⟩ := hdk
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one (2 ^ d) m

private lemma even_k_props {r : ℕ} (hr : 1 < r)
    (hdvd : 2 * r ∣ 2 ^ (2 * r) - 2)
    (hcop : Nat.Coprime (2 * r - 1) (2 ^ (2 * r) - 1)) :
    r % 6 = 1 ∧ ¬ r.Prime ∧ r ∣ 2 ^ (2 * r - 1) - 1 := by
  have h1 : 2 * r ∣ 2 * (2 ^ (2 * r - 1) - 1) := by
    have h2 : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
      rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
    have hge : 1 ≤ 2 ^ (2 * r - 1) := Nat.one_le_pow _ _ (by norm_num)
    rwa [h2, show 2 * 2 ^ (2 * r - 1) - 2 = 2 * (2 ^ (2 * r - 1) - 1) by omega] at hdvd
  have hrdvd : r ∣ 2 ^ (2 * r - 1) - 1 := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  have hodd : Odd r := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hev
    have h2 : 2 ∣ 2 ^ (2 * r - 1) - 1 := dvd_trans ⟨s, hs⟩ hrdvd
    have h2' : 2 ∣ 2 ^ (2 * r - 1) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := by
      have := Nat.dvd_sub h2' h2
      have hge : 1 ≤ 2 ^ (2 * r - 1) := Nat.one_le_pow _ _ (by norm_num)
      rwa [Nat.sub_sub_self hge] at this
    omega
  have hn3r : ¬ 3 ∣ r := by
    intro h3r
    have h3m : 3 ∣ 2 ^ (2 * r - 1) - 1 := dvd_trans h3r hrdvd
    have hmod : 2 ^ (2 * r - 1) % 3 = 2 := by
      obtain ⟨j, hj⟩ := hodd
      rw [show 2 * r - 1 = 2 * (2 * j) + 1 by omega, pow_succ, pow_mul]
      norm_num [Nat.pow_mod, Nat.mul_mod]
    have hge : 1 ≤ 2 ^ (2 * r - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h3m : 3 ∣ 2 ^ (2 * r) - 1 := by
    have : 2 ^ 2 - 1 ∣ 2 ^ (2 * r) - 1 := mersenne_dvd_mersenne ⟨r, rfl⟩
    simpa using this
  have hn3k : ¬ 3 ∣ 2 * r - 1 := by
    intro h3k
    have : 3 ∣ Nat.gcd (2 * r - 1) (2 ^ (2 * r) - 1) := Nat.dvd_gcd h3k h3m
    rw [hcop] at this
    omega
  have hr6 : r % 6 = 1 := by
    obtain ⟨j, hj⟩ := hodd
    have hr2 : r % 2 = 1 := by omega
    have : r % 3 ≠ 0 := fun h => hn3r (Nat.dvd_of_mod_eq_zero h)
    have : (2 * r - 1) % 3 ≠ 0 := fun h => hn3k (Nat.dvd_of_mod_eq_zero h)
    have hr3 : r % 3 = 1 := by omega
    omega
  have hnprime : ¬ r.Prime := by
    intro hp
    have : Fact r.Prime := ⟨hp⟩
    have hflt : (2 : ZMod r) ^ (r - 1) = 1 := by
      apply ZMod.pow_card_sub_one_eq_one
      intro h20
      have h2r : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
      have := Nat.le_of_dvd (by norm_num) h2r
      omega
    have hz : ((2 ^ (2 * r - 1) - 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr hrdvd
    have hge : 1 ≤ 2 ^ (2 * r - 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    have hpow2 : (2 : ZMod r) ^ (2 * r - 1) = 2 := by
      rw [show 2 * r - 1 = (r - 1) * 2 + 1 by omega, pow_succ, pow_mul, hflt, one_pow, one_mul]
    rw [hpow2] at hz
    have h10 : (1 : ZMod r) = 0 := by linear_combination hz
    exact absurd h10 one_ne_zero
  exact ⟨hr6, hnprime, hrdvd⟩

private lemma pow_two_add_one_fermat {a : ℕ} (ha : 1 ≤ a)
    (hdvd : 2 ^ a + 1 ∣ 2 ^ (2 ^ a + 1) - 2) :
    ∃ m : ℕ, 2 ^ a + 1 = 2 ^ (2 ^ m) + 1 := by
  set k := 2 ^ a + 1 with hk_def
  have hk3 : 3 ≤ k := by
    have : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    omega
  have hk_odd : Odd k := by
    have h2 : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, by omega⟩
  have h2a_div : k ∣ 2 ^ (2 ^ a) - 1 := by
    have h1 : k ∣ 2 * (2 ^ (2 ^ a) - 1) := by
      have hge : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_pow _ _ (by norm_num)
      have heq : 2 ^ (2 ^ a + 1) - 2 = 2 * (2 ^ (2 ^ a) - 1) := by
        rw [pow_succ']; omega
      rwa [← heq]
    exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat)).dvd_of_dvd_mul_left h1
  obtain ⟨m, v, hv_odd, ha_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
  by_cases hv1 : v = 1
  · subst hv1
    rw [mul_one] at ha_eq
    exact ⟨m, by rw [hk_def, ha_eq]⟩
  · exfalso
    have hv3 : 3 ≤ v := by obtain ⟨j, hj⟩ := hv_odd; omega
    have ha0 : 0 < 2 * a := by omega
    set u := (2 ^ a) % (2 * a) with hu_def
    have hu_lt : u < 2 * a := Nat.mod_lt _ ha0
    have h2a_mod : k ∣ 2 ^ (2 * a) - 1 := by
      have : 2 ^ (2 * a) - 1 = (2 ^ a - 1) * k := by
        have hge : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
        rw [hk_def]
        zify [hge, show 1 ≤ 2 ^ (2 * a) from Nat.one_le_pow _ _ (by norm_num)]
        rw [mul_comm 2 a, pow_mul]
        ring
      exact ⟨2 ^ a - 1, by rw [this, mul_comm]⟩
    have hu_cong : k ∣ 2 ^ u - 1 := by
      have hdiv : 2 ^ a = 2 * a * (2 ^ a / (2 * a)) + u := (Nat.div_add_mod (2 ^ a) (2 * a)).symm
      have h1 : (2 : ZMod k) ^ (2 * a) = 1 := by
        have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 * a) - 1) k).mpr h2a_mod
        have hge : 1 ≤ 2 ^ (2 * a) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      have h2 : (2 : ZMod k) ^ (2 ^ a) = 1 := by
        have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ a) - 1) k).mpr h2a_div
        have hge : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      have h3 : (2 : ZMod k) ^ u = 1 := by
        rw [← h2, hdiv, pow_add, pow_mul, h1, one_pow, one_mul]
      have hz : ((2 ^ u - 1 : ℕ) : ZMod k) = 0 := by
        have hge : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h3, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ k).mp hz
    by_cases hu0 : u = 0
    · have h2ad : 2 * a ∣ 2 ^ a := Nat.dvd_of_mod_eq_zero hu0
      have hvd : v ∣ 2 ^ a := dvd_trans ⟨2 ^ m * 2, by rw [ha_eq]; ring⟩ h2ad
      have hcop : Nat.Coprime v (2 ^ a) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hv_odd.not_two_dvd_nat).symm.pow_right a
      have hv1 : v ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hvd)
      have := Nat.le_of_dvd (by norm_num) hv1
      omega
    · by_cases hua : u < a
      · have hlt : 2 ^ u < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hua
        have hpos : 2 ≤ 2 ^ u := Nat.le_self_pow (by omega) 2
        have hle := Nat.le_of_dvd (by omega) hu_cong
        omega
      · by_cases hueq : u = a
        · rw [hueq] at hu_cong
          have hle := Nat.le_of_dvd (by have : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2; omega) hu_cong
          omega
        · have haw : a < u := by omega
          set w := u - a
          have hw_pos : 0 < w := by omega
          have hw_lt : w < a := by omega
          have hsum : k ∣ 2 ^ w + 1 := by
            have heq : 2 ^ u + 2 ^ w = k * 2 ^ w := by
              rw [show u = a + w by omega, pow_add, hk_def]
              ring
            have hz1 : ((2 ^ u - 1 : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ k).mpr hu_cong
            have hz2 : ((2 ^ u : ZMod k)) = 1 := by
              have hge : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by norm_num)
              rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz1
              exact hz1
            have hz3 : ((2 ^ u + 2 ^ w : ℕ) : ZMod k) = 0 := by
              rw [heq]; exact (ZMod.natCast_eq_zero_iff _ k).mpr (dvd_mul_right k _)
            push_cast at hz3
            rw [hz2, add_comm] at hz3
            exact (ZMod.natCast_eq_zero_iff (2 ^ w + 1) k).mp (by push_cast; exact hz3)
          have hlt : 2 ^ w < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hw_lt
          have hle := Nat.le_of_dvd (by positivity) hsum
          omega

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma checked_lucas (n : ℕ) (g : ZMod n) (L : List ℕ)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : g ^ (n - 1) = 1) (rest : ∀ q ∈ L, g ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq dv
  exact rest q (prime_mem_product hq L pr (fact ▸ dv))

private lemma p2_prime : Nat.Prime 2 := by norm_num1
private lemma p3_prime : Nat.Prime 3 := by norm_num1
private lemma p5_prime : Nat.Prime 5 := by norm_num1
private lemma p7_prime : Nat.Prime 7 := by norm_num1
private lemma p11_prime : Nat.Prime 11 := by norm_num1
private lemma p13_prime : Nat.Prime 13 := by norm_num1
private lemma p17_prime : Nat.Prime 17 := by norm_num1
private lemma p19_prime : Nat.Prime 19 := by norm_num1
private lemma p31_prime : Nat.Prime 31 := by norm_num1
private lemma p73_prime : Nat.Prime 73 := by norm_num1
private lemma p151_prime : Nat.Prime 151 := by norm_num1
private lemma p257_prime : Nat.Prime 257 := by norm_num1
private lemma p331_prime : Nat.Prime 331 := by norm_num1

private lemma m13_prime : Nat.Prime (2 ^ 13 - 1) := by
  rw [show 2 ^ 13 - 1 = 8191 by norm_num]
  apply checked_lucas 8191 17 [2, 3, 3, 5, 7, 13]
  · decide +kernel
  · simp [p2_prime, p3_prime, p5_prime, p7_prime, p13_prime]
  · change (17 : ZMod 8191) ^ 8190 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma m17_prime : Nat.Prime (2 ^ 17 - 1) := by
  rw [show 2 ^ 17 - 1 = 131071 by norm_num]
  apply checked_lucas 131071 3 [2, 3, 5, 17, 257]
  · decide +kernel
  · simp [p2_prime, p3_prime, p5_prime, p17_prime, p257_prime]
  · change (3 : ZMod 131071) ^ 131070 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma m19_prime : Nat.Prime (2 ^ 19 - 1) := by
  rw [show 2 ^ 19 - 1 = 524287 by norm_num]
  apply checked_lucas 524287 3 [2, 3, 3, 3, 7, 19, 73]
  · decide +kernel
  · simp [p2_prime, p3_prime, p7_prime, p19_prime, p73_prime]
  · change (3 : ZMod 524287) ^ 524286 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma m31_prime : Nat.Prime (2 ^ 31 - 1) := by
  rw [show 2 ^ 31 - 1 = 2147483647 by norm_num]
  apply checked_lucas 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331]
  · decide +kernel
  · simp [p2_prime, p3_prime, p7_prime, p11_prime, p31_prime, p151_prime, p331_prime]
  · change (7 : ZMod 2147483647) ^ 2147483646 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma p11_absurd (h : (11 - 1) ^ (2 ^ 11 - 2) ≡ 1 [MOD 2 ^ 11 - 1]) : False := by
  have hd : 89 ∣ 2 ^ 11 - 1 := by decide
  have hm : (10 : ZMod 89) ^ 2046 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff ((11 - 1) ^ (2 ^ 11 - 2)) 1 89).mpr (h.of_dvd hd)
    rw [show (11 - 1 : ℕ) = 10 by norm_num, show 2 ^ 11 - 2 = 2046 by norm_num,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact this
  have hval : (10 : ZMod 89) ^ 2046 = 88 := by reduce_mod_char
  rw [hval] at hm
  revert hm; decide

private lemma p23_absurd (h : (23 - 1) ^ (2 ^ 23 - 2) ≡ 1 [MOD 2 ^ 23 - 1]) : False := by
  have hd : 178481 ∣ 2 ^ 23 - 1 := by decide
  have hm : (22 : ZMod 178481) ^ 8388606 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff ((23 - 1) ^ (2 ^ 23 - 2)) 1 178481).mpr (h.of_dvd hd)
    rw [show (23 - 1 : ℕ) = 22 by norm_num, show 2 ^ 23 - 2 = 8388606 by norm_num,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact this
  have hval : (22 : ZMod 178481) ^ 8388606 = 140764 := by reduce_mod_char
  rw [hval] at hm
  revert hm; decide

private lemma p29_absurd (h : (29 - 1) ^ (2 ^ 29 - 2) ≡ 1 [MOD 2 ^ 29 - 1]) : False := by
  have hd : 233 ∣ 2 ^ 29 - 1 := by decide
  have hm : (28 : ZMod 233) ^ 536870910 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff ((29 - 1) ^ (2 ^ 29 - 2)) 1 233).mpr (h.of_dvd hd)
    rw [show (29 - 1 : ℕ) = 28 by norm_num, show 2 ^ 29 - 2 = 536870910 by norm_num,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact this
  have hval : (28 : ZMod 233) ^ 536870910 = 232 := by reduce_mod_char
  rw [hval] at hm
  revert hm; decide

private lemma small_prime_cases (p : ℕ) (hp : p.Prime) (hp31 : p ≤ 31)
    (hmod : (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) :
    (2 ^ p - 1).Prime := by
  by_cases h11 : p = 11
  · subst h11; exact False.elim (p11_absurd hmod)
  by_cases h23 : p = 23
  · subst h23; exact False.elim (p23_absurd hmod)
  by_cases h29 : p = 29
  · subst h29; exact False.elim (p29_absurd hmod)
  clear hmod
  by_cases h13 : p = 13
  · subst h13; exact m13_prime
  by_cases h17 : p = 17
  · subst h17; exact m17_prime
  by_cases h19 : p = 19
  · subst h19; exact m19_prime
  by_cases h31 : p = 31
  · subst h31; exact m31_prime
  interval_cases p <;> first
    | exact absurd rfl h11
    | exact absurd rfl h23
    | exact absurd rfl h29
    | exact absurd rfl h13
    | exact absurd rfl h17
    | exact absurd rfl h19
    | exact absurd rfl h31
    | exact absurd hp (by decide)
    | norm_num1

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000043_R1_H2_R1.H1 := by
  intro hEven hPrime hOdd3 hOddNo3 k hk hcong
  have hmk : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1] :=
    hcong.of_dvd (dvd_mul_right _ _)
  have hk2 : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD k ^ 2] :=
    hcong.of_dvd (dvd_mul_left _ _)
  have hdvd : k ∣ 2 ^ k - 2 := k_dvd_two_pow_sub_two hk hk2
  have hcop : Nat.Coprime (k - 1) (2 ^ k - 1) := coprime_sub_one_mersenne hk hmk
  by_cases hpow2 : ∃ a : ℕ, k = 2 ^ a + 1
  · obtain ⟨a, ha⟩ := hpow2
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · simp at ha
      subst ha
      exact Or.inl (by norm_num)
    · rw [ha] at hdvd
      obtain ⟨m, hm⟩ := pow_two_add_one_fermat ha1 hdvd
      exact Or.inr ⟨m, by rw [ha, hm]⟩
  by_cases hev : Even k
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hev
    by_cases hr1 : r = 1
    · subst hr1
      exact Or.inl (by norm_num)
    have hr : 1 < r := by omega
    obtain ⟨hr6, hnrp, hrdvd⟩ := even_k_props hr hdvd hcop
    exact (hEven r hr hr6 hnrp hrdvd hcop hmk).elim
  · rw [Nat.not_even_iff_odd] at hev
    by_cases hp : k.Prime
    · by_cases hp31 : k ≤ 31
      · exact Or.inl (small_prime_cases k hp hp31 hmk)
      · exact Or.inl (hPrime k hp (by omega) hpow2 hcop hmk)
    · have hsub : ∀ p : ℕ, p.Prime → p ∣ k →
          Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1] := by
        intro p _ hpk
        have hdm := mersenne_dvd_mersenne hpk
        exact ⟨hcop.coprime_dvd_right hdm, hmk.of_dvd hdm⟩
      by_cases h3 : 3 ∣ k
      · have h7m : 7 ∣ 2 ^ k - 1 := by
          have : 2 ^ 3 - 1 ∣ 2 ^ k - 1 := mersenne_dvd_mersenne h3
          simpa using this
        have hn7 : k % 7 ≠ 1 := by
          intro h71
          have h7k : 7 ∣ k - 1 := by omega
          have : 7 ∣ Nat.gcd (k - 1) (2 ^ k - 1) := Nat.dvd_gcd h7k h7m
          rw [hcop] at this
          omega
        exact (hOdd3 k hk hev hp h3 hn7 hpow2 hdvd hcop hsub hcong).elim
      · exact (hOddNo3 k hk hev hp h3 hpow2 hdvd hcop hsub hcong).elim

end OMA.R_oeis_a000043_R1_H2_R1_H1_R1
