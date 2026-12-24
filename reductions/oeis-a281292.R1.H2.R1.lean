import OMAReductions.R_oeis_a281292_R1

-- Reduction oeis-a281292.R1.H2.R1 of oeis-a281292.R1.H2
-- (OEIS A281292: squarefree numbers representable as a sum of two squares in a unique way).
--
-- We prove unconditionally two structural membership theorems in `InA281292`:
--   1. `prime_inA281292`: every prime `p = a^2 + b^2` (`a ≤ b`) lies in `InA281292`,
--      proved elementarily via the Brahmagupta-Fibonacci identities without Gaussian integers.
--   2. `two_mul_prime_inA281292`: for every odd prime `p = k^2 + d^2` (`d < k`),
--      `2 * p = (k - d)^2 + (k + d)^2` lies in `InA281292`.
--
-- Splitting `n > 500` by parity (`n = 2k + 1` with `k ≥ 250`, vs `n = 2k` with `k ≥ 251`)
-- reduces `OMA.R_oeis_a281292_R1.H2` completely to two pure prime-value hypotheses `H1` and `H2`,
-- eliminating `Squarefree`, uniqueness of two-square representations, integers, and `InA281292`.

namespace OMA.R_oeis_a281292_R1_H2_R1

open OMA.S_oeis_a281292

/-- Odd `n = 2k + 1` (`k ≥ 250`): there exists `0 ≤ a ≤ k` such that `a^2 + (2k + 1 - a)^2` is prime. -/
def H1 : Prop :=
  ∀ k : Nat, 250 ≤ k → ∃ a : Nat, a ≤ k ∧ (a ^ 2 + (2 * k + 1 - a) ^ 2).Prime

/-- Even `n = 2k` (`k ≥ 251`): there exists `d < k` such that `k^2 + d^2` is prime. -/
def H2 : Prop :=
  ∀ k : Nat, 251 ≤ k → ∃ d : Nat, d < k ∧ (k ^ 2 + d ^ 2).Prime

lemma sq_eq_mul_nat (n : Nat) : n ^ 2 = n * n := by
  simp [Nat.pow_succ]

lemma sq_eq_mul_int (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ]

lemma sq_le_sq_imp_le {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := by omega
    have hmul : y * y < x * x := Nat.mul_lt_mul_of_lt_of_lt hyx hyx
    omega

lemma sq_eq_sq_imp_eq {x y : Nat} (h : x * x = y * y) : x = y := by
  have h1 : x ≤ y := sq_le_sq_imp_le (by omega)
  have h2 : y ≤ x := sq_le_sq_imp_le (by omega)
  omega

lemma int_sq_nonneg (z : Int) : (0 : Int) ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hz' : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hz' hz'
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

lemma int_sq_eq_zero {z : Int} (h : z * z = 0) : z = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

lemma brahmagupta_mul (a b u v : Nat) :
    (a * v + b * u) * (a * u + b * v) =
      (a * a + b * b) * (u * v) + (u * u + v * v) * (a * b) := by
  have h1 : (a * v + b * u) * (a * u + b * v) =
      a * v * (a * u) + a * v * (b * v) + (b * u * (a * u) + b * u * (b * v)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h2 : (a * a + b * b) * (u * v) + (u * u + v * v) * (a * b) =
      a * a * (u * v) + b * b * (u * v) + (u * u * (a * b) + v * v * (a * b)) := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [h1, h2]
  have e1 : a * v * (a * u) = a * a * (u * v) := by ac_rfl
  have e2 : b * u * (b * v) = b * b * (u * v) := by ac_rfl
  have e3 : b * u * (a * u) = u * u * (a * b) := by ac_rfl
  have e4 : a * v * (b * v) = v * v * (a * b) := by ac_rfl
  rw [e1, e2, e3, e4]
  omega

lemma brahmagupta_sum_int (a b u v : Int) :
    (a * v + b * u) * (a * v + b * u) + (a * u - b * v) * (a * u - b * v) =
      (a * a + b * b) * (u * u + v * v) := by
  have h1 : (a * v + b * u) * (a * v + b * u) =
      a * v * (a * v) + a * v * (b * u) + (b * u * (a * v) + b * u * (b * u)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (a * u - b * v) * (a * u - b * v) =
      a * u * (a * u) - a * u * (b * v) - (b * v * (a * u) - b * v * (b * v)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h3 : (a * a + b * b) * (u * u + v * v) =
      a * a * (u * u) + a * a * (v * v) + (b * b * (u * u) + b * b * (v * v)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [h1, h2, h3]
  have c1 : a * v * (a * v) = a * a * (v * v) := by ac_rfl
  have c2 : b * u * (b * u) = b * b * (u * u) := by ac_rfl
  have c3 : a * u * (a * u) = a * a * (u * u) := by ac_rfl
  have c4 : b * v * (b * v) = b * b * (v * v) := by ac_rfl
  have c5 : a * v * (b * u) = a * b * u * v := by ac_rfl
  have c6 : b * u * (a * v) = a * b * u * v := by ac_rfl
  have c7 : a * u * (b * v) = a * b * u * v := by ac_rfl
  have c8 : b * v * (a * u) = a * b * u * v := by ac_rfl
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  omega

lemma brahmagupta_sum_int_swap (a b u v : Int) :
    (a * u + b * v) * (a * u + b * v) + (a * v - b * u) * (a * v - b * u) =
      (a * a + b * b) * (u * u + v * v) := by
  have h := brahmagupta_sum_int a b v u
  have h1 : v * v + u * u = u * u + v * v := Int.add_comm _ _
  rw [h1] at h
  exact h

lemma prime_squarefree {p : Nat} (hp : p.Prime) : Squarefree p := by
  intro x hx
  rw [Nat.isUnit_iff]
  have hp2 : 2 ≤ p := hp.two_le
  rcases hp.eq_one_or_self_of_dvd (x * x) hx with h1 | hp_eq
  · by_cases hx1 : x = 1
    · exact hx1
    · by_cases hx0 : x = 0
      · subst hx0; omega
      · have : 2 ≤ x := by omega
        have : 4 ≤ x * x := Nat.mul_le_mul this this
        omega
  · have hxdvd : x ∣ p := ⟨x, hp_eq.symm⟩
    rcases hp.eq_one_or_self_of_dvd x hxdvd with hx1 | hxp
    · subst hx1; omega
    · subst hxp
      have : 2 * x ≤ x * x := Nat.mul_le_mul_right x hp2
      omega

lemma prime_not_sq {p m : Nat} (hp : p.Prime) (h : m * m = p) : False := by
  have hsf := prime_squarefree hp m ⟨1, by omega⟩
  rw [Nat.isUnit_iff] at hsf
  subst hsf
  have := hp.two_le
  omega

lemma prime_two_sq_unique {p a b u v : Nat} (hp : p.Prime)
    (hab : a ≤ b) (hsum : a ^ 2 + b ^ 2 = p)
    (huv : u ≤ v) (hsum' : u ^ 2 + v ^ 2 = p) : u = a ∧ v = b := by
  rw [sq_eq_mul_nat, sq_eq_mul_nat] at hsum hsum'
  have hp2 : 2 ≤ p := hp.two_le
  have hb_pos : 0 < b := by
    by_cases hb0 : b = 0
    · subst hb0; have : a = 0 := by omega
      subst this; omega
    · omega
  have hv_pos : 0 < v := by
    by_cases hv0 : v = 0
    · subst hv0; have : u = 0 := by omega
      subst this; omega
    · omega
  have hprod : (a * v + b * u) * (a * u + b * v) = p * (u * v + a * b) := by
    rw [brahmagupta_mul, hsum, hsum', ← Nat.mul_add]
  have hdvd : p ∣ (a * v + b * u) * (a * u + b * v) := ⟨u * v + a * b, hprod⟩
  rcases (hp.dvd_mul).mp hdvd with hdiv1 | hdiv2
  · -- Case 1: `p ∣ a * v + b * u`
    have hid : ((a * v + b * u : Nat) : Int) * ((a * v + b * u : Nat) : Int) +
        ((a : Int) * (u : Int) - (b : Int) * (v : Int)) *
        ((a : Int) * (u : Int) - (b : Int) * (v : Int)) = (p : Int) * (p : Int) := by
      have h := brahmagupta_sum_int (a : Int) (b : Int) (u : Int) (v : Int)
      have ha_eq : (a : Int) * (a : Int) + (b : Int) * (b : Int) = (p : Int) := by exact_mod_cast hsum
      have hu_eq : (u : Int) * (u : Int) + (v : Int) * (v : Int) = (p : Int) := by exact_mod_cast hsum'
      rw [ha_eq, hu_eq] at h
      have hcast : ((a * v + b * u : Nat) : Int) = (a : Int) * (v : Int) + (b : Int) * (u : Int) := by
        push_cast; rfl
      rw [hcast]
      exact h
    have hsq_nn : (0 : Int) ≤ ((a : Int) * (u : Int) - (b : Int) * (v : Int)) *
        ((a : Int) * (u : Int) - (b : Int) * (v : Int)) := int_sq_nonneg _
    have hle_int : ((a * v + b * u : Nat) : Int) * ((a * v + b * u : Nat) : Int) ≤
        (p : Int) * (p : Int) := by omega
    have hle_nat : (a * v + b * u) * (a * v + b * u) ≤ p * p := by exact_mod_cast hle_int
    have hle : a * v + b * u ≤ p := sq_le_sq_imp_le hle_nat
    have hpos : 0 < a * v + b * u := by
      by_cases h0 : a * v + b * u = 0
      · have hav0 : a * v = 0 := by omega
        have ha0 : a = 0 := by
          rcases Nat.mul_eq_zero.mp hav0 with h | h
          · exact h
          · omega
        subst ha0
        exact False.elim (prime_not_sq hp (m := b) (by omega))
      · omega
    rcases hdiv1 with ⟨t, ht⟩
    have ht1 : t = 1 := by
      by_cases ht0 : t = 0
      · subst ht0; omega
      · by_cases ht2 : 2 ≤ t
        · have : 2 * p ≤ p * t := by
            have := Nat.mul_le_mul_left p ht2
            omega
          omega
        · omega
    have heq_p : a * v + b * u = p := by rw [ht, ht1, Nat.mul_one]
    have hdiff_sq : ((a : Int) * (u : Int) - (b : Int) * (v : Int)) *
        ((a : Int) * (u : Int) - (b : Int) * (v : Int)) = 0 := by
      have heq_p_int : ((a * v + b * u : Nat) : Int) = (p : Int) := by exact_mod_cast heq_p
      rw [heq_p_int] at hid
      omega
    have hdiff0 : (a : Int) * (u : Int) - (b : Int) * (v : Int) = 0 := int_sq_eq_zero hdiff_sq
    have hau_bv : a * u = b * v := by
      have : (a : Int) * (u : Int) = (b : Int) * (v : Int) := by omega
      exact_mod_cast this
    have hpu : p * u = p * b := by
      calc p * u = (a * a + b * b) * u := by rw [hsum]
        _ = a * (a * u) + b * (b * u) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        _ = a * (b * v) + b * (b * u) := by rw [hau_bv]
        _ = b * (a * v) + b * (b * u) := by
          have : a * (b * v) = b * (a * v) := by ac_rfl
          rw [this]
        _ = b * (a * v + b * u) := by rw [← Nat.mul_add]
        _ = b * p := by rw [heq_p]
        _ = p * b := Nat.mul_comm b p
    have hub : u = b := Nat.eq_of_mul_eq_mul_left (by omega) hpu
    have hva : v = a := sq_eq_sq_imp_eq (by subst hub; omega)
    constructor <;> omega
  · -- Case 2: `p ∣ a * u + b * v`
    have hid : ((a * u + b * v : Nat) : Int) * ((a * u + b * v : Nat) : Int) +
        ((a : Int) * (v : Int) - (b : Int) * (u : Int)) *
        ((a : Int) * (v : Int) - (b : Int) * (u : Int)) = (p : Int) * (p : Int) := by
      have h := brahmagupta_sum_int_swap (a : Int) (b : Int) (u : Int) (v : Int)
      have ha_eq : (a : Int) * (a : Int) + (b : Int) * (b : Int) = (p : Int) := by exact_mod_cast hsum
      have hu_eq : (u : Int) * (u : Int) + (v : Int) * (v : Int) = (p : Int) := by exact_mod_cast hsum'
      rw [ha_eq, hu_eq] at h
      have hcast : ((a * u + b * v : Nat) : Int) = (a : Int) * (u : Int) + (b : Int) * (v : Int) := by
        push_cast; rfl
      rw [hcast]
      exact h
    have hsq_nn : (0 : Int) ≤ ((a : Int) * (v : Int) - (b : Int) * (u : Int)) *
        ((a : Int) * (v : Int) - (b : Int) * (u : Int)) := int_sq_nonneg _
    have hle_int : ((a * u + b * v : Nat) : Int) * ((a * u + b * v : Nat) : Int) ≤
        (p : Int) * (p : Int) := by omega
    have hle_nat : (a * u + b * v) * (a * u + b * v) ≤ p * p := by exact_mod_cast hle_int
    have hle : a * u + b * v ≤ p := sq_le_sq_imp_le hle_nat
    have hbv_pos : 0 < b * v := Nat.mul_pos hb_pos hv_pos
    have hpos : 0 < a * u + b * v := by omega
    rcases hdiv2 with ⟨t, ht⟩
    have ht1 : t = 1 := by
      by_cases ht0 : t = 0
      · subst ht0; omega
      · by_cases ht2 : 2 ≤ t
        · have : 2 * p ≤ p * t := by
            have := Nat.mul_le_mul_left p ht2
            omega
          omega
        · omega
    have heq_p : a * u + b * v = p := by rw [ht, ht1, Nat.mul_one]
    have hdiff_sq : ((a : Int) * (v : Int) - (b : Int) * (u : Int)) *
        ((a : Int) * (v : Int) - (b : Int) * (u : Int)) = 0 := by
      have heq_p_int : ((a * u + b * v : Nat) : Int) = (p : Int) := by exact_mod_cast heq_p
      rw [heq_p_int] at hid
      omega
    have hdiff0 : (a : Int) * (v : Int) - (b : Int) * (u : Int) = 0 := int_sq_eq_zero hdiff_sq
    have hav_bu : a * v = b * u := by
      have : (a : Int) * (v : Int) = (b : Int) * (u : Int) := by omega
      exact_mod_cast this
    have hpu : p * u = p * a := by
      calc p * u = (a * a + b * b) * u := by rw [hsum]
        _ = a * (a * u) + b * (b * u) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        _ = a * (a * u) + b * (a * v) := by rw [← hav_bu]
        _ = a * (a * u) + a * (b * v) := by
          have : b * (a * v) = a * (b * v) := by ac_rfl
          rw [this]
        _ = a * (a * u + b * v) := by rw [← Nat.mul_add]
        _ = a * p := by rw [heq_p]
        _ = p * a := Nat.mul_comm a p
    have hua : u = a := Nat.eq_of_mul_eq_mul_left (by omega) hpu
    have hvb : v = b := sq_eq_sq_imp_eq (by subst hua; omega)
    exact ⟨hua, hvb⟩

/-- Every prime expressible as `a^2 + b^2` (`a ≤ b`) belongs to `InA281292`. -/
theorem prime_inA281292 {p a b : Nat} (hp : p.Prime) (hab : a ≤ b) (hsum : a ^ 2 + b ^ 2 = p) :
    InA281292 p := by
  refine ⟨prime_squarefree hp, ⟨(a, b), ⟨hab, hsum⟩, ?_⟩⟩
  rintro ⟨u, v⟩ ⟨huv, hsum'⟩
  have ⟨hua, hvb⟩ := prime_two_sq_unique hp hab hsum huv hsum'
  subst hua; subst hvb; rfl

lemma two_mul_odd_prime_squarefree {p : Nat} (hp : p.Prime) (hp2 : 2 < p) :
    Squarefree (2 * p) := by
  intro q hq
  rw [Nat.isUnit_iff]
  rcases hq with ⟨m, hm⟩
  by_cases hpdvd : p ∣ q
  · rcases hpdvd with ⟨t, rfl⟩
    have h2 : p * 2 = p * (p * (t * t * m)) := by
      have : p * t * (p * t) * m = p * (p * (t * t * m)) := by ac_rfl
      rw [Nat.mul_comm p 2, hm, this]
    have hcancel : 2 = p * (t * t * m) := Nat.eq_of_mul_eq_mul_left (by omega) h2
    by_cases htm : t * t * m = 0
    · rw [htm] at hcancel; omega
    · have : p ≤ p * (t * t * m) := Nat.le_mul_of_pos_right p (by omega)
      omega
  · have hndvd_qq : ¬ (p ∣ q * q) := by
      intro h
      rcases (hp.dvd_mul).mp h with h1 | h1 <;> exact hpdvd h1
    have hpdvd_prod : p ∣ q * q * m := ⟨2, by rw [← hm, Nat.mul_comm]⟩
    rcases (hp.dvd_mul).mp hpdvd_prod with h1 | hpm
    · exact False.elim (hndvd_qq h1)
    · rcases hpm with ⟨r, rfl⟩
      have h2 : p * 2 = p * (q * q * r) := by
        have : q * q * (p * r) = p * (q * q * r) := by ac_rfl
        rw [Nat.mul_comm p 2, hm, this]
      have hcancel : 2 = q * q * r := Nat.eq_of_mul_eq_mul_left (by omega) h2
      by_cases hq0 : q = 0
      · subst hq0; simp at hcancel
      · by_cases hq1 : q = 1
        · exact hq1
        · have hq2 : 2 ≤ q := by omega
          have hqq : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
          by_cases hr0 : r = 0
          · subst hr0; simp at hcancel
          · have : q * q ≤ q * q * r := Nat.le_mul_of_pos_right (q * q) (by omega)
            omega

lemma two_sq_twice_identity {k d : Nat} (hdk : d ≤ k) :
    (k - d) ^ 2 + (k + d) ^ 2 = 2 * (k ^ 2 + d ^ 2) := by
  rw [sq_eq_mul_nat, sq_eq_mul_nat, sq_eq_mul_nat, sq_eq_mul_nat]
  have hcast : ((k - d : Nat) : Int) = (k : Int) - (d : Int) := by omega
  suffices h : (((k - d) * (k - d) + (k + d) * (k + d) : Nat) : Int) =
      ((2 * (k * k + d * d) : Nat) : Int) by exact_mod_cast h
  push_cast
  rw [hcast]
  have e1 : ((k : Int) - (d : Int)) * ((k : Int) - (d : Int)) =
      (k : Int) * (k : Int) - (k : Int) * (d : Int) - ((d : Int) * (k : Int) - (d : Int) * (d : Int)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e2 : ((k : Int) + (d : Int)) * ((k : Int) + (d : Int)) =
      (k : Int) * (k : Int) + (k : Int) * (d : Int) + ((d : Int) * (k : Int) + (d : Int) * (d : Int)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have e3 : (d : Int) * (k : Int) = (k : Int) * (d : Int) := Int.mul_comm _ _
  rw [e1, e2, e3]
  omega

/-- For every odd prime `p = k^2 + d^2` with `d < k`, `2 * p = (k - d)^2 + (k + d)^2` lies in `InA281292`. -/
theorem two_mul_prime_inA281292 {p k d : Nat} (hp : p.Prime) (hp2 : 2 < p)
    (hdk : d < k) (hsum : k ^ 2 + d ^ 2 = p) :
    InA281292 (2 * p) := by
  have hsum_dk : d ^ 2 + k ^ 2 = p := by omega
  have h2p : (k - d) ^ 2 + (k + d) ^ 2 = 2 * p := by
    rw [two_sq_twice_identity (by omega), hsum]
  refine ⟨two_mul_odd_prime_squarefree hp hp2, ⟨(k - d, k + d), ⟨by omega, h2p⟩, ?_⟩⟩
  rintro ⟨u, v⟩ ⟨huv, huv_sum⟩
  dsimp only at huv huv_sum
  -- `u^2 + v^2 = 2 * p` forces `u % 2 = v % 2`
  have hmod : u % 2 = v % 2 := by
    have hsum_mul : u * u + v * v = 2 * p := by
      rw [← sq_eq_mul_nat, ← sq_eq_mul_nat]; exact huv_sum
    have h2 : (u * u + v * v) % 2 = 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
    simp [Nat.add_mod, Nat.mul_mod, hu, hv] at h2 ⊢
  let r : Nat := (v - u) / 2
  let s : Nat := (v + u) / 2
  have hrs_le : r ≤ s := by omega
  have hu_eq : u = s - r := by omega
  have hv_eq : v = s + r := by omega
  have h2rs : (s - r) ^ 2 + (s + r) ^ 2 = 2 * (s ^ 2 + r ^ 2) := two_sq_twice_identity hrs_le
  have hrs_sum : r ^ 2 + s ^ 2 = p := by
    rw [hu_eq, hv_eq] at huv_sum
    omega
  have ⟨hrd, hsk⟩ := prime_two_sq_unique hp (by omega) hsum_dk hrs_le hrs_sum
  have hu_final : u = k - d := by omega
  have hv_final : v = k + d := by omega
  subst hu_final; subst hv_final; rfl

theorem main : H1 → H2 → OMA.R_oeis_a281292_R1.H2 := by
  intro h1 h2 n hn
  by_cases hpar : n % 2 = 1
  · -- Odd `n = 2k + 1` with `k ≥ 250`
    let k : Nat := n / 2
    have hk : 250 ≤ k := by omega
    have hn_eq : n = 2 * k + 1 := by omega
    rcases h1 k hk with ⟨a, hak, hp⟩
    let b : Nat := 2 * k + 1 - a
    have hab : a ≤ b := by omega
    have hab_sum : a + b = n := by omega
    refine ⟨(a : Int), (b : Int), ?_, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg a), abs_of_nonneg (Int.natCast_nonneg b)]
      omega
    · have htoNat : (((a : Int) ^ 2 + (b : Int) ^ 2).toNat) = a ^ 2 + b ^ 2 := by
        rw [sq_eq_mul_int, sq_eq_mul_int, sq_eq_mul_nat, sq_eq_mul_nat]
        have hcast : (a : Int) * (a : Int) + (b : Int) * (b : Int) = ((a * a + b * b : Nat) : Int) := by
          push_cast; rfl
        rw [hcast]
        exact Int.toNat_natCast (a * a + b * b)
      rw [htoNat]
      exact prime_inA281292 hp hab rfl
  · -- Even `n = 2k` with `k ≥ 251`
    let k : Nat := n / 2
    have hk : 251 ≤ k := by omega
    have hn_eq : n = 2 * k := by omega
    rcases h2 k hk with ⟨d, hdk, hp⟩
    have hp2 : 2 < k ^ 2 + d ^ 2 := by
      rw [sq_eq_mul_nat, sq_eq_mul_nat]
      have : 251 * 251 ≤ k * k := Nat.mul_le_mul hk hk
      omega
    let x : Nat := k - d
    let y : Nat := k + d
    refine ⟨(x : Int), (y : Int), ?_, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg x), abs_of_nonneg (Int.natCast_nonneg y)]
      omega
    · have htoNat : (((x : Int) ^ 2 + (y : Int) ^ 2).toNat) = 2 * (k ^ 2 + d ^ 2) := by
        rw [sq_eq_mul_int, sq_eq_mul_int]
        have hcast : (x : Int) * (x : Int) + (y : Int) * (y : Int) = ((x * x + y * y : Nat) : Int) := by
          push_cast; rfl
        rw [hcast, Int.toNat_natCast]
        have hsq : x * x + y * y = x ^ 2 + y ^ 2 := by
          rw [sq_eq_mul_nat, sq_eq_mul_nat]
        rw [hsq]
        exact two_sq_twice_identity (by omega)
      rw [htoNat]
      exact two_mul_prime_inA281292 hp hp2 hdk rfl

end OMA.R_oeis_a281292_R1_H2_R1
