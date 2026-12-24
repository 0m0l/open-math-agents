import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `oeis-a297844.R1.H1.R1.H1.R1.H2`

We show `31 * root ^ 5 + 1 ≠ 32 ^ (exponent + 1)` for all `exponent ≥ 2` by proving the
equivalent statement `31 * y ^ 5 + 1 ≠ 2 ^ (5 * n)` for all `n ≥ 2` via strong induction
(Fermat infinite descent on `n`).

Writing `x = 2 ^ n`, the equation factors as `31 * y ^ 5 = (x - 1) * (x^4 + x^3 + x^2 + x + 1)`
with `gcd(x - 1, x^4 + x^3 + x^2 + x + 1) ∣ 5`:
- If `5 ∤ x - 1`, either `2 ^ n = u ^ 5 + 1` (impossible for `n ≥ 2` via the odd cofactor
  of `u ^ 5 + 1`) or `31 ∣ 2 ^ n - 1` (`5 ∣ n`, `x = t ^ 5`) and `t^20 + t^15 + t^10 + t^5 + 1`
  lies strictly between `(t ^ 4) ^ 5` and `(t ^ 4 + 1) ^ 5`.
- If `5 ∣ x - 1`, then `5 ‖ (x^4 + x^3 + x^2 + x + 1)` forces `5 ^ 4 ∣ 2 ^ n - 1`, hence
  `20 ∣ n` and `31 ∣ 2 ^ n - 1`, giving `2 ^ n - 1 = 31 * 5 ^ 4 * u ^ 5`. Writing `n = 2 * k`
  with `10 ∣ k`, the coprime split `(2 ^ k - 1) * (2 ^ k + 1) = 31 * 5 ^ 4 * u ^ 5` yields either
  `2 ^ k + 1 = w ^ 5` (impossible via the odd cofactor of `w ^ 5 - 1`) or
  `2 ^ k - 1 = 31 * z ^ 5` with `k = 5 * m`, `2 ≤ m < n`, contradicting minimality of `n`.
-/

namespace OMA.P_oeis_a297844_R1_H1_R1_H1_R1_H2

private lemma exists_pow_five_left {a b c : ℕ}
    (hcop : a.Coprime b) (h : a * b = c ^ 5) : ∃ u : ℕ, a = u ^ 5 := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · rw [hb, Nat.coprime_zero_right] at hcop
    exact ⟨1, by simp [hcop]⟩
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0] at h
    simp at h
    exact ha (h.resolve_right hb)
  have hdvd : ∀ p : ℕ, 5 ∣ a.factorization p := by
    intro p
    by_cases hp : p.Prime
    · have hfac : (a * b).factorization p = (c ^ 5).factorization p := congrArg (fun n => n.factorization p) h
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul] at hfac
      by_cases hpa : p ∣ a
      · have hpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
        have hbf : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
        rw [hbf, add_zero] at hfac
        exact ⟨c.factorization p, hfac⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
        exact dvd_zero 5
    · rw [Nat.factorization_eq_zero_of_not_prime a hp]
      exact dvd_zero 5
  refine ⟨a.factorization.prod (fun p k => p ^ (k / 5)), ?_⟩
  symm
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  have heq : (∏ p ∈ a.factorization.support, (p ^ (a.factorization p / 5)) ^ 5) =
      ∏ p ∈ a.factorization.support, p ^ (a.factorization p) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
  rw [heq]
  exact Nat.prod_factorization_pow_eq_self ha

private lemma exists_pow_five_right {a b c : ℕ}
    (hcop : a.Coprime b) (h : a * b = c ^ 5) : ∃ v : ℕ, b = v ^ 5 :=
  exists_pow_five_left hcop.symm (by rw [mul_comm, h])

private lemma odd_dvd_pow_two_eq_one {m n : ℕ} (hodd : m % 2 = 1) (hdvd : m ∣ 2 ^ n) : m = 1 := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases j with
  | zero => rfl
  | succ j =>
    have h2 : 2 ^ (j + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    omega

private lemma not_pow_two_eq_pow_five_add_one {n u : ℕ} (hn : 2 ≤ n) : 2 ^ n ≠ u ^ 5 + 1 := by
  intro h
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hu2 : 2 ≤ u := by
    by_contra hlt
    have hu1 : u ≤ 1 := by omega
    interval_cases u <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  have ht1 : 1 ≤ t := by omega
  let M : ℕ := (t + 1) ^ 3 * t + (t + 1) * t + 1
  have hfac : (t + 1) ^ 5 + 1 = (t + 2) * M := by dsimp [M]; ring
  have hMdvd : M ∣ 2 ^ n := ⟨t + 2, by rw [h, hfac, mul_comm]⟩
  have hteven : (t + 1) * t % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [h0]; rfl
    · rw [Nat.add_mod, h1]
  have hModd : M % 2 = 1 := by
    have h1 : M = ((t + 1) ^ 2 + 1) * ((t + 1) * t) + 1 := by dsimp [M]; ring
    rw [h1, Nat.add_mod, Nat.mul_mod, hteven]
    rfl
  have hM1 : M = 1 := odd_dvd_pow_two_eq_one hModd hMdvd
  have hMge : 2 ≤ M := by
    dsimp [M]
    have hpos : 1 ≤ (t + 1) * t := Nat.mul_pos (by omega) (by omega)
    omega
  omega

private lemma not_pow_two_add_one_eq_pow_five {k w : ℕ} (hk : 1 ≤ k) : 2 ^ k + 1 ≠ w ^ 5 := by
  intro h
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hw2 : 2 ≤ w := by
    by_contra hlt
    have hw1 : w ≤ 1 := by omega
    interval_cases w <;> omega
  have h2even : 2 ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    omega
  have hwodd : w % 2 = 1 := by
    by_contra hwe
    have hw0 : w % 2 = 0 := by omega
    have h5 : w ^ 5 % 2 = 0 := by
      have : w = 2 * (w / 2) := by omega
      rw [this, mul_pow]
      omega
    omega
  obtain ⟨t, rfl⟩ : ∃ t, w = t + 1 := ⟨w - 1, by omega⟩
  have ht1 : 1 ≤ t := by omega
  let M : ℕ := (t + 1) ^ 4 + (t + 1) ^ 3 + (t + 1) ^ 2 + (t + 1) + 1
  have hfac : (t + 1) ^ 5 = t * M + 1 := by dsimp [M]; ring
  have h2k : 2 ^ k = t * M := by omega
  have hMdvd : M ∣ 2 ^ k := ⟨t, by rw [h2k, mul_comm]⟩
  have hModd : M % 2 = 1 := by
    have hmod : ∀ d : ℕ, (t + 1) ^ d % 2 = 1 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, Nat.mul_mod, ih, hwodd]
    dsimp [M]
    have h4 := hmod 4
    have h3 := hmod 3
    have h2' := hmod 2
    omega
  have hM1 : M = 1 := odd_dvd_pow_two_eq_one hModd hMdvd
  have hMge : 2 ≤ M := by
    dsimp [M]
    omega
  omega

private lemma dvd_five_of_dvd_31_pow_two_sub_one {n : ℕ} (h : 31 ∣ 2 ^ n - 1) : 5 ∣ n := by
  have hpow : ∀ q : ℕ, 2 ^ (5 * q) % 31 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have hmod : 2 ^ n % 31 = 1 := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  have hsplit : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hrem : 2 ^ (n % 5) % 31 = 1 := by
    have h1 := hmod
    conv_lhs at h1 => rw [hsplit, pow_add]
    rw [Nat.mul_mod, hpow (n / 5), one_mul, Nat.mod_mod] at h1
    exact h1
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hcheck : ∀ r < 5, 2 ^ r % 31 = 1 → r = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hcheck (n % 5) hlt hrem)

private lemma dvd_20_of_dvd_25_pow_two_sub_one {n : ℕ} (h : 25 ∣ 2 ^ n - 1) : 20 ∣ n := by
  have hpow : ∀ q : ℕ, 2 ^ (20 * q) % 25 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have hmod : 2 ^ n % 25 = 1 := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  have hsplit : n = 20 * (n / 20) + n % 20 := (Nat.div_add_mod n 20).symm
  have hrem : 2 ^ (n % 20) % 25 = 1 := by
    have h1 := hmod
    conv_lhs at h1 => rw [hsplit, pow_add]
    rw [Nat.mul_mod, hpow (n / 20), one_mul, Nat.mod_mod] at h1
    exact h1
  have hlt : n % 20 < 20 := Nat.mod_lt n (by decide)
  have hcheck : ∀ r < 20, 2 ^ r % 25 = 1 → r = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hcheck (n % 20) hlt hrem)

private lemma dvd_31_of_five_dvd {n : ℕ} (h5 : 5 ∣ n) : 31 ∣ 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h5
  have hpow : ∀ q : ℕ, 2 ^ (5 * q) % 31 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have hpos : 1 ≤ 2 ^ (5 * k) := Nat.one_le_pow _ 2 (by decide)
  have hm := hpow k
  omega

private lemma not_cyclotomic5_eq_pow_five {t v : ℕ} (ht : 1 ≤ t) :
    t ^ 20 + t ^ 15 + t ^ 10 + t ^ 5 + 1 ≠ v ^ 5 := by
  intro h
  have hlo : (t ^ 4) ^ 5 < v ^ 5 := by
    rw [← h, ← pow_mul, show 4 * 5 = 20 by decide]
    omega
  have hhi : v ^ 5 < (t ^ 4 + 1) ^ 5 := by
    rw [← h]
    have hexp : (t ^ 4 + 1) ^ 5 =
        t ^ 20 + 5 * t ^ 16 + 10 * t ^ 12 + 10 * t ^ 8 + 5 * t ^ 4 + 1 := by ring
    rw [hexp]
    have h1 : t ^ 15 ≤ t ^ 16 := Nat.pow_le_pow_right ht (by decide)
    have h2 : t ^ 10 ≤ t ^ 12 := Nat.pow_le_pow_right ht (by decide)
    have h3 : t ^ 5 ≤ t ^ 8 := Nat.pow_le_pow_right ht (by decide)
    have h4 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
    omega
  by_cases hle : v ≤ t ^ 4
  · have := Nat.pow_le_pow_left hle 5
    omega
  · have hge : t ^ 4 + 1 ≤ v := by omega
    have := Nat.pow_le_pow_left hge 5
    omega

private lemma coprime_of_dvd_five {a b : ℕ} (hdvd : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p = 5)
    (h5 : ¬ 5 ∣ a ∨ ¬ 5 ∣ b) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
  have hp5 : p = 5 := hdvd p hp hpa hpb
  subst hp5
  rcases h5 with h5a | h5b
  · exact h5a hpa
  · exact h5b hpb

private lemma descent : ∀ n : ℕ, 2 ≤ n → ∀ y : ℕ, 31 * y ^ 5 + 1 ≠ 2 ^ (5 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn y heq
    set x : ℕ := 2 ^ n with hx_def
    have hx4 : 4 ≤ x := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    set A : ℕ := x - 1 with hA_def
    set B : ℕ := x ^ 4 + x ^ 3 + x ^ 2 + x + 1 with hB_def
    have hAB : A * B = 31 * y ^ 5 := by
      have h1 : A * B + 1 = x ^ 5 := by
        have hx1 : A + 1 = x := by omega
        have : A * B + 1 = (A + 1) ^ 5 := by
          dsimp [B]
          rw [← hx1]
          ring
        rw [this, hx1]
      have hx5 : x ^ 5 = 2 ^ (5 * n) := by
        rw [hx_def, ← pow_mul, Nat.mul_comm]
      omega
    have hBA : B = A * (x ^ 3 + 2 * x ^ 2 + 3 * x + 4) + 5 := by
      have hx1 : A + 1 = x := by omega
      dsimp [B]
      rw [← hx1]
      ring
    have hprime_common : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ B → p = 5 := by
      intro p hp hpA hpB
      have hp5 : p ∣ 5 := by
        have hmul : p ∣ A * (x ^ 3 + 2 * x ^ 2 + 3 * x + 4) := hpA.trans (dvd_mul_right _ _)
        rw [hBA] at hpB
        exact (Nat.dvd_add_right hmul).mp hpB
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5
    by_cases h5A : 5 ∣ A
    · -- Case 2: 5 ∣ x - 1
      obtain ⟨q, hq⟩ := h5A
      have hB_exp : B = 5 + 25 * (25 * q ^ 4 + 25 * q ^ 3 + 10 * q ^ 2 + 2 * q) := by
        have hx_eq : x = 5 * q + 1 := by omega
        dsimp [B]
        rw [hx_eq]
        ring
      have h5B : 5 ∣ B := ⟨1 + 5 * (25 * q ^ 4 + 25 * q ^ 3 + 10 * q ^ 2 + 2 * q), by omega⟩
      have h25B : ¬ 25 ∣ B := by omega
      have h5y : 5 ∣ y := by
        have h5prod : 5 ∣ 31 * y ^ 5 := by
          rw [← hAB]
          exact ⟨q * B, by rw [hq]; ring⟩
        have h5y5 : 5 ∣ y ^ 5 := ((Nat.prime_five.dvd_mul).mp h5prod).resolve_left (by decide)
        exact Nat.prime_five.dvd_of_dvd_pow h5y5
      obtain ⟨y', rfl⟩ := h5y
      obtain ⟨B', hB'⟩ := h5B
      have h5B' : ¬ 5 ∣ B' := by
        intro h
        apply h25B
        obtain ⟨r, rfl⟩ := h
        exact ⟨r, by omega⟩
      have hAB' : A * B' = 31 * 5 ^ 4 * y' ^ 5 := by
        have : 5 * (A * B') = 5 * (31 * 5 ^ 4 * y' ^ 5) := by
          calc 5 * (A * B') = A * (5 * B') := by ring
            _ = A * B := by rw [← hB']
            _ = 31 * (5 * y') ^ 5 := hAB
            _ = 5 * (31 * 5 ^ 4 * y' ^ 5) := by ring
        omega
      have hcop54 : (5 ^ 4).Coprime B' :=
        (Nat.prime_five.coprime_iff_not_dvd.mpr h5B').pow_left 4
      have h54A : 5 ^ 4 ∣ A := by
        have hd : 5 ^ 4 ∣ A * B' := ⟨31 * y' ^ 5, by rw [hAB']; ring⟩
        exact hcop54.dvd_of_dvd_mul_right hd
      have h25A : 25 ∣ 2 ^ n - 1 := dvd_trans (by decide : 25 ∣ 5 ^ 4) h54A
      have h20n : 20 ∣ n := dvd_20_of_dvd_25_pow_two_sub_one h25A
      obtain ⟨j, hj⟩ := h20n
      have hj1 : 1 ≤ j := by omega
      have h31A : 31 ∣ A := dvd_31_of_five_dvd ⟨4 * j, by omega⟩
      have hcop31_54 : (31 : ℕ).Coprime (5 ^ 4) := by decide
      have h31_54_A : 31 * 5 ^ 4 ∣ A := hcop31_54.mul_dvd_of_dvd_of_dvd h31A h54A
      obtain ⟨A', hA'⟩ := h31_54_A
      have hA'B' : A' * B' = y' ^ 5 := by
        have : 31 * 5 ^ 4 * (A' * B') = 31 * 5 ^ 4 * y' ^ 5 := by
          calc 31 * 5 ^ 4 * (A' * B') = (31 * 5 ^ 4 * A') * B' := by ring
            _ = A * B' := by rw [← hA']
            _ = 31 * 5 ^ 4 * y' ^ 5 := hAB'
        omega
      have hcopA'B' : A'.Coprime B' := by
        refine coprime_of_dvd_five (fun p hp hpA' hpB' => ?_) (Or.inr h5B')
        exact hprime_common p hp (hpA'.trans ⟨31 * 5 ^ 4, by rw [hA']; ring⟩)
          (hpB'.trans ⟨5, by rw [hB']; ring⟩)
      obtain ⟨u, rfl⟩ := exists_pow_five_left hcopA'B' hA'B'
      -- Now split 2 ^ n - 1 = (2 ^ k - 1) * (2 ^ k + 1) with k = 10 * j
      set k : ℕ := 10 * j with hk_def
      have hk1 : 1 ≤ k := by omega
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hsplit : (2 ^ k - 1) * (2 ^ k + 1) = 31 * 5 ^ 4 * u ^ 5 := by
        have h1 : (2 ^ k - 1) * (2 ^ k + 1) + 1 = (2 ^ k) ^ 2 := by
          have : (2 ^ k - 1) + 1 = 2 ^ k := by omega
          zify [h2k_pos]
          ring
        have h2 : (2 ^ k) ^ 2 = x := by
          rw [hx_def, ← pow_mul]
          congr 1
          omega
        omega
      have hcop_pm : (2 ^ k - 1).Coprime (2 ^ k + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hp1 : p ∣ 2 ^ k - 1 := hpg.trans (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ 2 ^ k + 1 := hpg.trans (Nat.gcd_dvd_right _ _)
        have hp_diff : p ∣ 2 := by
          have : (2 ^ k - 1) + 2 = 2 ^ k + 1 := by omega
          rw [← this] at hp2
          exact (Nat.dvd_add_right hp1).mp hp2
        have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_diff
        subst hp_eq2
        have h2k_even : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring⟩
        have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2k_even).mp hp2
        exact (by decide : ¬ 2 ∣ 1) h2_1
      have h31_minus : 31 ∣ 2 ^ k - 1 := dvd_31_of_five_dvd ⟨2 * j, by omega⟩
      obtain ⟨P, hP⟩ := h31_minus
      have hP_prod : P * (2 ^ k + 1) = 5 ^ 4 * u ^ 5 := by
        have : 31 * (P * (2 ^ k + 1)) = 31 * (5 ^ 4 * u ^ 5) := by
          calc 31 * (P * (2 ^ k + 1)) = (31 * P) * (2 ^ k + 1) := by ring
            _ = (2 ^ k - 1) * (2 ^ k + 1) := by rw [← hP]
            _ = 31 * (5 ^ 4 * u ^ 5) := by rw [hsplit]; ring
        omega
      have hcop_P : P.Coprime (2 ^ k + 1) :=
        hcop_pm.coprime_dvd_left ⟨31, by rw [hP]; ring⟩
      by_cases h5plus : 5 ∣ 2 ^ k + 1
      · -- Subcase 2b: 5 ∣ 2 ^ k + 1 -> 2 ^ k - 1 = 31 * z ^ 5 -> descent!
        have h5P : ¬ 5 ∣ P := fun h5P =>
          Nat.prime_five.not_dvd_one (hcop_P ▸ Nat.dvd_gcd h5P h5plus)
        have hcop54_P : (5 ^ 4).Coprime P :=
          (Nat.prime_five.coprime_iff_not_dvd.mpr h5P).pow_left 4
        have h54_plus : 5 ^ 4 ∣ 2 ^ k + 1 := by
          have hd : 5 ^ 4 ∣ P * (2 ^ k + 1) := ⟨u ^ 5, by rw [hP_prod]⟩
          exact hcop54_P.dvd_of_dvd_mul_left hd
        obtain ⟨Q, hQ⟩ := h54_plus
        have hPQ : P * Q = u ^ 5 := by
          have : 5 ^ 4 * (P * Q) = 5 ^ 4 * u ^ 5 := by
            calc 5 ^ 4 * (P * Q) = P * (5 ^ 4 * Q) := by ring
              _ = P * (2 ^ k + 1) := by rw [← hQ]
              _ = 5 ^ 4 * u ^ 5 := hP_prod
          omega
        have hcopPQ : P.Coprime Q := hcop_P.coprime_dvd_right ⟨5 ^ 4, by rw [hQ]; ring⟩
        obtain ⟨z, rfl⟩ := exists_pow_five_left hcopPQ hPQ
        have hdesc : 31 * z ^ 5 + 1 = 2 ^ (5 * (2 * j)) := by
          have hk_eq : k = 5 * (2 * j) := by omega
          rw [← hk_eq]
          omega
        exact ih (2 * j) (by omega) (by omega) z hdesc
      · -- Subcase 2a: ¬ 5 ∣ 2 ^ k + 1 -> 2 ^ k + 1 = w ^ 5 -> impossible!
        have hcop54_plus : (5 ^ 4).Coprime (2 ^ k + 1) :=
          (Nat.prime_five.coprime_iff_not_dvd.mpr h5plus).pow_left 4
        have h54_P : 5 ^ 4 ∣ P := by
          have hd : 5 ^ 4 ∣ P * (2 ^ k + 1) := ⟨u ^ 5, by rw [hP_prod]⟩
          exact hcop54_plus.dvd_of_dvd_mul_right hd
        obtain ⟨P', hP'⟩ := h54_P
        have hP'plus : P' * (2 ^ k + 1) = u ^ 5 := by
          have : 5 ^ 4 * (P' * (2 ^ k + 1)) = 5 ^ 4 * u ^ 5 := by
            calc 5 ^ 4 * (P' * (2 ^ k + 1)) = (5 ^ 4 * P') * (2 ^ k + 1) := by ring
              _ = P * (2 ^ k + 1) := by rw [← hP']
              _ = 5 ^ 4 * u ^ 5 := hP_prod
          omega
        have hcopP' : P'.Coprime (2 ^ k + 1) :=
          hcop_P.coprime_dvd_left ⟨5 ^ 4, by rw [hP']; ring⟩
        obtain ⟨w, hw⟩ := exists_pow_five_right hcopP' hP'plus
        exact not_pow_two_add_one_eq_pow_five hk1 hw
    · -- Case 1: ¬ 5 ∣ x - 1
      have hcopAB : A.Coprime B := coprime_of_dvd_five hprime_common (Or.inl h5A)
      have hp31 : Nat.Prime 31 := by decide
      by_cases h31A : 31 ∣ A
      · -- Subcase 1b: 31 ∣ A -> B = v ^ 5 and 5 ∣ n -> sandwiched between consecutive 5th powers!
        obtain ⟨A', hA'⟩ := h31A
        have hA'B : A' * B = y ^ 5 := by
          have : 31 * (A' * B) = 31 * y ^ 5 := by
            calc 31 * (A' * B) = (31 * A') * B := by ring
              _ = A * B := by rw [← hA']
              _ = 31 * y ^ 5 := hAB
          omega
        have hcopA'B : A'.Coprime B := hcopAB.coprime_dvd_left ⟨31, by rw [hA']; ring⟩
        obtain ⟨v, hv⟩ := exists_pow_five_right hcopA'B hA'B
        have h5n : 5 ∣ n := dvd_five_of_dvd_31_pow_two_sub_one ⟨A', hA'⟩
        obtain ⟨k, rfl⟩ := h5n
        set t : ℕ := 2 ^ k with ht_def
        have ht1 : 1 ≤ t := Nat.one_le_pow k 2 (by decide)
        have hxt5 : x = t ^ 5 := by
          rw [hx_def, ht_def, ← pow_mul, Nat.mul_comm]
        have hB_t : t ^ 20 + t ^ 15 + t ^ 10 + t ^ 5 + 1 = v ^ 5 := by
          rw [← hv]
          dsimp [B]
          rw [hxt5]
          ring
        exact not_cyclotomic5_eq_pow_five ht1 hB_t
      · -- Subcase 1a: ¬ 31 ∣ A -> A = u ^ 5 -> 2 ^ n = u ^ 5 + 1 -> impossible!
        have h31B : 31 ∣ B := by
          have h31AB : 31 ∣ A * B := ⟨y ^ 5, hAB⟩
          exact (hp31.dvd_mul.mp h31AB).resolve_left h31A
        obtain ⟨B', hB'⟩ := h31B
        have hAB' : A * B' = y ^ 5 := by
          have : 31 * (A * B') = 31 * y ^ 5 := by
            calc 31 * (A * B') = A * (31 * B') := by ring
              _ = A * B := by rw [← hB']
              _ = 31 * y ^ 5 := hAB
          omega
        have hcopAB' : A.Coprime B' := hcopAB.coprime_dvd_right ⟨31, by rw [hB']; ring⟩
        obtain ⟨u, hu⟩ := exists_pow_five_left hcopAB' hAB'
        have h2n : 2 ^ n = u ^ 5 + 1 := by omega
        exact not_pow_two_eq_pow_five_add_one hn h2n

end OMA.P_oeis_a297844_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H2 := by
  intro exponent root hexp h
  have h32 : 32 ^ (exponent + 1) = 2 ^ (5 * (exponent + 1)) := by
    rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul]
  rw [h32] at h
  exact OMA.P_oeis_a297844_R1_H1_R1_H1_R1_H2.descent (exponent + 1) (by omega) root h
