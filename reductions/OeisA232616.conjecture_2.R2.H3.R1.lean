import OMAReductions.R_OeisA232616_conjecture_2_R2

/-!
# Step `OeisA232616.conjecture_2.R2.H3`: prime exponent `p ≥ 5`

`H3` of the merged reduction `OeisA232616.conjecture_2.R2` says that
`x ^ n - n = z ^ p` has no solution for a prime `p ≥ 5` with `p ∤ n` and, at every
prime `q ∣ x`, `n.factorization q = p * z.factorization q`.

This file splits `H3` into the two residual hypotheses `H1`, `H2` (the cases left over)
and proves, unconditionally and inside the `H3` hypotheses, the two infinite
families that the residual hypotheses exclude.

* Sub-case A (`sub_case_ppow`): `x` is a perfect `p`-th power, `x = a ^ p`.
  Then `x ^ n = (a ^ n) ^ p`, and `z ^ p < (a ^ n) ^ p` forces `z ≤ a ^ n - 1`.
  Since consecutive `p`-th powers differ by at least `(k - 1) ^ (p - 1)`, we get
  `n = (a ^ n) ^ p - z ^ p ≥ (a ^ n - 1) ^ (p - 1) ≥ (a ^ n - 1) ^ 4 ≥ n ^ 4`,
  which contradicts `1 < n`.
* Sub-case B (`sub_case_rad`): every prime dividing `z` divides `x`. Then at each
  prime `q ∣ z` the valuation hypothesis gives `p * z.factorization q ∣` the
  `q`-part of `n`, i.e. `z ^ p ∣ n`. Writing `n = z ^ p * B` with `B ≥ 1` turns
  `x ^ n = z ^ p + n` into `x ^ n = z ^ p * (B + 1) ≤ 2 * n`, which is impossible
  for `x ≥ 2` and `n ≥ 2`: it forces `n = 2` and `x = 2`, i.e. `z ^ p = 2`.

The residual `H1` is `H3` with `x` not a perfect `p`-th power and with a prime
divisor of `z` outside `x`.

Credit: @MBimrose
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H3_R1

/-- `(k - 1) ^ p + (k - 1) ^ (p - 1) ≤ k ^ p` for `p ≥ 1`. -/
private lemma pow_add_one_ge (y p : ℕ) (hp : 1 ≤ p) :
    y ^ p + y ^ (p - 1) ≤ (y + 1) ^ p := by
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hy : y ^ (p - 1) ≤ (y + 1) ^ (p - 1) := Nat.pow_le_pow_left (by omega) _
  have h1 : y ^ p = y ^ (p - 1) * y := by
    conv_lhs => rw [← hp']
    rw [pow_succ]
  have h2 : (y + 1) ^ p = (y + 1) ^ (p - 1) * (y + 1) := by
    conv_lhs => rw [← hp']
    rw [pow_succ]
  rw [h1, h2]
  calc y ^ (p - 1) * y + y ^ (p - 1) = y ^ (p - 1) * (y + 1) := by ring
    _ ≤ (y + 1) ^ (p - 1) * (y + 1) := Nat.mul_le_mul_right _ hy

/-- Sub-case A: `x` is a perfect `p`-th power `a ^ p` with `p ≥ 5`. -/
private lemma sub_case_ppow (x z n p : ℕ) (hx : 1 < x) (hz : 1 < z) (hn : 1 < n)
    (h5 : 5 ≤ p) (he : x ^ n - n = z ^ p) (hbase : ∃ a : ℕ, x = a ^ p) : False := by
  obtain ⟨a, rfl⟩ := hbase
  have ha : 2 ≤ a := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have h1 : a ^ p ≤ 1 := by
        calc a ^ p ≤ 1 ^ p := Nat.pow_le_pow_left (by omega) p
          _ = 1 := one_pow p
      omega
    · exact h
  have hpow : (a ^ p) ^ n = (a ^ n) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow] at he
  have hp0 : p ≠ 0 := by omega
  have hkn : n < a ^ n := by
    calc n < 2 ^ n := n.lt_two_pow_self
      _ ≤ a ^ n := Nat.pow_le_pow_left ha n
  have hnA : n ≤ (a ^ n) ^ p := by
    have h1 : n ≤ a ^ n := le_of_lt hkn
    have h2 : a ^ n ≤ (a ^ n) ^ p := Nat.le_self_pow hp0 _
    exact le_trans h1 h2
  have hsum : z ^ p + n = (a ^ n) ^ p := by
    rw [← he]
    exact Nat.sub_add_cancel hnA
  have hzlt : z < a ^ n := by
    have hlt : z ^ p < (a ^ n) ^ p := by
      have h1 : (a ^ n) ^ p - n < (a ^ n) ^ p :=
        Nat.sub_lt (pow_pos (by omega) _) (by omega)
      rwa [he] at h1
    exact (Nat.pow_lt_pow_iff_left hp0).mp hlt
  have hsub : z ^ p ≤ (a ^ n - 1) ^ p := by
    have h1 : z ≤ a ^ n - 1 := by omega
    exact Nat.pow_le_pow_left h1 p
  have hgap : (a ^ n - 1) ^ (p - 1) ≤ (a ^ n) ^ p - (a ^ n - 1) ^ p := by
    have h := pow_add_one_ge (a ^ n - 1) p (by omega)
    have hk1 : (a ^ n - 1) + 1 = a ^ n := Nat.sub_add_cancel (by omega)
    rw [hk1, add_comm] at h
    exact Nat.le_sub_of_add_le h
  have hmono1 : (a ^ n - 1) ^ 4 ≤ (a ^ n - 1) ^ (p - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmono2 : n ^ 4 ≤ (a ^ n - 1) ^ 4 := by
    have h1 : n ≤ a ^ n - 1 := by omega
    exact Nat.pow_le_pow_left h1 4
  have hne : (a ^ n) ^ p - z ^ p = n := by
    rw [← hsum, Nat.add_sub_cancel_left]
  have hle : n ^ 4 ≤ n := by
    calc n ^ 4 ≤ (a ^ n - 1) ^ 4 := hmono2
      _ ≤ (a ^ n - 1) ^ (p - 1) := hmono1
      _ ≤ (a ^ n) ^ p - (a ^ n - 1) ^ p := hgap
      _ ≤ (a ^ n) ^ p - z ^ p := Nat.sub_le_sub_left hsub _
      _ = n := hne
  have h2 : 2 ≤ n := by omega
  have hnn : n * n ≤ n := by
    calc n * n = n ^ 2 := (pow_two n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n := hle
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n h2
  omega

/-- `2 * n < 2 ^ n` from `n ≥ 3`. -/
private lemma two_mul_lt_two_pow : ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih : 2 * (n + 3) < 2 ^ (n + 3) := two_mul_lt_two_pow (n + 3) (by omega)
    have hstep : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      rw [show n + 4 = (n + 3) + 1 by omega, pow_succ]
      ring
    rw [hstep]
    omega

/-- Sub-case B: every prime dividing `z` divides `x`, so `z ^ p ∣ n`. -/
private lemma zp_dvd_n {x z n p : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hval : ∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q)
    (hrad : ∀ q : ℕ, q.Prime → q ∣ z → q ∣ x) : z ^ p ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero p (by omega : z ≠ 0)) (by omega : n ≠ 0)]
  refine Finsupp.le_def.mpr (fun q => ?_)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q.Prime
  · by_cases hqz : q ∣ z
    · rw [hval q hq (hrad q hq hqz)]
    · rw [Nat.factorization_eq_zero_of_not_dvd hqz, mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime z hq, mul_zero]
    exact Nat.zero_le _

/-- Sub-case B, concluded. -/
private lemma sub_case_rad (x z n p : ℕ) (hx : 1 < x) (hz : 1 < z) (hn : 1 < n)
    (hp : 2 ≤ p) (h5 : 5 ≤ p)
    (hval : ∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q)
    (hrad : ∀ q : ℕ, q.Prime → q ∣ z → q ∣ x) (he : x ^ n - n = z ^ p) : False := by
  have hzp : z ^ p ∣ n := zp_dvd_n (by omega) (by omega) hval hrad
  have hnX : n ≤ x ^ n := by
    have h1 : n < 2 ^ n := n.lt_two_pow_self
    have h2 : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left (by omega : 2 ≤ x) n
    omega
  have hxn : x ^ n = z ^ p + n := by
    rw [← he, Nat.sub_add_cancel hnX]
  obtain ⟨B, hB⟩ := hzp
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, mul_zero] at hB
      omega
    · exact h
  have hle : x ^ n ≤ 2 * n := by
    calc x ^ n = z ^ p + z ^ p * B := by rw [hxn, hB]
      _ = z ^ p * (B + 1) := by ring
      _ ≤ z ^ p * (2 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * n := by rw [hB]; ring
  have h2n : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left (by omega : 2 ≤ x) n
  have hn2 : n = 2 := by
    by_contra h
    have h3 : 3 ≤ n := by omega
    have hlt := two_mul_lt_two_pow n h3
    omega
  subst hn2
  have hx4 : x ^ 2 ≤ 2 * 2 := by simpa using hle
  have hxle : x ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ x := by omega
    have h9 : 3 * 3 ≤ x * x := Nat.mul_le_mul h3 h3
    have h4 : x * x ≤ 4 := by simpa [pow_two] using hx4
    omega
  have hx2 : x = 2 := by omega
  subst hx2
  have hz2 : z ^ p = 2 := by
    have h : 2 ^ 2 - 2 = z ^ p := he
    norm_num at h
    exact h.symm
  have hz32 : 32 ≤ z ^ p := by
    have h1 : 2 ≤ z := by omega
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h5
      _ ≤ z ^ p := Nat.pow_le_pow_left h1 p
  omega

/-- Residual H1 of `H3`: the case where `x` is not a perfect `p`-th power.
(The other residual hypothesis, `H2`, handles a prime divisor of `z` outside `x`.) -/
def H1 : Prop :=
  ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∀ a : ℕ, x ≠ a ^ p) →
    x ^ n - n = z ^ p → False

/-- Residual H2 of `H3`: the case where some prime divisor of `z` does not divide `x`. -/
def H2 : Prop :=
  ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ z ∧ ¬ q ∣ x) →
    x ^ n - n = z ^ p → False

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2.H3 := by
  intro h1 h2 x z n p hx hz hn hpp h5 hpn hval
  intro he
  by_cases hbase : ∃ a : ℕ, x = a ^ p
  · exact sub_case_ppow x z n p hx hz hn h5 he hbase
  · have hnoa : ∀ a : ℕ, x ≠ a ^ p := fun a ha => hbase ⟨a, ha⟩
    by_cases hrad : ∃ q : ℕ, q.Prime ∧ q ∣ z ∧ ¬ q ∣ x
    · exact h1 x z n p hx hz hn hpp h5 hpn hval hnoa he
    · have hsub : ∀ q : ℕ, q.Prime → q ∣ z → q ∣ x := by
        intro q hq hqz
        by_contra hqx
        exact hrad ⟨q, hq, hqz, hqx⟩
      by_cases hpw : ∀ a : ℕ, x ≠ a ^ p
      · exact sub_case_rad x z n p hx hz hn hpp.two_le h5 hval hsub he
      · push_neg at hpw
        exact sub_case_ppow x z n p hx hz hn h5 he hpw

end OMA.R_OeisA232616_conjecture_2_R2_H3_R1
