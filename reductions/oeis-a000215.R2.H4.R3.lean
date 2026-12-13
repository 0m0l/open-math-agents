import OMAReductions.R_oeis_a000215_R2

-- Reduction oeis-a000215.R2.H4.R3 of step oeis-a000215.R2.H4 (Hasler's converse).
-- Credit: @liangzhang44
-- The split is by a prime factor r of x that exceeds its cofactor c, x = c * r.
-- The merged reductions strip r from the exponent of the x - 1 test only (strip_large_prime, by
-- @thepigeonslastflight building on @DavidHallgren). Proved here, for all three factors of x^4 - 1:
--   strip_minus           c < r:  x - 1 divides 2^c - 1 (every c);
--   plus_prime_or_dvd     c < r:  x + 1 divides 2^c - 1 or is prime;
--   sq_prime_or_dvd       c^2 < r:  x^2 + 1 divides 2^c - 1 or is prime;
--   sq_prime_or_dvd_wide  c = 4 s, s^2 < 4 r:  the same in a wider range, because divisors of
--                         x^2 + 1 are 1 modulo 4 r;
--   odd_cofactor          c = 4 s, s odd, c < r, s^2 < 4 r:  (x - 1) * (x^2 + 1) divides 2^c - 1
--                         (the prime case of x^2 + 1 is refuted with symbol_obstruction of R2).
-- So for 4 | c and c^2 < 64 r the test on 2^x - 1 becomes a test on 2^c - 1: finitely many r
-- for each c.
--   H1: cofactor at most 100 (finite, by the complete factorizations of 2^c - 1);
--   H2: cofactor c = 4 s above 100 with s^2 < 4 r, with the conclusions above as hypotheses;
--   H3: every other x, with the conclusions for c < r as hypotheses.

namespace OMA.R_oeis_a000215_R2_H4_R3

/-- Cofactor at most 100: x = c * r with r prime and c < r never passes the test. -/
def H1 : Prop := ∀ c r : ℕ, 0 < c → c ≤ 100 → r.Prime → c < r →
    ¬ ((c * r) ^ 4 - 1 ∣ 2 ^ (c * r) - 1)

/-- Dominant prime: x = 4 * s * r with r prime, s ^ 2 < 4 * r and cofactor 4 * s above 100.
    The three factors of x ^ 4 - 1 are then absorbed by 2 ^ (4 * s) - 1 or prime. -/
def H2 : Prop := ∀ s r : ℕ, 25 < s → r.Prime → s ^ 2 < 4 * r →
    4 * s * r - 1 ∣ 2 ^ (4 * s) - 1 →
    (4 * s * r + 1 ∣ 2 ^ (4 * s) - 1 ∨ (4 * s * r + 1).Prime) →
    ((4 * s * r) ^ 2 + 1 ∣ 2 ^ (4 * s) - 1 ∨ ((4 * s * r) ^ 2 + 1).Prime) →
    (s % 2 = 1 → (4 * s * r - 1) * ((4 * s * r) ^ 2 + 1) ∣ 2 ^ (4 * s) - 1) →
    ¬ ((4 * s * r) ^ 4 - 1 ∣ 2 ^ (4 * s * r) - 1)

/-- Everything else: whenever a prime r exceeds its cofactor c in x = c * r, then 100 < c and
    64 * r ≤ c ^ 2, and the tests on x - 1 and x + 1 are already reduced to 2 ^ c - 1. -/
def H3 : Prop := ∀ x : ℕ, 4 < x → 4 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
      x ≠ 4 * p ^ k ∧ (x = 8 * p ^ k → p = 3 ∧ k % 4 = 3) ∧
      x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p^a < r → x = 4*p^a*r → p = 3 ∧ 1 < a ∧ 5 ∣ x-1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36*11^k ∧ x ≠ 36*71^k) →
    (x % 8 = 4 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (x % 8 = 4 → ∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∀ c r : ℕ, r.Prime → c < r → x = c * r →
      100 < c ∧ 64 * r ≤ c ^ 2 ∧ x - 1 ∣ 2 ^ c - 1 ∧ (x + 1 ∣ 2 ^ c - 1 ∨ (x + 1).Prime)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)


theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩


-- ### Arithmetic core (as in oeis-a000215-cube-bound.lean)

/-- Shape of a factorisation `q * b = P * M - 1` with `q ≡ 1 [MOD P]`. -/
theorem minus_shape {P M q b : ℕ} (hP : 0 < P) (hq : 1 < q) (hd : P ∣ q - 1)
    (h : q * b + 1 = P * M) :
    ∃ α β : ℕ, 0 < α ∧ 0 < β ∧ q = P * α + 1 ∧ b + 1 = P * β ∧ (P * α + 1) * β = M + α := by
  obtain ⟨α, hα⟩ := hd
  have hqα : q = P * α + 1 := by omega
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with rfl | h0
    · simp at hα; omega
    · exact h0
  subst hqα
  have hsum : P * M = P * (α * b) + (b + 1) := by rw [← h]; ring
  have hdb : P ∣ b + 1 :=
    (Nat.dvd_add_right (dvd_mul_right P (α * b))).mp (hsum ▸ dvd_mul_right P M)
  obtain ⟨β, hβ⟩ := hdb
  have hβ0 : 0 < β := by
    rcases Nat.eq_zero_or_pos β with rfl | h0
    · simp at hβ
    · exact h0
  refine ⟨α, β, hα0, hβ0, rfl, hβ, ?_⟩
  have e : (P * α + 1) * (b + 1) = (P * α + 1) * b + 1 + P * α := by ring
  rw [h, hβ] at e
  apply Nat.eq_of_mul_eq_mul_left hP
  calc P * ((P * α + 1) * β) = (P * α + 1) * (P * β) := by ring
    _ = P * M + P * α := e
    _ = P * (M + α) := by ring

/-- In a factorisation `q * b = P * M - 1` with `q ≡ 1 [MOD P]`, the cofactor `M` is at least `P`. -/
theorem minus_le {P M q b : ℕ} (hP : 0 < P) (hq : 1 < q) (hd : P ∣ q - 1)
    (h : q * b + 1 = P * M) : P ≤ M := by
  obtain ⟨α, β, hα, hβ, -, -, e⟩ := minus_shape hP hq hd h
  have h1 : P * α ≤ P * α * β := Nat.le_mul_of_pos_right _ hβ
  have h2 : P ≤ P * α := Nat.le_mul_of_pos_right _ hα
  nlinarith [e, h1, h2]

/-- Cube bound for `x - 1`: if `q * b = P * M - 1`, `q ≡ 1 [MOD P]` and `P ∣ M`, then
`P ^ 3 ≤ P * M`, unless `P * M = (q - 1) ^ 2` (and then `b = q - 2`). -/
theorem minus_cube {P M q b : ℕ} (hP : 0 < P) (hPM : P ∣ M) (hq : 1 < q) (hd : P ∣ q - 1)
    (h : q * b + 1 = P * M) :
    P ^ 3 ≤ P * M ∨ (q = b + 2 ∧ (q - 1) ^ 2 = P * M) := by
  obtain ⟨α, β, hα, hβ, hqα, hbβ, e⟩ := minus_shape hP hq hd h
  obtain ⟨M', rfl⟩ := hPM
  have hmod : β ≡ α [MOD P] := by
    have h1 : (P * α + 1) * β ≡ β [MOD P] := by
      have : (P * α + 1) * β = β + P * (α * β) := by ring
      unfold Nat.ModEq
      rw [this, Nat.add_mul_mod_self_left]
    have h2 : P * M' + α ≡ α [MOD P] := by
      unfold Nat.ModEq
      exact Nat.mul_add_mod P M' α
    exact h1.symm.trans (e ▸ h2)
  rcases lt_trichotomy α β with hlt | heq | hgt
  · left
    have hdiff : P ∣ β - α := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    have hge : P ≤ β - α := Nat.le_of_dvd (by omega) hdiff
    have hβP : α + P ≤ β := by omega
    have h1 : P * P ≤ P * α * β := by
      calc P * P ≤ P * β := Nat.mul_le_mul_left _ (by omega)
        _ ≤ P * β * α := Nat.le_mul_of_pos_right _ hα
        _ = P * α * β := by ring
    have hM : P * P ≤ P * M' := by nlinarith [e, h1, hβP]
    calc P ^ 3 = P * (P * P) := by ring
      _ ≤ P * (P * M') := Nat.mul_le_mul_left _ hM
  · right
    subst heq
    have hM : P * M' = P * α * α := by nlinarith [e]
    refine ⟨by omega, ?_⟩
    rw [hqα, Nat.add_sub_cancel, hM]; ring
  · left
    have hdiff : P ∣ α - β := (Nat.modEq_iff_dvd' hgt.le).mp hmod
    have hge : P ≤ α - β := Nat.le_of_dvd (by omega) hdiff
    obtain ⟨c, rfl⟩ : ∃ c, α = β + P + c := ⟨α - β - P, by omega⟩
    obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    have hM : (P' + 1) * (P' + 1) ≤ (P' + 1) * M' := by nlinarith [e]
    calc (P' + 1) ^ 3 = (P' + 1) * ((P' + 1) * (P' + 1)) := by ring
      _ ≤ (P' + 1) * ((P' + 1) * M') := Nat.mul_le_mul_left _ hM

/-- Shape of a factorisation `q * b = P * M + 1` with `q ≡ 1 [MOD P]` and both factors proper. -/
theorem plus_shape {P M q b : ℕ} (hP : 0 < P) (hq : 1 < q) (hb : 1 < b) (hd : P ∣ q - 1)
    (h : q * b = P * M + 1) :
    ∃ α β : ℕ, 0 < α ∧ 0 < β ∧ P * α * β + α + β = M := by
  obtain ⟨α, hα⟩ := hd
  have hqα : q = P * α + 1 := by omega
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with rfl | h0
    · simp at hα; omega
    · exact h0
  subst hqα
  have hsum : P * M = P * (α * b) + (b - 1) := by
    have : (P * α + 1) * b = P * (α * b) + (b - 1) + 1 := by
      have : b = b - 1 + 1 := by omega
      nlinarith [this]
    omega
  have hdb : P ∣ b - 1 :=
    (Nat.dvd_add_right (dvd_mul_right P (α * b))).mp (hsum ▸ dvd_mul_right P M)
  obtain ⟨β, hβ⟩ := hdb
  have hβ0 : 0 < β := by
    rcases Nat.eq_zero_or_pos β with rfl | h0
    · simp at hβ; omega
    · exact h0
  have hbβ : b = P * β + 1 := by omega
  subst hbβ
  refine ⟨α, β, hα0, hβ0, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hP
  nlinarith [h]

/-- In a factorisation `q * b = P * M + 1` with `q ≡ 1 [MOD P]`, the cofactor `M` is at least `P`. -/
theorem plus_le {P M q b : ℕ} (hP : 0 < P) (hq : 1 < q) (hb : 1 < b) (hd : P ∣ q - 1)
    (h : q * b = P * M + 1) : P ≤ M := by
  obtain ⟨α, β, hα, hβ, e⟩ := plus_shape hP hq hb hd h
  have h1 : P ≤ P * α := Nat.le_mul_of_pos_right _ hα
  have h2 : P * α ≤ P * α * β := Nat.le_mul_of_pos_right _ hβ
  omega

/-- Cube bound for `x + 1` and `x ^ 2 + 1`: if `q * b = P * M + 1` with both factors proper,
`q ≡ 1 [MOD P]` and `P ∣ M`, then `P ^ 3 ≤ P * M`. -/
theorem plus_cube {P M q b : ℕ} (hP : 0 < P) (hPM : P ∣ M) (hq : 1 < q) (hb : 1 < b)
    (hd : P ∣ q - 1) (h : q * b = P * M + 1) : P ^ 3 ≤ P * M := by
  obtain ⟨α, β, hα, hβ, e⟩ := plus_shape hP hq hb hd h
  have hdvd : P ∣ α + β := by
    have h1 : P ∣ P * α * β + (α + β) := by rw [← add_assoc, e]; exact hPM
    exact (Nat.dvd_add_right (Dvd.intro _ (by ring : P * (α * β) = P * α * β))).mp h1
  have hge : P ≤ α + β := Nat.le_of_dvd (by omega) hdvd
  have hprod : α + β ≤ α * β + 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, α = a + 1 := ⟨α - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, β = c + 1 := ⟨β - 1, by omega⟩
    nlinarith [Nat.zero_le (a * c)]
  have hM : P * P ≤ M := by
    have h3 : P * (α + β) ≤ P * (α * β + 1) := Nat.mul_le_mul_left _ hprod
    have h4 : P * P ≤ P * (α + β) := Nat.mul_le_mul_left _ hge
    nlinarith [e, h3, h4, hge]
  calc P ^ 3 = P * (P * P) := by ring
    _ ≤ P * M := Nat.mul_le_mul_left _ hM

-- ### Removing a large prime from the exponent
--
-- Let `x = c * r` with `r` prime and `c < r` (so `r` is the largest prime factor of `x`, it occurs
-- once, and it exceeds the cofactor). The merged reduction `oeis-a000215.R1` proves the case
-- `c = 4 * s` for the predecessor test (`strip_large_prime`). Here: every `c`, and all three
-- factors of `x ^ 4 - 1`.

/-- No factorisation `w * d = c * r - 1` with `w ≡ 1 [MOD r]`, `1 < w` and `c < r`. -/
theorem no_minus {r c w d : ℕ} (hr : 0 < r) (hw : 1 < w) (hd : r ∣ w - 1) (hcr : c < r)
    (h : w * d + 1 = r * c) : False := by
  obtain ⟨α, β, hα, hβ, -, -, e⟩ := minus_shape hr hw hd h
  have e' : r * α * β + β = c + α := by rw [← e]; ring
  have h1 : r * α ≤ r * α * β := Nat.le_mul_of_pos_right _ hβ
  have h2 : r ≤ r * α := Nat.le_mul_of_pos_right _ hα
  by_cases hαβ : α ≤ β
  · omega
  · obtain ⟨a, rfl⟩ : ∃ a, α = a + 2 := ⟨α - 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    nlinarith [e', h1, Nat.zero_le (s * a), hβ]

/-- No factorisation `w * d = c * r + 1` with `w ≡ 1 [MOD r]`, both factors proper, `c < r`. -/
theorem no_plus {r c w d : ℕ} (hr : 0 < r) (hw : 1 < w) (hd1 : 1 < d) (hd : r ∣ w - 1)
    (hcr : c < r) (h : w * d = r * c + 1) : False := by
  have := plus_le hr hw hd1 hd h
  omega

/-- Split `v` into its part inside `2 ^ c - 1` and a part congruent to `1` modulo `r`. -/
theorem split_one (c r v : ℕ) (hc : 0 < c) (hr : r.Prime) (hn : ¬ r ∣ v)
    (h : v ∣ 2 ^ (c * r) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ c - 1 ∧ w ≡ 1 [MOD r] ∧ d = v.gcd (2 ^ c - 1) := by
  have h' : v ∣ 2 ^ (c * r ^ (0 + 1)) - 1 := by rw [zero_add, pow_one]; exact h
  obtain ⟨w, d, h1, h2, h3, h4⟩ := split_test c r 0 1 v hc hr hn h'
  rw [pow_zero, mul_one] at h2 h4
  rw [zero_add, pow_one] at h3
  exact ⟨w, d, h1, h2, h3, h4⟩

/-- **Predecessor.** If `x = c * r` with `r` prime, `c < r`, and `x - 1 ∣ 2 ^ x - 1`, then
already `x - 1 ∣ 2 ^ c - 1`. -/
theorem strip_minus (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c < r)
    (test : c * r - 1 ∣ 2 ^ (c * r) - 1) : c * r - 1 ∣ 2 ^ c - 1 := by
  have hx : 0 < c * r := Nat.mul_pos hc hr.pos
  have hn : ¬ r ∣ c * r - 1 := by
    intro hd
    have h1 : r ∣ c * r - (c * r - 1) := Nat.dvd_sub (dvd_mul_left r c) hd
    rw [Nat.sub_sub_self hx] at h1
    exact hr.not_dvd_one h1
  obtain ⟨w, d, hwd, hd, hw, -⟩ := split_one c r _ hc hr hn test
  rcases Nat.lt_trichotomy w 1 with hw0 | hw1 | hw2
  · have : w = 0 := by omega
    subst this
    rw [zero_mul] at hwd
    have h2 : 2 ≤ c * r := le_trans hr.two_le (Nat.le_mul_of_pos_left r hc)
    omega
  · subst hw1
    rw [one_mul] at hwd
    rw [hwd]; exact hd
  · exfalso
    have hdvd : r ∣ w - 1 := (Nat.modEq_iff_dvd' hw2.le).mp hw.symm
    exact no_minus (d := d) hr.pos hw2 hdvd hcr (by rw [← hwd, mul_comm r c]; omega)

/-- **Successor.** If `x = c * r` with `r` prime, `c < r`, and `x + 1 ∣ 2 ^ x - 1`, then
`x + 1 ∣ 2 ^ c - 1` or `x + 1` is coprime to `2 ^ c - 1`. -/
theorem strip_plus (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c < r)
    (test : c * r + 1 ∣ 2 ^ (c * r) - 1) :
    c * r + 1 ∣ 2 ^ c - 1 ∨ Nat.Coprime (c * r + 1) (2 ^ c - 1) := by
  have hn : ¬ r ∣ c * r + 1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left r c)).mp hd)
  obtain ⟨w, d, hwd, hd, hw, hg⟩ := split_one c r _ hc hr hn test
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_mul] at hwd; omega
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hwd; omega
  by_cases hw1 : w = 1
  · left; subst hw1; rw [one_mul] at hwd; rw [hwd]; exact hd
  by_cases hd1 : d = 1
  · right; rw [Nat.Coprime, ← hg, hd1]
  exfalso
  have hw2 : 1 < w := by omega
  have hdvd : r ∣ w - 1 := (Nat.modEq_iff_dvd' hw2.le).mp hw.symm
  exact no_plus (d := d) hr.pos hw2 (by omega) hdvd hcr (by rw [← hwd, mul_comm r c])

/-- **Square plus one.** If `x = c * r` with `r` prime, `c ^ 2 < r`, and
`x ^ 2 + 1 ∣ 2 ^ x - 1`, then `x ^ 2 + 1 ∣ 2 ^ c - 1` or `x ^ 2 + 1` is coprime to `2 ^ c - 1`. -/
theorem strip_sq (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c ^ 2 < r)
    (test : (c * r) ^ 2 + 1 ∣ 2 ^ (c * r) - 1) :
    (c * r) ^ 2 + 1 ∣ 2 ^ c - 1 ∨ Nat.Coprime ((c * r) ^ 2 + 1) (2 ^ c - 1) := by
  have hn : ¬ r ∣ (c * r) ^ 2 + 1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_right
      (dvd_pow (dvd_mul_left r c) (by norm_num))).mp hd)
  obtain ⟨w, d, hwd, hd, hw, hg⟩ := split_one c r _ hc hr hn test
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_mul] at hwd; omega
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hwd; omega
  by_cases hw1 : w = 1
  · left; subst hw1; rw [one_mul] at hwd; rw [hwd]; exact hd
  by_cases hd1 : d = 1
  · right; rw [Nat.Coprime, ← hg, hd1]
  exfalso
  have hw2 : 1 < w := by omega
  have hdvd : r ∣ w - 1 := (Nat.modEq_iff_dvd' hw2.le).mp hw.symm
  have h : w * d = r * (c ^ 2 * r) + 1 := by rw [← hwd]; ring
  have h3 := plus_cube hr.pos (dvd_mul_left r (c ^ 2)) hw2 (by omega) hdvd h
  have hr0 := hr.pos
  have h4 : r * r * r ≤ r * r * c ^ 2 := by nlinarith [h3]
  have h5 : r ≤ c ^ 2 := Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos hr0 hr0)
  omega

/-- **All three at once.** If `x = c * r` with `r` prime and `c ^ 2 < r` passes Hasler's test,
then `x - 1` divides `2 ^ c - 1`, and each of `x + 1`, `x ^ 2 + 1` either divides `2 ^ c - 1` or
is coprime to it. -/
theorem large_prime (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c ^ 2 < r)
    (test : (c * r) ^ 4 - 1 ∣ 2 ^ (c * r) - 1) :
    c * r - 1 ∣ 2 ^ c - 1 ∧
    (c * r + 1 ∣ 2 ^ c - 1 ∨ Nat.Coprime (c * r + 1) (2 ^ c - 1)) ∧
    ((c * r) ^ 2 + 1 ∣ 2 ^ c - 1 ∨ Nat.Coprime ((c * r) ^ 2 + 1) (2 ^ c - 1)) := by
  have hx : 0 < c * r := Nat.mul_pos hc hr.pos
  have hlt : c < r := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) c) hcr
  have f1 : c * r - 1 ∣ (c * r) ^ 4 - 1 := Nat.sub_one_dvd_pow_sub_one _ 4
  have f2 : c * r + 1 ∣ (c * r) ^ 4 - 1 := by
    obtain ⟨y, hy⟩ : ∃ y, c * r = y + 1 := ⟨c * r - 1, by omega⟩
    rw [hy]
    exact ⟨y * ((y + 1) ^ 2 + 1), Nat.sub_eq_of_eq_add (by ring)⟩
  have f3 : (c * r) ^ 2 + 1 ∣ (c * r) ^ 4 - 1 := by
    obtain ⟨y, hy⟩ : ∃ y, (c * r) ^ 2 = y + 1 :=
      ⟨(c * r) ^ 2 - 1, by have := Nat.pow_pos (n := 2) hx; omega⟩
    have h4 : (c * r) ^ 4 = (y + 1) ^ 2 := by rw [← hy]; ring
    rw [h4, hy]
    exact ⟨y, Nat.sub_eq_of_eq_add (by ring)⟩
  exact ⟨strip_minus c r hc hr hlt (f1.trans test), strip_plus c r hc hr hlt (f2.trans test),
    strip_sq c r hc hr hcr (f3.trans test)⟩

-- ### Prime or absorbed
--
-- The coprime alternative of `strip_plus` and `strip_sq` forces primality: every divisor is then
-- congruent to `1` modulo `r`, and two such proper factors are too large.

/-- If `N ∣ 2 ^ (c * r) - 1` is coprime to `2 ^ c - 1`, every divisor of `N` is `1` modulo `r`. -/
theorem dvd_modEq_one (c r N v : ℕ) (hc : 0 < c) (hr : r.Prime) (hn : ¬ r ∣ N)
    (test : N ∣ 2 ^ (c * r) - 1) (cop : Nat.Coprime N (2 ^ c - 1)) (hv : v ∣ N) :
    v ≡ 1 [MOD r] := by
  have hnv : ¬ r ∣ v := fun h => hn (h.trans hv)
  obtain ⟨w, d, hwd, -, hw, hg⟩ := split_one c r v hc hr hnv (hv.trans test)
  have hd1 : d = 1 := by
    rw [hg]; exact Nat.Coprime.coprime_dvd_left hv cop
  rw [hwd, hd1, mul_one]; exact hw

/-- **Successor, sharpened.** `x + 1` divides `2 ^ c - 1` or is prime. -/
theorem plus_prime_or_dvd (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c < r)
    (test : c * r + 1 ∣ 2 ^ (c * r) - 1) :
    c * r + 1 ∣ 2 ^ c - 1 ∨ (c * r + 1).Prime := by
  rcases strip_plus c r hc hr hcr test with h | cop
  · exact Or.inl h
  right
  have hn : ¬ r ∣ c * r + 1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left r c)).mp hd)
  have hx : 0 < c * r := Nat.mul_pos hc hr.pos
  have hN : c * r + 1 ≠ 1 := by omega
  by_contra hnp
  have hq := Nat.minFac_prime hN
  obtain ⟨b, hb⟩ := Nat.minFac_dvd (c * r + 1)
  have hb1 : 1 < b := by
    rcases Nat.lt_trichotomy b 1 with h0 | h1 | h2
    · have : b = 0 := by omega
      subst this; omega
    · subst h1; rw [mul_one] at hb; exact (hnp (hb ▸ hq)).elim
    · exact h2
  have hmod := dvd_modEq_one c r _ _ hc hr hn test cop (Nat.minFac_dvd (c * r + 1))
  have hdvd : r ∣ Nat.minFac (c * r + 1) - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm
  exact no_plus (d := b) hr.pos hq.one_lt hb1 hdvd hcr (by rw [← hb, mul_comm r c])

/-- **Square plus one, sharpened.** `x ^ 2 + 1` divides `2 ^ c - 1` or is prime. -/
theorem sq_prime_or_dvd (c r : ℕ) (hc : 0 < c) (hr : r.Prime) (hcr : c ^ 2 < r)
    (test : (c * r) ^ 2 + 1 ∣ 2 ^ (c * r) - 1) :
    (c * r) ^ 2 + 1 ∣ 2 ^ c - 1 ∨ ((c * r) ^ 2 + 1).Prime := by
  rcases strip_sq c r hc hr hcr test with h | cop
  · exact Or.inl h
  right
  have hn : ¬ r ∣ (c * r) ^ 2 + 1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_right
      (dvd_pow (dvd_mul_left r c) (by norm_num))).mp hd)
  have hx : 0 < (c * r) ^ 2 := Nat.pow_pos (Nat.mul_pos hc hr.pos)
  have hN : (c * r) ^ 2 + 1 ≠ 1 := by omega
  by_contra hnp
  have hq := Nat.minFac_prime hN
  obtain ⟨b, hb⟩ := Nat.minFac_dvd ((c * r) ^ 2 + 1)
  have hb1 : 1 < b := by
    rcases Nat.lt_trichotomy b 1 with h0 | h1 | h2
    · have : b = 0 := by omega
      subst this; omega
    · subst h1; rw [mul_one] at hb; exact (hnp (hb ▸ hq)).elim
    · exact h2
  have hmod := dvd_modEq_one c r _ _ hc hr hn test cop (Nat.minFac_dvd ((c * r) ^ 2 + 1))
  have hdvd : r ∣ Nat.minFac ((c * r) ^ 2 + 1) - 1 :=
    (Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm
  have h : Nat.minFac ((c * r) ^ 2 + 1) * b = r * (c ^ 2 * r) + 1 := by rw [← hb]; ring
  have h3 := plus_cube hr.pos (dvd_mul_left r (c ^ 2)) hq.one_lt hb1 hdvd h
  have hr0 := hr.pos
  have h4 : r * r * r ≤ r * r * c ^ 2 := by nlinarith [h3]
  have h5 : r ≤ c ^ 2 := Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos hr0 hr0)
  omega

-- ### The prime case when `x ≡ 4 [MOD 8]`

/-- If `x ≡ 4 [MOD 8]` and `x ^ 2 + 1` is prime, then `x ^ 2 + 1` does not divide `2 ^ x - 1`:
`x + 1` is a non-residue, `(x + 1) ^ 2 ≡ 2 * x`, and `x ^ 4 ≡ 1`. -/
theorem prime_sq_fails (x : ℕ) (hx : x % 8 = 4) (hp : (x ^ 2 + 1).Prime) :
    ¬ x ^ 2 + 1 ∣ 2 ^ x - 1 := by
  intro hdiv
  obtain ⟨k, rfl⟩ : ∃ k, x = 4 * (2 * k + 1) := ⟨x / 8, by omega⟩
  generalize ht : 2 * k + 1 = t at *
  have : Fact ((4 * t) ^ 2 + 1).Prime := ⟨hp⟩
  have h2 : (2 : ZMod ((4 * t) ^ 2 + 1)) ^ (4 * t) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hxx : ((4 * t : ℕ) : ZMod ((4 * t) ^ 2 + 1)) ^ 2 = -1 := by
    have h : (((4 * t) ^ 2 + 1 : ℕ) : ZMod ((4 * t) ^ 2 + 1)) = 0 := ZMod.natCast_self _
    push_cast at h ⊢
    linear_combination h
  have hj := OMA.R_oeis_a000215_R2.symbol_obstruction (4 * t) hx
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hj
  have he := legendreSym.eq_pow ((4 * t) ^ 2 + 1) ((4 * t + 1 : ℕ) : ℤ)
  rw [hj] at he
  have hhalf : ((4 * t) ^ 2 + 1) / 2 = 2 * (4 * t ^ 2) := by
    have : (4 * t) ^ 2 + 1 = 2 * (2 * (4 * t ^ 2)) + 1 := by ring
    omega
  rw [hhalf, pow_mul] at he
  have hsq : ((((4 * t + 1 : ℕ) : ℤ) : ZMod ((4 * t) ^ 2 + 1))) ^ 2
      = 2 * ((4 * t : ℕ) : ZMod ((4 * t) ^ 2 + 1)) := by
    push_cast at hxx ⊢
    linear_combination hxx
  have hx4 : ((4 * t : ℕ) : ZMod ((4 * t) ^ 2 + 1)) ^ (4 * t ^ 2) = 1 := by
    rw [show 4 * t ^ 2 = 2 * (2 * t ^ 2) by ring, pow_mul, hxx, pow_mul]; norm_num
  have h24 : (2 : ZMod ((4 * t) ^ 2 + 1)) ^ (4 * t ^ 2) = 1 := by
    rw [show 4 * t ^ 2 = 4 * t * t by ring, pow_mul, h2, one_pow]
  have hpow : (2 * ((4 * t : ℕ) : ZMod ((4 * t) ^ 2 + 1))) ^ (4 * t ^ 2) = 1 := by
    rw [mul_pow (2 : ZMod ((4 * t) ^ 2 + 1)), hx4, h24, mul_one]
  rw [hsq, hpow] at he
  have two : (2 : ZMod ((4 * t) ^ 2 + 1)) = 0 := by
    push_cast at he
    linear_combination -he
  have hd : (4 * t) ^ 2 + 1 ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using two)
  have hle := Nat.le_of_dvd (by norm_num) hd
  have ht1 : 1 ≤ t := by omega
  nlinarith [hle, ht1]

-- ### Wider range for `x ^ 2 + 1` when `4 ∣ x`
--
-- Divisors of `y ^ 2 + 1` with `y` even are `1` modulo `4`, so the modulus `r` improves to `4 * r`
-- and the range `c ^ 2 < r` to `c ^ 2 < 64 * r` (with `c = 4 * s`: `s ^ 2 < 4 * r`).

theorem sq_add_one_dvd (x : ℕ) (hx : 0 < x) : x ^ 2 + 1 ∣ x ^ 4 - 1 := by
  obtain ⟨y, hy⟩ : ∃ y, x ^ 2 = y + 1 := ⟨x ^ 2 - 1, by have := Nat.pow_pos (n := 2) hx; omega⟩
  have h4 : x ^ 4 = (y + 1) ^ 2 := by rw [← hy]; ring
  rw [h4, hy]
  exact ⟨y, Nat.sub_eq_of_eq_add (by ring)⟩

/-- Every divisor of `y ^ 2 + 1` with `y` even is `1` modulo `4`. -/
theorem dvd_sq_add_one_mod_four (y v : ℕ) (hy : Even y) (hv : v ∣ y ^ 2 + 1) : v % 4 = 1 := by
  induction v using Nat.recOnMul with
  | zero => simp at hv
  | one => rfl
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h2
      · subst h2
        obtain ⟨k, rfl⟩ := hy
        have e : (k + k) ^ 2 + 1 = 2 * (2 * k ^ 2) + 1 := by ring
        omega
      · exact h2
    have hsq : ((y : ℕ) : ZMod q) ^ 2 = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hv
      push_cast at h
      linear_combination h
    have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
    omega
  | mul a b ia ib =>
    have ha := ia ((dvd_mul_right a b).trans hv)
    have hb := ib ((dvd_mul_left b a).trans hv)
    rw [Nat.mul_mod, ha, hb]

/-- No proper factorisation `w * d = (4 * s * r) ^ 2 + 1` with `w ≡ 1 [MOD r]` when `s ^ 2 < 4 * r`. -/
theorem no_sq_split {s r w d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hsr : s ^ 2 < 4 * r)
    (hw : 1 < w) (hd : 1 < d) (hwr : r ∣ w - 1) (h : w * d = (4 * s * r) ^ 2 + 1) : False := by
  have hev : Even (4 * s * r) := ⟨2 * s * r, by ring⟩
  have hw4 : w % 4 = 1 := dvd_sq_add_one_mod_four _ w hev ⟨d, h.symm⟩
  have h4 : 4 ∣ w - 1 := (Nat.modEq_iff_dvd' hw.le).mp (by unfold Nat.ModEq; omega)
  have cop2 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have cop : Nat.Coprime 4 r := Nat.Coprime.pow_left 2 cop2
  have h4r : 4 * r ∣ w - 1 := cop.mul_dvd_of_dvd_of_dvd h4 hwr
  have h' : w * d = 4 * r * (4 * r * s ^ 2) + 1 := by rw [h]; ring
  have h3 := plus_cube (by have := hr.pos; omega) (dvd_mul_right (4 * r) (s ^ 2)) hw hd h4r h'
  have hr0 := hr.pos
  have h5 : (4 * r) * (4 * r) * (4 * r) ≤ (4 * r) * (4 * r) * s ^ 2 := by nlinarith [h3]
  have h6 : 4 * r ≤ s ^ 2 := Nat.le_of_mul_le_mul_left h5 (by positivity)
  omega

/-- **Square plus one, wide range.** Let `x = 4 * s * r` with `r` an odd prime and
`s ^ 2 < 4 * r`. If `x ^ 2 + 1 ∣ 2 ^ x - 1`, then `x ^ 2 + 1` divides `2 ^ (4 * s) - 1` or is prime. -/
theorem sq_prime_or_dvd_wide (s r : ℕ) (hs : 0 < s) (hr : r.Prime) (hr2 : r ≠ 2)
    (hsr : s ^ 2 < 4 * r) (test : (4 * s * r) ^ 2 + 1 ∣ 2 ^ (4 * s * r) - 1) :
    (4 * s * r) ^ 2 + 1 ∣ 2 ^ (4 * s) - 1 ∨ ((4 * s * r) ^ 2 + 1).Prime := by
  have hc : 0 < 4 * s := by omega
  have hn : ¬ r ∣ (4 * s * r) ^ 2 + 1 := by
    intro hd
    exact hr.not_dvd_one ((Nat.dvd_add_right
      (dvd_pow (dvd_mul_left r (4 * s)) (by norm_num))).mp hd)
  have hx : 0 < (4 * s * r) ^ 2 := Nat.pow_pos (Nat.mul_pos hc hr.pos)
  obtain ⟨w, d, hwd, hd, hw, hg⟩ := split_one (4 * s) r _ hc hr hn test
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_mul] at hwd; omega
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hwd; omega
  by_cases hw1 : w = 1
  · left; subst hw1; rw [one_mul] at hwd; rw [hwd]; exact hd
  by_cases hd1 : d = 1
  swap
  · exfalso
    have hw2 : 1 < w := by omega
    exact no_sq_split hr hr2 hsr hw2 (by omega)
      ((Nat.modEq_iff_dvd' hw2.le).mp hw.symm) hwd.symm
  right
  have cop : Nat.Coprime ((4 * s * r) ^ 2 + 1) (2 ^ (4 * s) - 1) := by
    rw [Nat.Coprime, ← hg, hd1]
  have hN : (4 * s * r) ^ 2 + 1 ≠ 1 := by omega
  by_contra hnp
  have hq := Nat.minFac_prime hN
  obtain ⟨b, hb⟩ := Nat.minFac_dvd ((4 * s * r) ^ 2 + 1)
  have hb1 : 1 < b := by
    rcases Nat.lt_trichotomy b 1 with h0 | h1 | h2
    · have : b = 0 := by omega
      subst this; omega
    · subst h1; rw [mul_one] at hb; exact (hnp (hb ▸ hq)).elim
    · exact h2
  have hmod := dvd_modEq_one (4 * s) r _ _ hc hr hn test cop
    (Nat.minFac_dvd ((4 * s * r) ^ 2 + 1))
  exact no_sq_split hr hr2 hsr hq.one_lt hb1
    ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm) hb.symm

-- ### Odd cofactor: both `x - 1` and `x ^ 2 + 1` are absorbed

/-- **Odd cofactor.** Let `x = 4 * s * r` with `s` odd, `r` prime, `4 * s < r` and
`s ^ 2 < 4 * r`. If `x` passes Hasler's test, then `(x - 1) * (x ^ 2 + 1)` divides
`2 ^ (4 * s) - 1`. -/
theorem odd_cofactor (s r : ℕ) (hs : Odd s) (hr : r.Prime) (hlt : 4 * s < r)
    (hsr : s ^ 2 < 4 * r) (test : (4 * s * r) ^ 4 - 1 ∣ 2 ^ (4 * s * r) - 1) :
    (4 * s * r - 1) * ((4 * s * r) ^ 2 + 1) ∣ 2 ^ (4 * s) - 1 := by
  have hs0 := hs.pos
  have hc : 0 < 4 * s := by omega
  have hx : 0 < 4 * s * r := Nat.mul_pos hc hr.pos
  have h1 := strip_minus (4 * s) r hc hr hlt ((Nat.sub_one_dvd_pow_sub_one _ 4).trans test)
  have hr2 : r ≠ 2 := by omega
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hx8 : (4 * s * r) % 8 = 4 := by
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := hrodd
    have : 4 * (2 * a + 1) * (2 * b + 1) = 8 * (2 * a * b + a + b) + 4 := by ring
    omega
  have h3 : (4 * s * r) ^ 2 + 1 ∣ 2 ^ (4 * s) - 1 := by
    rcases sq_prime_or_dvd_wide s r hs0 hr hr2 hsr ((sq_add_one_dvd _ hx).trans test) with h | hp
    · exact h
    · exact (prime_sq_fails _ hx8 hp ((sq_add_one_dvd _ hx).trans test)).elim
  have cop : Nat.Coprime (4 * s * r - 1) ((4 * s * r) ^ 2 + 1) := by
    obtain ⟨y, hy⟩ : ∃ y, 4 * s * r = y + 1 := ⟨4 * s * r - 1, by omega⟩
    rw [hy, Nat.add_sub_cancel]
    apply Nat.coprime_of_dvd
    intro q hq hqy hqs
    have e : (y + 1) ^ 2 + 1 = y * (y + 2) + 2 := by ring
    rw [e] at hqs
    have hq2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hqy _)).mp hqs
    have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    subst this
    omega
  exact cop.mul_dvd_of_dvd_of_dvd h1 h3

theorem succ_dvd (x : ℕ) (hx : 0 < x) : x + 1 ∣ x ^ 4 - 1 := by
  obtain ⟨y, hy⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [hy]
  exact ⟨y * ((y + 1) ^ 2 + 1), Nat.sub_eq_of_eq_add (by ring)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R2.H4 := by
  intro h1 h2 h3 x hx h4 hnp hpow hA hB hC hD hE hF test
  by_cases hfam : ∃ c r : ℕ, r.Prime ∧ c < r ∧ x = c * r ∧ (c ≤ 100 ∨ c ^ 2 < 64 * r)
  · obtain ⟨c, r, hr, hcr, rfl, hsmall⟩ := hfam
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hx
      · exact h
    by_cases hc100 : c ≤ 100
    · exact h1 c r hc hc100 hr hcr test
    · have hsq : c ^ 2 < 64 * r := by
        rcases hsmall with h | h
        · exact absurd h hc100
        · exact h
      have hr2 : r ≠ 2 := by omega
      have h4c : 4 ∣ c := by
        have cop2 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
        have cop : Nat.Coprime (2 ^ 2) r := Nat.Coprime.pow_left 2 cop2
        exact cop.dvd_of_dvd_mul_right h4
      obtain ⟨s, rfl⟩ := h4c
      have hs : 0 < s := by omega
      have hxp : 0 < 4 * s * r := by omega
      have hsr : s ^ 2 < 4 * r := by
        have e : (4 * s) ^ 2 = 16 * s ^ 2 := by ring
        omega
      have g1 := strip_minus (4 * s) r hc hr hcr ((Nat.sub_one_dvd_pow_sub_one _ 4).trans test)
      have g2 := plus_prime_or_dvd (4 * s) r hc hr hcr ((succ_dvd _ hxp).trans test)
      have g3 := sq_prime_or_dvd_wide s r hs hr hr2 hsr ((sq_add_one_dvd _ hxp).trans test)
      exact h2 s r (by omega) hr hsr g1 g2 g3
        (fun hodd => odd_cofactor s r (Nat.odd_iff.mpr hodd) hr hcr hsr test) test
  · refine h3 x hx h4 hnp hpow hA hB hC hD hE hF ?_ test
    intro c r hr hcr hxe
    subst hxe
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hx
      · exact h
    have hxp : 0 < c * r := by omega
    have hc100 : 100 < c := by
      by_contra h
      exact hfam ⟨c, r, hr, hcr, rfl, Or.inl (by omega)⟩
    have hrle : 64 * r ≤ c ^ 2 := by
      by_contra h
      exact hfam ⟨c, r, hr, hcr, rfl, Or.inr (by omega)⟩
    exact ⟨hc100, hrle,
      strip_minus c r hc hr hcr ((Nat.sub_one_dvd_pow_sub_one _ 4).trans test),
      plus_prime_or_dvd c r hc hr hcr ((succ_dvd _ hxp).trans test)⟩

end OMA.R_oeis_a000215_R2_H4_R3
