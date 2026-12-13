import OMAReductions.R_oeis_a000215_R2_H4_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Problem: step oeis-a000215.R2.H4.R3.H1 (x = c * r with r prime, c < r, c at most 100, in
-- Hasler's converse).
-- Credit: @liangzhang44
-- Method: for c < r the test on x - 1 reduces to c * r - 1 dividing 2^c - 1. For each even c the
-- divisors of 2^c - 1 are enumerated from its complete factorization (kernel-checked, primes by
-- Lucas certificates); the 17 pairs that survive are refuted on x + 1 or x^2 + 1.

namespace HaslerSmallCofactor

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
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
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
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

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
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


/-! Arithmetic core (as in oeis-a000215-cube-bound.lean) -/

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

/-! Removing a large prime from the exponent

Let `x = c * r` with `r` prime and `c < r` (so `r` is the largest prime factor of `x`, it occurs
once, and it exceeds the cofactor). The merged reduction `oeis-a000215.R1` proves the case
`c = 4 * s` for the predecessor test (`strip_large_prime`). Here: every `c`, and all three
factors of `x ^ 4 - 1`. -/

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

/-! Small cofactor: divisors of `2 ^ c - 1` of the form `c * r - 1` -/

/-- Modular power by repeated squaring, with fuel `f`. -/
def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | f + 1, a, e => if e = 0 then 1 % q else
      if e % 2 = 1 then a * pm q f (a * a % q) (e / 2) % q else pm q f (a * a % q) (e / 2)

theorem pm_spec (q : ℕ) : ∀ (f a e : ℕ), e < 2 ^ f → pm q f a e = a ^ e % q
  | 0, a, e, h => by
    have h0 : e = 0 := by simpa using h
    subst h0
    simp [pm]
  | f + 1, a, e, h => by
    unfold pm
    by_cases he : e = 0
    · subst he; simp
    · have ih := pm_spec q f (a * a % q) (e / 2) (by rw [pow_succ] at h; omega)
      have h2 : (a * a % q) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
      rw [if_neg he, ih]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho]
        have ea : a ^ e = a * (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
        rw [ea]
        exact ((Nat.mod_modEq _ _).trans h2).mul_left a
      · rw [if_neg ho]
        have ea : a ^ e = (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]
          congr 1; omega
        rw [ea]
        exact h2

/-- A divisor `q` of `x ^ 4 - 1` with `2 ^ x ≢ 1 [MOD q]` refutes Hasler's test for `x`. -/
theorem fail_of_witness (x q f : ℕ) (hq : q ∣ x ^ 4 - 1) (hf : x < 2 ^ f)
    (h : (pm q f 2 x != 1 % q) = true) : ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1) := by
  intro t
  have h1 : 1 ≡ 2 ^ x [MOD q] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (hq.trans t)
  rw [pm_spec q f 2 x hf] at h
  exact (bne_iff_ne.mp h) h1.symm

/-- All products `∏ p ^ i` with `i ≤ e`, for a list of pairs `(p, e)`. -/
def divs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | pe :: t => (List.range (pe.2 + 1)).flatMap (fun i => (divs t).map (fun d => pe.1 ^ i * d))

theorem mem_divs : ∀ (L : List (ℕ × ℕ)), (∀ pe ∈ L, pe.1.Prime) →
    ∀ D, D ∣ (L.map (fun pe => pe.1 ^ pe.2)).prod → D ∈ divs L
  | [], _, D, h => by simpa [divs] using h
  | pe :: t, hL, D, h => by
    rw [List.map_cons, List.prod_cons] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (hL pe (by simp))).mp ha
    have hb' := mem_divs t (fun q hq => hL q (by simp [hq])) b hb
    simp only [divs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, by omega, b, hb', rfl⟩

/-- Kernel check: every `D` in `divs L` with `D ≡ -1 [MOD c]` and `r = (D + 1) / c > c` has `r`
divisible by a proper factor from `ws`, or `r` in the list `ex`. -/
def chk (c : ℕ) (L : List (ℕ × ℕ)) (ws ex : List ℕ) : Bool :=
  (divs L).all (fun D => D % c != c - 1 || decide ((D + 1) / c ≤ c) ||
    ws.any (fun q => (D + 1) / c % q == 0 && decide (1 < q) && decide (q < (D + 1) / c)) ||
    ex.contains ((D + 1) / c))

/-- If the factorisation `L` of `2 ^ c - 1` passes `chk`, then a prime `r > c` with
`c * r - 1 ∣ 2 ^ c - 1` lies in the exceptional list `ex`. -/
theorem core (c : ℕ) (L : List (ℕ × ℕ)) (ws ex : List ℕ) (hc : 0 < c)
    (hL : ∀ pe ∈ L, pe.1.Prime) (hprod : (L.map (fun pe => pe.1 ^ pe.2)).prod = 2 ^ c - 1)
    (hchk : chk c L ws ex = true) (r : ℕ) (hr : r.Prime) (hcr : c < r)
    (h : c * r - 1 ∣ 2 ^ c - 1) : r ∈ ex := by
  have hm := mem_divs L hL _ (hprod ▸ h)
  have hx : c ≤ c * r := Nat.le_mul_of_pos_right c hr.pos
  have h1 := List.all_eq_true.mp hchk _ hm
  have e1 : c * r - 1 + 1 = c * r := by omega
  have e2 : (c * r - 1 + 1) / c = r := by rw [e1]; exact Nat.mul_div_cancel_left r hc
  have e3 : (c * r - 1) % c = c - 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := hr.pos; omega⟩
    have : c * (s + 1) - 1 = c - 1 + c * s := by rw [mul_add, mul_one]; omega
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e2, e3] at h1
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem, ne_eq, not_true_eq_false, false_or] at h1
  rcases h1 with (h1 | ⟨q, -, ⟨hq0, hq1⟩, hq2⟩) | h1
  · omega
  · exfalso
    have := (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero hq0)
    omega
  · exact h1

theorem prime_mem (q : ℕ) (hq : q.Prime) : ∀ L : List (ℕ × ℕ), (∀ pe ∈ L, pe.1.Prime) →
    q ∣ (L.map (fun pe => pe.1 ^ pe.2)).prod → ∃ pe ∈ L, pe.1 = q
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | pe :: t, hL, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨pe, by simp, ((Nat.prime_dvd_prime_iff_eq hq (hL pe (by simp))).mp
        (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨pe', hm, e⟩ := prime_mem q hq t (fun x hx => hL x (by simp [hx])) h
      exact ⟨pe', by simp [hm], e⟩

/-- Lucas primality test with the modular powers computed by `pm` and `Q - 1` factored as `L`. -/
theorem lucas_L (Q a f : ℕ) (L : List (ℕ × ℕ)) (hQ : 1 < Q) (hf : Q - 1 < 2 ^ f)
    (h1 : pm Q f a (Q - 1) = 1) (hL : ∀ pe ∈ L, pe.1.Prime)
    (hprod : (L.map (fun pe => pe.1 ^ pe.2)).prod = Q - 1)
    (hall : L.all (fun pe => pm Q f a ((Q - 1) / pe.1) != 1) = true) : Q.Prime := by
  apply lucas_primality Q (a : ZMod Q)
  · have h := pm_spec Q f a (Q - 1) hf
    rw [h1] at h
    have h2 : ((a ^ (Q - 1) : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← h, Nat.mod_eq_of_lt hQ])
    simpa using h2
  · intro q hq hd hcontra
    obtain ⟨pe, hm, rfl⟩ := prime_mem q hq L hL (hprod ▸ hd)
    have hb := List.all_eq_true.mp hall pe hm
    have hlt : (Q - 1) / pe.1 < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have h := pm_spec Q f a ((Q - 1) / pe.1) hlt
    have h2 : a ^ ((Q - 1) / pe.1) % Q = 1 % Q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hcontra)
    rw [← h, Nat.mod_eq_of_lt hQ] at h2
    simp [h2] at hb

theorem dv_2 (r : ℕ) (hr : r.Prime) (hcr : 2 < r) (h : 2 * r - 1 ∣ 2 ^ 2 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 2 [(3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_2 (r : ℕ) (hr : r.Prime) (hcr : 2 < r) :
    ¬ ((2 * r) ^ 4 - 1 ∣ 2 ^ (2 * r) - 1) := by
  intro t
  have hm := dv_2 r hr hcr (strip_minus 2 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_4 (r : ℕ) (hr : r.Prime) (hcr : 4 < r) (h : 4 * r - 1 ∣ 2 ^ 4 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 4 [(5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_4 (r : ℕ) (hr : r.Prime) (hcr : 4 < r) :
    ¬ ((4 * r) ^ 4 - 1 ∣ 2 ^ (4 * r) - 1) := by
  intro t
  have hm := dv_4 r hr hcr (strip_minus 4 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_6 (r : ℕ) (hr : r.Prime) (hcr : 6 < r) (h : 6 * r - 1 ∣ 2 ^ 6 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 6 [(7, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_6 (r : ℕ) (hr : r.Prime) (hcr : 6 < r) :
    ¬ ((6 * r) ^ 4 - 1 ∣ 2 ^ (6 * r) - 1) := by
  intro t
  have hm := dv_6 r hr hcr (strip_minus 6 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_8 (r : ℕ) (hr : r.Prime) (hcr : 8 < r) (h : 8 * r - 1 ∣ 2 ^ 8 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 8 [(17, 1), (5, 1), (3, 1)]
    [2] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_8 (r : ℕ) (hr : r.Prime) (hcr : 8 < r) :
    ¬ ((8 * r) ^ 4 - 1 ∣ 2 ^ (8 * r) - 1) := by
  intro t
  have hm := dv_8 r hr hcr (strip_minus 8 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_10 (r : ℕ) (hr : r.Prime) (hcr : 10 < r) (h : 10 * r - 1 ∣ 2 ^ 10 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 10 [(31, 1), (11, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_10 (r : ℕ) (hr : r.Prime) (hcr : 10 < r) :
    ¬ ((10 * r) ^ 4 - 1 ∣ 2 ^ (10 * r) - 1) := by
  intro t
  have hm := dv_10 r hr hcr (strip_minus 10 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_12 (r : ℕ) (hr : r.Prime) (hcr : 12 < r) (h : 12 * r - 1 ∣ 2 ^ 12 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 12 [(13, 1), (7, 1), (5, 1), (3, 2)]
    [2] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_12 (r : ℕ) (hr : r.Prime) (hcr : 12 < r) :
    ¬ ((12 * r) ^ 4 - 1 ∣ 2 ^ (12 * r) - 1) := by
  intro t
  have hm := dv_12 r hr hcr (strip_minus 12 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_14 (r : ℕ) (hr : r.Prime) (hcr : 14 < r) (h : 14 * r - 1 ∣ 2 ^ 14 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 14 [(127, 1), (43, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_14 (r : ℕ) (hr : r.Prime) (hcr : 14 < r) :
    ¬ ((14 * r) ^ 4 - 1 ∣ 2 ^ (14 * r) - 1) := by
  intro t
  have hm := dv_14 r hr hcr (strip_minus 14 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_16 (r : ℕ) (hr : r.Prime) (hcr : 16 < r) (h : 16 * r - 1 ∣ 2 ^ 16 - 1) :
    r ∈ ([241] : List ℕ) := by
  refine core 16 [(257, 1), (17, 1), (5, 1), (3, 1)]
    [2] [241] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_16 (r : ℕ) (hr : r.Prime) (hcr : 16 < r) :
    ¬ ((16 * r) ^ 4 - 1 ∣ 2 ^ (16 * r) - 1) := by
  intro t
  have hm := dv_16 r hr hcr (strip_minus 16 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  · exact fail_of_witness (16 * 241) 3857 12 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem dv_18 (r : ℕ) (hr : r.Prime) (hcr : 18 < r) (h : 18 * r - 1 ∣ 2 ^ 18 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 18 [(73, 1), (19, 1), (7, 1), (3, 3)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_18 (r : ℕ) (hr : r.Prime) (hcr : 18 < r) :
    ¬ ((18 * r) ^ 4 - 1 ∣ 2 ^ (18 * r) - 1) := by
  intro t
  have hm := dv_18 r hr hcr (strip_minus 18 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_20 (r : ℕ) (hr : r.Prime) (hcr : 20 < r) (h : 20 * r - 1 ∣ 2 ^ 20 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 20 [(41, 1), (31, 1), (11, 1), (5, 2), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_20 (r : ℕ) (hr : r.Prime) (hcr : 20 < r) :
    ¬ ((20 * r) ^ 4 - 1 ∣ 2 ^ (20 * r) - 1) := by
  intro t
  have hm := dv_20 r hr hcr (strip_minus 20 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_22 (r : ℕ) (hr : r.Prime) (hcr : 22 < r) (h : 22 * r - 1 ∣ 2 ^ 22 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 22 [(683, 1), (89, 1), (23, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_22 (r : ℕ) (hr : r.Prime) (hcr : 22 < r) :
    ¬ ((22 * r) ^ 4 - 1 ∣ 2 ^ (22 * r) - 1) := by
  intro t
  have hm := dv_22 r hr hcr (strip_minus 22 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_24 (r : ℕ) (hr : r.Prime) (hcr : 24 < r) (h : 24 * r - 1 ∣ 2 ^ 24 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 24 [(241, 1), (17, 1), (13, 1), (7, 1), (5, 1), (3, 2)]
    [3, 5] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_24 (r : ℕ) (hr : r.Prime) (hcr : 24 < r) :
    ¬ ((24 * r) ^ 4 - 1 ∣ 2 ^ (24 * r) - 1) := by
  intro t
  have hm := dv_24 r hr hcr (strip_minus 24 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_26 (r : ℕ) (hr : r.Prime) (hcr : 26 < r) (h : 26 * r - 1 ∣ 2 ^ 26 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 26 [(8191, 1), (2731, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_26 (r : ℕ) (hr : r.Prime) (hcr : 26 < r) :
    ¬ ((26 * r) ^ 4 - 1 ∣ 2 ^ (26 * r) - 1) := by
  intro t
  have hm := dv_26 r hr hcr (strip_minus 26 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_28 (r : ℕ) (hr : r.Prime) (hcr : 28 < r) (h : 28 * r - 1 ∣ 2 ^ 28 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 28 [(127, 1), (113, 1), (43, 1), (29, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_28 (r : ℕ) (hr : r.Prime) (hcr : 28 < r) :
    ¬ ((28 * r) ^ 4 - 1 ∣ 2 ^ (28 * r) - 1) := by
  intro t
  have hm := dv_28 r hr hcr (strip_minus 28 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_30 (r : ℕ) (hr : r.Prime) (hcr : 30 < r) (h : 30 * r - 1 ∣ 2 ^ 30 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 30 [(331, 1), (151, 1), (31, 1), (11, 1), (7, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_30 (r : ℕ) (hr : r.Prime) (hcr : 30 < r) :
    ¬ ((30 * r) ^ 4 - 1 ∣ 2 ^ (30 * r) - 1) := by
  intro t
  have hm := dv_30 r hr hcr (strip_minus 30 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_32 (r : ℕ) (hr : r.Prime) (hcr : 32 < r) (h : 32 * r - 1 ∣ 2 ^ 32 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 32 [(65537, 1), (257, 1), (17, 1), (5, 1), (3, 1)]
    [2] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_32 (r : ℕ) (hr : r.Prime) (hcr : 32 < r) :
    ¬ ((32 * r) ^ 4 - 1 ∣ 2 ^ (32 * r) - 1) := by
  intro t
  have hm := dv_32 r hr hcr (strip_minus 32 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_34 (r : ℕ) (hr : r.Prime) (hcr : 34 < r) (h : 34 * r - 1 ∣ 2 ^ 34 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 34 [(131071, 1), (43691, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_34 (r : ℕ) (hr : r.Prime) (hcr : 34 < r) :
    ¬ ((34 * r) ^ 4 - 1 ∣ 2 ^ (34 * r) - 1) := by
  intro t
  have hm := dv_34 r hr hcr (strip_minus 34 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_36 (r : ℕ) (hr : r.Prime) (hcr : 36 < r) (h : 36 * r - 1 ∣ 2 ^ 36 - 1) :
    r ∈ ([71] : List ℕ) := by
  refine core 36 [(109, 1), (73, 1), (37, 1), (19, 1), (13, 1), (7, 1), (5, 1), (3, 3)]
    [2, 3, 11] [71] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_36 (r : ℕ) (hr : r.Prime) (hcr : 36 < r) :
    ¬ ((36 * r) ^ 4 - 1 ∣ 2 ^ (36 * r) - 1) := by
  intro t
  have hm := dv_36 r hr hcr (strip_minus 36 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  · exact fail_of_witness (36 * 71) 6533137 12 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem dv_38 (r : ℕ) (hr : r.Prime) (hcr : 38 < r) (h : 38 * r - 1 ∣ 2 ^ 38 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 38 [(524287, 1), (174763, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_38 (r : ℕ) (hr : r.Prime) (hcr : 38 < r) :
    ¬ ((38 * r) ^ 4 - 1 ∣ 2 ^ (38 * r) - 1) := by
  intro t
  have hm := dv_38 r hr hcr (strip_minus 38 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_40 (r : ℕ) (hr : r.Prime) (hcr : 40 < r) (h : 40 * r - 1 ∣ 2 ^ 40 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 40 [(61681, 1), (41, 1), (31, 1), (17, 1), (11, 1), (5, 2), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_40 (r : ℕ) (hr : r.Prime) (hcr : 40 < r) :
    ¬ ((40 * r) ^ 4 - 1 ∣ 2 ^ (40 * r) - 1) := by
  intro t
  have hm := dv_40 r hr hcr (strip_minus 40 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_42 (r : ℕ) (hr : r.Prime) (hcr : 42 < r) (h : 42 * r - 1 ∣ 2 ^ 42 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 42 [(5419, 1), (337, 1), (127, 1), (43, 1), (7, 2), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_42 (r : ℕ) (hr : r.Prime) (hcr : 42 < r) :
    ¬ ((42 * r) ^ 4 - 1 ∣ 2 ^ (42 * r) - 1) := by
  intro t
  have hm := dv_42 r hr hcr (strip_minus 42 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_44 (r : ℕ) (hr : r.Prime) (hcr : 44 < r) (h : 44 * r - 1 ∣ 2 ^ 44 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 44 [(2113, 1), (683, 1), (397, 1), (89, 1), (23, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_44 (r : ℕ) (hr : r.Prime) (hcr : 44 < r) :
    ¬ ((44 * r) ^ 4 - 1 ∣ 2 ^ (44 * r) - 1) := by
  intro t
  have hm := dv_44 r hr hcr (strip_minus 44 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_46 (r : ℕ) (hr : r.Prime) (hcr : 46 < r) (h : 46 * r - 1 ∣ 2 ^ 46 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 46 [(2796203, 1), (178481, 1), (47, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_46 (r : ℕ) (hr : r.Prime) (hcr : 46 < r) :
    ¬ ((46 * r) ^ 4 - 1 ∣ 2 ^ (46 * r) - 1) := by
  intro t
  have hm := dv_46 r hr hcr (strip_minus 46 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_48 (r : ℕ) (hr : r.Prime) (hcr : 48 < r) (h : 48 * r - 1 ∣ 2 ^ 48 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 48 [(673, 1), (257, 1), (241, 1), (97, 1), (17, 1), (13, 1), (7, 1), (5, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_48 (r : ℕ) (hr : r.Prime) (hcr : 48 < r) :
    ¬ ((48 * r) ^ 4 - 1 ∣ 2 ^ (48 * r) - 1) := by
  intro t
  have hm := dv_48 r hr hcr (strip_minus 48 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_50 (r : ℕ) (hr : r.Prime) (hcr : 50 < r) (h : 50 * r - 1 ∣ 2 ^ 50 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 50 [(4051, 1), (1801, 1), (601, 1), (251, 1), (31, 1), (11, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_50 (r : ℕ) (hr : r.Prime) (hcr : 50 < r) :
    ¬ ((50 * r) ^ 4 - 1 ∣ 2 ^ (50 * r) - 1) := by
  intro t
  have hm := dv_50 r hr hcr (strip_minus 50 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_52 (r : ℕ) (hr : r.Prime) (hcr : 52 < r) (h : 52 * r - 1 ∣ 2 ^ 52 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 52 [(8191, 1), (2731, 1), (1613, 1), (157, 1), (53, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_52 (r : ℕ) (hr : r.Prime) (hcr : 52 < r) :
    ¬ ((52 * r) ^ 4 - 1 ∣ 2 ^ (52 * r) - 1) := by
  intro t
  have hm := dv_52 r hr hcr (strip_minus 52 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_54 (r : ℕ) (hr : r.Prime) (hcr : 54 < r) (h : 54 * r - 1 ∣ 2 ^ 54 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 54 [(262657, 1), (87211, 1), (73, 1), (19, 1), (7, 1), (3, 4)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_54 (r : ℕ) (hr : r.Prime) (hcr : 54 < r) :
    ¬ ((54 * r) ^ 4 - 1 ∣ 2 ^ (54 * r) - 1) := by
  intro t
  have hm := dv_54 r hr hcr (strip_minus 54 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_56 (r : ℕ) (hr : r.Prime) (hcr : 56 < r) (h : 56 * r - 1 ∣ 2 ^ 56 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 56 [(15790321, 1), (127, 1), (113, 1), (43, 1), (29, 1), (17, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_56 (r : ℕ) (hr : r.Prime) (hcr : 56 < r) :
    ¬ ((56 * r) ^ 4 - 1 ∣ 2 ^ (56 * r) - 1) := by
  intro t
  have hm := dv_56 r hr hcr (strip_minus 56 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_58 (r : ℕ) (hr : r.Prime) (hcr : 58 < r) (h : 58 * r - 1 ∣ 2 ^ 58 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 58 [(3033169, 1), (2089, 1), (1103, 1), (233, 1), (59, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_58 (r : ℕ) (hr : r.Prime) (hcr : 58 < r) :
    ¬ ((58 * r) ^ 4 - 1 ∣ 2 ^ (58 * r) - 1) := by
  intro t
  have hm := dv_58 r hr hcr (strip_minus 58 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_60 (r : ℕ) (hr : r.Prime) (hcr : 60 < r) (h : 60 * r - 1 ∣ 2 ^ 60 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 60 [(1321, 1), (331, 1), (151, 1), (61, 1), (41, 1), (31, 1), (13, 1), (11, 1), (7, 1), (5, 2), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_60 (r : ℕ) (hr : r.Prime) (hcr : 60 < r) :
    ¬ ((60 * r) ^ 4 - 1 ∣ 2 ^ (60 * r) - 1) := by
  intro t
  have hm := dv_60 r hr hcr (strip_minus 60 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_L 715827883 5 30 [(331, 1), (151, 1), (31, 1), (11, 1), (7, 1), (3, 1), (2, 1)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem prime_2147483647 : Nat.Prime 2147483647 := by
  refine lucas_L 2147483647 7 31 [(331, 1), (151, 1), (31, 1), (11, 1), (7, 1), (3, 2), (2, 1)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_62 (r : ℕ) (hr : r.Prime) (hcr : 62 < r) (h : 62 * r - 1 ∣ 2 ^ 62 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 62 [(2147483647, 1), (715827883, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_2147483647, ?_⟩
  refine ⟨prime_715827883, ?_⟩
  norm_num

theorem fin_62 (r : ℕ) (hr : r.Prime) (hcr : 62 < r) :
    ¬ ((62 * r) ^ 4 - 1 ∣ 2 ^ (62 * r) - 1) := by
  intro t
  have hm := dv_62 r hr hcr (strip_minus 62 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_64 (r : ℕ) (hr : r.Prime) (hcr : 64 < r) (h : 64 * r - 1 ∣ 2 ^ 64 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 64 [(6700417, 1), (65537, 1), (641, 1), (257, 1), (17, 1), (5, 1), (3, 1)]
    [2] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_64 (r : ℕ) (hr : r.Prime) (hcr : 64 < r) :
    ¬ ((64 * r) ^ 4 - 1 ∣ 2 ^ (64 * r) - 1) := by
  intro t
  have hm := dv_64 r hr hcr (strip_minus 64 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_66 (r : ℕ) (hr : r.Prime) (hcr : 66 < r) (h : 66 * r - 1 ∣ 2 ^ 66 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 66 [(599479, 1), (20857, 1), (683, 1), (89, 1), (67, 1), (23, 1), (7, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_66 (r : ℕ) (hr : r.Prime) (hcr : 66 < r) :
    ¬ ((66 * r) ^ 4 - 1 ∣ 2 ^ (66 * r) - 1) := by
  intro t
  have hm := dv_66 r hr hcr (strip_minus 66 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_68 (r : ℕ) (hr : r.Prime) (hcr : 68 < r) (h : 68 * r - 1 ∣ 2 ^ 68 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 68 [(131071, 1), (43691, 1), (26317, 1), (953, 1), (137, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_68 (r : ℕ) (hr : r.Prime) (hcr : 68 < r) :
    ¬ ((68 * r) ^ 4 - 1 ∣ 2 ^ (68 * r) - 1) := by
  intro t
  have hm := dv_68 r hr hcr (strip_minus 68 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_70 (r : ℕ) (hr : r.Prime) (hcr : 70 < r) (h : 70 * r - 1 ∣ 2 ^ 70 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 70 [(122921, 1), (86171, 1), (281, 1), (127, 1), (71, 1), (43, 1), (31, 1), (11, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_70 (r : ℕ) (hr : r.Prime) (hcr : 70 < r) :
    ¬ ((70 * r) ^ 4 - 1 ∣ 2 ^ (70 * r) - 1) := by
  intro t
  have hm := dv_70 r hr hcr (strip_minus 70 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_72 (r : ℕ) (hr : r.Prime) (hcr : 72 < r) (h : 72 * r - 1 ∣ 2 ^ 72 - 1) :
    r ∈ ([1523, 22943, 568523, 659453, 58995913, 74027839, 8201823209, 24544067641, 389354224813] : List ℕ) := by
  refine core 72 [(38737, 1), (433, 1), (241, 1), (109, 1), (73, 1), (37, 1), (19, 1), (17, 1), (13, 1), (7, 1), (5, 1), (3, 3)]
    [2, 3, 5, 7, 11, 13, 17, 61, 109, 131, 139, 233, 499, 503, 12289] [1523, 22943, 568523, 659453, 58995913, 74027839, 8201823209, 24544067641, 389354224813] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_72 (r : ℕ) (hr : r.Prime) (hcr : 72 < r) :
    ¬ ((72 * r) ^ 4 - 1 ∣ 2 ^ (72 * r) - 1) := by
  intro t
  have hm := dv_72 r hr hcr (strip_minus 72 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fail_of_witness (72 * 1523) 109657 17 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 22943) 1651897 21 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 568523) 40933657 26 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 659453) 2254408895739457 26 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 58995913) 4247705737 32 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 74027839) 5330004409 33 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 8201823209) 590531271049 40 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 24544067641) 1767172870153 41 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (72 * 389354224813) 28033504186537 45 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem prime_25781083 : Nat.Prime 25781083 := by
  refine lucas_L 25781083 5 25 [(116131, 1), (37, 1), (3, 1), (2, 1)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem prime_616318177 : Nat.Prime 616318177 := by
  refine lucas_L 616318177 5 30 [(1039, 1), (167, 1), (37, 1), (3, 1), (2, 5)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_74 (r : ℕ) (hr : r.Prime) (hcr : 74 < r) (h : 74 * r - 1 ∣ 2 ^ 74 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 74 [(616318177, 1), (25781083, 1), (1777, 1), (223, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_616318177, ?_⟩
  refine ⟨prime_25781083, ?_⟩
  norm_num

theorem fin_74 (r : ℕ) (hr : r.Prime) (hcr : 74 < r) :
    ¬ ((74 * r) ^ 4 - 1 ∣ 2 ^ (74 * r) - 1) := by
  intro t
  have hm := dv_74 r hr hcr (strip_minus 74 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_76 (r : ℕ) (hr : r.Prime) (hcr : 76 < r) (h : 76 * r - 1 ∣ 2 ^ 76 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 76 [(525313, 1), (524287, 1), (174763, 1), (457, 1), (229, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_76 (r : ℕ) (hr : r.Prime) (hcr : 76 < r) :
    ¬ ((76 * r) ^ 4 - 1 ∣ 2 ^ (76 * r) - 1) := by
  intro t
  have hm := dv_76 r hr hcr (strip_minus 76 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_22366891 : Nat.Prime 22366891 := by
  refine lucas_L 22366891 3 25 [(2731, 1), (13, 1), (7, 1), (5, 1), (3, 2), (2, 1)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_78 (r : ℕ) (hr : r.Prime) (hcr : 78 < r) (h : 78 * r - 1 ∣ 2 ^ 78 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 78 [(22366891, 1), (121369, 1), (8191, 1), (2731, 1), (79, 1), (7, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_22366891, ?_⟩
  norm_num

theorem fin_78 (r : ℕ) (hr : r.Prime) (hcr : 78 < r) :
    ¬ ((78 * r) ^ 4 - 1 ∣ 2 ^ (78 * r) - 1) := by
  intro t
  have hm := dv_78 r hr hcr (strip_minus 78 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_L 4278255361 23 32 [(65537, 1), (17, 1), (5, 1), (3, 1), (2, 8)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_80 (r : ℕ) (hr : r.Prime) (hcr : 80 < r) (h : 80 * r - 1 ∣ 2 ^ 80 - 1) :
    r ∈ ([1693] : List ℕ) := by
  refine core 80 [(4278255361, 1), (61681, 1), (257, 1), (41, 1), (31, 1), (17, 1), (11, 1), (5, 2), (3, 1)]
    [2, 7] [1693] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_4278255361, ?_⟩
  norm_num

theorem fin_80 (r : ℕ) (hr : r.Prime) (hcr : 80 < r) :
    ¬ ((80 * r) ^ 4 - 1 ∣ 2 ^ (80 * r) - 1) := by
  intro t
  have hm := dv_80 r hr hcr (strip_minus 80 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  · exact fail_of_witness (80 * 1693) 135441 18 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem prime_164511353 : Nat.Prime 164511353 := by
  refine lucas_L 164511353 3 28 [(8501, 1), (59, 1), (41, 1), (2, 3)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem prime_8831418697 : Nat.Prime 8831418697 := by
  refine lucas_L 8831418697 15 34 [(2991673, 1), (41, 1), (3, 2), (2, 3)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_82 (r : ℕ) (hr : r.Prime) (hcr : 82 < r) (h : 82 * r - 1 ∣ 2 ^ 82 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 82 [(8831418697, 1), (164511353, 1), (13367, 1), (83, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_8831418697, ?_⟩
  refine ⟨prime_164511353, ?_⟩
  norm_num

theorem fin_82 (r : ℕ) (hr : r.Prime) (hcr : 82 < r) :
    ¬ ((82 * r) ^ 4 - 1 ∣ 2 ^ (82 * r) - 1) := by
  intro t
  have hm := dv_82 r hr hcr (strip_minus 82 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_84 (r : ℕ) (hr : r.Prime) (hcr : 84 < r) (h : 84 * r - 1 ∣ 2 ^ 84 - 1) :
    r ∈ ([193, 2221, 8196173] : List ℕ) := by
  refine core 84 [(14449, 1), (5419, 1), (1429, 1), (337, 1), (127, 1), (113, 1), (43, 1), (29, 1), (13, 1), (7, 2), (5, 1), (3, 2)]
    [2, 3, 5, 7, 17, 23, 347, 1009, 2621, 9151, 12577, 33521, 269413, 281719] [193, 2221, 8196173] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_84 (r : ℕ) (hr : r.Prime) (hcr : 84 < r) :
    ¬ ((84 * r) ^ 4 - 1 ∣ 2 ^ (84 * r) - 1) := by
  intro t
  have hm := dv_84 r hr hcr (strip_minus 84 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact fail_of_witness (84 * 193) 16213 14 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (84 * 2221) 186565 18 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t
  · exact fail_of_witness (84 * 8196173) 688478533 30 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_L 2932031007403 3 42 [(5419, 1), (337, 1), (127, 1), (43, 1), (7, 2), (3, 1), (2, 1)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_86 (r : ℕ) (hr : r.Prime) (hcr : 86 < r) (h : 86 * r - 1 ∣ 2 ^ 86 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 86 [(2932031007403, 1), (2099863, 1), (9719, 1), (431, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_2932031007403, ?_⟩
  norm_num

theorem fin_86 (r : ℕ) (hr : r.Prime) (hcr : 86 < r) :
    ¬ ((86 * r) ^ 4 - 1 ∣ 2 ^ (86 * r) - 1) := by
  intro t
  have hm := dv_86 r hr hcr (strip_minus 86 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_2931542417 : Nat.Prime 2931542417 := by
  refine lucas_L 2931542417 3 32 [(8707, 1), (1913, 1), (11, 1), (2, 4)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_88 (r : ℕ) (hr : r.Prime) (hcr : 88 < r) (h : 88 * r - 1 ∣ 2 ^ 88 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 88 [(2931542417, 1), (2113, 1), (683, 1), (397, 1), (353, 1), (89, 1), (23, 1), (17, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_2931542417, ?_⟩
  norm_num

theorem fin_88 (r : ℕ) (hr : r.Prime) (hcr : 88 < r) :
    ¬ ((88 * r) ^ 4 - 1 ∣ 2 ^ (88 * r) - 1) := by
  intro t
  have hm := dv_88 r hr hcr (strip_minus 88 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_90 (r : ℕ) (hr : r.Prime) (hcr : 90 < r) (h : 90 * r - 1 ∣ 2 ^ 90 - 1) :
    r ∈ ([1678133] : List ℕ) := by
  refine core 90 [(18837001, 1), (23311, 1), (631, 1), (331, 1), (151, 1), (73, 1), (31, 1), (19, 1), (11, 1), (7, 1), (3, 3)]
    [2, 3, 5, 7, 23, 53, 59, 37847] [1678133] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_90 (r : ℕ) (hr : r.Prime) (hcr : 90 < r) :
    ¬ ((90 * r) ^ 4 - 1 ∣ 2 ^ (90 * r) - 1) := by
  intro t
  have hm := dv_90 r hr hcr (strip_minus 90 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  · exact fail_of_witness (90 * 1678133) 151031971 28 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) t

theorem dv_92 (r : ℕ) (hr : r.Prime) (hcr : 92 < r) (h : 92 * r - 1 ∣ 2 ^ 92 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 92 [(2796203, 1), (178481, 1), (30269, 1), (1657, 1), (1013, 1), (277, 1), (47, 1), (5, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_92 (r : ℕ) (hr : r.Prime) (hcr : 92 < r) :
    ¬ ((92 * r) ^ 4 - 1 ∣ 2 ^ (92 * r) - 1) := by
  intro t
  have hm := dv_92 r hr hcr (strip_minus 92 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_L 165768537521 3 38 [(15271, 1), (2887, 1), (47, 1), (5, 1), (2, 4)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_94 (r : ℕ) (hr : r.Prime) (hcr : 94 < r) (h : 94 * r - 1 ∣ 2 ^ 94 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 94 [(165768537521, 1), (13264529, 1), (4513, 1), (2351, 1), (283, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_165768537521, ?_⟩
  norm_num

theorem fin_94 (r : ℕ) (hr : r.Prime) (hcr : 94 < r) :
    ¬ ((94 * r) ^ 4 - 1 ∣ 2 ^ (94 * r) - 1) := by
  intro t
  have hm := dv_94 r hr hcr (strip_minus 94 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_22253377 : Nat.Prime 22253377 := by
  refine lucas_L 22253377 5 25 [(115903, 1), (3, 1), (2, 6)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_96 (r : ℕ) (hr : r.Prime) (hcr : 96 < r) (h : 96 * r - 1 ∣ 2 ^ 96 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 96 [(22253377, 1), (65537, 1), (673, 1), (257, 1), (241, 1), (193, 1), (97, 1), (17, 1), (13, 1), (7, 1), (5, 1), (3, 2)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_22253377, ?_⟩
  norm_num

theorem fin_96 (r : ℕ) (hr : r.Prime) (hcr : 96 < r) :
    ¬ ((96 * r) ^ 4 - 1 ∣ 2 ^ (96 * r) - 1) := by
  intro t
  have hm := dv_96 r hr hcr (strip_minus 96 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_L 4363953127297 5 42 [(5419, 1), (337, 1), (127, 1), (7, 2), (3, 1), (2, 7)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem prime_4432676798593 : Nat.Prime 4432676798593 := by
  refine lucas_L 4432676798593 5 43 [(5419, 1), (337, 1), (43, 1), (7, 2), (3, 2), (2, 7)]
    (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_98 (r : ℕ) (hr : r.Prime) (hcr : 98 < r) (h : 98 * r - 1 ∣ 2 ^ 98 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 98 [(4432676798593, 1), (4363953127297, 1), (127, 1), (43, 1), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨prime_4432676798593, ?_⟩
  refine ⟨prime_4363953127297, ?_⟩
  norm_num

theorem fin_98 (r : ℕ) (hr : r.Prime) (hcr : 98 < r) :
    ¬ ((98 * r) ^ 4 - 1 ∣ 2 ^ (98 * r) - 1) := by
  intro t
  have hm := dv_98 r hr hcr (strip_minus 98 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

theorem dv_100 (r : ℕ) (hr : r.Prime) (hcr : 100 < r) (h : 100 * r - 1 ∣ 2 ^ 100 - 1) :
    r ∈ ([] : List ℕ) := by
  refine core 100 [(268501, 1), (8101, 1), (4051, 1), (1801, 1), (601, 1), (251, 1), (101, 1), (41, 1), (31, 1), (11, 1), (5, 3), (3, 1)]
    [] [] (by norm_num) ?_ (by decide +kernel) (by decide +kernel) r hr hcr h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem fin_100 (r : ℕ) (hr : r.Prime) (hcr : 100 < r) :
    ¬ ((100 * r) ^ 4 - 1 ∣ 2 ^ (100 * r) - 1) := by
  intro t
  have hm := dv_100 r hr hcr (strip_minus 100 r (by norm_num) hr hcr
    ((Nat.sub_one_dvd_pow_sub_one _ 4).trans t))
  simp at hm

/-- For odd `x` the number `x ^ 4 - 1` is even, while `2 ^ x - 1` is odd. -/
theorem odd_fail (x : ℕ) (hx : x % 2 = 1) : ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1) := by
  intro t
  have h2 : 2 ∣ x ^ 4 - 1 := by
    have : x ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hx]
    omega
  have h3 := h2.trans t
  have h4 : 2 ^ x % 2 = 0 := by
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    rw [pow_succ]; omega
  have h5 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  omega

/-- **Small cofactor, every `c`.** If `x = c * r` with `r` prime, `c < r` and `c ≤ 100`, then
`x` fails the test `x ^ 4 - 1 ∣ 2 ^ x - 1`. -/
theorem small_cofactor_all (c r : ℕ) (hc0 : 0 < c) (hcN : c ≤ 100) (hr : r.Prime)
    (hcr : c < r) : ¬ ((c * r) ^ 4 - 1 ∣ 2 ^ (c * r) - 1) := by
  by_cases hodd : c % 2 = 1
  · rcases hr.eq_two_or_odd with h2 | h2
    · have h1 : c = 1 := by omega
      subst h1 h2
      decide
    · exact odd_fail _ (by rw [Nat.mul_mod, hodd, h2])
  have hcs : c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10 ∨ c = 12 ∨ c = 14 ∨ c = 16 ∨ c = 18 ∨ c = 20 ∨ c = 22 ∨ c = 24 ∨ c = 26 ∨ c = 28 ∨ c = 30 ∨ c = 32 ∨ c = 34 ∨ c = 36 ∨ c = 38 ∨ c = 40 ∨ c = 42 ∨ c = 44 ∨ c = 46 ∨ c = 48 ∨ c = 50 ∨ c = 52 ∨ c = 54 ∨ c = 56 ∨ c = 58 ∨ c = 60 ∨ c = 62 ∨ c = 64 ∨ c = 66 ∨ c = 68 ∨ c = 70 ∨ c = 72 ∨ c = 74 ∨ c = 76 ∨ c = 78 ∨ c = 80 ∨ c = 82 ∨ c = 84 ∨ c = 86 ∨ c = 88 ∨ c = 90 ∨ c = 92 ∨ c = 94 ∨ c = 96 ∨ c = 98 ∨ c = 100 := by omega
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin_2 r hr hcr
  · exact fin_4 r hr hcr
  · exact fin_6 r hr hcr
  · exact fin_8 r hr hcr
  · exact fin_10 r hr hcr
  · exact fin_12 r hr hcr
  · exact fin_14 r hr hcr
  · exact fin_16 r hr hcr
  · exact fin_18 r hr hcr
  · exact fin_20 r hr hcr
  · exact fin_22 r hr hcr
  · exact fin_24 r hr hcr
  · exact fin_26 r hr hcr
  · exact fin_28 r hr hcr
  · exact fin_30 r hr hcr
  · exact fin_32 r hr hcr
  · exact fin_34 r hr hcr
  · exact fin_36 r hr hcr
  · exact fin_38 r hr hcr
  · exact fin_40 r hr hcr
  · exact fin_42 r hr hcr
  · exact fin_44 r hr hcr
  · exact fin_46 r hr hcr
  · exact fin_48 r hr hcr
  · exact fin_50 r hr hcr
  · exact fin_52 r hr hcr
  · exact fin_54 r hr hcr
  · exact fin_56 r hr hcr
  · exact fin_58 r hr hcr
  · exact fin_60 r hr hcr
  · exact fin_62 r hr hcr
  · exact fin_64 r hr hcr
  · exact fin_66 r hr hcr
  · exact fin_68 r hr hcr
  · exact fin_70 r hr hcr
  · exact fin_72 r hr hcr
  · exact fin_74 r hr hcr
  · exact fin_76 r hr hcr
  · exact fin_78 r hr hcr
  · exact fin_80 r hr hcr
  · exact fin_82 r hr hcr
  · exact fin_84 r hr hcr
  · exact fin_86 r hr hcr
  · exact fin_88 r hr hcr
  · exact fin_90 r hr hcr
  · exact fin_92 r hr hcr
  · exact fin_94 r hr hcr
  · exact fin_96 r hr hcr
  · exact fin_98 r hr hcr
  · exact fin_100 r hr hcr

/-- **Small cofactor.** If `x = c * r` with `r` prime, `c < r`, `4 ∣ c` and `c ≤ 100`, then `x`
fails the test `x ^ 4 - 1 ∣ 2 ^ x - 1`. -/
theorem small_cofactor (c r : ℕ) (_hc4 : 4 ∣ c) (hc0 : 0 < c) (hcN : c ≤ 100) (hr : r.Prime)
    (hcr : c < r) : ¬ ((c * r) ^ 4 - 1 ∣ 2 ^ (c * r) - 1) :=
  small_cofactor_all c r hc0 hcN hr hcr

end HaslerSmallCofactor

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R3.H1 := by
  intro c r hc0 hcN hr hcr
  exact HaslerSmallCofactor.small_cofactor_all c r hc0 hcN hr hcr
