import OMAReductions.R_BealConjecture_beal_conjecture_R1
import Mathlib

/-!
# Odd-prime signatures of Beal: Euler's cubes and the Sophie Germain first case, proved here

Reduction BealConjecture.beal_conjecture.R1.H1.R2 of step BealConjecture.beal_conjecture.R1.H1
(Beal for exponents that are all odd primes).
Credit: @noaholland

Closed inside main, so these are no hypotheses:

* (3,3,3), by Mathlib's fermatLastTheoremThree.
* (p,p,p) in the first case (p divides none of the bases) for every prime p >= 5 such that
  n p + 1 is prime for some n in 2, 4, 8, 10, 14, 16. That covers every prime p from 5 to 193
  (the first prime left out is 197). This is Sophie Germain's theorem (about 1823) with
  Legendre's extension. It is proved below from scratch through a general criterion
  (theorem criterion): the first case holds for p as soon as an auxiliary prime q satisfies
  (A) a sum of three p-th powers vanishes modulo q only if one of them does, and
  (B) p is not a p-th power modulo q.
  The proof uses the Barlow-Abel relations. For q = n p + 1 the nonzero p-th powers modulo q
  are n-th roots of unity, and (A) follows from an explicit Bezout certificate that X ^ n - 1
  and (1 + X) ^ n - 1 have no common root modulo q (Wendt's condition); (B) holds because q
  does not divide n ^ n - 1.

What is left, split by signature:

* H1: (p,p,p), p >= 5, in the second case (p divides a b c), and in the first case for the
  primes that none of the six auxiliary primes reaches (197, 223, 227, ...).
  Fermat's Last Theorem (Wiles, Taylor-Wiles 1995). Known, not in Mathlib.
* H2: (p,p,3), p >= 5, over the integers so that it covers every position of the cube.
  Darmon-Merel 1997, Winding quotients and some variants of Fermat's Last Theorem
  (unconditional since modularity of all elliptic curves over Q, Breuil-Conrad-Diamond-Taylor 2001).
  Known, not in Mathlib.
* H3: (3,3,p), p >= 5, over the integers. Known for every prime p up to 10^9 (Bruin, Dahmen,
  Kraus, Chen-Siksek) and for p = 2 mod 3 (Freitas 2016). Open in general.
* H4: every other odd-prime signature (all exponents distinct, or two equal exponents p >= 5
  with a third prime q >= 5, q different from p). Open.

H2, H3 and H4 are each implied by Beal, and H1 by Fermat, so nothing stronger than the target is
assumed. The difficulty that remains is entirely in H3 and H4.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2

/-- What is left of Fermat's Last Theorem for prime exponents at least five: the second case,
and the first case when n p + 1 is composite for n = 2, 4, 8, 10, 14 and 16. -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    (p ∣ a * b * c ∨ (¬ (2 * p + 1).Prime ∧ ¬ (4 * p + 1).Prime ∧ ¬ (8 * p + 1).Prime ∧
      ¬ (10 * p + 1).Prime ∧ ¬ (14 * p + 1).Prime ∧ ¬ (16 * p + 1).Prime)) →
    a ^ p + b ^ p ≠ c ^ p

/-- Signature (p,p,3) over the integers (Darmon-Merel): a nonzero solution is not primitive. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ p + b ^ p = c ^ 3 → ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b ∧ (q : ℤ) ∣ c

/-- Signature (3,3,p) over the integers: a nonzero solution is not primitive. -/
def H3 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ 3 + b ^ 3 = c ^ p → ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b ∧ (q : ℤ) ∣ c

/-- All remaining odd-prime signatures: not (p,p,p), not a permutation of (p,p,3) or (3,3,p). -/
def H4 : Prop :=
  ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    ¬ (x = y ∧ (z = x ∨ z = 3 ∨ x = 3)) → ¬ (x = z ∧ (y = 3 ∨ x = 3)) →
    ¬ (y = z ∧ (x = 3 ∨ y = 3)) →
    A ^ x + B ^ y = C ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-- The cofactor of y + z in y ^ p + z ^ p, and its residue modulo y + z. -/
lemma cofactor {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

/-- Barlow-Abel relation: if u ^ p + v ^ p + w ^ p = 0 with u, v coprime and p not dividing w,
then u + v is a p-th power and so is the cofactor, which is p * u ^ (p - 1) modulo u + v. -/
lemma barlow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w : ℤ} (huv : IsCoprime u v)
    (h : u ^ p + v ^ p + w ^ p = 0) (hw : ¬ (p : ℤ) ∣ w) :
    ∃ a α : ℤ, u + v = a ^ p ∧ (u + v) ∣ α ^ p - (p : ℤ) * u ^ (p - 1) := by
  obtain ⟨φ, hφ, hdiv⟩ := cofactor hodd u v
  have hprod : (u + v) * φ = (-w) ^ p := by
    rw [Odd.neg_pow hodd, ← hφ]
    linear_combination h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnp : ¬ (p : ℤ) ∣ u + v := by
    intro hd
    have h1 : (p : ℤ) ∣ (-w) ^ p := by
      rw [← hprod]
      exact Dvd.dvd.mul_right hd φ
    exact hw ((dvd_neg).mp (hpZ.dvd_of_dvd_pow h1))
  have hcop : IsCoprime (u + v) φ := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, -⟩
      exact hnp (by rw [h1]; exact dvd_zero _)
    · intro l hl hl1 hl2
      have h3 : l ∣ (p : ℤ) * u ^ (p - 1) := by
        have h4 := dvd_sub hl2 (hl1.trans hdiv)
        rwa [sub_sub_cancel] at h4
      rcases hl.dvd_or_dvd h3 with h4 | h4
      · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp h4
        exact hnp (hassoc.dvd_iff_dvd_left.mp hl1)
      · have hu : l ∣ u := hl.dvd_of_dvd_pow h4
        have hv : l ∣ v := by
          have h5 := dvd_sub hl1 hu
          rwa [add_sub_cancel_left] at h5
        exact hl.not_isUnit (huv.isUnit_of_dvd' hu hv)
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
  obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd hprod
  refine ⟨a, α, ha, ?_⟩
  rw [← hα]
  exact hdiv

/-- Modulo q = 2 p + 1 a p-th power is 0, 1 or -1. -/
lemma pow_trichotomy {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hq : q = 2 * p + 1) (t : ZMod q) :
    t ^ p = 0 ∨ t ^ p = 1 ∨ t ^ p = -1 := by
  by_cases ht : t = 0
  · left
    rw [ht]
    exact zero_pow hp0
  · right
    have h1 : t ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have h2 : q - 1 = p * 2 := by omega
    rw [h2, pow_mul] at h1
    exact sq_eq_one_iff.mp h1

lemma three_ne {q : ℕ} (hq : 3 < q) : (3 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h4 := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Three residues among 0, 1, -1 with sum 0 modulo a prime above 3: one of them is 0. -/
lemma sum_three {q : ℕ} [Fact q.Prime] (h3 : (3 : ZMod q) ≠ 0) {e1 e2 e3 : ZMod q}
    (he1 : e1 = 0 ∨ e1 = 1 ∨ e1 = -1) (he2 : e2 = 0 ∨ e2 = 1 ∨ e2 = -1)
    (he3 : e3 = 0 ∨ e3 = 1 ∨ e3 = -1) (hs : e1 + e2 + e3 = 0) :
    e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
  by_contra hcon
  have n1 : e1 ≠ 0 := fun h0 => hcon (Or.inl h0)
  have n2 : e2 ≠ 0 := fun h0 => hcon (Or.inr (Or.inl h0))
  have n3 : e3 ≠ 0 := fun h0 => hcon (Or.inr (Or.inr h0))
  rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl <;>
    rcases he3 with rfl | rfl | rfl <;>
    first
      | exact absurd rfl n1
      | exact absurd rfl n2
      | exact absurd rfl n3
      | exact h3 (by linear_combination hs)
      | exact h3 (by linear_combination (-1 : ZMod q) * hs)
      | exact h1 (by linear_combination hs)
      | exact h1 (by linear_combination (-1 : ZMod q) * hs)

lemma not_both_zero {q : ℕ} [Fact q.Prime] {x z : ℤ} (h : IsCoprime x z)
    (hx : (x : ZMod q) = 0) (hz : (z : ZMod q) = 0) : False := by
  obtain ⟨u, v, huv⟩ := h
  have hc := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at hc
  rw [hx, hz] at hc
  simp at hc

lemma five_ne {q : ℕ} (hq : 5 < q) : (5 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((5 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h4 := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Sophie Germain's argument for an auxiliary prime q with properties (A) and (B), once q is
known to divide x. -/
lemma core {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hx : (x : ZMod q) = 0) : False := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨a, α, ha, hα⟩ := barlow hp hodd hyz (by linear_combination h) hpx
  obtain ⟨b, -, hb, -⟩ := barlow hp hodd hxz.symm (by linear_combination h) hpy
  obtain ⟨c, -, hc, -⟩ := barlow hp hodd hxy h hpz
  have ha' : (y : ZMod q) + (z : ZMod q) = (a : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) ha
  have hb' : (z : ZMod q) + (x : ZMod q) = (b : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hb
  have hc' : (x : ZMod q) + (y : ZMod q) = (c : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hc
  rw [hx, add_zero] at hb'
  rw [hx, zero_add] at hc'
  have hy0 : (y : ZMod q) ≠ 0 := fun h0 => not_both_zero hxy hx h0
  have hz0 : (z : ZMod q) ≠ 0 := fun h0 => not_both_zero hxz hx h0
  have hsum : (c : ZMod q) ^ p + (b : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [Odd.neg_pow hodd, ← hc', ← hb', ← ha']
    ring
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro t
    apply hy0
    rw [hc', t, zero_pow hp0]
  have hyz0 : (y : ZMod q) + (z : ZMod q) = 0 := by
    rcases hA _ _ _ hsum with t | t | t
    · exact absurd t hc0
    · exfalso
      apply hz0
      rw [hb', t, zero_pow hp0]
    · rw [ha', neg_eq_zero.mp t, zero_pow hp0]
  obtain ⟨k, hk⟩ := hα
  have hk' : (α : ZMod q) ^ p - (p : ZMod q) * (y : ZMod q) ^ (p - 1)
      = ((y : ZMod q) + (z : ZMod q)) * (k : ZMod q) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hk
  rw [hyz0, zero_mul] at hk'
  have hαp : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := sub_eq_zero.mp hk'
  have hd0 : ((c : ZMod q) ^ (p - 1)) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc0)
  have hy1 : (y : ZMod q) ^ (p - 1) = ((c : ZMod q) ^ (p - 1)) ^ p := by
    rw [hc', ← pow_mul, ← pow_mul, mul_comm]
  apply hB ((α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹)
  rw [mul_pow, inv_pow, hαp, hy1]
  exact mul_inv_cancel_right₀ hd0 _

/-- The Sophie Germain criterion: if an auxiliary prime q satisfies (A) and (B), then
x ^ p + y ^ p + z ^ p = 0 with pairwise coprime integers forces p to divide x * y * z. -/
theorem criterion {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hcon
  have hpx : ¬ (p : ℤ) ∣ x := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_right hd y) z)
  have hpy : ¬ (p : ℤ) ∣ y := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd x) z)
  have hpz : ¬ (p : ℤ) ∣ z := fun hd => hcon (Dvd.dvd.mul_left hd (x * y))
  have hc := congrArg (Int.cast : ℤ → ZMod q) h
  push_cast at hc
  rcases hA _ _ _ hc with t | t | t
  · exact core hp hodd hA hB h hxy hyz hxz hpx hpy hpz t
  · exact core hp hodd hA hB (by linear_combination h) hyz hxz.symm hxy.symm hpy hpz hpx t
  · exact core hp hodd hA hB (by linear_combination h) hxz.symm hxy hyz.symm hpz hpx hpy t

/-- Property (A) for q = 2 p + 1. -/
lemma germain_A {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hp3 : 3 ≤ p) (hq : q = 2 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  intro e1 e2 e3 hs
  have h3 : (3 : ZMod q) ≠ 0 := three_ne (by omega)
  rcases sum_three h3 (pow_trichotomy hp0 hq e1) (pow_trichotomy hp0 hq e2)
    (pow_trichotomy hp0 hq e3) hs with t | t | t
  · exact Or.inl ((pow_eq_zero_iff hp0).mp t)
  · exact Or.inr (Or.inl ((pow_eq_zero_iff hp0).mp t))
  · exact Or.inr (Or.inr ((pow_eq_zero_iff hp0).mp t))

/-- Property (B) for q = 2 p + 1. -/
lemma germain_B {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q = 2 * p + 1) :
    ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  intro s hαp
  rcases pow_trichotomy hp.ne_zero hq s with t | t | t
  · rw [t] at hαp
    have h0 : ((p : ℕ) : ZMod q) = 0 := hαp.symm
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd hp.pos h0
    omega
  · rw [t] at hαp
    have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, ← hαp, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd (by omega) h0
    omega
  · rw [t] at hαp
    have h0 : ((p + 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, ← hαp]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd (by omega) h0
    omega

/-- Modulo q = 4 p + 1 a p-th power is 0 or a fourth root of unity. -/
lemma pow_four {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hq : q = 4 * p + 1) (t : ZMod q) :
    t ^ p = 0 ∨ (t ^ p) ^ 4 = 1 := by
  by_cases ht : t = 0
  · left
    rw [ht]
    exact zero_pow hp0
  · right
    have h1 : t ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have h2 : q - 1 = p * 4 := by omega
    rw [h2, pow_mul] at h1
    exact h1

/-- In a field where 3 and 5 are nonzero, three fourth roots of unity never sum to zero. -/
lemma no_three_fourth_roots {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0)
    {E1 E2 E3 : F} (h1 : E1 ^ 4 = 1) (h2 : E2 ^ 4 = 1) (h3' : E3 ^ 4 = 1)
    (hs : E1 + E2 + E3 = 0) : False := by
  have hE3 : E3 = -(E1 + E2) := by linear_combination hs
  have h12 : (E1 + E2) ^ 4 = 1 := by
    have h4 : (E1 + E2) ^ 4 = E3 ^ 4 := by
      rw [hE3]
      ring
    rw [h4, h3']
  have e1 : 4 * (E1 * E2) * (E1 ^ 2 + E2 ^ 2) + 6 * (E1 * E2) ^ 2 + 1 = 0 := by
    linear_combination h12 - h1 - h2
  have e2 : (E1 ^ 2 + E2 ^ 2) ^ 2 - (2 + 2 * (E1 * E2) ^ 2) = 0 := by
    linear_combination h1 + h2
  have hw : (E1 * E2) ^ 4 - 1 = 0 := by
    linear_combination E2 ^ 4 * h1 + h2
  have hT : 20 * (E1 * E2) ^ 2 - 5 = 0 := by
    linear_combination (4 * (E1 * E2) * (E1 ^ 2 + E2 ^ 2) - 6 * (E1 * E2) ^ 2 - 1) * e1
      - 16 * (E1 * E2) ^ 2 * e2 + 4 * hw
  have h375 : (3 : F) * (5 * (5 * 5)) = 0 := by
    linear_combination (20 * (E1 * E2) ^ 2 + 5) * hT - 400 * hw
  rcases mul_eq_zero.mp h375 with t | t
  · exact h3 t
  · rcases mul_eq_zero.mp t with t | t
    · exact h5 t
    · rcases mul_eq_zero.mp t with t | t
      · exact h5 t
      · exact h5 t

/-- Property (A) for q = 4 p + 1. -/
lemma four_A {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hp3 : 3 ≤ p) (hq : q = 4 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  intro e1 e2 e3 hs
  rcases pow_four hp0 hq e1 with t1 | t1
  · exact Or.inl ((pow_eq_zero_iff hp0).mp t1)
  rcases pow_four hp0 hq e2 with t2 | t2
  · exact Or.inr (Or.inl ((pow_eq_zero_iff hp0).mp t2))
  rcases pow_four hp0 hq e3 with t3 | t3
  · exact Or.inr (Or.inr ((pow_eq_zero_iff hp0).mp t3))
  exact (no_three_fourth_roots (three_ne (by omega)) (five_ne (by omega)) t1 t2 t3 hs).elim

/-- Property (B) for q = 4 p + 1: otherwise q would divide 255. -/
lemma four_B {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (hq : q = 4 * p + 1) :
    ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  intro s hs
  obtain ⟨j, hj⟩ := hodd
  have hp2 := hp.two_le
  have hpq : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd hp.pos h0
    omega
  have hq0 : 4 * (p : ZMod q) + 1 = 0 := by
    have h0 : ((4 * p + 1 : ℕ) : ZMod q) = 0 := by
      rw [← hq]
      exact ZMod.natCast_self q
    push_cast at h0
    exact h0
  rcases pow_four hp.ne_zero hq s with t | t
  · rw [t] at hs
    exact hpq hs.symm
  · rw [hs] at t
    have h255 : ((255 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination (4 * (p : ZMod q) - 1) * (16 * (p : ZMod q) ^ 2 + 1) * hq0 - 256 * t
    rw [ZMod.natCast_eq_zero_iff] at h255
    obtain ⟨m, hm⟩ := h255
    have hm1 : m ≤ 19 := by
      by_contra hcon
      have h20 : 20 ≤ m := by omega
      have h5 : q * 20 ≤ q * m := Nat.mul_le_mul_left q h20
      omega
    interval_cases m
    all_goals first
      | omega
      | (have h4 : p = 21 := by omega
         rw [h4] at hp
         norm_num at hp)

/-- In a ^ m + b ^ n = c ^ k with a, b coprime, the base c is coprime to a and to b. -/
lemma coprime_third {a b c m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hab : a.Coprime b) (he : a ^ m + b ^ n = c ^ k) : a.Coprime c ∧ b.Coprime c := by
  have hNo {l : ℕ} (hl : l.Prime) (ha : l ∣ a) (hb : l ∣ b) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, ha, hb⟩) hab
  constructor
  · apply Nat.coprime_of_dvd
    intro l hl ha hc
    have hA : l ∣ a ^ m := dvd_pow ha hm
    have hC : l ∣ a ^ m + b ^ n := by
      rw [he]
      exact dvd_pow hc hk
    have hB := (Nat.dvd_add_right hA).mp hC
    exact hNo hl ha (hl.dvd_of_dvd_pow hB)
  · apply Nat.coprime_of_dvd
    intro l hl hb hc
    have hB : l ∣ b ^ n := dvd_pow hb hn
    have hC : l ∣ a ^ m + b ^ n := by
      rw [he]
      exact dvd_pow hc hk
    have hA := (Nat.dvd_add_left hB).mp hC
    exact hNo hl (hl.dvd_of_dvd_pow hA) hb

/-- First case of Fermat's Last Theorem in natural numbers, from an auxiliary prime q with
properties (A) and (B). -/
theorem flt_first_case {p q a b c : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  intro he
  obtain ⟨hac, hbc⟩ := coprime_third hp.ne_zero hp.ne_zero hp.ne_zero hab he
  have hZ : (a : ℤ) ^ p + (b : ℤ) ^ p + (-(c : ℤ)) ^ p = 0 := by
    have he' : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast he
    rw [Odd.neg_pow hodd]
    linear_combination he'
  have h1 : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have h2 : IsCoprime (b : ℤ) (-(c : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hbc).neg_right
  have h3 : IsCoprime (a : ℤ) (-(c : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hac).neg_right
  have hd := criterion hp hodd hA hB hZ h1 h2 h3
  apply hn
  have hd' : (p : ℤ) ∣ ((a * b * c : ℕ) : ℤ) := by
    push_cast
    have h4 : (a : ℤ) * b * -(c : ℤ) = -((a : ℤ) * b * c) := by ring
    rw [h4] at hd
    exact (dvd_neg).mp hd
  exact Int.natCast_dvd_natCast.mp hd'

/-- Sophie Germain: the first case for p when 2 p + 1 is prime. -/
theorem flt_first_case_two {p a b c : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hq : (2 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (2 * p + 1).Prime := ⟨hq⟩
  exact flt_first_case (q := 2 * p + 1) hp (hp.odd_of_ne_two (by omega))
    (germain_A hp.ne_zero (by omega) rfl) (germain_B hp (by omega) rfl) hab hn

/-- Legendre: the first case for p when 4 p + 1 is prime. -/
theorem flt_first_case_four {p a b c : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hq : (4 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (4 * p + 1).Prime := ⟨hq⟩
  exact flt_first_case (q := 4 * p + 1) hp (hp.odd_of_ne_two (by omega))
    (four_A hp.ne_zero (by omega) rfl) (four_B hp (hp.odd_of_ne_two (by omega)) rfl) hab hn

/-- A prime q for which the prime l vanishes in ZMod q is l itself. -/
lemma prime_of_cast_zero {q l : ℕ} [hq : Fact q.Prime] (hl : l.Prime) (h : (l : ZMod q) = 0) :
    q = l := by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact (Nat.prime_dvd_prime_iff_eq hq.out hl).mp h

/-- Modulo q = n p + 1 a p-th power is 0 or an n-th root of unity. -/
lemma pow_n {p q n : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hq : q = n * p + 1) (t : ZMod q) :
    t ^ p = 0 ∨ (t ^ p) ^ n = 1 := by
  by_cases ht : t = 0
  · left
    rw [ht]
    exact zero_pow hp0
  · right
    have h1 : t ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have h2 : q - 1 = p * n := by
      rw [hq, Nat.add_sub_cancel, Nat.mul_comm]
    rw [h2, pow_mul] at h1
    exact h1

/-- Three n-th roots of unity with sum zero (n even) give a root u of unity with 1 + u a root
of unity as well. -/
lemma roots_reduce {F : Type*} [Field F] {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) {E1 E2 E3 : F}
    (h1 : E1 ^ n = 1) (h2 : E2 ^ n = 1) (h3 : E3 ^ n = 1) (hs : E1 + E2 + E3 = 0) :
    ∃ u : F, u ^ n = 1 ∧ (1 + u) ^ n = 1 := by
  have hE1 : E1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at h1
    exact zero_ne_one h1
  have hinv : E1 * E1⁻¹ = 1 := mul_inv_cancel₀ hE1
  refine ⟨E2 * E1⁻¹, ?_, ?_⟩
  · rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
  · have h4 : 1 + E2 * E1⁻¹ = (-E3) * E1⁻¹ := by
      linear_combination E1⁻¹ * hs - hinv
    rw [h4, mul_pow, inv_pow, h1, hn.neg_pow, h3, inv_one, mul_one]

/-- Property (A) for q = n p + 1 from a certificate that X ^ n - 1 and (1 + X) ^ n - 1 have no
common root modulo q (Wendt's condition). -/
lemma aux_A {p q n : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hn : Even n) (hn0 : n ≠ 0)
    (hq : q = n * p + 1) (hcert : ∀ u : ZMod q, u ^ n = 1 → (1 + u) ^ n = 1 → False) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  intro e1 e2 e3 hs
  rcases pow_n hp0 hq e1 with t1 | t1
  · exact Or.inl ((pow_eq_zero_iff hp0).mp t1)
  rcases pow_n hp0 hq e2 with t2 | t2
  · exact Or.inr (Or.inl ((pow_eq_zero_iff hp0).mp t2))
  rcases pow_n hp0 hq e3 with t3 | t3
  · exact Or.inr (Or.inr ((pow_eq_zero_iff hp0).mp t3))
  obtain ⟨u, hu, h1u⟩ := roots_reduce hn hn0 t1 t2 t3 hs
  exact (hcert u hu h1u).elim

/-- Property (B) for q = n p + 1 from a refutation of n P + 1 = 0 together with P ^ n = 1. -/
lemma aux_B {p q n : ℕ} [Fact q.Prime] (hp : p.Prime) (hn : 0 < n) (hq : q = n * p + 1)
    (hN : ∀ P : ZMod q, (n : ZMod q) * P + 1 = 0 → P ^ n = 1 → False) :
    ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  intro s hs
  have hpq : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd hp.pos h0
    have h5 : p ≤ n * p := Nat.le_mul_of_pos_left p hn
    omega
  have hq0 : (n : ZMod q) * (p : ZMod q) + 1 = 0 := by
    have h0 : ((n * p + 1 : ℕ) : ZMod q) = 0 := by
      rw [← hq]
      exact ZMod.natCast_self q
    push_cast at h0
    exact h0
  rcases pow_n hp.ne_zero hq s with t | t
  · rw [t] at hs
    exact hpq hs.symm
  · rw [hs] at t
    exact hN _ hq0 t

/-- Certificate for n = 8: a common root of X ^ 8 - 1 and (1 + X) ^ 8 - 1 forces
3 * 5 * 17 = 0. -/
lemma cert_8 {F : Type*} [Field F] (u : F) (hu : u ^ 8 = 1) (h1u : (1 + u) ^ 8 = 1) :
    (3 : F) * (5 * (17)) = 0 := by
  linear_combination ((-255) + (-680) * u + (-1804) * u ^ 2 + (-3032) * u ^ 3 + (-2990) * u ^ 4 + (-1720) * u ^ 5 + (-540) * u ^ 6 + (-72) * u ^ 7) * hu
    + ((-85) + 72 * u + (-36) * u ^ 2 + (-8) * u ^ 3 + 30 * u ^ 4 + (-8) * u ^ 5 + (-36) * u ^ 6 + 72 * u ^ 7) * h1u

/-- Property (A) for q = 8 p + 1. -/
lemma A_8 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 8 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_A (n := 8) hp.ne_zero ⟨4, by norm_num⟩ (by norm_num) hq ?_
  intro u hu h1u
  have h := cert_8 u hu h1u
  simp only [mul_eq_zero] at h
  rcases h with t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 5) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 17) (by norm_num) (by exact_mod_cast t)
    omega

/-- Property (B) for q = 8 p + 1: otherwise q would divide 8 ^ 8 - 1. -/
lemma B_8 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 8 * p + 1) : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_B (n := 8) hp (by norm_num) hq ?_
  intro P h1 h2
  push_cast at h1
  have h : (3 : ZMod q) * (3 * (5 * (7 * (13 * (17 * (241)))))) = 0 := by
    linear_combination ((8 * P) ^ 7 + (-1) * (8 * P) ^ 6 + (8 * P) ^ 5 + (-1) * (8 * P) ^ 4 + (8 * P) ^ 3 + (-1) * (8 * P) ^ 2 + (8 * P) ^ 1 + (-1) * (8 * P) ^ 0) * h1
      - 16777216 * h2
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 5) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 7) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 13) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 17) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 241) (by norm_num) (by exact_mod_cast t)
    omega

/-- The first case for p when 8 p + 1 is prime. -/
theorem first_case_8 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (8 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (8 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact flt_first_case (q := 8 * p + 1) hp hodd (A_8 hp hodd h5 rfl) (B_8 hp hodd h5 rfl)
    hab hn

/-- Certificate for n = 10: a common root of X ^ 10 - 1 and (1 + X) ^ 10 - 1 forces
3 * 11 * 31 = 0. -/
lemma cert_10 {F : Type*} [Field F] (u : F) (hu : u ^ 10 = 1) (h1u : (1 + u) ^ 10 = 1) :
    (3 : F) * (11 * (31)) = 0 := by
  linear_combination ((-1023) + (-3410) * u + (-12545) * u ^ 2 + (-29720) * u ^ 3 + (-44210) * u ^ 4 + (-42932) * u ^ 5 + (-27455) * u ^ 6 + (-11210) * u ^ 7 + (-2660) * u ^ 8 + (-280) * u ^ 9) * hu
    + ((-341) + 280 * u + (-140) * u ^ 2 + 10 * u ^ 3 + 55 * u ^ 4 + (-68) * u ^ 5 + 55 * u ^ 6 + 10 * u ^ 7 + (-140) * u ^ 8 + 280 * u ^ 9) * h1u

/-- Property (A) for q = 10 p + 1. -/
lemma A_10 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 10 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_A (n := 10) hp.ne_zero ⟨5, by norm_num⟩ (by norm_num) hq ?_
  intro u hu h1u
  have h := cert_10 u hu h1u
  simp only [mul_eq_zero] at h
  rcases h with t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 11) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 31) (by norm_num) (by exact_mod_cast t)
    omega

/-- Property (B) for q = 10 p + 1: otherwise q would divide 10 ^ 10 - 1. -/
lemma B_10 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 10 * p + 1) : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_B (n := 10) hp (by norm_num) hq ?_
  intro P h1 h2
  push_cast at h1
  have h : (3 : ZMod q) * (3 * (11 * (41 * (271 * (9091))))) = 0 := by
    linear_combination ((10 * P) ^ 9 + (-1) * (10 * P) ^ 8 + (10 * P) ^ 7 + (-1) * (10 * P) ^ 6 + (10 * P) ^ 5 + (-1) * (10 * P) ^ 4 + (10 * P) ^ 3 + (-1) * (10 * P) ^ 2 + (10 * P) ^ 1 + (-1) * (10 * P) ^ 0) * h1
      - 10000000000 * h2
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 11) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 41) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 271) (by norm_num) (by exact_mod_cast t)
    have h6 : p = 27 := by omega
    rw [h6] at hp
    norm_num at hp
  · have h4 := prime_of_cast_zero (q := q) (l := 9091) (by norm_num) (by exact_mod_cast t)
    have h6 : p = 909 := by omega
    rw [h6] at hp
    norm_num at hp

/-- The first case for p when 10 p + 1 is prime. -/
theorem first_case_10 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (10 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (10 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact flt_first_case (q := 10 * p + 1) hp hodd (A_10 hp hodd h5 rfl) (B_10 hp hodd h5 rfl)
    hab hn

/-- Certificate for n = 14: a common root of X ^ 14 - 1 and (1 + X) ^ 14 - 1 forces
2 * 2 * 2 * 3 * 29 * 43 * 127 = 0. -/
lemma cert_14 {F : Type*} [Field F] (u : F) (hu : u ^ 14 = 1) (h1u : (1 + u) ^ 14 = 1) :
    (2 : F) * (2 * (2 * (3 * (29 * (43 * (127)))))) = 0 := by
  linear_combination ((-3800856) + (-17737328) * u + (-100558332) * u ^ 2 + (-372764728) * u ^ 3 + (-933310077) * u ^ 4 + (-1672280029) * u ^ 5 + (-2208042718) * u ^ 6 + (-2174206162) * u ^ 7 + (-1596528808) * u ^ 8 + (-863960342) * u ^ 9 + (-335203750) * u ^ 10 + (-88384625) * u ^ 11 + (-14208075) * u ^ 12 + (-1052450) * u ^ 13) * hu
    + ((-1266952) + 1052450 * u + (-526225) * u ^ 2 + (-21175) * u ^ 3 + 294875 * u ^ 4 + (-197533) * u ^ 5 + (-85330) * u ^ 6 + 233060 * u ^ 7 + (-85330) * u ^ 8 + (-197533) * u ^ 9 + 294875 * u ^ 10 + (-21175) * u ^ 11 + (-526225) * u ^ 12 + 1052450 * u ^ 13) * h1u

/-- Property (A) for q = 14 p + 1. -/
lemma A_14 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 14 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_A (n := 14) hp.ne_zero ⟨7, by norm_num⟩ (by norm_num) hq ?_
  intro u hu h1u
  have h := cert_14 u hu h1u
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 2) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 2) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 2) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 29) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 43) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 127) (by norm_num) (by exact_mod_cast t)
    have h6 : p = 9 := by omega
    rw [h6] at hp
    norm_num at hp

/-- Property (B) for q = 14 p + 1: otherwise q would divide 14 ^ 14 - 1. -/
lemma B_14 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 14 * p + 1) : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_B (n := 14) hp (by norm_num) hq ?_
  intro P h1 h2
  push_cast at h1
  have h : (3 : ZMod q) * (5 * (13 * (7027567 * (8108731)))) = 0 := by
    linear_combination ((14 * P) ^ 13 + (-1) * (14 * P) ^ 12 + (14 * P) ^ 11 + (-1) * (14 * P) ^ 10 + (14 * P) ^ 9 + (-1) * (14 * P) ^ 8 + (14 * P) ^ 7 + (-1) * (14 * P) ^ 6 + (14 * P) ^ 5 + (-1) * (14 * P) ^ 4 + (14 * P) ^ 3 + (-1) * (14 * P) ^ 2 + (14 * P) ^ 1 + (-1) * (14 * P) ^ 0) * h1
      - 11112006825558016 * h2
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 5) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 13) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 7027567) (by norm_num) (by exact_mod_cast t)
    have h6 : p = 501969 := by omega
    rw [h6] at hp
    norm_num at hp
  · have h4 := prime_of_cast_zero (q := q) (l := 8108731) (by norm_num) (by exact_mod_cast t)
    have h6 : p = 579195 := by omega
    rw [h6] at hp
    norm_num at hp

/-- The first case for p when 14 p + 1 is prime. -/
theorem first_case_14 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (14 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (14 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact flt_first_case (q := 14 * p + 1) hp hodd (A_14 hp hodd h5 rfl) (B_14 hp hodd h5 rfl)
    hab hn

/-- Certificate for n = 16: a common root of X ^ 16 - 1 and (1 + X) ^ 16 - 1 forces
3 * 5 * 7 * 17 * 257 = 0. -/
lemma cert_16 {F : Type*} [Field F] (u : F) (hu : u ^ 16 = 1) (h1u : (1 + u) ^ 16 = 1) :
    (3 : F) * (5 * (7 * (17 * (257)))) = 0 := by
  linear_combination ((-458745) + (-2446640) * u + (-16330728) * u ^ 2 + (-71498896) * u ^ 3 + (-215189588) * u ^ 4 + (-472974000) * u ^ 5 + (-784335512) * u ^ 6 + (-998581648) * u ^ 7 + (-983997890) * u ^ 8 + (-750779344) * u ^ 9 + (-440213112) * u ^ 10 + (-194932592) * u ^ 11 + (-63145412) * u ^ 12 + (-14134736) * u ^ 13 + (-1955976) * u ^ 14 + (-126192) * u ^ 15) * hu
    + ((-152915) + 126192 * u + (-63096) * u ^ 2 + 1232 * u ^ 3 + 29700 * u ^ 4 + (-26128) * u ^ 5 + 5304 * u ^ 6 + 13392 * u ^ 7 + (-20270) * u ^ 8 + 13392 * u ^ 9 + 5304 * u ^ 10 + (-26128) * u ^ 11 + 29700 * u ^ 12 + 1232 * u ^ 13 + (-63096) * u ^ 14 + 126192 * u ^ 15) * h1u

/-- Property (A) for q = 16 p + 1. -/
lemma A_16 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 16 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_A (n := 16) hp.ne_zero ⟨8, by norm_num⟩ (by norm_num) hq ?_
  intro u hu h1u
  have h := cert_16 u hu h1u
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 5) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 7) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 17) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 257) (by norm_num) (by exact_mod_cast t)
    omega

/-- Property (B) for q = 16 p + 1: otherwise q would divide 16 ^ 16 - 1. -/
lemma B_16 {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : q = 16 * p + 1) : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  obtain ⟨j, hj⟩ := hodd
  refine aux_B (n := 16) hp (by norm_num) hq ?_
  intro P h1 h2
  push_cast at h1
  have h : (3 : ZMod q) * (5 * (17 * (257 * (641 * (65537 * (6700417)))))) = 0 := by
    linear_combination ((16 * P) ^ 15 + (-1) * (16 * P) ^ 14 + (16 * P) ^ 13 + (-1) * (16 * P) ^ 12 + (16 * P) ^ 11 + (-1) * (16 * P) ^ 10 + (16 * P) ^ 9 + (-1) * (16 * P) ^ 8 + (16 * P) ^ 7 + (-1) * (16 * P) ^ 6 + (16 * P) ^ 5 + (-1) * (16 * P) ^ 4 + (16 * P) ^ 3 + (-1) * (16 * P) ^ 2 + (16 * P) ^ 1 + (-1) * (16 * P) ^ 0) * h1
      - 18446744073709551616 * h2
  simp only [mul_eq_zero] at h
  rcases h with t | t | t | t | t | t | t
  · have h4 := prime_of_cast_zero (q := q) (l := 3) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 5) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 17) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 257) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 641) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 65537) (by norm_num) (by exact_mod_cast t)
    omega
  · have h4 := prime_of_cast_zero (q := q) (l := 6700417) (by norm_num) (by exact_mod_cast t)
    omega

/-- The first case for p when 16 p + 1 is prime. -/
theorem first_case_16 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (16 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (16 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact flt_first_case (q := 16 * p + 1) hp hodd (A_16 hp hodd h5 rfl) (B_16 hp hodd h5 rfl)
    hab hn

lemma five_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra h
  have h4 : p = 4 := by omega
  rw [h4] at hp
  exact absurd hp (by norm_num)

lemma neg_pow_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (a : ℤ) : (-a) ^ p = -(a ^ p) :=
  Odd.neg_pow (hp.odd_of_ne_two (by omega)) a

lemma lift_nat {q A B C : ℕ} (hq : q.Prime) (ha : (q : ℤ) ∣ (A : ℤ)) (hb : (q : ℤ) ∣ (B : ℤ))
    (hc : (q : ℤ) ∣ (C : ℤ)) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C :=
  ⟨q, hq, Int.natCast_dvd_natCast.mp ha, Int.natCast_dvd_natCast.mp hb,
    Int.natCast_dvd_natCast.mp hc⟩

/-- A ^ p + B ^ p = C ^ 3. -/
lemma sig_pp3 (h2 : H2) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ p + B ^ p = C ^ 3) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases h3 : p = 3
  · rw [h3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ p + (B : ℤ) ^ p = (C : ℤ) ^ 3 := by exact_mod_cast heq
    obtain ⟨q, hq, ha, hb, hc⟩ := h2 p (A : ℤ) (B : ℤ) (C : ℤ) hp (five_le_of_prime hp hp2 h3)
      (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB) (Nat.cast_ne_zero.mpr hC) hZ
    exact lift_nat hq ha hb hc

/-- A ^ p + B ^ 3 = C ^ p, read as C ^ p + (-A) ^ p = B ^ 3. -/
lemma sig_p3p (h2 : H2) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ p + B ^ 3 = C ^ p) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases h3 : p = 3
  · rw [h3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ p + (B : ℤ) ^ 3 = (C : ℤ) ^ p := by exact_mod_cast heq
    have hZ' : (C : ℤ) ^ p + (-(A : ℤ)) ^ p = (B : ℤ) ^ 3 := by
      rw [neg_pow_prime hp hp2]
      linear_combination (-1 : ℤ) * hZ
    obtain ⟨q, hq, hc, ha, hb⟩ := h2 p (C : ℤ) (-(A : ℤ)) (B : ℤ) hp
      (five_le_of_prime hp hp2 h3) (Nat.cast_ne_zero.mpr hC)
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hA)) (Nat.cast_ne_zero.mpr hB) hZ'
    exact lift_nat hq ((dvd_neg).mp ha) hb hc

/-- A ^ 3 + B ^ 3 = C ^ p. -/
lemma sig_33p (h3 : H3) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ 3 + B ^ 3 = C ^ p) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases hp3 : p = 3
  · rw [hp3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ 3 + (B : ℤ) ^ 3 = (C : ℤ) ^ p := by exact_mod_cast heq
    obtain ⟨q, hq, ha, hb, hc⟩ := h3 p (A : ℤ) (B : ℤ) (C : ℤ) hp (five_le_of_prime hp hp2 hp3)
      (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB) (Nat.cast_ne_zero.mpr hC) hZ
    exact lift_nat hq ha hb hc

/-- A ^ 3 + B ^ p = C ^ 3, read as C ^ 3 + (-A) ^ 3 = B ^ p. -/
lemma sig_3p3 (h3 : H3) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ 3 + B ^ p = C ^ 3) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases hp3 : p = 3
  · rw [hp3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ 3 + (B : ℤ) ^ p = (C : ℤ) ^ 3 := by exact_mod_cast heq
    have hZ' : (C : ℤ) ^ 3 + (-(A : ℤ)) ^ 3 = (B : ℤ) ^ p := by
      linear_combination (-1 : ℤ) * hZ
    obtain ⟨q, hq, hc, ha, hb⟩ := h3 p (C : ℤ) (-(A : ℤ)) (B : ℤ) hp
      (five_le_of_prime hp hp2 hp3) (Nat.cast_ne_zero.mpr hC)
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hA)) (Nat.cast_ne_zero.mpr hB) hZ'
    exact lift_nat hq ((dvd_neg).mp ha) hb hc


/-- Fermat for a prime p at least five and coprime bases, from H1 and the first case proved
above. -/
theorem fermat_coprime (h1 : H1) {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b) : a ^ p + b ^ p ≠ c ^ p := by
  by_cases hn : p ∣ a * b * c
  · exact h1 p a b c hp h5 ha hb hc hab (Or.inl hn)
  by_cases g2 : (2 * p + 1).Prime
  · exact flt_first_case_two hp (by omega) g2 hab hn
  by_cases g4 : (4 * p + 1).Prime
  · exact flt_first_case_four hp (by omega) g4 hab hn
  by_cases g8 : (8 * p + 1).Prime
  · exact first_case_8 hp h5 g8 hab hn
  by_cases g10 : (10 * p + 1).Prime
  · exact first_case_10 hp h5 g10 hab hn
  by_cases g14 : (14 * p + 1).Prime
  · exact first_case_14 hp h5 g14 hab hn
  by_cases g16 : (16 * p + 1).Prime
  · exact first_case_16 hp h5 g16 hab hn
  exact h1 p a b c hp h5 ha hb hc hab (Or.inr ⟨g2, g4, g8, g10, g14, g16⟩)

/-- A common prime of A and B divides C. -/
lemma common_prime {A B C x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hnc : ¬ A.Coprime B)
    (he : A ^ x + B ^ y = C ^ z) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  obtain ⟨q, hq, qa, qb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hC : q ∣ C ^ z := by
    rw [← he]
    exact Nat.dvd_add (dvd_pow qa hx) (dvd_pow qb hy)
  exact ⟨q, hq, qa, qb, hq.dvd_of_dvd_pow hC⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1.H1 := by
  intro h1 h2 h3 h4 A B C x y z hA hB hC hx hy hz heq
  by_cases c1 : x = y ∧ (z = x ∨ z = 3 ∨ x = 3)
  · obtain ⟨hxy, hc⟩ := c1
    rw [← hxy] at heq
    rcases hc with hzx | hz3 | hx3
    · rw [hzx] at heq
      by_cases hx3 : x = 3
      · rw [hx3] at heq
        exact (fermatLastTheoremThree A B C hA hB hC heq).elim
      · by_cases hab : A.Coprime B
        · exact (fermat_coprime h1 hx.2 (five_le_of_prime hx.2 hx.1 hx3) (Nat.pos_of_ne_zero hA)
            (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC) hab heq).elim
        · exact common_prime hx.2.ne_zero hx.2.ne_zero hab heq
    · rw [hz3] at heq
      exact sig_pp3 h2 hA hB hC hx.2 hx.1 heq
    · rw [hx3] at heq
      exact sig_33p h3 hA hB hC hz.2 hz.1 heq
  by_cases c2 : x = z ∧ (y = 3 ∨ x = 3)
  · obtain ⟨hxz, hc⟩ := c2
    rw [← hxz] at heq
    rcases hc with hy3 | hx3
    · rw [hy3] at heq
      exact sig_p3p h2 hA hB hC hx.2 hx.1 heq
    · rw [hx3] at heq
      exact sig_3p3 h3 hA hB hC hy.2 hy.1 heq
  by_cases c3 : y = z ∧ (x = 3 ∨ y = 3)
  · obtain ⟨hyz, hc⟩ := c3
    rw [← hyz, Nat.add_comm] at heq
    rcases hc with hx3 | hy3
    · rw [hx3] at heq
      obtain ⟨r, hr, hb, ha, hc'⟩ := sig_p3p h2 hB hA hC hy.2 hy.1 heq
      exact ⟨r, hr, ha, hb, hc'⟩
    · rw [hy3] at heq
      obtain ⟨r, hr, hb, ha, hc'⟩ := sig_3p3 h3 hB hA hC hx.2 hx.1 heq
      exact ⟨r, hr, ha, hb, hc'⟩
  exact h4 hA hB hC hx hy hz c1 c2 c3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2
