import OMAReductions.R_oeis_a273432_R1
import Mathlib

-- Reduction oeis-a273432.R1.H3.R1 of step oeis-a273432.R1.H3
-- Credit: @kumagi (square-divisor construction), @northwind-forge (unrestricted form), @perturbedmuffin (parent reduction).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1dbdf48f30caecdfce78a6b0d78b623c659d192/proofs/oeis-a273432.R1.H1.lean (via LTS Wiki).
-- The proof of the unrestricted ternary theorem is reused, with its two form definitions expanded.


/-!
Step oeis-a273432.R1.H1: every n with n % 3 ≠ 1 that is not 4^a (8 b + 7) is
2 a^2 + 3 b^2 + 6 c^2 over the integers (Dickson's list; Sun, Restricted sums of four squares,
Lemma 2.5).

Proof: n = x^2 + y^2 + z^2 by Legendre's three-square theorem (proved below, Dirichlet's proof).
Since n is not 1 mod 3, signs can be chosen with 3 | x + y + z (`signs3_aux`), and two of the
three numbers have the same parity, say x and y. The lattice x = y mod 2, x + y + z = 0 mod 3
has the orthogonal basis (1, -1, 0), (1, 1, 1), (1, 1, -2) of norms 2, 3, 6 (`key236`).
The three-square part is due to @northwind-forge, pull request 210530 (oeis-a275678.R2.H1).

Plan of the proof.
* `red`: every positive ternary form a x^2 + b y^2 + c z^2 + 2 d y z + 2 e x z + 2 f x y of
  determinant one takes only values that are sums of three squares. Induction on a + (a b - f^2):
  if 3 a^2 > 4 (a b - f^2), a shear in x, y and a swap lower a; if 3 (a b - f^2)^2 > 4 a, a shear
  in y, z and a swap lower a b - f^2 (the leading minor of the adjoint form); otherwise
  a = a b - f^2 = 1 and the form is (x + f y + e z)^2 + (y + (d - e f) z)^2 + z^2.
* `of_sqrt`: if delta > 0, b = delta m - 1 > 0 and b divides t^2 + delta, the form with
  a = (t^2 + delta) / b, c = m, d = 0, e = 1, f = t has determinant one and takes the value m.
* `caseE` (m = 2 mod 4): a prime p = (4 j + 1) m - 1 (Dirichlet's theorem on primes in
  progressions, in Mathlib), delta = 4 j + 1; `jacE` gives (-delta / p) = 1 by reciprocity.
* `caseO` (m = 1, 3, 5 mod 8): c = 1 or 3 with (c m - 1) / 2 odd, a prime
  p = 4 m j + (c m - 1) / 2, delta = 8 j + c, so 2 p = delta m - 1; `jacO` gives
  (-delta / p) = 1 from (-2 p / delta) = 1 and reciprocity; the root is made to work modulo 2 p.
* `three_squares`: strong induction removes factors 4.
No table, no kernel computation.
-/

namespace OMA.R_oeis_a273432_R1_H3_R1
namespace ThreeSquares

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → 
    ∀ x y z : ℤ, ∃ u v w : ℤ, u^2 + v^2 + w^2 =
      a*x^2 + b*y^2 + c*z^2 + 2*d*y*z + 2*e*x*z + 2*f*x*y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

theorem sq3 (p : ℤ) :
    (p % 3 = 0 ∧ p ^ 2 % 3 = 0) ∨ ((p % 3 = 1 ∨ p % 3 = 2) ∧ p ^ 2 % 3 = 1) := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have e : p ^ 2 % 3 = (p % 3) * (p % 3) % 3 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] at e <;> norm_num at e <;> omega

theorem signs3_aux (p q r P Q R : ℤ)
    (hp : (p % 3 = 0 ∧ P % 3 = 0) ∨ ((p % 3 = 1 ∨ p % 3 = 2) ∧ P % 3 = 1))
    (hq : (q % 3 = 0 ∧ Q % 3 = 0) ∨ ((q % 3 = 1 ∨ q % 3 = 2) ∧ Q % 3 = 1))
    (hr : (r % 3 = 0 ∧ R % 3 = 0) ∨ ((r % 3 = 1 ∨ r % 3 = 2) ∧ R % 3 = 1))
    (h : (P + Q + R) % 3 ≠ 1) :
    ∃ p' q' r' : ℤ, (p' = p ∨ p' = -p) ∧ (q' = q ∨ q' = -q) ∧ (r' = r ∨ r' = -r) ∧
      3 ∣ p' + q' + r' := by
  rcases hp with ⟨hp, hP⟩ | ⟨hp | hp, hP⟩ <;> rcases hq with ⟨hq, hQ⟩ | ⟨hq | hq, hQ⟩ <;>
    rcases hr with ⟨hr, hR⟩ | ⟨hr | hr, hR⟩ <;>
    first
    | exact ⟨p, q, r, .inl rfl, .inl rfl, .inl rfl, by omega⟩
    | exact ⟨p, q, -r, .inl rfl, .inl rfl, .inr rfl, by omega⟩
    | exact ⟨p, -q, r, .inl rfl, .inr rfl, .inl rfl, by omega⟩
    | exact ⟨p, -q, -r, .inl rfl, .inr rfl, .inr rfl, by omega⟩

/-- The lattice `x = y mod 2`, `x + y + z = 0 mod 3` has the orthogonal basis
`(1, -1, 0)`, `(1, 1, 1)`, `(1, 1, -2)` of norms 2, 3, 6. -/
theorem key236 (x y z : ℤ) (h2 : 2 ∣ x - y) (h3 : 3 ∣ x + y + z) :
    ∃ a b c : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2 := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ b - z := by omega
  refine ⟨a, b, c, ?_⟩
  have hz : z = b - 2 * c := by omega
  have hy : y = b + c - a := by omega
  have hx : x = a + b + c := by omega
  subst hx hy hz
  ring

theorem cor236 : ∀ n : ℕ, n % 3 ≠ 1 → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
    ∃ a b c : ℤ, (n : ℤ) = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2 := by
  intro n h3 hn
  obtain ⟨u, v, w, h⟩ := three_squares n (by rintro ⟨s, t, rfl⟩; exact hn s t rfl)
  have h' : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = n := by exact_mod_cast h
  obtain ⟨p, q, r, hp, hq, hr, hd⟩ := signs3_aux u v w _ _ _ (sq3 u) (sq3 v) (sq3 w)
    (by rw [h']; omega)
  have e : p ^ 2 + q ^ 2 + r ^ 2 = n := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      linear_combination h'
  have hpar : 2 ∣ p - q ∨ 2 ∣ p - r ∨ 2 ∣ q - r := by omega
  rcases hpar with hpar | hpar | hpar
  · obtain ⟨a, b, c, hk⟩ := key236 p q r hpar hd
    exact ⟨a, b, c, by linarith⟩
  · obtain ⟨a, b, c, hk⟩ := key236 p r q hpar (by omega)
    exact ⟨a, b, c, by linarith⟩
  · obtain ⟨a, b, c, hk⟩ := key236 q r p hpar (by omega)
    exact ⟨a, b, c, by linarith⟩

end ThreeSquares


/-! For each of four dilation factors, the following linear transformations
multiply the ternary form by the square of that factor. The linear case
tests ensure that the transformed vector lies in the required region.
The input vector need not satisfy either geometric inequality. -/

private theorem lift13 (a b w s : ℤ) (hs : s=1 ∨ s=2 ∨ s=4)
    (ha : 3 ∣ a+s) (hb : b%2=s%2) (hb0 : 0≤b) (hw0 : 0≤w) :
    ∃ A B W : ℤ, 13^2*(2*a^2+3*b^2+6*w^2) = 2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+s ∧ B%2=s%2 ∧ 0≤2*A-s ∧ 2*A-s≤3*B := by
  by_cases h0 : s ≤ 2*(4*a+15*b-3*w) ∧ 2*(4*a+15*b-3*w)-s ≤ 3*(2*a+b+18*w)
  · exact ⟨4*a+15*b-3*w, 2*a+b+18*w, 7*a-3*b-2*w, by ring, by omega, by omega, by omega, h0.2⟩
  by_cases h1 : s ≤ 2*(4*a+3*b+21*w) ∧ 2*(4*a+3*b+21*w)-s ≤ 3*(-10*a-b+6*w)
  · exact ⟨4*a+3*b+21*w, -10*a-b+6*w, a-9*b+2*w, by ring, by omega, by omega, by omega, h1.2⟩
  by_cases h2 : s ≤ 2*(13*a) ∧ 2*(13*a)-s ≤ 3*(13*b)
  · exact ⟨13*a, 13*b, 13*w, by ring, by omega, by omega, by omega, h2.2⟩
  by_cases h3 : s ≤ 2*(4*a+15*b+3*w) ∧ 2*(4*a+15*b+3*w)-s ≤ 3*(-2*a-b+18*w)
  · exact ⟨4*a+15*b+3*w, -2*a-b+18*w, 7*a-3*b+2*w, by ring, by omega, by omega, by omega, h3.2⟩
  by_cases h4 : s ≤ 2*(-11*a+12*w) ∧ 2*(-11*a+12*w)-s ≤ 3*(13*b)
  · exact ⟨-11*a+12*w, 13*b, 4*a+11*w, by ring, by omega, by omega, by omega, h4.2⟩
  by_cases h5 : s ≤ 2*(4*a-3*b+21*w) ∧ 2*(4*a-3*b+21*w)-s ≤ 3*(10*a-b-6*w)
  · exact ⟨4*a-3*b+21*w, 10*a-b-6*w, a+9*b+2*w, by ring, by omega, by omega, by omega, h5.2⟩
  by_cases h6 : s ≤ 2*(-5*a+12*b-12*w) ∧ 2*(-5*a+12*b-12*w)-s ≤ 3*(-8*a+b+12*w)
  · exact ⟨-5*a+12*b-12*w, -8*a+b+12*w, 4*a+6*b+7*w, by ring, by omega, by omega, by omega, h6.2⟩
  omega

private theorem lift25 (a b w s : ℤ) (hs : s=1 ∨ s=2 ∨ s=4)
    (ha : 3 ∣ a+s) (hb : b%2=s%2) (hb0 : 0≤b) (hw0 : 0≤w) :
    ∃ A B W : ℤ, 25^2*(2*a^2+3*b^2+6*w^2) = 2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+s ∧ B%2=s%2 ∧ 0≤2*A-s ∧ 2*A-s≤3*B := by
  by_cases h0 : s ≤ 2*(13*a-6*b+36*w) ∧ 2*(13*a-6*b+36*w)-s ≤ 3*(-4*a+23*b+12*w)
  · exact ⟨13*a-6*b+36*w, -4*a+23*b+12*w, 12*a+6*b-11*w, by ring, by omega, by omega, by omega, h0.2⟩
  by_cases h1 : s ≤ 2*(16*a-21*b+15*w) ∧ 2*(16*a-21*b+15*w)-s ≤ 3*(2*a+13*b+30*w)
  · exact ⟨16*a-21*b+15*w, 2*a+13*b+30*w, 11*a+9*b-10*w, by ring, by omega, by omega, by omega, h1.2⟩
  by_cases h2 : s ≤ 2*(7*a+24*b+24*w) ∧ 2*(7*a+24*b+24*w)-s ≤ 3*(-16*a+13*b-12*w)
  · exact ⟨7*a+24*b+24*w, -16*a+13*b-12*w, 8*a+6*b-19*w, by ring, by omega, by omega, by omega, h2.2⟩
  by_cases h3 : s ≤ 2*(13*a+6*b+36*w) ∧ 2*(13*a+6*b+36*w)-s ≤ 3*(4*a+23*b-12*w)
  · exact ⟨13*a+6*b+36*w, 4*a+23*b-12*w, 12*a-6*b-11*w, by ring, by omega, by omega, by omega, h3.2⟩
  by_cases h4 : s ≤ 2*(7*a-24*b+24*w) ∧ 2*(7*a-24*b+24*w)-s ≤ 3*(16*a+13*b+12*w)
  · exact ⟨7*a-24*b+24*w, 16*a+13*b+12*w, 8*a-6*b-19*w, by ring, by omega, by omega, by omega, h4.2⟩
  by_cases h5 : s ≤ 2*(-8*a-9*b+39*w) ∧ 2*(-8*a-9*b+39*w)-s ≤ 3*(-18*a+11*b-6*w)
  · exact ⟨-8*a-9*b+39*w, -18*a+11*b-6*w, 5*a+15*b+10*w, by ring, by omega, by omega, by omega, h5.2⟩
  by_cases h6 : s ≤ 2*(-20*a-15*b-15*w) ∧ 2*(-20*a-15*b-15*w)-s ≤ 3*(-10*a+5*b+30*w)
  · exact ⟨-20*a-15*b-15*w, -10*a+5*b+30*w, 5*a-15*b+10*w, by ring, by omega, by omega, by omega, h6.2⟩
  omega

private theorem lift31 (a b w s : ℤ) (hs : s=1 ∨ s=2 ∨ s=4)
    (ha : 3 ∣ a+s) (hb : b%2=s%2) (hb0 : 0≤b) (hw0 : 0≤w) :
    ∃ A B W : ℤ, 31^2*(2*a^2+3*b^2+6*w^2) = 2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+s ∧ B%2=s%2 ∧ 0≤2*A-s ∧ 2*A-s≤3*B := by
  by_cases h0 : s ≤ 2*(-20*a+27*b+15*w) ∧ 2*(-20*a+27*b+15*w)-s ≤ 3*(6*a-5*b+42*w)
  · exact ⟨-20*a+27*b+15*w, 6*a-5*b+42*w, 13*a+15*b-2*w, by ring, by omega, by omega, by omega, h0.2⟩
  by_cases h1 : s ≤ 2*(13*a+6*b+48*w) ∧ 2*(13*a+6*b+48*w)-s ≤ 3*(-20*a+17*b+12*w)
  · exact ⟨13*a+6*b+48*w, -20*a+17*b+12*w, 8*a+18*b-11*w, by ring, by omega, by omega, by omega, h1.2⟩
  by_cases h2 : s ≤ 2*(28*a-15*b-9*w) ∧ 2*(28*a-15*b-9*w)-s ≤ 3*(10*a+19*b+30*w)
  · exact ⟨28*a-15*b-9*w, 10*a+19*b+30*w, 3*a+15*b-22*w, by ring, by omega, by omega, by omega, h2.2⟩
  by_cases h3 : s ≤ 2*(-20*a-9*b-39*w) ∧ 2*(-20*a-9*b-39*w)-s ≤ 3*(-18*a-5*b+30*w)
  · exact ⟨-20*a-9*b-39*w, -18*a-5*b+30*w, 5*a-21*b+2*w, by ring, by omega, by omega, by omega, h3.2⟩
  by_cases h4 : s ≤ 2*(13*a-6*b+48*w) ∧ 2*(13*a-6*b+48*w)-s ≤ 3*(20*a+17*b-12*w)
  · exact ⟨13*a-6*b+48*w, 20*a+17*b-12*w, 8*a-18*b-11*w, by ring, by omega, by omega, by omega, h4.2⟩
  by_cases h5 : s ≤ 2*(-23*a+36*w) ∧ 2*(-23*a+36*w)-s ≤ 3*(31*b)
  · exact ⟨-23*a+36*w, 31*b, 12*a+23*w, by ring, by omega, by omega, by omega, h5.2⟩
  by_cases h6 : s ≤ 2*(-23*a+24*b-12*w) ∧ 2*(-23*a+24*b-12*w)-s ≤ 3*(16*a+17*b-24*w)
  · exact ⟨-23*a+24*b-12*w, 16*a+17*b-24*w, 4*a+12*b+25*w, by ring, by omega, by omega, by omega, h6.2⟩
  omega

private theorem lift49 (a b w s : ℤ) (hs : s=1 ∨ s=2 ∨ s=4)
    (ha : 3 ∣ a+s) (hb : b%2=s%2) (hb0 : 0≤b) (hw0 : 0≤w) :
    ∃ A B W : ℤ, 49^2*(2*a^2+3*b^2+6*w^2) = 2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+s ∧ B%2=s%2 ∧ 0≤2*A-s ∧ 2*A-s≤3*B := by
  by_cases h0 : s ≤ 2*(-8*a-39*b+63*w) ∧ 2*(-8*a-39*b+63*w)-s ≤ 3*(-10*a+37*b+42*w)
  · exact ⟨-8*a-39*b+63*w, -10*a+37*b+42*w, 27*a+3*b+14*w, by ring, by omega, by omega, by omega, h0.2⟩
  by_cases h1 : s ≤ 2*(7*a+84*w) ∧ 2*(7*a+84*w)-s ≤ 3*(49*b)
  · exact ⟨7*a+84*w, 49*b, 28*a-7*w, by ring, by omega, by omega, by omega, h1.2⟩
  by_cases h2 : s ≤ 2*(a+60*b) ∧ 2*(a+60*b)-s ≤ 3*(40*a-b)
  · exact ⟨a+60*b, 40*a-b, 49*w, by ring, by omega, by omega, by omega, h2.2⟩
  by_cases h3 : s ≤ 2*(-17*a+24*b-72*w) ∧ 2*(-17*a+24*b-72*w)-s ≤ 3*(-16*a+37*b+36*w)
  · exact ⟨-17*a+24*b-72*w, -16*a+37*b+36*w, 24*a+18*b-5*w, by ring, by omega, by omega, by omega, h3.2⟩
  omega

private theorem excluded_shape (a b : ℕ) :
    let m := 4^a*(8*b+7)
    m%8=7 ∨ m%32=28 ∨ m%32=16 ∨ m%32=0 := by
  dsimp only
  rcases a with _ | a
  · simp
  rcases a with _ | a
  · omega
  rcases a with _ | a
  · omega
  rw [show 4^(a+1+1+1)*(8*b+7)=64*(4^a*(8*b+7)) by repeat rw [pow_succ];ring]
  omega

private theorem parity_sq (b : ℤ) : b^2%2=b%2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one b with h | h <;> rw [h] <;> decide

/-- Every shell divisible by one of the four selected squares has an integral
point satisfying both congruences and both inequalities. -/
theorem square_divisor (n k d m : ℕ) (hn : n%16=10) (hk : k=1 ∨ k=2 ∨ k=4)
    (hd : d=13 ∨ d=25 ∨ d=31 ∨ d=49) (he : 6*n = d^2*m+k^2) :
    ∃ A B W : ℤ, 6*(n:ℤ)-(k:ℤ)^2=2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+(k:ℤ) ∧ B%2=(k:ℤ)%2 ∧ 0≤2*A-(k:ℤ) ∧ 2*A-(k:ℤ)≤3*B := by
  have hm : m%3=2 ∧ m%2=k%2 ∧ m%8≠7 ∧ m%32≠28 ∧ m%32≠16 ∧ m%32≠0 := by
    rcases hk with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> norm_num at he ⊢ <;> omega
  obtain ⟨a,b,w,hform⟩ := ThreeSquares.cor236 m (by omega)
    (fun i j eq => by have h := excluded_shape i j; dsimp only at h; rw [←eq] at h;omega)
  have hn3 : ¬ (3:ℤ) ∣ a := by
    rintro ⟨v,rfl⟩
    have e : (m:ℤ)=3*(6*v^2+b^2+2*w^2) := by rw [hform];ring
    omega
  have hkz : (k:ℤ)=1 ∨ (k:ℤ)=2 ∨ (k:ℤ)=4 := by exact_mod_cast hk
  have orient : ∃ a' : ℤ, a'^2=a^2 ∧ 3 ∣ a'+(k:ℤ) := by
    by_cases h : 3 ∣ a+(k:ℤ)
    · exact ⟨a,rfl,h⟩
    · exact ⟨-a,by ring,by omega⟩
  obtain ⟨a',hqa,ha⟩ := orient
  have hb : |b|%2=(k:ℤ)%2 := by
    have eq : (m:ℤ)=2*(a^2+b^2+3*w^2)+b^2 := by rw [hform];ring
    have h := parity_sq b
    rcases le_total 0 b with bp | bn
    · rw [abs_of_nonneg bp];omega
    · rw [abs_of_nonpos bn];omega
  have scaled : ∃ A B W : ℤ, (d:ℤ)^2*(2*a'^2+3*|b|^2+6*|w|^2)=2*A^2+3*B^2+6*W^2 ∧
      3 ∣ A+(k:ℤ) ∧ B%2=(k:ℤ)%2 ∧ 0≤2*A-(k:ℤ) ∧ 2*A-(k:ℤ)≤3*B := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact lift13 _ _ _ _ hkz ha hb (abs_nonneg _) (abs_nonneg _)
    · exact lift25 _ _ _ _ hkz ha hb (abs_nonneg _) (abs_nonneg _)
    · exact lift31 _ _ _ _ hkz ha hb (abs_nonneg _) (abs_nonneg _)
    · exact lift49 _ _ _ _ hkz ha hb (abs_nonneg _) (abs_nonneg _)
  rw [hqa,sq_abs,sq_abs,←hform] at scaled
  have hez : 6*(n:ℤ)=(d:ℤ)^2*(m:ℤ)+(k:ℤ)^2 := by exact_mod_cast he
  rwa [show 6*(n:ℤ)-(k:ℤ)^2=(d:ℤ)^2*(m:ℤ) by linarith]

/-- Odd linear value: the remaining ordered binary slices use consecutive
integers b and b+1. The four square divisors are already settled. -/
def H1 : Prop := ∀ n : ℕ, n%16=10 →
    (∀ d ∈ ([13,25,31,49] : List ℕ), ¬ d^2 ∣ (6*n-1)) →
    ∃ t b w : ℕ, t≤b ∧ n=w^2+2*b*(b+1)+3*t^2+4*t+2

/-- Even linear values 2q: the remaining slices use twice a square. -/
def H2 : Prop := ∀ n q : ℕ, n%16=10 → q ∈ ([1,2] : List ℕ) →
    (∀ d ∈ ([13,25,31,49] : List ℕ), ¬ d^2 ∣ (6*n-(2*q)^2)) →
    ∃ t b w : ℕ, t≤b ∧ n=w^2+2*b^2+3*t^2+2*q*t+q^2

/-- The two outstanding slice statements are also necessary. -/
theorem necessary (parent : OMA.R_oeis_a273432_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro n hn _
    obtain ⟨A,B,W,eq,ha,hb,lo,hi⟩ := parent n hn 1 (by decide)
    let t := (A-2)/3
    let b := (B-1)/2
    have h : A=3*t+2 ∧ B=2*b+1 ∧ 0≤t ∧ 0≤b ∧ t≤b := by dsimp [t,b];omega
    refine ⟨t.toNat,b.toNat,W.natAbs,Int.toNat_le_toNat h.2.2.2.2,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h.2.2.1,Int.toNat_of_nonneg h.2.2.2.1,sq_abs]
    rw [h.1,h.2.1] at eq
    nlinarith only [eq]
  · intro n q hn hq _
    have hq' : q=1 ∨ q=2 := by simpa using hq
    have mem : (2*(q:ℤ)) ∈ ({1,2,4} : Finset ℤ) := by rcases hq' with rfl | rfl <;> decide
    obtain ⟨A,B,W,eq,ha,hb,lo,hi⟩ := parent n hn _ mem
    let t := (A-(q:ℤ))/3
    let b := B/2
    have h : A=3*t+q ∧ B=2*b ∧ 0≤t ∧ 0≤b ∧ t≤b := by dsimp [t,b];omega
    refine ⟨t.toNat,b.toNat,W.natAbs,Int.toNat_le_toNat h.2.2.2.2,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h.2.2.1,Int.toNat_of_nonneg h.2.2.2.1,sq_abs]
    rw [h.1,h.2.1] at eq
    nlinarith only [eq]

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1.H3 := by
  intro oddCase evenCase n hn s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, (k=1 ∨ k=2 ∨ k=4) ∧ s=(k:ℤ) := by
    rcases hs with rfl | rfl | rfl
    · exact ⟨1,Or.inl rfl,rfl⟩
    · exact ⟨2,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨4,Or.inr (Or.inr rfl),rfl⟩
  by_cases free : ∀ d ∈ ([13,25,31,49] : List ℕ), ¬ d^2 ∣ (6*n-k^2)
  · rcases hk with rfl | h
    · obtain ⟨t,b,w,ht,eq⟩ := oddCase n hn (by simpa using free)
      refine ⟨3*(t:ℤ)+2,2*(b:ℤ)+1,w,?_,by omega,by omega,by omega,by omega⟩
      rw [eq];push_cast;ring
    · obtain ⟨q,hq,eq⟩ : ∃ q : ℕ, q ∈ ([1,2] : List ℕ) ∧ k=2*q := by
        rcases h with rfl | rfl
        · exact ⟨1,by decide,rfl⟩
        · exact ⟨2,by decide,rfl⟩
      subst k
      obtain ⟨t,b,w,ht,e⟩ := evenCase n q hn hq free
      refine ⟨3*(t:ℤ)+q,2*(b:ℤ),w,?_,?_,?_,?_,?_⟩
      · rw [e];push_cast;ring
      all_goals push_cast;omega
  · push Not at free
    obtain ⟨d,hd,m,hm⟩ := free
    have hle : k^2 ≤ 6*n := by rcases hk with rfl | rfl | rfl <;> norm_num <;> omega
    apply square_divisor n k d m hn hk
    · simpa using hd
    · omega

end OMA.R_oeis_a273432_R1_H3_R1
