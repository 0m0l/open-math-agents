import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1
import Mathlib

-- Step OeisA160324.conjecture4.R1.H1.R1.H1

/-!
Step OeisA160324.conjecture4.R1.H1.R1.H1 (Sun's signed representation): every 24 n + 4 is
24 x^2 + (6y-1)^2 + 3 (4z-1)^2 over the integers.

Proof: `cor236` (Dickson: a number that is not 1 mod 3 and not 4^a (8 b + 7) is
2 a^2 + 3 b^2 + 6 c^2) applied to 12 n + 2, where b is even: 6 n + 1 = a^2 + 3 c^2 + 6 w^2
(`rep6`). Then 24 w^2 + (a + 3c)^2 + 3 (a - c)^2 = 24 n + 4; a + 3c is odd and prime to 3, so it
is 6y-1 up to sign (`unit6`); a - c is odd, so it is 4z-1 up to sign (`unit4`).
`cor236` comes from Legendre's three-square theorem (proved below by Dirichlet's method, the
proof of our pull request 210530) and the orthogonal basis (1, -1, 0), (1, 1, 1), (1, 1, -2).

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

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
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
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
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
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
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
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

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
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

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

theorem sorted_three (n : ℕ) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ n = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hn : ¬∃ s t : ℕ, n = 4 ^ s * (8 * t + 7) := by
    rintro ⟨s, t, rfl⟩
    cases s with
    | zero => omega
    | succ s => rw [pow_succ] at h4; apply h4; rw [mul_assoc, mul_comm (4 ^ s), mul_assoc]; omega
  obtain ⟨u, v, w, h⟩ := three_squares n hn
  rcases le_total u v with h1 | h1 <;> rcases le_total v w with h2 | h2 <;>
    rcases le_total u w with h3 | h3
  · exact ⟨u, v, w, h1, h2, by rw [← h]⟩
  · exact ⟨u, v, w, h1, h2, by rw [← h]⟩
  · exact ⟨u, w, v, h3, h2, by rw [← h]; ring⟩
  · exact ⟨w, u, v, h3, h1, by rw [← h]; ring⟩
  · exact ⟨v, u, w, h1, h3, by rw [← h]; ring⟩
  · exact ⟨v, w, u, h2, h3, by rw [← h]; ring⟩
  · exact ⟨w, v, u, h2, h1, by rw [← h]; ring⟩
  · exact ⟨w, v, u, h2, h1, by rw [← h]; ring⟩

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

theorem sq8 (p : ℤ) :
    (p % 2 = 1 ∧ p ^ 2 % 8 = 1) ∨ (p % 2 = 0 ∧ (p ^ 2 % 8 = 0 ∨ p ^ 2 % 8 = 4)) := by
  have h : p % 8 = 0 ∨ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 3 ∨ p % 8 = 4 ∨ p % 8 = 5 ∨ p % 8 = 6 ∨
      p % 8 = 7 := by omega
  have e : p ^ 2 % 8 = (p % 8) * (p % 8) % 8 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] at e <;> norm_num at e <;> omega

theorem signs_n (a b c : ℤ) (h : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c)) :
    ∃ a' b' c' : ℤ, (a' = a ∨ a' = -a) ∧ (b' = b ∨ b' = -b) ∧ (c' = c ∨ c' = -c) ∧
      ¬ 3 ∣ a' + b' + c' := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    first
    | exact ⟨a, b, c, .inl rfl, .inl rfl, .inl rfl, by omega⟩
    | exact ⟨a, b, -c, .inl rfl, .inl rfl, .inr rfl, by omega⟩
    | exact ⟨a, -b, c, .inl rfl, .inr rfl, .inl rfl, by omega⟩

/-- Every `n = 3 mod 8` is a sum of three squares that are not all divisible by 3:
if all three are, divide by 9 and come back with
`(2a+2b-c)^2 + (2a-b+2c)^2 + (-a+2b+2c)^2 = 9(a^2+b^2+c^2)`. -/
theorem not_all3 : ∀ n : ℕ, n % 8 = 3 →
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n ∧ ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨u, v, w, -, -, h⟩ := sorted_three n (by omega) (by omega)
    by_cases hall : 3 ∣ u ∧ 3 ∣ v ∧ 3 ∣ w
    · obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩⟩ := hall
      have hn' : n = 9 * (u' ^ 2 + v' ^ 2 + w' ^ 2) := by rw [h]; ring
      obtain ⟨a, b, c, hs, hna⟩ := ih (u' ^ 2 + v' ^ 2 + w' ^ 2) (by omega) (by omega)
      obtain ⟨p, q, r, hp, hq, hr, hd⟩ := signs_n a b c hna
      have e : p ^ 2 + q ^ 2 + r ^ 2 = ((u' ^ 2 + v' ^ 2 + w' ^ 2 : ℕ) : ℤ) := by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
          linear_combination hs
      refine ⟨2 * p + 2 * q - r, 2 * p - q + 2 * r, -p + 2 * q + 2 * r, ?_, ?_⟩
      · rw [hn']; push_cast; push_cast at e; linear_combination 9 * e
      · rintro ⟨h1, -, -⟩
        omega
    · refine ⟨u, v, w, by rw [h]; push_cast; ring, ?_⟩
      rintro ⟨h1, h2, h3⟩
      exact hall ⟨by omega, by omega, by omega⟩

theorem unit6 (a : ℤ) (h2 : a % 2 = 1) (h3 : a % 3 ≠ 0) : ∃ x : ℤ, (6 * x - 1) ^ 2 = a ^ 2 := by
  have h6 : a % 6 = 1 ∨ a % 6 = 5 := by omega
  rcases h6 with h | h
  · exact ⟨(1 - a) / 6, by rw [show 6 * ((1 - a) / 6) - 1 = -a by omega]; ring⟩
  · exact ⟨(a + 1) / 6, by rw [show 6 * ((a + 1) / 6) - 1 = a by omega]⟩

theorem odd_aux (a b c A B C M : ℤ)
    (ha : (a % 2 = 1 ∧ A % 8 = 1) ∨ (a % 2 = 0 ∧ (A % 8 = 0 ∨ A % 8 = 4)))
    (hb : (b % 2 = 1 ∧ B % 8 = 1) ∨ (b % 2 = 0 ∧ (B % 8 = 0 ∨ B % 8 = 4)))
    (hc : (c % 2 = 1 ∧ C % 8 = 1) ∨ (c % 2 = 0 ∧ (C % 8 = 0 ∨ C % 8 = 4)))
    (h : A + B + C = 24 * M + 3) : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  rcases ha with ⟨ha, hA⟩ | ⟨ha, hA | hA⟩ <;> rcases hb with ⟨hb, hB⟩ | ⟨hb, hB | hB⟩ <;>
    rcases hc with ⟨hc, hC⟩ | ⟨hc, hC | hC⟩ <;> omega

theorem three_aux (a b c A B C M : ℤ)
    (ha : (a % 3 = 0 ∧ A % 3 = 0) ∨ ((a % 3 = 1 ∨ a % 3 = 2) ∧ A % 3 = 1))
    (hb : (b % 3 = 0 ∧ B % 3 = 0) ∨ ((b % 3 = 1 ∨ b % 3 = 2) ∧ B % 3 = 1))
    (hc : (c % 3 = 0 ∧ C % 3 = 0) ∨ ((c % 3 = 1 ∨ c % 3 = 2) ∧ C % 3 = 1))
    (h : A + B + C = 24 * M + 3) (hn : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c)) :
    a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 := by
  rcases ha with ⟨ha, hA⟩ | ⟨ha, hA⟩ <;> rcases hb with ⟨hb, hB⟩ | ⟨hb, hB⟩ <;>
    rcases hc with ⟨hc, hC⟩ | ⟨hc, hC⟩ <;> omega

theorem cor6 : ∀ m : ℕ, ∃ x y z : ℤ,
    (6 * x - 1) ^ 2 + (6 * y - 1) ^ 2 + (6 * z - 1) ^ 2 = 24 * (m : ℤ) + 3 := by
  intro m
  obtain ⟨a, b, c, h, hn⟩ := not_all3 (24 * m + 3) (by omega)
  push_cast at h
  obtain ⟨oa, ob, oc⟩ := odd_aux a b c _ _ _ _ (sq8 a) (sq8 b) (sq8 c) h
  obtain ⟨ta, tb, tc⟩ := three_aux a b c _ _ _ _ (sq3 a) (sq3 b) (sq3 c) h hn
  obtain ⟨x, hx⟩ := unit6 a oa ta
  obtain ⟨y, hy⟩ := unit6 b ob tb
  obtain ⟨z, hz⟩ := unit6 c oc tc
  exact ⟨x, y, z, by rw [hx, hy, hz, h]⟩

/-- `6 n + 1 = a^2 + 3 c^2 + 6 w^2`: apply `cor236` to `12 n + 2`; the middle variable is even. -/
theorem rep6 (n : ℕ) : ∃ a c w : ℤ, a ^ 2 + 3 * c ^ 2 + 6 * w ^ 2 = 6 * (n : ℤ) + 1 := by
  obtain ⟨a, b, c, h⟩ := cor236 (12 * n + 2) (by omega) (by
    intro s t h
    cases s with
    | zero => omega
    | succ s =>
      have : 4 ∣ 12 * n + 2 := ⟨4 ^ s * (8 * t + 7), by rw [h]; ring⟩
      omega)
  push_cast at h
  have hb : (2 : ℤ) ∣ b := by
    have h2 : (2 : ℤ) ∣ b * b := ⟨6 * n + 1 - a ^ 2 - 3 * c ^ 2 - b ^ 2, by linarith⟩
    exact (Int.prime_two.dvd_mul.mp h2).elim id id
  obtain ⟨w, rfl⟩ := hb
  have h2 : 2 * (a ^ 2 + 3 * c ^ 2 + 6 * w ^ 2) = 2 * (6 * (n : ℤ) + 1) := by
    linear_combination -h
  exact ⟨a, c, w, by linarith⟩

theorem sq2 (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- `(a + 3c)^2 + 3 (a - c)^2 = 4 (a^2 + 3 c^2)`, and both numbers are odd when `a + c` is. -/
theorem cor24 : ∀ n : ℕ, ∃ u v w : ℕ,
    u % 2 = 1 ∧ u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * n + 4 := by
  intro n
  obtain ⟨a, c, w, h⟩ := rep6 n
  refine ⟨(a + 3 * c).natAbs, (a - c).natAbs, w.natAbs, ?_, ?_⟩
  · have ha := sq2 a
    have hc := sq2 c
    omega
  · apply Int.natCast_inj.mp
    push_cast [Int.natCast_natAbs, sq_abs]
    linear_combination 4 * h

theorem cor24z : ∀ input : ℕ, ∃ first second third : ℤ,
    first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 = 24 * (input : ℤ) + 4 ∧
    0 ≤ first ∧ (first % 6 = 1 ∨ first % 6 = 5) := by
  intro n
  obtain ⟨u, v, w, hu, h⟩ := cor24 n
  have h3 : ¬ 3 ∣ u := by
    intro hd
    have := dvd_pow hd (two_ne_zero)
    omega
  exact ⟨u, v, w, by exact_mod_cast h, by positivity, by omega⟩

theorem unit4 (a : ℤ) (h2 : a % 2 = 1) : ∃ z : ℤ, (4 * z - 1) ^ 2 = a ^ 2 := by
  have h4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h4 with h | h
  · exact ⟨(1 - a) / 4, by rw [show 4 * ((1 - a) / 4) - 1 = -a by omega]; ring⟩
  · exact ⟨(a + 1) / 4, by rw [show 4 * ((a + 1) / 4) - 1 = a by omega]⟩

/-- Sun's signed representation: `24 n + 4 = 24 x^2 + (6y-1)^2 + 3 (4z-1)^2`. -/
theorem cor_sun : ∀ n : ℕ, ∃ x y z : ℤ,
    24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4 := by
  intro n
  obtain ⟨a, c, w, h⟩ := rep6 n
  have ha := sq2 a
  have hc := sq2 c
  have ha3 := sq3 a
  obtain ⟨y, hy⟩ := unit6 (a + 3 * c) (by omega) (by omega)
  obtain ⟨z, hz⟩ := unit4 (a - c) (by omega)
  exact ⟨w, y, z, by rw [hy, hz]; linear_combination 4 * h⟩

end ThreeSquares

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H1_R1.H1 := ThreeSquares.cor_sun
