import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib

-- Credit: @science-prince
-- ThreeSquares below is reused from the merged R2.H1 proof, Git blob
-- 9cd47ed387ba580ca9c118aeea8d139508d95fcc:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- For related quaternion methods for the different H3 step, see
-- https://github.com/lefttosolve2/open-math-agents/pull/205988 by @kili1.


-- Step oeis-a094739.R1.H1

/-!
Step oeis-a094739.R1.H1: every n not of the form 4^a (8b+7) is a sum of three squares.
This is Legendre's three-square theorem, the hard direction (Legendre 1798, Gauss 1801), proved
here in full by Dirichlet's method: `red` (reduction of positive ternary forms of determinant
one), `of_sqrt` (a form of determinant one taking the value m), `caseE`, `caseO` (Dirichlet's
theorem on primes in progressions and Jacobi reciprocity give the square root), `three_squares`,
`sorted_three`, then the step as `cor`. No table, no kernel computation.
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

theorem cor : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n :=
  fun n h => three_squares n (fun ⟨s, t, e⟩ => h s t e)

end ThreeSquares

/-!
# A one-rotation construction for the square of a single prime

In fact if s = 7 mod 8 and p is any odd integer at least 400 prime to 5,
we find a representation p²s = a² + b² + 125c². Neither primality nor
squarefreeness is needed. Apply the three-square theorem to 5s and prepare
the vector by sign changes, permutations and, if needed, a factor of two.
A quaternion of norm p, 2p, 4p or 8p, with last coordinate 5 mod 25,
can always be arranged to force one rotated coordinate to vanish mod 25.
The key is a first-order expansion of one row in all seven inputs:
the two possible sorted quaternion profiles are (0,1,1) and (2,2,2)
modulo 5, and in the latter case the exceptional sign equation is
resolved by swapping the first two vector coordinates and negating one.
Cancel the powers of two, then divide the remaining two-square norm by 5.
-/
namespace PrimeScaled
def S (x y z : Int) : Int := x^2+y^2+z^2
def Q (a b c d : Int) : Int := S a b c + d^2
def row (a b c d x y z : Int) : Int :=
  (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z
def Hit (n : Int) : Prop := ∃ x y z : Int, S x y z = n ∧ x%25=0
def Ready (n : Int) : Prop :=
  ∃ x y z : Int, S x y z = n ∧ x%5=1 ∧ y%5=2 ∧ z%25=10

theorem rotate (a b c d x y z : Int) (h : row a b c d x y z % 25 = 0) :
    Hit ((Q a b c d)^2 * S x y z) := by
  refine ⟨row a b c d x y z,
    2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z,
    2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z, ?_, h⟩
  unfold Q S row
  grind only

theorem part5 (x : Int) :
   (x%5=0 ∧ x^2%5=0) ∨ ((x%5=1 ∨ x%5=4) ∧ x^2%5=1) ∨
   ((x%5=2 ∨ x%5=3) ∧ x^2%5=4) := by
  rw [show x^2=x*x by grind only, Int.mul_emod]
  have : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

theorem small (x : Int) : ∃ y : Int, y^2=x^2 ∧
    ((y%5=0 ∧ y^2%5=0) ∨ (y%5=1 ∧ y^2%5=1) ∨ (y%5=2 ∧ y^2%5=4)) := by
  by_cases hx : x%5 ≤ 2
  · exact ⟨x,rfl, by have := part5 x; omega⟩
  · exact ⟨-x, by grind only, by have := part5 (-x); omega⟩

theorem sort5 (x y z : Int) :
    ∃ a b c : Int, S a b c = S x y z ∧ a%5 ≤ b%5 ∧ b%5 ≤ c%5 ∧ c%5 ≤ 2 ∧ (c%5=0 → x%5=0) := by
  obtain ⟨a,ha,ha'⟩ := small x
  obtain ⟨b,hb,hb'⟩ := small y
  obtain ⟨c,hc,hc'⟩ := small z
  have p : (a%5 ≤ b%5 ∧ b%5 ≤ c%5) ∨ (a%5 ≤ c%5 ∧ c%5 ≤ b%5) ∨
      (b%5 ≤ a%5 ∧ a%5 ≤ c%5) ∨ (b%5 ≤ c%5 ∧ c%5 ≤ a%5) ∨
      (c%5 ≤ a%5 ∧ a%5 ≤ b%5) ∨ (c%5 ≤ b%5 ∧ b%5 ≤ a%5) := by omega
  have xa := part5 x
  rcases p with p|p|p|p|p|p
  · exact ⟨a,b,c, by unfold S; omega, p.1,p.2, by omega, by omega⟩
  · exact ⟨a,c,b, by unfold S; omega, p.1,p.2, by omega, by omega⟩
  · exact ⟨b,a,c, by unfold S; omega, p.1,p.2, by omega, by omega⟩
  · exact ⟨b,c,a, by unfold S; omega, p.1,p.2, by omega, by omega⟩
  · exact ⟨c,a,b, by unfold S; omega, p.1,p.2, by omega, by omega⟩
  · exact ⟨c,b,a, by unfold S; omega, p.1,p.2, by omega, by omega⟩

theorem arrange (x y z : Int) (hx : x%5=1) (hy : y%5=2) (hz : z%5=0) :
    Hit (S x y z) ∨ Ready (S x y z) ∨ Ready (4 * S x y z) := by
  have p : z%25=0 ∨ z%25=10 ∨ z%25=15 ∨ z%25=5 ∨ z%25=20 := by omega
  rcases p with p|p|p|p|p
  · exact .inl ⟨z,x,y, by unfold S; omega, p⟩
  · exact .inr (.inl ⟨x,y,z,rfl,hx,hy,p⟩)
  · exact .inr (.inl ⟨x,y,-z,by unfold S; grind only,hx,hy,by omega⟩)
  · exact .inr (.inr ⟨-2*y,2*x,2*z,by unfold S; grind only,by omega,by omega,by omega⟩)
  · exact .inr (.inr ⟨-2*y,2*x,-2*z,by unfold S; grind only,by omega,by omega,by omega⟩)

theorem prepPrim (n x y z : Int) (hn : n%5=0) (hn' : S x y z=n) (hx : x%5≠0) :
    Hit n ∨ Ready n ∨ Ready (4*n) := by
  obtain ⟨a,b,c,h,h1,h2,h3,h4⟩ := sort5 x y z
  have e := h.trans hn'
  have g : a%5=0 ∧ b%5=1 ∧ c%5=2 := by
    have a' := part5 a
    have b' := part5 b
    have c' := part5 c
    unfold S at e
    omega
  rw [← e, show S a b c=S b c a by unfold S; omega]
  exact arrange b c a g.2.1 g.2.2 g.1

theorem prep (n x y z : Int) (hn : n%5=0) (hn' : S x y z=n) :
    Hit n ∨ Ready n ∨ Ready (4*n) := by
  by_cases hx : x%5=0
  · by_cases hy : y%5=0
    · by_cases h0 : x%25=0
      · exact .inl ⟨x,y,z,hn',h0⟩
      obtain ⟨a,ha⟩ : ∃ a : Int, x=5*a := ⟨x/5,by omega⟩
      obtain ⟨b,hb⟩ : ∃ b : Int, y=5*b := ⟨y/5,by omega⟩
      have hh : (3*a+4*b)%5≠0 ∨ (3*a-4*b)%5≠0 := by omega
      rcases hh with hm|hm
      · apply prepPrim n (3*a+4*b) (4*a-3*b) z hn _ hm
        rw [← hn',ha,hb]
        unfold S
        grind only
      · apply prepPrim n (3*a-4*b) (4*a+3*b) z hn _ hm
        rw [← hn',ha,hb]
        unfold S
        grind only
    exact prepPrim n y x z hn (by unfold S at *; omega) hy
  exact prepPrim n x y z hn hn' hx

/-- First-order expansion in all seven inputs modulo 25. -/
def cross (a b c d A B C D x y z : Int) : Int :=
  2*(a*A+b*B-c*C-d*D)*x + 2*(b*C+c*B-a*D-d*A)*y + 2*(b*D+d*B+a*C+c*A)*z

theorem taylor (a b c d x y z A B C D X Y Z : Int) :
    row (a+5*A) (b+5*B) (c+5*C) (d+5*D) (x+5*X) (y+5*Y) (z+5*Z) % 25 =
    (row a b c d x y z + 5*(row a b c d X Y Z + cross a b c d A B C D x y z)) % 25 := by
  symm
  rw [← Int.add_mul_emod_self_left _ 25
    (row A B C D x y z + cross a b c d A B C D X Y Z + 5*row A B C D X Y Z)]
  congr 1
  unfold row cross
  grind only

theorem denseA (A B C D X Y Z δ ε : Int) :
    row (2+5*A) (2+5*B) (2+5*C) (δ*(5+25*D)) (1+5*X) (2+5*Y) (ε*(10+25*Z)) % 25 =
    (20*(1+A+3*B+C+X+2*Y-2*δ+4*ε))%25 := by
  rw [show δ*(5+25*D) = 0+5*(δ+5*(δ*D)) by grind only,
    show ε*(10+25*Z) = 0+5*(2*ε+5*(ε*Z)) by grind only, taylor]
  symm
  rw [← Int.add_mul_emod_self_left _ 25 (8*ε*Z-8*δ*D)]
  congr 1
  unfold row cross
  grind only

theorem denseB (A B C D X Y Z δ ε : Int) :
    row (2+5*A) (2+5*B) (2+5*C) (δ*(5+25*D)) (2+5*Y) (-(1+5*X)) (ε*(10+25*Z)) % 25 =
    (20*(2*A+B-3*C+Y-2*X+δ+4*ε))%25 := by
  rw [show δ*(5+25*D) = 0+5*(δ+5*(δ*D)) by grind only,
    show ε*(10+25*Z) = 0+5*(2*ε+5*(ε*Z)) by grind only,
    show -(1+5*X) = -1+5*(-X) by grind only, taylor]
  symm
  rw [← Int.add_mul_emod_self_left _ 25 (8*ε*Z+4*δ*D)]
  congr 1
  unfold row cross
  grind only

theorem sparseA (A B C D X Y Z δ ε ζ : Int) :
    row (1+5*A) (1+5*B) (5*C) (δ*(5+25*D)) (10+25*Z) (ε*(1+5*X)) (ζ*(2+5*Y)) % 25 =
    (10*(2+(C-δ)*ε+2*(C+δ)*ζ))%25 := by
  rw [show δ*(5+25*D) = 0+5*(δ+5*(δ*D)) by grind only,
    show 5*C=0+5*C by grind only, show 10+25*Z=0+5*(2+5*Z) by grind only,
    show ε*(1+5*X) = ε+5*(ε*X) by grind only,
    show ζ*(2+5*Y) = 2*ζ+5*(ζ*Y) by grind only, taylor]
  symm
  rw [← Int.add_mul_emod_self_left _ 25 (2*Z-2*δ*D*ε+4*δ*D*ζ)]
  congr 1
  unfold row cross
  grind only

theorem signsDense (T : Int) (h : T%5 ≠ 0) :
    ∃ δ ε : Int, δ^2 = 1 ∧ ε^2 = 1 ∧ (20*(T-2*δ+4*ε))%25 = 0 := by
  have : T%5=1 ∨ T%5=2 ∨ T%5=3 ∨ T%5=4 := by omega
  rcases this with r|r|r|r
  · exact ⟨1,-1,by decide,by decide,by omega⟩
  · exact ⟨-1,-1,by decide,by decide,by omega⟩
  · exact ⟨1,1,by decide,by decide,by omega⟩
  · exact ⟨-1,1,by decide,by decide,by omega⟩

theorem signsSparse (C : Int) :
    ∃ δ ε ζ : Int, δ^2 = 1 ∧ ε^2 = 1 ∧ ζ^2 = 1 ∧
      (10*(2+(C-δ)*ε+2*(C+δ)*ζ))%25 = 0 := by
  have : C%5=0 ∨ C%5=1 ∨ C%5=2 ∨ C%5=3 ∨ C%5=4 := by omega
  rcases this with r|r|r|r|r
  · exact ⟨1,-1,1,by decide,by decide,by decide,by omega⟩
  · exact ⟨-1,-1,1,by decide,by decide,by decide,by omega⟩
  · exact ⟨1,-1,-1,by decide,by decide,by decide,by omega⟩
  · exact ⟨-1,1,1,by decide,by decide,by decide,by omega⟩
  · exact ⟨1,1,1,by decide,by decide,by decide,by omega⟩

theorem signSquare (δ u : Int) (h : δ^2=1) : (δ*u)^2=u^2 := by grind only

theorem denseCase (A B C D X Y Z U V : Int)
    (hQ : Q (2+5*A) (2+5*B) (2+5*C) (5+25*D) = U)
    (hS : S (1+5*X) (2+5*Y) (10+25*Z) = V)
    (h : (1+A+3*B+C+X+2*Y)%5 ≠ 0) : Hit (U^2*V) := by
  obtain ⟨δ,ε,hδ,hε,hr⟩ := signsDense _ h
  have g := rotate _ _ _ _ _ _ _ ((denseA A B C D X Y Z δ ε).trans hr)
  rw [← hQ,← hS]
  unfold Q S at *
  rw [signSquare δ _ hδ, signSquare ε _ hε] at g
  exact g

theorem dense (A B C D X Y Z U V : Int)
    (hQ : Q (2+5*A) (2+5*B) (2+5*C) (5+25*D) = U)
    (hS : S (1+5*X) (2+5*Y) (10+25*Z) = V) : Hit (U^2*V) := by
  by_cases h : (1+A+3*B+C+X+2*Y)%5 ≠ 0
  · exact denseCase A B C D X Y Z U V hQ hS h
  by_cases h' : (1+B+3*A+C+X+2*Y)%5 ≠ 0
  · exact denseCase B A C D X Y Z U V (by unfold Q S at *; omega) hS h'
  by_cases h'' : (1+A+3*C+B+X+2*Y)%5 ≠ 0
  · exact denseCase A C B D X Y Z U V (by unfold Q S at *; omega) hS h''
  have hr : (20*(2*A+B-3*C+Y-2*X+(-1)+4*1))%25 = 0 := by omega
  have g := rotate _ _ _ _ _ _ _ ((denseB A B C D X Y Z (-1) 1).trans hr)
  rw [← hQ,← hS]
  unfold Q S at *
  rw [signSquare (-1) _ (by decide), signSquare 1 _ (by decide),
      show (-(1+5*X))^2=(1+5*X)^2 by grind only,
      Int.add_comm ((2+5*Y)^2) ((1+5*X)^2)] at g
  exact g

theorem sparse (A B C D X Y Z U V : Int)
    (hQ : Q (1+5*A) (1+5*B) (5*C) (5+25*D) = U)
    (hS : S (1+5*X) (2+5*Y) (10+25*Z) = V) : Hit (U^2*V) := by
  obtain ⟨δ,ε,ζ,hδ,hε,hζ,hr⟩ := signsSparse C
  have g := rotate _ _ _ _ _ _ _ ((sparseA A B C D X Y Z δ ε ζ).trans hr)
  have g' : S (10+25*Z) (ε*(1+5*X)) (ζ*(2+5*Y)) = V := by
    unfold S at hS ⊢
    rw [signSquare ε _ hε,signSquare ζ _ hζ]
    omega
  rw [g'] at g
  rw [← hQ]
  unfold Q at *
  rw [signSquare δ _ hδ] at g
  exact g

/-- Any quaternion of norm 2 modulo 5 whose last coordinate is 5 modulo 25
can be signed and permuted to give the required first coordinate. -/
theorem force (U V x y z d : Int) (hu : U%5=2)
    (hq : Q x y z d = U) (hd : d%25=5) (hv : Ready V) : Hit (U^2*V) := by
  obtain ⟨a,b,c,h,h1,h2,h3,_⟩ := sort5 x y z
  have hq' : Q a b c d = U := by unfold Q at *; rw [h,hq]
  have e : (a%5=0 ∧ b%5=1 ∧ c%5=1) ∨ (a%5=2 ∧ b%5=2 ∧ c%5=2) := by
    have ha := part5 a
    have hb := part5 b
    have hc := part5 c
    have hdd := part5 d
    unfold Q S at hq'
    omega
  obtain ⟨i,j,k,hv',hi,hj,hk⟩ := hv
  obtain ⟨X,rfl⟩ : ∃ X : Int, i=1+5*X := ⟨i/5,by omega⟩
  obtain ⟨Y,rfl⟩ : ∃ Y : Int, j=2+5*Y := ⟨j/5,by omega⟩
  obtain ⟨Z,rfl⟩ : ∃ Z : Int, k=10+25*Z := ⟨k/25,by omega⟩
  obtain ⟨D,rfl⟩ : ∃ D : Int, d=5+25*D := ⟨d/25,by omega⟩
  rcases e with h0|h0
  · obtain ⟨A,rfl⟩ : ∃ A : Int, a=5*A := ⟨a/5,by omega⟩
    obtain ⟨B,rfl⟩ : ∃ B : Int, b=1+5*B := ⟨b/5,by omega⟩
    obtain ⟨C,rfl⟩ : ∃ C : Int, c=1+5*C := ⟨c/5,by omega⟩
    exact sparse B C A D X Y Z U V (by unfold Q S at *; omega) hv'
  · obtain ⟨A,rfl⟩ : ∃ A : Int, a=2+5*A := ⟨a/5,by omega⟩
    obtain ⟨B,rfl⟩ : ∃ B : Int, b=2+5*B := ⟨b/5,by omega⟩
    obtain ⟨C,rfl⟩ : ∃ C : Int, c=2+5*C := ⟨c/5,by omega⟩
    exact dense A B C D X Y Z U V hq' hv'

theorem sq4 (x : Int) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  rw [show x^2=x*x by grind only, Int.mul_emod]
  have : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> omega

theorem half (n : Int) (h : Hit (4*n)) : Hit n := by
  obtain ⟨x,y,z,hs,hx⟩ := h
  have e : x%2=0 ∧ y%2=0 ∧ z%2=0 := by
    have := sq4 x
    have yi := sq4 y
    have zi := sq4 z
    unfold S at hs
    omega
  obtain ⟨a,ha⟩ : ∃ a : Int, x=2*a := ⟨x/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : Int, y=2*b := ⟨y/2,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c : Int, z=2*c := ⟨z/2,by omega⟩
  have : 4*S a b c = S x y z := by rw [ha,hb,hc]; unfold S; grind only
  exact ⟨a,b,c,by omega,by omega⟩

theorem scale (n p : Int) (h : Hit n) : Hit (p^2*n) := by
  obtain ⟨x,y,z,hs,hx⟩ := h
  obtain ⟨a,ha⟩ : ∃ a : Int, x=25*a := ⟨x/25,by omega⟩
  refine ⟨25*(p*a),p*y,p*z,?_, Int.mul_emod_right _ _⟩
  rw [← hs,ha]
  unfold S
  grind only

/-- The only representation theorem used, restricted to the easy residue classes. -/
def Three : Prop :=
  ∀ n : Int, 0 ≤ n → n%4≠0 → n%8≠7 → ∃ x y z : Int, S x y z = n

theorem forceFive (H : Three) (u n : Int) (h0 : 25 ≤ u) (h1 : u%5=2)
    (h2 : (u-25)%4≠0) (h3 : (u-25)%8≠7) (hn : Ready n) : Hit (u^2*n) := by
  obtain ⟨a,b,c,h⟩ := H (u-25) (by omega) h2 h3
  exact force u n a b c 5 h1 (by unfold Q; omega) (by decide) hn

/-- Pick a quaternion of norm p, 2p, 4p, or 8p, then remove the power of two. -/
theorem produce (H : Three) (p n : Int) (h0 : 400 ≤ p) (hp : p%2=1)
    (h5 : p%5≠0) (hn : Ready n) : Hit (p^2*n) := by
  have e : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  rcases e with e|e|e|e
  · apply half
    rw [show 4*(p^2*n)=(2*p)^2*n by grind only]
    exact forceFive H _ _ (by omega) (by omega) (by omega) (by omega) hn
  · by_cases h4 : p%4=1
    · obtain ⟨a,b,c,h⟩ := H (p-400) (by omega) (by omega) (by omega)
      exact force p n a b c (-20) e (by unfold Q; omega) (by decide) hn
    exact forceFive H _ _ (by omega) e (by omega) (by omega) hn
  · apply half
    apply half
    rw [show 4*(4*(p^2*n))=(4*p)^2*n by grind only]
    exact forceFive H _ _ (by omega) (by omega) (by omega) (by omega) hn
  · apply half
    apply half
    apply half
    rw [show 4*(4*(4*(p^2*n)))=(8*p)^2*n by grind only]
    obtain ⟨a,b,c,h⟩ := H (2*p-100) (by omega) (by omega) (by omega)
    apply force (8*p) n (2*a) (2*b) (2*c) (-20) (by omega) _ (by decide) hn
    have he : S (2*a) (2*b) (2*c) = 4*S a b c := by unfold S; grind only
    unfold Q
    omega

theorem step (H : Three) (s p : Int) (hs : 0 ≤ s) (h7 : s%8=7) (h0 : 400 ≤ p)
    (hp : p%2=1) (h5 : p%5≠0) : Hit (5*(p^2*s)) := by
  obtain ⟨a,b,c,h⟩ := H (5*s) (by omega) (by omega) (by omega)
  rw [show 5*(p^2*s)=p^2*(5*s) by grind only]
  rcases prep _ _ _ _ (by omega) h with h|h|h
  · exact scale _ _ h
  · exact produce H p _ h0 hp h5 h
  · apply half
    rw [show 4*(p^2*(5*s))=p^2*(4*(5*s)) by grind only]
    exact produce H p _ h0 hp h5 h

theorem undo (n x y z : Int) (h : S x y z = 5*n) (hx : x%25=0)
    (hy : (y+2*z)%5=0) (hz : (2*y-z)%5=0) :
    ∃ a b c : Int, a^2+b^2+5^3*c^2=n := by
  obtain ⟨a,ha⟩ : ∃ a : Int, y+2*z=5*a := ⟨(y+2*z)/5,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : Int, 2*y-z=5*b := ⟨(2*y-z)/5,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c : Int, x=25*c := ⟨x/25,by omega⟩
  have : S x y z = 5*(a^2+b^2+5^3*c^2) := by
    rw [hc, show y=a+2*b by omega, show z=2*a-b by omega]
    unfold S
    grind only
  exact ⟨a,b,c,by omega⟩

theorem extract (n : Int) (hn : Hit (5*n)) :
    ∃ a b c : Int, a^2+b^2+5^3*c^2=n := by
  obtain ⟨x,y,z,h,hx⟩ := hn
  have e : ((y+2*z)%5=0 ∧ (2*y-z)%5=0) ∨ ((y+2*(-z))%5=0 ∧ (2*y-(-z))%5=0) := by
    have xi := part5 x
    have yi := part5 y
    have zi := part5 z
    unfold S at h
    omega
  rcases e with e|e
  · exact undo n x y z h hx e.1 e.2
  · exact undo n x y (-z) (by unfold S at *; rw [show (-z)^2=z^2 by grind only]; exact h) hx e.1 e.2

theorem absSq (a : Int) : ((a.natAbs : Int)^2)=a^2 := by
  rcases Int.natAbs_eq a with h|h <;> grind only

theorem uniform (H : Three) (s p : Nat) (h7 : s%8=7) (h0 : 400 ≤ p)
    (hp : p%2=1) (h5 : p%5≠0) : ∃ a b c : Nat, a^2+b^2+5^3*c^2=p^2*s := by
  obtain ⟨a,b,c,h⟩ := extract _ (step H s p (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨a.natAbs,b.natAbs,c.natAbs,?_⟩
  apply Int.natCast_inj.mp
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow,
    Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, absSq a, absSq b, absSq c]
  exact h

end PrimeScaled

namespace PrimeScaled

theorem threeSq : Three := by
  intro n hn h4 h7
  obtain ⟨a,b,c,_,_,h⟩ := ThreeSquares.sorted_three n.toNat (by omega) (by omega)
  refine ⟨a,b,c,?_⟩
  unfold S
  have e := congrArg (fun k : Nat => (k : Int)) h
  change (n.toNat : Int) = ((a^2+b^2+c^2 : Nat) : Int) at e
  rw [Int.toNat_of_nonneg hn, Int.natCast_add, Int.natCast_add,
    Int.natCast_pow, Int.natCast_pow, Int.natCast_pow] at e
  exact e.symm

theorem fullSquare (a : ℕ) : Nat.Full 2 (a^2) := by
  intro q hq
  obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact pow_dvd_pow_of_dvd (hq'.dvd_of_dvd_pow hd) 2

theorem fullLast (a : ℕ) : Nat.Full 2 (5^3*a^2) := by
  intro q hq
  obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases hq'.dvd_mul.mp hd with h|h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd_of_le (hq'.dvd_of_dvd_pow h) (by decide)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq'.dvd_of_dvd_pow h) 2) _

end PrimeScaled

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H2 := by
  intro s _ hs
  refine (Filter.eventually_ge_atTop (400 : ℕ)).mono ?_
  intro p h0 hp hprime
  have h5 : p%5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨a,b,c,h⟩ := PrimeScaled.uniform PrimeScaled.threeSq s p hs h0 hp h5
  exact ⟨a^2,b^2,5^3*c^2,PrimeScaled.fullSquare a,PrimeScaled.fullSquare b,PrimeScaled.fullLast c,h⟩
