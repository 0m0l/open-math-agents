import OMAReductions.R_oeis_a306250_R1_H2_R1
import Mathlib

-- Step oeis-a306250.R1.H2.R1.H1: oriented representations 49(12m+9) = (6u+1)^2+(6z+2)^2+(6w-2)^2.
-- Uses Legendre's three-square theorem (namespace A306250Legendre), copied with only the namespace
-- renamed from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean on main (Dirichlet's method).
-- Proof: Legendre gives 12m+9 = x^2+y^2+z^2; the 9-rotation [[1,2,2],[2,1,-2],[2,-2,1]] makes all
-- entries prime to 3; exactly one entry is odd; then 7v or the norm-49 rotation
-- [[3,-2,6],[6,3,-2],[-2,6,3]] (quaternion 2+i+j+k) with suitable signs gives the residues mod 6.

namespace A306250Legendre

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

end A306250Legendre

namespace A306250H1

theorem sq3 (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  have h : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Int.mul_emod]
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h0 | h0 | h0 <;> rw [h0] at h <;> norm_num at h <;> omega

theorem sq4 (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Int.mul_emod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> norm_num at h <;> omega

/-- The 9-rotation: from a representation not divisible by 3, one of 9N with no entry divisible by 3. -/
theorem nine_lift (N a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = N)
    (hn : ¬ (a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 9 * N ∧ x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ z % 3 ≠ 0 := by
  have key : (a - b - c) % 3 ≠ 0 ∨ (a + b + c) % 3 ≠ 0 ∨ (a + b - c) % 3 ≠ 0 := by omega
  rcases key with k | k | k
  · exact ⟨a + 2 * b + 2 * c, 2 * a + b - 2 * c, 2 * a - 2 * b + c, by rw [← h]; ring,
      by omega, by omega, by omega⟩
  · exact ⟨-a + 2 * b + 2 * c, -2 * a + b - 2 * c, -2 * a - 2 * b + c, by rw [← h]; ring,
      by omega, by omega, by omega⟩
  · exact ⟨a - 2 * b + 2 * c, 2 * a - b - 2 * c, 2 * a + 2 * b + c, by rw [← h]; ring,
      by omega, by omega, by omega⟩

/-- A representation with every entry prime to 3, for `N` divisible by 3 and a sum of three squares. -/
theorem prim : ∀ N : ℕ, N % 4 ≠ 0 → N % 8 ≠ 7 → N % 3 = 0 →
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (N : ℤ) ∧ x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ z % 3 ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro h4 h8 h3
  by_cases h9 : N % 9 = 0
  · obtain ⟨K, rfl⟩ : ∃ K, N = 9 * K := ⟨N / 9, by omega⟩
    have hK : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (K : ℤ) ∧
        ¬ (a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0) := by
      by_cases hK3 : K % 3 = 0
      · obtain ⟨a, b, c, e', ha, hb, hc⟩ := ih K (by omega) (by omega) (by omega) hK3
        exact ⟨a, b, c, e', by omega⟩
      · obtain ⟨a, b, c, -, -, hk⟩ := A306250Legendre.sorted_three K (by omega) (by omega)
        have ek : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (K : ℤ) := by rw [hk]; push_cast; ring
        refine ⟨a, b, c, ek, ?_⟩
        rintro ⟨ha, hb, hc⟩
        have h1 := sq3 (a : ℤ)
        have h2 := sq3 (b : ℤ)
        have h3' := sq3 (c : ℤ)
        omega
    obtain ⟨a, b, c, e', hn⟩ := hK
    obtain ⟨x, y, z, e'', hx, hy, hz⟩ := nine_lift (K : ℤ) a b c e' hn
    exact ⟨x, y, z, by rw [e'']; push_cast; ring, hx, hy, hz⟩
  · obtain ⟨u, v, w, -, -, hu⟩ := A306250Legendre.sorted_three N h4 h8
    have e : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = (N : ℤ) := by rw [hu]; push_cast; ring
    refine ⟨u, v, w, e, ?_⟩
    have h1 := sq3 (u : ℤ)
    have h2 := sq3 (v : ℤ)
    have h3' := sq3 (w : ℤ)
    have hall : ((u : ℤ) % 3 = 0 ∧ (v : ℤ) % 3 = 0 ∧ (w : ℤ) % 3 = 0) ∨
        ((u : ℤ) % 3 ≠ 0 ∧ (v : ℤ) % 3 ≠ 0 ∧ (w : ℤ) % 3 ≠ 0) := by omega
    rcases hall with ⟨hu3, hv3, hw3⟩ | hall
    · exfalso
      obtain ⟨p, hp⟩ : (3 : ℤ) ∣ (u : ℤ) := Int.dvd_of_emod_eq_zero hu3
      obtain ⟨q, hq⟩ : (3 : ℤ) ∣ (v : ℤ) := Int.dvd_of_emod_eq_zero hv3
      obtain ⟨r, hr⟩ : (3 : ℤ) ∣ (w : ℤ) := Int.dvd_of_emod_eq_zero hw3
      have : (N : ℤ) = 9 * (p ^ 2 + q ^ 2 + r ^ 2) := by rw [← e, hp, hq, hr]; ring
      omega
    · exact hall

/-- The residue conditions that give the three shapes `6u+1`, `6z+2`, `6w-2`. -/
def G (X Y Z : ℤ) : Prop :=
  (X % 6 = 1 ∨ X % 6 = 5) ∧ ((0 < Y ∧ Y % 6 = 2) ∨ (Y < 0 ∧ Y % 6 = 4)) ∧
    ((0 < Z ∧ Z % 6 = 4) ∨ (Z < 0 ∧ Z % 6 = 2) ∨ Z = 2 ∨ Z = -2)

theorem fin (X Y Z : ℤ) (g : G X Y Z) :
    ∃ (u : ℤ) (z w : ℕ), (6 * u + 1) ^ 2 + (6 * (z : ℤ) + 2) ^ 2 + (6 * (w : ℤ) - 2) ^ 2 =
      X ^ 2 + Y ^ 2 + Z ^ 2 := by
  obtain ⟨hX, hY, hZ⟩ := g
  have hx : ∃ u : ℤ, (6 * u + 1) ^ 2 = X ^ 2 := by
    rcases hX with h | h
    · exact ⟨X / 6, by rw [show 6 * (X / 6) + 1 = X by omega]⟩
    · exact ⟨-(X / 6) - 1, by rw [show 6 * (-(X / 6) - 1) + 1 = -X by omega]; ring⟩
  have hy : ∃ z : ℕ, (6 * (z : ℤ) + 2) ^ 2 = Y ^ 2 := by
    rcases hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(Y / 6).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show 6 * (Y / 6) + 2 = Y by omega]
    · refine ⟨((-Y) / 6).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show 6 * ((-Y) / 6) + 2 = -Y by omega]; ring
  have hz : ∃ w : ℕ, (6 * (w : ℤ) - 2) ^ 2 = Z ^ 2 := by
    rcases hZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · refine ⟨(Z / 6 + 1).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show 6 * (Z / 6 + 1) - 2 = Z by omega]
    · refine ⟨((-Z) / 6 + 1).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), show 6 * ((-Z) / 6 + 1) - 2 = -Z by omega]; ring
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨0, by rw [h]; norm_num⟩
  obtain ⟨u, hu⟩ := hx
  obtain ⟨z, hz'⟩ := hy
  obtain ⟨w, hw⟩ := hz
  exact ⟨u, z, w, by rw [hu, hz', hw]⟩

theorem orient (A B C : ℤ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hA6 : A % 6 = 1 ∨ A % 6 = 5) (hB6 : B % 6 = 2 ∨ B % 6 = 4) (hC6 : C % 6 = 2 ∨ C % 6 = 4) :
    ∃ (u : ℤ) (z w : ℕ), (6 * u + 1) ^ 2 + (6 * (z : ℤ) + 2) ^ 2 + (6 * (w : ℤ) - 2) ^ 2 =
      49 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  rcases hA6 with a | a <;> rcases hB6 with b | b <;> rcases hC6 with c | c
  · have k : G (3*A-2*B+6*C) (6*A+3*B-2*C) (-2*A+6*B+3*C) ∨
        G (3*A+2*B-6*C) (-2*A-6*B-3*C) (6*A-3*B+2*C) := by unfold G; omega
    rcases k with k | k
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (7*A) (7*B) (7*C) := by unfold G; omega
    obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (7*A) (7*C) (7*B) := by unfold G; omega
    obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (3*A-2*B-6*C) (6*A+3*B+2*C) (-2*A+6*B-3*C) ∨
        G (3*A-6*B-2*C) (6*A+2*B+3*C) (-2*A-3*B+6*C) ∨
        G (3*A+2*B+6*C) (-2*A-6*B+3*C) (6*A-3*B-2*C) := by unfold G; omega
    rcases k with k | k | k
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (3*A-2*B-6*C) (-2*A+6*B-3*C) (6*A+3*B+2*C) ∨
        G (3*A-6*B-2*C) (-2*A-3*B+6*C) (6*A+2*B+3*C) ∨
        G (3*A+2*B+6*C) (6*A-3*B-2*C) (-2*A-6*B+3*C) := by unfold G; omega
    rcases k with k | k | k
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (7*A) (7*B) (7*C) := by unfold G; omega
    obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (7*A) (7*C) (7*B) := by unfold G; omega
    obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
  · have k : G (3*A-2*B+6*C) (-2*A+6*B+3*C) (6*A+3*B-2*C) ∨
        G (3*A+2*B-6*C) (6*A-3*B+2*C) (-2*A-6*B-3*C) := by unfold G; omega
    rcases k with k | k
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩
    · obtain ⟨u, z, w, h⟩ := fin _ _ _ k; exact ⟨u, z, w, h.trans (by ring)⟩

theorem pos_rep (A : ℤ) (h : A ≠ 0) : ∃ A' : ℤ, 0 < A' ∧ A' ^ 2 = A ^ 2 ∧ (A' = A ∨ A' = -A) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-A, by omega, by ring, Or.inr rfl⟩
  · exact ⟨A, h, rfl, Or.inl rfl⟩

theorem finish (A B C : ℤ) (hA : A % 2 = 1) (hB : B % 2 = 0) (hC : C % 2 = 0)
    (hA3 : A % 3 ≠ 0) (hB3 : B % 3 ≠ 0) (hC3 : C % 3 ≠ 0) :
    ∃ (u : ℤ) (z w : ℕ), (6 * u + 1) ^ 2 + (6 * (z : ℤ) + 2) ^ 2 + (6 * (w : ℤ) - 2) ^ 2 =
      49 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  obtain ⟨A', pA, sA, eA⟩ := pos_rep A (by omega)
  obtain ⟨B', pB, sB, eB⟩ := pos_rep B (by omega)
  obtain ⟨C', pC, sC, eC⟩ := pos_rep C (by omega)
  obtain ⟨u, z, w, h⟩ := orient A' B' C' pA pB pC (by omega) (by omega) (by omega)
  exact ⟨u, z, w, by rw [h, sA, sB, sC]⟩

end A306250H1

theorem OMA.solution : OMA.R_oeis_a306250_R1_H2_R1.H1 := by
  intro m
  obtain ⟨x, y, z, e, hx, hy, hz⟩ := A306250H1.prim (12 * m + 9) (by omega) (by omega) (by omega)
  have e' : x ^ 2 + y ^ 2 + z ^ 2 = 12 * (m : ℤ) + 9 := by rw [e]; push_cast; ring
  have px := A306250H1.sq4 x
  have py := A306250H1.sq4 y
  have pz := A306250H1.sq4 z
  have par : (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) ∨ (y % 2 = 1 ∧ x % 2 = 0 ∧ z % 2 = 0) ∨
      (z % 2 = 1 ∧ x % 2 = 0 ∧ y % 2 = 0) := by omega
  rcases par with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨u, z', w, h⟩ := A306250H1.finish x y z h1 h2 h3 hx hy hz
    exact ⟨u, z', w, by rw [h, e']⟩
  · obtain ⟨u, z', w, h⟩ := A306250H1.finish y x z h1 h2 h3 hy hx hz
    exact ⟨u, z', w, by rw [h, ← e']; ring⟩
  · obtain ⟨u, z', w, h⟩ := A306250H1.finish z x y h1 h2 h3 hz hx hy
    exact ⟨u, z', w, by rw [h, ← e']; ring⟩
