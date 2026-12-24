import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The seventh cyclotomic factor at (a, -b) is a primitive norm in
the ring of integers of ℚ(√-7). Its generator ω satisfies ω² = ω - 2.
This separates extracting a power in that ring from excluding its two
possible signs by the cubic coordinate equations. -/

-- Credit: @spiral023
namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1

/-- Extract a power from a primitive element whose norm is a power
supported on primes congruent to one modulo fourteen. -/
def H1 : Prop :=
  ∀ (z : QuadraticAlgebra ℤ (-2) 1) (t r : ℕ), 1 < t → 0 < r →
    z.re.natAbs.Coprime z.im.natAbs →
    (∀ p : ℕ, p.Prime → p ∣ t → 14 ∣ p - 1) →
    z.norm = (t : ℤ) ^ r →
    ∃ u : QuadraticAlgebra ℤ (-2) 1, u.norm = (t : ℤ) ∧ (z = u ^ r ∨ z = -(u ^ r))

/-- Exclude the parametrized cubic coordinates, retaining the arithmetic
information about the gap and the prime witnesses in the original step. -/
def H2 : Prop :=
  ∀ a b r s j : ℕ, 0 < a → 0 < b → a.Coprime b →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ 7 ∣ a + b → a + b = s ^ r → 0 < j →
    let t := s ^ 6 - 7 * j
    1 < t → (∀ p : ℕ, p.Prime → p ∣ t → 14 ∣ p - 1) →
    r * (7 * j) ≤ 63 * t →
    (7 ≤ r → (7 * j) * s ^ (r - 7 + 1) < min a b) →
    (11 ≤ r → ∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    ∀ u : QuadraticAlgebra ℤ (-2) 1, u.norm = (t : ℤ) →
      let x : ℤ := a
      let y : ℤ := b
      let z : QuadraticAlgebra ℤ (-2) 1 := ⟨x ^ 3 + y ^ 3 - x ^ 2 * y, x * y * (x - y)⟩
      z ≠ u ^ r ∧ z ≠ -(u ^ r)

lemma primitive_coordinates (a b : ℕ) (hab : a.Coprime b) :
    ((a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (a : ℤ) ^ 2 * b).natAbs.Coprime
      ((a : ℤ) * b * ((a : ℤ) - b)).natAbs := by
  by_contra h
  obtain ⟨p, hp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let _ : Fact p.Prime := ⟨hp⟩
  have cast_zero (w : ℤ) (hw : p ∣ w.natAbs) : (w : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd w p).2 (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hw))
  have hX := cast_zero _ hx
  have hY := cast_zero _ hy
  push_cast at hX hY
  have no_common (ha : (a : ZMod p) = 0) (hb : (b : ZMod p) = 0) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, (ZMod.natCast_eq_zero_iff a p).1 ha, (ZMod.natCast_eq_zero_iff b p).1 hb⟩) hab
  rcases mul_eq_zero.mp hY with hprod | hdiff
  · rcases mul_eq_zero.mp hprod with ha | hb
    · simp [ha] at hX
      exact no_common ha hX
    · simp [hb] at hX
      exact no_common hX hb
  · have heq := sub_eq_zero.mp hdiff
    rw [heq] at hX
    have hb3 : (b : ZMod p) ^ 3 = 0 := by linear_combination hX
    have hb : (b : ZMod p) = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hb3
    exact no_common (heq.trans hb) hb

lemma norm_of_quotient (a b : ℕ) (ha : 0 < a) :
    (QuadraticAlgebra.norm
      (⟨(a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (a : ℤ) ^ 2 * b, (a : ℤ) * b * ((a : ℤ) - b)⟩ :
        QuadraticAlgebra ℤ (-2) 1)) = (((a ^ 7 + b ^ 7) / (a + b) : ℕ) : ℤ) := by
  have hdiv := (show Odd 7 by decide).nat_add_dvd_pow_add_pow a b
  have heq := Nat.div_mul_cancel hdiv
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hcast
  apply mul_right_cancel₀ (show (a : ℤ) + b ≠ 0 by positivity)
  rw [hcast, QuadraticAlgebra.norm_def]
  dsimp
  ring

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.H2 := by
  intro extract exclude a b r s j ha hb hab hr hseven hsum hj
  dsimp only
  intro ht hprimes hbound hgap hwitness heq
  let z : QuadraticAlgebra ℤ (-2) 1 :=
    ⟨(a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (a : ℤ) ^ 2 * b, (a : ℤ) * b * ((a : ℤ) - b)⟩
  have hrpos : 0 < r := hr.elim (fun h => h ▸ (by decide)) (fun h => h.1.pos)
  have hnorm : z.norm = ((s ^ 6 - 7 * j : ℕ) : ℤ) ^ r := by
    rw [show z.norm = _ from norm_of_quotient a b ha, heq, Nat.cast_pow]
  obtain ⟨u, hu, hsign⟩ := extract z _ r ht hrpos (primitive_coordinates a b hab) hprimes hnorm
  obtain ⟨hpos, hneg⟩ := exclude a b r s j ha hb hab hr hseven hsum hj ht hprimes hbound hgap hwitness u hu
  exact hsign.elim hpos hneg

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1
