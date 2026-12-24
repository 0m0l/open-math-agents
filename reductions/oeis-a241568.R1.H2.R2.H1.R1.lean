import OMAReductions.R_oeis_a241568_R1_H2_R2

/-!
# Three additional restrictions in the plus branch

The symbol at 2 is already positive, and the given condition modulo 5 makes
the symbol at 5 positive. Thus the Fibonacci values 34 and 610 force the
symbols at 17 and 61 to be positive in any counterexample. When 2584 is
admissible, its factorization as 8 times 17 times 19 then forces the symbol
at 19 as well. Reciprocity puts the new tests at fixed denominators.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a241568_R1_H2_R2_H1_R1

private theorem swap_symbol {p : ℕ} (hp : p % 24 = 1) (q : ℕ)
    (hq : q % 2 = 1) : jacobiSym p q = jacobiSym q p := by
  have h := jacobiSym.quadratic_reciprocity_if (a := p) (b := q)
    (by omega) hq
  simpa [show p % 4 ≠ 3 by omega] using h.symm

theorem restrictions {p : ℕ} (hp : p.Prime) (hb : 3194 < p)
    (h24 : p % 24 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4)
    (hs : ∀ i : ℕ, 0 < Nat.fib i → 2 * Nat.fib i < p →
      IsSquare (Nat.fib i : ZMod p)) :
    jacobiSym p 17 = 1 ∧ jacobiSym p 61 = 1 ∧
      (5168 < p → jacobiSym p 19 = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have jc (i : ℕ) (hi : 0 < Nat.fib i) (hpi : 2 * Nat.fib i < p) :
      jacobiSym (Nat.fib i) p = 1 := by
    have nz : (Nat.fib i : ZMod p) ≠ 0 := fun hz =>
      Nat.not_dvd_of_pos_of_lt hi (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    exact (jacobiSym.legendreSym.to_jacobiSym p (Nat.fib i)).symm.trans
      ((legendreSym.eq_one_iff' p nz).mpr (hs i hi hpi))
  have j2 : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p % 2 ≠ 0 by omega, show p % 8 = 1 by omega]
  have j5 : jacobiSym 5 p = 1 := by
    have hswap : jacobiSym p 5 = jacobiSym 5 p := by
      simpa only [Nat.cast_ofNat] using swap_symbol h24 5 (by decide)
    rw [← hswap, jacobiSym.mod_left]
    have he : (p : ℤ) % 5 = ((p % 5 : ℕ) : ℤ) := by exact_mod_cast (rfl : p % 5 = p % 5)
    change jacobiSym ((p : ℤ) % (5 : ℤ)) 5 = 1
    rw [he]
    rcases h5 with h | h <;> rw [h] <;> norm_num
  have j34 : jacobiSym 34 p = 1 := by
    have e : Nat.fib 9 = 34 := by decide
    have h := jc 9 (by rw [e]; decide) (by rw [e]; omega)
    simpa only [e, Nat.cast_ofNat] using h
  have j610 : jacobiSym 610 p = 1 := by
    have e : Nat.fib 15 = 610 := by decide
    have h := jc 15 (by rw [e]; decide) (by rw [e]; omega)
    simpa only [e, Nat.cast_ofNat] using h
  have j17 : jacobiSym 17 p = 1 := by
    change jacobiSym (2 * 17) p = 1 at j34
    simpa only [jacobiSym.mul_left, j2, one_mul] using j34
  have j61 : jacobiSym 61 p = 1 := by
    change jacobiSym (2 * (5 * 61)) p = 1 at j610
    simpa only [jacobiSym.mul_left, j2, j5, one_mul] using j610
  refine ⟨(swap_symbol h24 17 (by decide)).trans j17,
    (swap_symbol h24 61 (by decide)).trans j61, ?_⟩
  intro hlarge
  have e : Nat.fib 18 = 2584 := by decide
  have h := jc 18 (by rw [e]; decide) (by rw [e]; omega)
  have j2584 : jacobiSym (2 ^ 3 * (17 * 19)) p = 1 := by
    rw [show (2 : ℤ) ^ 3 * (17 * 19) = 2584 by norm_num]
    simpa only [e, Nat.cast_ofNat] using h
  have j19 : jacobiSym 19 p = 1 := by
    simpa only [jacobiSym.mul_left, jacobiSym.pow_left, j2, j17, one_pow, one_mul] using j2584
  exact (swap_symbol h24 19 (by decide)).trans j19

/-- The remaining primes below the threshold must pass two additional tests. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3194 < p → p ≤ 5168 → p % 24 = 1 →
  (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ) →
  (∀ i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ), jacobiSym p (Nat.fib i) = 1) →
  jacobiSym p 17 = 1 → jacobiSym p 61 = 1 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

/-- Above that threshold the third fixed-denominator test also applies. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5168 < p → p % 24 = 1 →
  (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ) →
  (∀ i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ), jacobiSym p (Nat.fib i) = 1) →
  jacobiSym p 17 = 1 → jacobiSym p 61 = 1 → jacobiSym p 19 = 1 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

theorem main : H1 → H2 → OMA.R_oeis_a241568_R1_H2_R2.H1 := by
  intro hsmall hlarge p hp hb h24 h5 h13 hold
  by_contra hno
  have hs (i : ℕ) (hi : 0 < Nat.fib i) (hpi : 2 * Nat.fib i < p) :
      IsSquare (Nat.fib i : ZMod p) := by
    by_contra hn
    exact hno ⟨Nat.fib i, hi, by omega, ⟨i, rfl⟩, hn⟩
  obtain ⟨h17, h61, h19⟩ := restrictions hp hb h24 h5 hs
  by_cases hbound : p ≤ 5168
  · exact hno (hsmall p hp hb hbound h24 h5 h13 hold h17 h61)
  · have hh : 5168 < p := by omega
    exact hno (hlarge p hp hh h24 h5 h13 hold h17 h61 (h19 hh))

end OMA.R_oeis_a241568_R1_H2_R2_H1_R1
