import OMAReductions.R_mo_304251_R1_H2_R1_H2_R2
import Mathlib

private theorem cast_nonzero {p a : ℕ} (apos : 0 < a) (small : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro zero
  exact small.not_ge (Nat.le_of_dvd apos ((ZMod.natCast_eq_zero_iff a p).mp zero))

private theorem residue_nonsquare {p : ℕ} (hp : p.Prime) (large : 7 ≤ p)
    (residue : p % 2289 = 764) : ¬ IsSquare (112161 : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have p7 : 7 < p := by omega
  have cast7 : ((7 : ℤ) : ZMod p) ≠ 0 := by
    exact_mod_cast (cast_nonzero (p := p) (a := 7) (by decide) p7)
  have odd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have qr : jacobiSym 2289 p = jacobiSym (p : ℤ) 2289 := by
    simpa using jacobiSym.quadratic_reciprocity_one_mod_four (a := 2289) (by decide) odd
  have rem : (p : ℤ) % 2289 = (764 : ℤ) % 2289 := by
    exact_mod_cast (show p % 2289 = 764 % 2289 by simpa using residue)
  have small : jacobiSym 764 2289 = -1 := by norm_num
  have symbol : legendreSym p 112161 = -1 := by
    rw [show (112161 : ℤ) = 7 ^ 2 * 2289 by norm_num,
      legendreSym.mul, legendreSym.sq_one' p cast7, one_mul, jacobiSym.legendreSym.to_jacobiSym,
      qr, jacobiSym.mod_left' rem, small]
  simpa only [Int.cast_ofNat] using (legendreSym.eq_neg_one_iff p).mp symbol

private theorem expand_index_four (x : ℤ) :
    (∑ j ∈ Finset.range (4 + 1),
      (-1 : ℤ) ^ (4 + j) * ((4 : ℕ).choose j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (x + 4 + (r : ℤ) + 1)) *
        (∏ r ∈ Finset.range (4 - j), (x - 4 - (r : ℤ) - 1))) =
      30 * (3 * x ^ 4 - 495 * x ^ 2 + 11072) := by
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]
  ring

private theorem index_four_exclusion : OMA.R_mo_304251_R1_H2_R1_H2_R2.H1 := by
  intro p x hp large witness divides
  letI : Fact p.Prime := ⟨hp⟩
  have nonsquare : ¬ IsSquare (112161 : ZMod p) :=
    witness.elim id (residue_nonsquare hp large)
  rw [expand_index_four] at divides
  have modular := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divides
  push_cast at modular
  let y : ZMod p := x
  change (30 : ZMod p) * (3 * y ^ 4 - 495 * y ^ 2 + 11072) = 0 at modular
  have c2 : (2 : ZMod p) ≠ 0 := cast_nonzero (a := 2) (by decide) (by omega)
  have c3 : (3 : ZMod p) ≠ 0 := cast_nonzero (a := 3) (by decide) (by omega)
  have c5 : (5 : ZMod p) ≠ 0 := cast_nonzero (a := 5) (by decide) (by omega)
  have c30 : (30 : ZMod p) ≠ 0 := by
    rw [show (30 : ZMod p) = (2 * 3) * 5 by norm_num]
    exact mul_ne_zero (mul_ne_zero c2 c3) c5
  have root := (mul_eq_zero.mp modular).resolve_left c30
  apply nonsquare
  refine ⟨6 * y ^ 2 - 495, ?_⟩
  linear_combination -12 * root

theorem OMA.racah_progression_nonvanishing
    (transfer : OMA.R_mo_304251_R1_H2_R1.H1) (N : ℕ) :
    ∃ k > N, Odd k ∧ ¬ k.Prime ∧ ∀ m ≥ k, OMA.S_mo_304251.racahSum k m ≠ 0 := by
  obtain ⟨p, big, hp, res⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 7)
    (q := 2289) (a := 764) (by decide) (by decide)
  have residue : p % 2289 = 764 := by simpa [Nat.ModEq] using res
  have mod3 : p % 3 = 2 := by
    rw [← Nat.mod_mod_of_dvd p (show 3 ∣ 2289 by decide), residue]
  have comp : ¬ (p + 4).Prime := by
    intro prime
    have hdiv : 3 ∣ p + 4 := Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, mod3])
    rcases (Nat.dvd_prime prime).mp hdiv with h | h <;> omega
  refine ⟨p + 4, by omega, (hp.odd_of_ne_two (by omega)).add_even (by decide), comp, ?_⟩
  intro m hm zero
  have hit := transfer (p + 4) m p hm hp (by omega) (by omega) (by omega) zero
  rw [show p + 4 - p = 4 by omega] at hit
  exact index_four_exclusion p ((m : ℤ) + 1) hp (by omega) (Or.inr residue) (by simpa using hit)

theorem OMA.solution : OMA.R_mo_304251_R1_H2_R1_H2_R2.H1 := index_four_exclusion
