import OMAReductions.R_oeis_a205531_R1
import Mathlib

/-!
Every prime p has an Underwood witness.

* p = 2: take y = 1, and check both divisibilities by hand.
* p odd: if t^2 - 4 were a square for every t, the squares would be closed under subtracting 4,
  so every element of ZMod p would be a square; hence some y has y^2 - 4 a nonsquare, and the
  Kronecker symbol is the Legendre symbol, equal to -1. In AdjoinRoot of X^2 - y X + 1 the root r
  and s = y - r satisfy r s = 1 and (r - s)^2 = y^2 - 4, so by Euler's criterion
  (r - s)^p = -(r - s), while (r + s)^p = r + s. Hence r^p = s, and
  (r + 2)^(p+1) = (s + 2)(r + 2) = 5 + 2 y. Replacing y by -y gives the second divisibility.
-/

namespace OMA.P_oeis_a205531_R1_H1

open Polynomial OMA.S_oeis_a205531

theorem frob_dvd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p)
    (hD : ¬ IsSquare (y ^ 2 - 4)) :
    (X ^ 2 - C y * X + 1 : (ZMod p)[X]) ∣ ((X + C 2) ^ (p + 1) - C (5 + 2 * y)) := by
  set f : (ZMod p)[X] := X ^ 2 - C y * X + 1 with hf
  have hdeg : f.degree ≠ 0 := by
    have h2 : f.degree = 2 := by rw [hf]; compute_degree!
    rw [h2]; decide
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg
  have : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  rw [← AdjoinRoot.mk_eq_zero]
  set φ := AdjoinRoot.of f
  set r := AdjoinRoot.root f
  have hr : r ^ 2 - φ y * r + 1 = 0 := by
    have := AdjoinRoot.eval₂_root f
    rw [hf] at this
    simpa only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one] using this
  set s := φ y - r with hs
  have hsum : r + s = φ y := by rw [hs]; ring
  have hprod : r * s = 1 := by linear_combination (-1 : AdjoinRoot f) * hr
  have hD0 : y ^ 2 - 4 ≠ 0 := fun h => hD (by rw [h]; exact ⟨0, by ring⟩)
  have heul : (y ^ 2 - 4) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hD0 with h | h
    · exact (hD ((ZMod.euler_criterion p hD0).2 h)).elim
    · exact h
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.out.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp.out with h | h
      · exact absurd h hp2
      · exact h
    omega
  have hfix : ∀ z : ZMod p, φ z ^ p = φ z := by
    intro z; rw [← map_pow, ZMod.pow_card]
  have hd2 : (r - s) ^ 2 = φ (y ^ 2 - 4) := by
    rw [map_sub, map_pow, map_ofNat]
    linear_combination (r + s + φ y) * hsum - 4 * hprod
  have hdp : (r - s) ^ p = -(r - s) := by
    calc (r - s) ^ p = (r - s) ^ (2 * (p / 2) + 1) := congrArg (fun n => (r - s) ^ n) hodd
      _ = -(r - s) := by rw [pow_succ, pow_mul, hd2, ← map_pow, heul]; simp
  have hsp : r ^ p + s ^ p = r + s := by
    rw [← add_pow_char, hsum, hfix]
  have hdp' : r ^ p - s ^ p = -(r - s) := by rw [← sub_pow_char, hdp]
  have h2 : (2 : AdjoinRoot f) * (r ^ p - s) = 0 := by
    linear_combination hsp + hdp'
  have h2u : IsUnit (2 : AdjoinRoot f) := by
    have : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have hu : IsUnit (φ 2) := (IsUnit.mk0 _ this).map φ
    rw [map_ofNat] at hu; exact hu
  have hrp : r ^ p = s := by
    have := h2u.mul_right_eq_zero.1 h2
    linear_combination this
  have h2p : (2 : AdjoinRoot f) ^ p = 2 := by
    have := hfix 2; rw [map_ofNat] at this; exact this
  simp only [map_sub, map_pow, map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  show (r + φ 2) ^ (p + 1) - (φ 5 + φ (2 * y)) = 0
  rw [pow_succ, add_pow_char, hrp, hfix, map_mul]
  simp only [map_ofNat]
  linear_combination hprod + 2 * hsum

theorem exists_nonsq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ t : ZMod p, ¬ IsSquare (t ^ 2 - 4) := by
  by_contra h
  push Not at h
  have hstep : ∀ x : ZMod p, IsSquare x → IsSquare (x - 4) := by
    rintro x ⟨s, rfl⟩
    have := h s
    rwa [sq] at this
  have hall : ∀ k : ℕ, IsSquare (-(4 * (k : ZMod p))) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      have := hstep _ ih
      convert this using 1
      push_cast; ring
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare hc
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hc
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  apply hz
  have := hall (-z / 4).val
  rw [ZMod.natCast_zmod_val] at this
  convert this using 1
  field_simp

theorem kron_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (ha : ¬ IsSquare (a : ZMod p)) : kronecker a p = -1 := by
  have hk : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 hd).symm
  unfold kronecker
  rw [if_neg hp.out.ne_zero, hk]
  show kroneckerTwo a ^ 0 * jacobiSym a (p / 2 ^ 0) = -1
  rw [pow_zero, pow_zero, Nat.div_one, one_mul, ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_neg_one_iff p).2 ha

theorem witness_two : ∃ y : ℕ, IsUnderwoodWitness 2 y := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C 2 from (map_ofNat C 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  refine ⟨1, ?_, ?_, ?_⟩
  · unfold kronecker
    rw [if_neg (by norm_num), Nat.Prime.factorization_self Nat.prime_two]
    show kroneckerTwo _ ^ 1 * jacobiSym _ (2 / 2 ^ 1) = -1
    rw [show 2 / 2 ^ 1 = 1 from rfl, jacobiSym.one_right, mul_one, pow_one]
    decide
  · refine ⟨X + 1, ?_⟩
    simp only [Nat.cast_one, map_add, map_mul, map_one, map_ofNat]
    linear_combination (3 * X ^ 2 + 6 * X) * h2
  · refine ⟨X - 1, ?_⟩
    simp only [Nat.cast_one, map_sub, map_mul, map_one, map_ofNat]
    linear_combination (3 * X ^ 2 + 6 * X + 3) * h2

theorem H1_proof : ∀ p : ℕ, Nat.Prime p → ∃ y : ℕ, IsUnderwoodWitness p y := by
  intro p hpp
  have : Fact p.Prime := ⟨hpp⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact witness_two
  · obtain ⟨t, ht⟩ := exists_nonsq p hp2
    refine ⟨t.val, ?_, ?_, ?_⟩
    · apply kron_odd p hp2
      push_cast
      rwa [ZMod.natCast_zmod_val]
    · rw [ZMod.natCast_zmod_val]
      exact frob_dvd p hp2 t ht
    · rw [ZMod.natCast_zmod_val]
      have := frob_dvd p hp2 (-t) (by rwa [neg_sq])
      simpa [sub_eq_add_neg, mul_neg] using this

end OMA.P_oeis_a205531_R1_H1

theorem OMA.solution : OMA.R_oeis_a205531_R1.H1 :=
  OMA.P_oeis_a205531_R1_H1.H1_proof
