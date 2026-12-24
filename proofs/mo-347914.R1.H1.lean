import OMAReductions.R_mo_347914_R1
import Mathlib

-- MathOverflow 347914 by JeremyDevs and its two-base answer. Reduction and prior Lean proof by @ptc-prover-bot (PRs #105944 and #105992). LocalSymmetry shortens the Dirichlet residue construction with an explicit Bézout identity. OpenAI Codex, gpt-6.2-astra.

namespace Gnomon.Binary

theorem one_term (q0 : ℕ) (hq0 : 0 < q0) :
    {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ 1 * (q0 : ℤ) ^ n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (b + q0 + 1)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  intro n hdvd
  rw [one_mul] at hdvd
  have h1 : p ∣ q0 ^ n := by exact_mod_cast hdvd
  have h2 : p ∣ q0 := hp.dvd_of_dvd_pow h1
  have h3 := Nat.le_of_dvd hq0 h2
  omega

private theorem two_terms (q0 q1 : ℕ) (h0 : 0 < q0) (h1 : 0 < q1) :
    {p : ℕ | p.Prime ∧ ∀ n : ℕ,
      ¬ (p : ℤ) ∣ 1 * (q0 : ℤ) ^ n + (-((4 * (q0 * q1) - 1 : ℕ) : ℤ)) * (q1 : ℤ) ^ n}.Infinite := by
  let x := 4 * (q0 * q1)
  let l := x - 1
  have hx : 4 ≤ x := by dsimp [x]; have := Nat.mul_pos h0 h1; omega
  have hl : (l : ℤ) = (x : ℤ) - 1 := Int.natCast_sub (by omega)
  let a : ℤ := 1 - 2 * (x : ℤ)
  have unit : IsCoprime a (↑(x*l) : ℤ) := by
    refine ⟨a, -4, ?_⟩
    push_cast
    rw [hl]
    dsimp [a]
    ring
  apply Set.infinite_of_forall_exists_gt
  intro B
  have hxl : x * l ≠ 0 := Nat.mul_ne_zero (by omega) (by dsimp [l]; omega)
  obtain ⟨p, hB, hp, h⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hxl unit
  refine ⟨p, ⟨hp, ?_⟩, hB⟩
  push_cast at h
  have hx1 : p ≡ 1 [MOD x] := by
    apply Int.natCast_modEq_iff.mp
    apply (h.of_dvd (dvd_mul_right ..)).trans
    exact Int.modEq_iff_dvd.mpr ⟨2, by dsimp [a]; push_cast; ring⟩
  have hneg : (p : ℤ) ≡ -1 [ZMOD (l : ℤ)] := by
    apply (h.of_dvd (dvd_mul_left ..)).trans
    exact Int.modEq_iff_dvd.mpr ⟨2, by rw [hl]; dsimp [a]; ring⟩
  have hp4 : p % 4 = 1 := hx1.of_dvd (dvd_mul_right ..)
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have jac (q : ℕ) (hq : 0 < q) (hd : 4*q ∣ x) : jacobiSym (q : ℤ) p = 1 := by
    have hmod := hx1.of_dvd hd
    rw [jacobiSym.mod_right _ hodd, Int.natAbs_natCast, show p % (4*q) = 1 from
      Eq.trans hmod (Nat.mod_eq_of_lt (by omega)), jacobiSym.one_right]
  have j0 := jac q0 h0 ⟨q1, by dsimp [x]; ring⟩
  have j1 := jac q1 h1 ⟨q0, by dsimp [x]; ring⟩
  have hl4 : l % 4 = 3 := by dsimp [l,x]; have := Nat.mul_pos h0 h1; omega
  have hlo : Odd l := Nat.odd_iff.mpr (by omega)
  have jl : jacobiSym (l : ℤ) p = -1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hlo,
      jacobiSym.mod_left' hneg, jacobiSym.at_neg_one hlo, ZMod.χ₄_nat_three_mod_four hl4]
  intro n hd
  change (p : ℤ) ∣ 1 * (q0 : ℤ)^n + (-(l : ℤ)) * (q1 : ℤ)^n at hd
  have hm : (l : ℤ) * (q1 : ℤ)^n ≡ (q0 : ℤ)^n [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    convert hd using 1 <;> ring
  have e := jacobiSym.mod_left' hm
  simp [jacobiSym.mul_left, jacobiSym.pow_left, j0, j1, jl] at e

end Gnomon.Binary

theorem OMA.solution : OMA.R_mo_347914_R1.H1 := by
  intro m hm hm2 q _hq h2q
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    have h := Gnomon.Binary.one_term (q 0) (by have := h2q 0; omega)
    simpa only [Fin.sum_univ_one] using h
  · refine ⟨![1, -((4 * (q 0 * q 1) - 1 : ℕ) : ℤ)], ?_, ?_⟩
    · intro i
      fin_cases i
      · simp
      · have h0 := h2q 0
        have h1 := h2q 1
        have hpos : 0 < 4 * (q 0 * q 1) - 1 := by
          have : 1 ≤ q 0 * q 1 := Nat.mul_pos (by omega) (by omega)
          omega
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
          neg_eq_zero, Nat.cast_eq_zero]
        omega
    · have h := Gnomon.Binary.two_terms (q 0) (q 1) (by have := h2q 0; omega)
        (by have := h2q 1; omega)
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using h

