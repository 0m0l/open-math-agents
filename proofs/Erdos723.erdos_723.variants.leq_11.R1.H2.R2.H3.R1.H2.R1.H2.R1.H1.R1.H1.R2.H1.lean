import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-! Count the occupied points by the first two multiplicity moments. Prior proof by @VestigeClub. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  classical
  intro E d rows meet bound oneTriple
  let I (a : Fin 8) (p : Fin 111) : Nat := if E a p = true then 1 else 0
  have byPoint (p : Fin 111) : d p = ∑ a, I a p := by simp [d, I]
  have byRow (a : Fin 8) : ∑ p, I a p = 11 := by simpa [I] using rows a
  have firstMoment : ∑ p, d p = 88 := by
    simp_rw [byPoint]
    rw [Finset.sum_comm]
    simp [byRow]
  have byPair (a b : Fin 8) : ∑ p, I a p * I b p = if a = b then 11 else 1 := by
    have eqCount : ∑ p, I a p * I b p = (univ.filter fun p => E a p = true ∧ E b p = true).card := by
      calc
        _ = ∑ p, if E a p = true ∧ E b p = true then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          cases ha : E a p <;> cases hb : E b p <;> simp [I, ha, hb]
        _ = _ := by simp
    rw [eqCount]
    by_cases hab : a = b
    · subst b
      simpa using rows a
    · rw [if_neg hab]
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simpa using meet a b hab
  have bySquare (p : Fin 111) : d p * d p = ∑ a, ∑ b, I a p * I b p := by
    rw [byPoint, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have secondMoment : ∑ p, d p * d p = 144 := by
    simp_rw [bySquare]
    calc
      _ = ∑ a, ∑ b, ∑ p, I a p * I b p := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = 144 := by simp_rw [byPair]; decide
  have occupied (p : Fin 111) : (∃ a, E a p = true) ↔ 0 < d p := by
    simp [d, Finset.card_pos, Finset.Nonempty]
  have pointIdentity (p : Fin 111) :
      2 * (if 0 < d p then 1 else 0) + d p * d p =
      3 * d p + 2 * (if d p = 3 then 1 else 0) := by
    have h : d p ≤ 3 := bound p
    interval_cases v : d p <;> decide
  have identity := Finset.sum_congr (s₁ := (univ : Finset (Fin 111))) rfl (fun p _ => pointIdentity p)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at identity
  rw [firstMoment, secondMoment, sum_boole, sum_boole, oneTriple] at identity
  simp only [Nat.cast_id] at identity
  simp_rw [occupied]
  omega
