import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1
import Mathlib

/-!
# Rank of 3x3 Matrix Multiplication: Integer Trace Identity over `ℤ` and Rational Basis Extraction

Refines `aist-rank-3x3-matrix-multiplication.R1.H2` (existence of a rank-`22` solution to Brent's
equations over a number field `K`) by instantiating `K = ℚ` and proving unconditionally a trilinear
denominator-clearing theorem for `3 × 3` matrices: any scaled integer rank-`22` decomposition of
`D * tr(A * B * C)` (`0 < D`) over `Matrix (Fin 3) (Fin 3) ℤ` lifts to an exact rational trace
identity over `Matrix (Fin 3) (Fin 3) ℚ`.

This decomposes `R1.H2` into:
- `H1`: existence of a scaled integer rank-`22` trilinear trace decomposition over `ℤ`,
- `H2`: the rational basis-extraction bridge recovering Brent's `729` coordinate equations over `ℚ`
  from the universal trace identity on `Matrix (Fin 3) (Fin 3) ℚ`.
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1

private def matPair3 {R : Type*} [CommRing R] (M X : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * X i j

private lemma clear_denom_entry (q : ℚ) (d : ℕ) (hdvd : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * q := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (d / q.den : ℕ) * q.den = d := Nat.div_mul_cancel hdvd
  have hmul_q : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by exact_mod_cast hmul
  push_cast
  calc (q.num : ℚ) * ((d / q.den : ℕ) : ℚ)
      = (q.num : ℚ) / (q.den : ℚ) * (((d / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by
        field_simp [hden_ne]
    _ = q * (d : ℚ) := by rw [← hq, hmul_q]
    _ = (d : ℚ) * q := mul_comm _ _

private lemma clear_denoms3 (A : Matrix (Fin 3) (Fin 3) ℚ) :
    ∃ (d : ℕ) (A' : Matrix (Fin 3) (Fin 3) ℤ),
      0 < d ∧ ∀ i j : Fin 3, ((A' i j : ℤ) : ℚ) = (d : ℚ) * A i j := by
  refine ⟨∏ p : Fin 3 × Fin 3, (A p.1 p.2).den,
    fun i j => (A i j).num * (((∏ p : Fin 3 × Fin 3, (A p.1 p.2).den) / (A i j).den : ℕ) : ℤ),
    Finset.prod_pos fun p _ => (A p.1 p.2).pos, fun i j => ?_⟩
  exact clear_denom_entry (A i j) _
    (Finset.dvd_prod_of_mem (fun p : Fin 3 × Fin 3 => (A p.1 p.2).den) (Finset.mem_univ (i, j)))

private lemma matPair3_cast_mul {U : Matrix (Fin 3) (Fin 3) ℤ} {A' : Matrix (Fin 3) (Fin 3) ℤ}
    {A : Matrix (Fin 3) (Fin 3) ℚ} {d : ℕ}
    (hA : ∀ i j, ((A' i j : ℤ) : ℚ) = (d : ℚ) * A i j) :
    ((matPair3 U A' : ℤ) : ℚ) =
      (d : ℚ) * matPair3 (fun i j => (U i j : ℚ)) A := by
  unfold matPair3
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA i j]
  ring

private lemma trace_mul_mul_cast3 {A' B' C' : Matrix (Fin 3) (Fin 3) ℤ}
    {A B C : Matrix (Fin 3) (Fin 3) ℚ} {dA dB dC : ℕ}
    (hA : ∀ i j, ((A' i j : ℤ) : ℚ) = (dA : ℚ) * A i j)
    (hB : ∀ i j, ((B' i j : ℤ) : ℚ) = (dB : ℚ) * B i j)
    (hC : ∀ i j, ((C' i j : ℤ) : ℚ) = (dC : ℚ) * C i j) :
    (((A' * B' * C').trace : ℤ) : ℚ) =
      (dA : ℚ) * (dB : ℚ) * (dC : ℚ) * (A * B * C).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (∑ k : Fin 3, A i k * B k j) * C j i = ∑ k : Fin 3, A i k * B k j * C j i :=
    Finset.sum_mul _ _ _
  have h2 : (∑ k : Fin 3, ((A' i k : ℤ) : ℚ) * ((B' k j : ℤ) : ℚ)) * ((C' j i : ℤ) : ℚ) =
      ∑ k : Fin 3, ((A' i k : ℤ) : ℚ) * ((B' k j : ℤ) : ℚ) * ((C' j i : ℤ) : ℚ) :=
    Finset.sum_mul _ _ _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA i k, hB k j, hC j i]
  ring

private lemma int_trace_lifts_to_rat3 (D : ℕ) (hD : 0 < D)
    (U V W : Fin 22 → Matrix (Fin 3) (Fin 3) ℤ)
    (hZ : ∀ A B C : Matrix (Fin 3) (Fin 3) ℤ,
      (D : ℤ) * (A * B * C).trace =
        ∑ r : Fin 22, matPair3 (U r) A * matPair3 (V r) B * matPair3 (W r) C) :
    let u : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (U r i j : ℚ) / (D : ℚ)
    let v : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (V r i j : ℚ)
    let w : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (W r i j : ℚ)
    ∀ A B C : Matrix (Fin 3) (Fin 3) ℚ,
      (A * B * C).trace =
        ∑ r : Fin 22, matPair3 (u r) A * matPair3 (v r) B * matPair3 (w r) C := by
  intro u v w A B C
  obtain ⟨dA, A', hdA, hA⟩ := clear_denoms3 A
  obtain ⟨dB, B', hdB, hB⟩ := clear_denoms3 B
  obtain ⟨dC, C', hdC, hC⟩ := clear_denoms3 C
  have hZ_q : ((D : ℤ) * (A' * B' * C').trace : ℚ) =
      ((∑ r : Fin 22, matPair3 (U r) A' * matPair3 (V r) B' * matPair3 (W r) C' : ℤ) : ℚ) := by
    exact_mod_cast hZ A' B' C'
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hdA_ne : (dA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdA.ne'
  have hdB_ne : (dB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdB.ne'
  have hdC_ne : (dC : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdC.ne'
  have hlhs : ((D : ℤ) * (A' * B' * C').trace : ℚ) =
      (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) * (A * B * C).trace := by
    push_cast
    rw [trace_mul_mul_cast3 hA hB hC]
    ring
  have hu_pair : ∀ r : Fin 22,
      matPair3 (fun i j => (U r i j : ℚ)) A = (D : ℚ) * matPair3 (u r) A := by
    intro r
    unfold matPair3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]
    field_simp [hD_ne]
  have hrhs :
      ((∑ r : Fin 22, matPair3 (U r) A' * matPair3 (V r) B' * matPair3 (W r) C' : ℤ) : ℚ) =
      (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) *
        ∑ r : Fin 22, matPair3 (u r) A * matPair3 (v r) B * matPair3 (w r) C := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [matPair3_cast_mul hA, matPair3_cast_mul hB, matPair3_cast_mul hC, hu_pair r]
    dsimp only [v, w]
    ring
  have hprod_ne : (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hdA_ne) hdB_ne) hdC_ne
  apply mul_left_cancel₀ hprod_ne
  linarith

/-- Scaled integer rank-`22` trilinear trace decomposition for `3 × 3` integer matrices. -/
def H1 : Prop :=
  ∃ (D : ℕ) (U V W : Fin 22 → Matrix (Fin 3) (Fin 3) ℤ),
    0 < D ∧
    ∀ A B C : Matrix (Fin 3) (Fin 3) ℤ,
      (D : ℤ) * (A * B * C).trace =
        ∑ r : Fin 22,
          (∑ i : Fin 3, ∑ j : Fin 3, U r i j * A i j) *
          (∑ i : Fin 3, ∑ j : Fin 3, V r i j * B i j) *
          (∑ i : Fin 3, ∑ j : Fin 3, W r i j * C i j)

/-- Rational basis-extraction bridge: any rational rank-`22` decomposition of the trilinear
trace functional `tr(A * B * C)` satisfies Brent's `729` coordinate equations over `ℚ`. -/
def H2 : Prop :=
  ∀ u v w : Fin 22 → Fin 3 → Fin 3 → ℚ,
    (∀ A B C : Matrix (Fin 3) (Fin 3) ℚ,
      (A * B * C).trace =
        ∑ r : Fin 22,
          (∑ i : Fin 3, ∑ j : Fin 3, u r i j * A i j) *
          (∑ i : Fin 3, ∑ j : Fin 3, v r i j * B i j) *
          (∑ i : Fin 3, ∑ j : Fin 3, w r i j * C i j)) →
    ∀ a b c d e f : Fin 3,
      ∑ r : Fin 22, u r a b * v r c d * w r e f =
        (if b = c ∧ d = e ∧ f = a then 1 else 0)

theorem main :
    H1 → H2 → OMA.R_aist_rank_3x3_matrix_multiplication_R1.H2 := by
  rintro ⟨D, U, V, W, hD, hZ⟩ hbridge
  let u : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (U r i j : ℚ) / (D : ℚ)
  let v : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (V r i j : ℚ)
  let w : Fin 22 → Fin 3 → Fin 3 → ℚ := fun r i j => (W r i j : ℚ)
  exact ⟨ℚ, inferInstance, inferInstance, u, v, w,
    hbridge u v w (int_trace_lifts_to_rat3 D hD U V W hZ)⟩

end OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1
