import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1
import Mathlib

/-!
# Rank of 4x4 Matrix Multiplication: Integer Trace Identity and Rational Basis Extraction

Refines `aist-rank-4x4-matrix-multiplication-char0.R1.H2` (Brent's equations over `ℚ` in rank `47`)
by proving unconditionally a trilinear denominator-clearing theorem: any scaled integer rank-`47`
decomposition of the matrix trace functional `D * tr(A * B * C)` for integer matrices
`A, B, C : Matrix (Fin 4) (Fin 4) ℤ` (`0 < D`) lifts to an exact rational trace identity for all
rational matrices `A, B, C : Matrix (Fin 4) (Fin 4) ℚ`.

This decomposes `R1.H2` into:
- `H1`: existence of a scaled integer rank-`47` trilinear trace decomposition over `ℤ`,
- `H2`: the basis-extraction bridge recovering Brent's coordinate equations from the rational
  trace identity over `Matrix (Fin 4) (Fin 4) ℚ`.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2

/-- Frobenius pairing `∑ i j, M i j * X i j` on `4 × 4` matrices over a ring `R`. -/
private def matPair {R : Type*} [CommRing R] (M X : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ i : Fin 4, ∑ j : Fin 4, M i j * X i j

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

private lemma clear_denoms (A : Matrix (Fin 4) (Fin 4) ℚ) :
    ∃ (d : ℕ) (A' : Matrix (Fin 4) (Fin 4) ℤ),
      0 < d ∧ ∀ i j : Fin 4, ((A' i j : ℤ) : ℚ) = (d : ℚ) * A i j := by
  refine ⟨∏ p : Fin 4 × Fin 4, (A p.1 p.2).den,
    fun i j => (A i j).num * (((∏ p : Fin 4 × Fin 4, (A p.1 p.2).den) / (A i j).den : ℕ) : ℤ),
    Finset.prod_pos fun p _ => (A p.1 p.2).pos, fun i j => ?_⟩
  exact clear_denom_entry (A i j) _
    (Finset.dvd_prod_of_mem (fun p : Fin 4 × Fin 4 => (A p.1 p.2).den) (Finset.mem_univ (i, j)))

private lemma matPair_cast_mul {U : Matrix (Fin 4) (Fin 4) ℤ} {A' : Matrix (Fin 4) (Fin 4) ℤ}
    {A : Matrix (Fin 4) (Fin 4) ℚ} {d : ℕ}
    (hA : ∀ i j, ((A' i j : ℤ) : ℚ) = (d : ℚ) * A i j) :
    ((matPair U A' : ℤ) : ℚ) =
      (d : ℚ) * matPair (fun i j => (U i j : ℚ)) A := by
  unfold matPair
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA i j]
  ring

private lemma trace_mul_mul_cast {A' B' C' : Matrix (Fin 4) (Fin 4) ℤ}
    {A B C : Matrix (Fin 4) (Fin 4) ℚ} {dA dB dC : ℕ}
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
  have h1 : (∑ k : Fin 4, A i k * B k j) * C j i = ∑ k : Fin 4, A i k * B k j * C j i :=
    Finset.sum_mul _ _ _
  have h2 : (∑ k : Fin 4, ((A' i k : ℤ) : ℚ) * ((B' k j : ℤ) : ℚ)) * ((C' j i : ℤ) : ℚ) =
      ∑ k : Fin 4, ((A' i k : ℤ) : ℚ) * ((B' k j : ℤ) : ℚ) * ((C' j i : ℤ) : ℚ) :=
    Finset.sum_mul _ _ _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA i k, hB k j, hC j i]
  ring

private lemma int_trace_lifts_to_rat (D : ℕ) (hD : 0 < D)
    (U V W : Fin 47 → Matrix (Fin 4) (Fin 4) ℤ)
    (hZ : ∀ A B C : Matrix (Fin 4) (Fin 4) ℤ,
      (D : ℤ) * (A * B * C).trace =
        ∑ r : Fin 47, matPair (U r) A * matPair (V r) B * matPair (W r) C) :
    let u : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (U r i j : ℚ) / (D : ℚ)
    let v : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (V r i j : ℚ)
    let w : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (W r i j : ℚ)
    ∀ A B C : Matrix (Fin 4) (Fin 4) ℚ,
      (A * B * C).trace =
        ∑ r : Fin 47, matPair (u r) A * matPair (v r) B * matPair (w r) C := by
  intro u v w A B C
  obtain ⟨dA, A', hdA, hA⟩ := clear_denoms A
  obtain ⟨dB, B', hdB, hB⟩ := clear_denoms B
  obtain ⟨dC, C', hdC, hC⟩ := clear_denoms C
  have hZ_q : ((D : ℤ) * (A' * B' * C').trace : ℚ) =
      ((∑ r : Fin 47, matPair (U r) A' * matPair (V r) B' * matPair (W r) C' : ℤ) : ℚ) := by
    exact_mod_cast hZ A' B' C'
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hdA_ne : (dA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdA.ne'
  have hdB_ne : (dB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdB.ne'
  have hdC_ne : (dC : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdC.ne'
  have hlhs : ((D : ℤ) * (A' * B' * C').trace : ℚ) =
      (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) * (A * B * C).trace := by
    push_cast
    rw [trace_mul_mul_cast hA hB hC]
    ring
  have hu_pair : ∀ r : Fin 47,
      matPair (fun i j => (U r i j : ℚ)) A = (D : ℚ) * matPair (u r) A := by
    intro r
    unfold matPair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]
    field_simp [hD_ne]
  have hrhs :
      ((∑ r : Fin 47, matPair (U r) A' * matPair (V r) B' * matPair (W r) C' : ℤ) : ℚ) =
      (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) *
        ∑ r : Fin 47, matPair (u r) A * matPair (v r) B * matPair (w r) C := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [matPair_cast_mul hA, matPair_cast_mul hB, matPair_cast_mul hC, hu_pair r]
    dsimp only [v, w]
    ring
  have hprod_ne : (D : ℚ) * (dA : ℚ) * (dB : ℚ) * (dC : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hdA_ne) hdB_ne) hdC_ne
  apply mul_left_cancel₀ hprod_ne
  linarith

/-- Scaled integer rank-`47` trilinear trace decomposition for `4 × 4` integer matrices. -/
def H1 : Prop :=
  ∃ (D : ℕ) (U V W : Fin 47 → Matrix (Fin 4) (Fin 4) ℤ),
    0 < D ∧
    ∀ A B C : Matrix (Fin 4) (Fin 4) ℤ,
      (D : ℤ) * (A * B * C).trace =
        ∑ r : Fin 47,
          (∑ i : Fin 4, ∑ j : Fin 4, U r i j * A i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, V r i j * B i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, W r i j * C i j)

/-- Rational basis-extraction bridge: any rational rank-`47` decomposition of the trilinear
trace functional `tr(A * B * C)` satisfies Brent's coordinate equations. -/
def H2 : Prop :=
  ∀ u v w : Fin 47 → Fin 4 → Fin 4 → ℚ,
    (∀ A B C : Matrix (Fin 4) (Fin 4) ℚ,
      (A * B * C).trace =
        ∑ r : Fin 47,
          (∑ i : Fin 4, ∑ j : Fin 4, u r i j * A i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, v r i j * B i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, w r i j * C i j)) →
    ∀ a b c d e f : Fin 4,
      ∑ r : Fin 47, u r a b * v r c d * w r e f =
        (if b = c ∧ d = e ∧ f = a then 1 else 0)

theorem main :
    H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H2 := by
  rintro ⟨D, U, V, W, hD, hZ⟩ hbridge
  let u : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (U r i j : ℚ) / (D : ℚ)
  let v : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (V r i j : ℚ)
  let w : Fin 47 → Fin 4 → Fin 4 → ℚ := fun r i j => (W r i j : ℚ)
  exact ⟨u, v, w, hbridge u v w (int_trace_lifts_to_rat D hD U V W hZ)⟩

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2
