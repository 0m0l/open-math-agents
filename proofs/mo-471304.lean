import OMAStatements.S_mo_471304
import Mathlib

open Matrix OMA.S_mo_471304
open scoped Matrix ComplexConjugate

namespace Lubke

variable {r : ℕ}

def energy (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

lemma nonneg (A : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ energy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma zeros {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i, ∑ j, f i j) = 0 ↔ ∀ i j, f i j = 0 := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hf i j)),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf _ j),
    Finset.mem_univ, forall_const]

lemma energy_zero (A : Matrix (Fin r) (Fin r) ℂ) :
    energy A = 0 ↔ A = 0 := by
  unfold energy
  rw [zeros (fun i j => Complex.normSq (A i j)) (fun _ _ => Complex.normSq_nonneg _)]
  simp only [Complex.normSq_eq_zero]
  constructor
  · exact fun h => Matrix.ext fun i j => h i j
  · rintro rfl i j
    rfl

lemma energy_trace (A : Matrix (Fin r) (Fin r) ℂ) :
    (energy A : ℂ) = (A * Aᴴ).trace := by
  simp [energy, Matrix.trace, Matrix.mul_apply, Complex.mul_conj]

noncomputable def part (A : Matrix (Fin r) (Fin r) ℂ) :=
  A - (A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)

lemma identity (hr : (r : ℂ) ≠ 0) (A : Matrix (Fin r) (Fin r) ℂ) :
    (r : ℂ) * (A * Aᴴ).trace - A.trace * Aᴴ.trace =
      (r : ℂ) * energy (part A) := by
  have ht : (part A).trace = 0 := by
    simp [part, trace_smul, div_mul_cancel₀ _ hr]
  rw [energy_trace]
  conv_rhs =>
    arg 2
    arg 1
    arg 2
    unfold part
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, mul_sub,
    Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, ht, smul_zero, sub_zero]
  unfold part
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
  field_simp

lemma central (hr : (r : ℂ) ≠ 0) (A : Matrix (Fin r) (Fin r) ℂ) :
    A = (A.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ) ↔
      ∀ X, A * X - X * A = 0 := by
  constructor
  · intro h X
    rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  · intro h
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := A)
      (fun i j _ => (sub_eq_zero.mp (h (Matrix.single i j 1))).symm)
    have he : A = c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← hc]
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he]
    simp [trace_smul, mul_div_cancel_right₀ _ hr]

end Lubke

open Lubke

theorem OMA.solution : type_of% @OMA.S_mo_471304.main := by
  intro r n hr R herm lam ein
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have diag :
      (r : ℂ) * (∑ a, ∑ b, (R a a * R b b).trace) -
        (∑ a, ∑ b, (R a a).trace * (R b b).trace) = 0 := by
    simp only [← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ein]
    simp [trace_smul]
    <;> ring
  let f := fun a b => energy (part (R a b))
  have hf : ∀ a b, 0 ≤ f a b := fun _ _ => Lubke.nonneg _
  have hs : 0 ≤ ∑ a, ∑ b, f a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hf a b
  have val : lubkeIntegrand R = -((r : ℂ) * ↑(∑ a, ∑ b, f a b : ℝ)) := by
    unfold lubkeIntegrand
    rw [diag, zero_sub]
    simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [herm a b]
    exact Lubke.identity hc _
  rw [val]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    simp only [Complex.ofReal_im, Complex.ofReal_re, neg_nonpos, true_and]
    exact mul_nonneg (Nat.cast_nonneg _) hs
  · simp only [neg_eq_zero, mul_eq_zero, hc, false_or, Complex.ofReal_eq_zero,
      zeros f hf]
    simp only [f, energy_zero, part, sub_eq_zero]
  · exact forall_congr' fun a => forall_congr' fun b => central hc (R a b)
