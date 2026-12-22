import OMAReductions.R_arxiv_2410_19186_R1

/-!
For a reduced integrand N/D, the derivative of a candidate primitive A/D has
numerator A' D - A D' over D². On the monomial basis this gives a finite linear
system over ℂ. The first step bounds the possible numerator of a primitive.
The second asks which exponent triples pass the resulting span test.
-/

namespace OMA.R_arxiv_2410_19186_R1_H2_R1

open Polynomial

/-- Put a primitive over the denominator of its derivative and bound its numerator. -/
def H1 : Prop :=
  ∀ (f : RatFunc ℂ) (P Q : ℂ[X]), Q ≠ 0 →
    algebraMap ℂ[X] (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
      f * algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2) →
    ∃ A : ℂ[X], A.natDegree ≤ max f.denom.natDegree (f.num.natDegree + 1) ∧
      A.derivative * f.denom - A * f.denom.derivative = f.num * f.denom

/-- Classify the triples for which the numerator lies in the indicated finite span. -/
def H2 : Prop :=
  ∀ a b c : ℤ,
    let k : RatFunc ℂ := RatFunc.X
    let f := (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
      (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)
    let D := f.denom
    let B := max D.natDegree (f.num.natDegree + 1)
    f.num * D ∈ Submodule.span ℂ (Set.range fun i : Fin (B + 1) =>
      ((X : ℂ[X]) ^ (i : ℕ)).derivative * D - X ^ (i : ℕ) * D.derivative) →
      (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
        (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
        (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ, let t := (m : ℤ)
        (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
        (a, b, c) = (2 * t + 1, 0, 0) ∨
        (a, b, c) = (-2 * t - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * t + 1, -2 * t - 2)

lemma numerator_mem_span (A D : ℂ[X]) (B : ℕ) (hB : A.natDegree ≤ B) :
    A.derivative * D - A * D.derivative ∈ Submodule.span ℂ
      (Set.range fun i : Fin (B + 1) =>
        ((X : ℂ[X]) ^ (i : ℕ)).derivative * D - X ^ (i : ℕ) * D.derivative) := by
  classical
  let S := Submodule.span ℂ (Set.range fun i : Fin (B + 1) =>
    ((X : ℂ[X]) ^ (i : ℕ)).derivative * D - X ^ (i : ℕ) * D.derivative)
  change _ ∈ S
  have expansion := A.as_sum_range_C_mul_X_pow' (n := B + 1) (by omega)
  have hexpand : A.derivative * D - A * D.derivative =
        ∑ i ∈ Finset.range (B + 1), A.coeff i •
          (((X : ℂ[X]) ^ i).derivative * D - X ^ i * D.derivative) := by
      conv_lhs => rw [expansion]
      rw [derivative_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [derivative_C_mul, Polynomial.smul_eq_C_mul]
      ring
  rw [hexpand]
  apply Submodule.sum_mem
  intro i hi
  apply S.smul_mem
  exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_arxiv_2410_19186_R1.H2 := by
  intro clear classify a b c
  dsimp only
  rintro ⟨P, Q, hQ, hder⟩
  apply classify a b c
  obtain ⟨A, hdeg, heq⟩ := clear _ P Q hQ hder
  rw [← heq]
  exact numerator_mem_span A _ _ hdeg

end OMA.R_arxiv_2410_19186_R1_H2_R1

