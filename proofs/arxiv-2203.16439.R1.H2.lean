import OMAReductions.R_arxiv_2203_16439_R1
import Mathlib

-- Kronecker product of regular matrices of orders a^2 and b^2 is regular of order (a b)^2. From a
-- Hadamard H of order r, the matrix H_ij H_ik H_jl H_kl on pairs is Hadamard of order r^2 with row
-- sums r. Uses the reduction's hadamard_row_dot and regular_of_rows.

namespace OMA.P_A2203R1H2

open OMA.S_arxiv_2203_16439 OMA.R_arxiv_2203_16439_R1

theorem sq_sign {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem row_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} {c : ℤ}
    (h : H.mulVec (fun _ => 1) = c • (fun _ => 1)) (i : Fin n) : ∑ k, H i k = c := by
  have := congrFun h i
  simpa [Matrix.mulVec, dotProduct] using this

theorem h2 : OMA.R_arxiv_2203_16439_R1.H2 := by
  refine ⟨fun a b ha hb => ?_, fun r hr => ?_⟩
  · obtain ⟨A, hA, hA1⟩ := ha
    obtain ⟨B, hB, hB1⟩ := hb
    have dA := hadamard_row_dot hA
    have dB := hadamard_row_dot hB
    refine regular_of_rows ((finCongr (mul_pow a b 2)).trans finProdFinEquiv.symm)
      (fun x y => A x.1 y.1 * B x.2 y.2) (fun x y => sign_mul (hA.1 _ _) (hB.1 _ _)) ?_ ?_
    · rintro ⟨i1, i2⟩ ⟨j1, j2⟩
      rw [Fintype.sum_prod_type]
      have e : ∀ k1 k2, A i1 k1 * B i2 k2 * (A j1 k1 * B j2 k2) =
          (A i1 k1 * A j1 k1) * (B i2 k2 * B j2 k2) := fun _ _ => by ring
      simp only [e]
      rw [← Finset.sum_mul_sum, dA, dB]
      by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2] <;> push_cast <;> ring
    · rintro ⟨i1, i2⟩
      rw [Fintype.sum_prod_type]
      simp only
      rw [← Finset.sum_mul_sum, row_sum hA1, row_sum hB1]
      push_cast
      ring
  · obtain ⟨H, hH⟩ := hr
    have dH := hadamard_row_dot hH
    refine regular_of_rows ((finCongr (sq r)).trans finProdFinEquiv.symm)
      (fun x y => H x.1 x.2 * H x.1 y.1 * H x.2 y.2 * H y.1 y.2)
      (fun x y => sign_mul (sign_mul (sign_mul (hH.1 _ _) (hH.1 _ _)) (hH.1 _ _)) (hH.1 _ _))
      ?_ ?_
    · rintro ⟨i, j⟩ ⟨i', j'⟩
      rw [Fintype.sum_prod_type]
      have e : ∀ k l, H i j * H i k * H j l * H k l * (H i' j' * H i' k * H j' l * H k l) =
          (H i j * H i' j') * ((H i k * H i' k) * (H j l * H j' l)) := by
        intro k l
        have := sq_sign (hH.1 k l)
        linear_combination (H i j * H i' j' * H i k * H i' k * H j l * H j' l) * this
      simp only [e]
      have e2 : ∀ k, ∑ l, H i j * H i' j' * (H i k * H i' k * (H j l * H j' l)) =
          H i j * H i' j' * (H i k * H i' k) * ∑ l, H j l * H j' l := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      simp only [e2]
      rw [← Finset.sum_mul, ← Finset.mul_sum, dH i i', dH j j']
      by_cases h1 : i = i' <;> by_cases h2 : j = j'
      · subst h1; subst h2
        simp only [if_true]
        have := sq_sign (hH.1 i j)
        push_cast
        linear_combination ((r : ℤ) ^ 2) * this
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rintro ⟨i, j⟩
      rw [Fintype.sum_prod_type]
      simp only
      have e : ∀ k, ∑ l, H i j * H i k * H j l * H k l = H i j * H i k * ∑ l, H k l * H j l := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      simp only [e]
      have e2 : ∀ k, H i j * H i k * ∑ l, H k l * H j l = H i j * H i k * (if k = j then (r : ℤ) else 0) := by
        intro k
        rw [dH k j]
      simp only [e2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := sq_sign (hH.1 i j)
      linear_combination (r : ℤ) * this

end OMA.P_A2203R1H2

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1.H2 := OMA.P_A2203R1H2.h2
