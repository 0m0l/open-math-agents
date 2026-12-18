import OMAStatements.S_arxiv_2610_25035
import Mathlib

open Matrix

private lemma detBound {n : ℕ} (d x y : Fin n → ℝ) (hd : ∀ i j, i ≠ j → d i * d j ≤ 0) :
    (∑ i, d i * x i ^ 2) * (∑ i, d i * y i ^ 2) - (∑ i, d i * x i * y i)^2 ≤ 0 := by
  have h : ∑ i, ∑ j, d i * d j * (x i * y j - x j * y i)^2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases e : i = j
    · simp [e]
    · exact mul_nonpos_of_nonpos_of_nonneg (hd i j e) (sq_nonneg _)
  have eqn : (∑ i, ∑ j, d i * d j * (x i * y j - x j * y i)^2) =
      (∑ i, d i * x i ^ 2) * (∑ i, d i * y i ^ 2) + (∑ i, d i * y i ^ 2) * (∑ i, d i * x i ^ 2) - ((∑ i, d i * x i * y i) * (∑ i, d i * x i * y i) + (∑ i, d i * x i * y i) * (∑ i, d i * x i * y i)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [eqn, sq (∑ i, d i * x i * y i)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  classical
  intro n A hA
  let d := hA.eigenvalues
  let b := hA.eigenvectorBasis
  have orth (i j : Fin n) : (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      have hn := b.orthonormal.1 i
      have hh : inner ℝ (b i) (b i) = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
      field_simp
      assumption
    · have hz := b.orthonormal.2 e
      rw [if_neg e]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hz
  constructor
  · intro h
    have pair (i j : Fin n) (e : i ≠ j) : d i * d j ≤ 0 := by
      have z := h (b i).ofLp (b j).ofLp (by simp [orth]) (by simp [orth]) (by simp [orth,e])
      simpa [b, hA.mulVec_eigenvectorBasis, dotProduct_smul, ← show hA.eigenvectorBasis = b from rfl, orth, e, d] using z
    constructor <;> apply Finset.card_le_one.mpr <;> intro i hi j hj <;> by_contra e
    · exact (not_lt_of_ge (pair i j e)) (mul_pos (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    · exact (not_lt_of_ge (pair i j e)) (mul_pos_of_neg_of_neg (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · rintro ⟨hp,hn⟩ u v _ _ _
    have hd (i j : Fin n) (e : i ≠ j) : d i * d j ≤ 0 := by
      by_contra! h
      rcases mul_pos_iff.mp h with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact e (Finset.card_le_one.mp hp i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      · exact e (Finset.card_le_one.mp hn i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    have spec : A = U * diagonal d * star U := by
      simpa [Unitary.conjStarAlgAut_apply, d, U] using hA.spectral_theorem
    have form (a c : Fin n → ℝ) : a ⬝ᵥ (A *ᵥ c) = ∑ i, d i * (star U *ᵥ a) i * (star U *ᵥ c) i := by
      rw [spec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec_diagonal]
      have q : (a ᵥ* U) i = (star U *ᵥ a) i := by
        simp [vecMul, mulVec, dotProduct, star_eq_conjTranspose, mul_comm]
      rw [q]
      ring
    simpa only [form, pow_two, mul_assoc] using detBound d (star U *ᵥ u) (star U *ᵥ v) hd
