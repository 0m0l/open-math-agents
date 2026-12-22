import OMAStatements.S_arxiv_2510_00679
import Mathlib

-- Proposition 3.5 of arXiv:2510.00679 with the ideal decomposition used for Proposition 3.10.
-- Zero set: case split on the two factored equations. Ideals: the span of p_1, p_2 lies in each
-- I_i; the I_i are pairwise coprime, so their intersection is their product; and each of the 16
-- products of generators is an explicit combination of p_1 and p_2 (with s = 1/6).

namespace OMA.Proof_arxiv_2510_00679

open MvPolynomial OMA.S_arxiv_2510_00679

private theorem key (x y s : MvPolynomial (Fin 2) ℂ) (hs : 6 * s = 1) :
    (Ideal.span {x * (2 * x - 4 * y + 1), y * (2 * y - 4 * x + 1)} : Ideal (MvPolynomial (Fin 2) ℂ)) =
        Ideal.span {x, y} * Ideal.span {x, y + 3 * s} * Ideal.span {x + 3 * s, y} *
          Ideal.span {x - 3 * s, y - 3 * s} ∧
    (Ideal.span {x * (2 * x - 4 * y + 1), y * (2 * y - 4 * x + 1)} : Ideal (MvPolynomial (Fin 2) ℂ)) =
        Ideal.span {x, y} ⊓ Ideal.span {x, y + 3 * s} ⊓ Ideal.span {x + 3 * s, y} ⊓
          Ideal.span {x - 3 * s, y - 3 * s} := by
  set J : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span {x * (2 * x - 4 * y + 1), y * (2 * y - 4 * x + 1)} with hJ
  have c0 : x * x * ((x + 3 * s) * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-9*s^2*x + 3*s*x^2 - 4*s*y^2 - 2*s*y + x*y, -8*s*x*y + 2*s*x, by
      linear_combination (-3*s*x^3 + 6*s*x^2*y + x^4 - 2*x^3*y + 4*x^2*y^2 - x^2*y) * hs⟩
  have c1 : x * x * ((x + 3 * s) * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-9*s^2*x + 3*s*x*y - 2*s*y^2 - s*y, -4*s*x*y + s*x, by
      linear_combination (-3*s*x^3 + 6*s*x^2*y + x^3*y) * hs⟩
  have c2 : x * x * (y * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨3*s*x*y - 2*s*y^2 - s*y, -4*s*x*y + s*x, by
      linear_combination (x^3*y) * hs⟩
  have c3 : x * x * (y * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-3*s^2*y - s*y^2, 3*s^2*x - 2*s*x*y, by
      linear_combination (-3*s*x^2*y + 3*s*x*y^2 + x^2*y^2) * hs⟩
  have c4 : x * (y + 3 * s) * ((x + 3 * s) * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-27*s^3 + 9*s^2*x - 15*s^2*y + 3*s*x*y - 2*s*y^2, -4*s*x*y - 2*s*x, by
      linear_combination (-9*s^2*x^2 + 18*s^2*x*y + 3*s*x^3 - 11*s*x^2*y + 10*s*x*y^2 + 2*s*x*y + x^3*y) * hs⟩
  have c5 : x * (y + 3 * s) * ((x + 3 * s) * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-27*s^3 - s*y^2 - 2*s*y, -2*s*x*y - s*x, by
      linear_combination (-9*s^2*x^2 + 18*s^2*x*y + 3*s*x*y + x^2*y^2) * hs⟩
  have c6 : x * (y + 3 * s) * (y * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-3*s^2*y - s*y^2, -2*s*x*y - s*x, by
      linear_combination (-s*x^2*y + 2*s*x*y^2 + s*x*y + x^2*y^2) * hs⟩
  have c7 : x * (y + 3 * s) * (y * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-2*s*y^2 - s*y, -3*s^2*x - s*x*y, by
      linear_combination (2*s*x^2*y - s*x*y^2 + s*x*y + x*y^3) * hs⟩
  have c8 : y * x * ((x + 3 * s) * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-9*s^2*y + 3*s*x*y - 2*s*y^2, -4*s*x*y, by
      linear_combination (-3*s*x^2*y + 6*s*x*y^2 + x^3*y) * hs⟩
  have c9 : y * x * ((x + 3 * s) * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-9*s^2*y - s*y^2, -2*s*x*y, by
      linear_combination (-3*s*x^2*y + 6*s*x*y^2 + x^2*y^2) * hs⟩
  have c10 : y * x * (y * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-s*y^2, -2*s*x*y, by
      linear_combination (x^2*y^2) * hs⟩
  have c11 : y * x * (y * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-2*s*y^2, -s*x*y, by
      linear_combination (x*y^3) * hs⟩
  have c12 : y * (y + 3 * s) * ((x + 3 * s) * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-9*s^2*y - s*y^2, -27*s^3 - 9*s^2*x - 2*s*x*y, by
      linear_combination (18*s^2*x*y - 9*s^2*y^2 + 3*s*x^2*y + 3*s*x*y^2 + x^2*y^2) * hs⟩
  have c13 : y * (y + 3 * s) * ((x + 3 * s) * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-2*s*y^2 - 3*s*y, -27*s^3 - 9*s^2*x + 9*s^2*y - s*x*y, by
      linear_combination (18*s^2*x*y - 9*s^2*y^2 + 6*s*x^2*y - 9*s*x*y^2 + 3*s*x*y + 3*s*y^3 + x*y^3) * hs⟩
  have c14 : y * (y + 3 * s) * (y * (x - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-2*s*y^2, -9*s^2*y - s*x*y, by
      linear_combination (6*s*x*y^2 - 3*s*y^3 + x*y^3) * hs⟩
  have c15 : y * (y + 3 * s) * (y * (y - 3 * s)) ∈ J :=
    Ideal.mem_span_pair.mpr ⟨-4*s*y^2, -9*s^2*y - 2*s*x*y + 3*s*y^2, by
      linear_combination (6*s*x*y^2 - 3*s*y^3 + y^4) * hs⟩
  -- the product lies in J
  have hprod : Ideal.span {x, y} * Ideal.span {x, y + 3 * s} * Ideal.span {x + 3 * s, y} *
      Ideal.span {x - 3 * s, y - 3 * s} ≤ J := by
    rw [mul_assoc, Ideal.span_pair_mul_span_pair, Ideal.span_pair_mul_span_pair,
      Ideal.span_mul_span', Ideal.span_le, Set.mul_subset_iff]
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  -- pairwise coprimality
  have k12 : IsCoprime (Ideal.span {x, y}) (Ideal.span {x, y + 3 * s}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨-2 * y, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      2 * (y + 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have k13 : IsCoprime (Ideal.span {x, y}) (Ideal.span {x + 3 * s, y}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨-2 * x, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      2 * (x + 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have k14 : IsCoprime (Ideal.span {x, y}) (Ideal.span {x - 3 * s, y - 3 * s}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨2 * x, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      -2 * (x - 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have k23 : IsCoprime (Ideal.span {x, y + 3 * s}) (Ideal.span {x + 3 * s, y}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨-2 * x, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      2 * (x + 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have k24 : IsCoprime (Ideal.span {x, y + 3 * s}) (Ideal.span {x - 3 * s, y - 3 * s}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨2 * x, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      -2 * (x - 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have k34 : IsCoprime (Ideal.span {x + 3 * s, y}) (Ideal.span {x - 3 * s, y - 3 * s}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨2 * y, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      -2 * (y - 3 * s), Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), by linear_combination hs⟩
  have hinf : Ideal.span {x, y} ⊓ Ideal.span {x, y + 3 * s} ⊓ Ideal.span {x + 3 * s, y} ⊓
      Ideal.span {x - 3 * s, y - 3 * s} =
      Ideal.span {x, y} * Ideal.span {x, y + 3 * s} * Ideal.span {x + 3 * s, y} *
        Ideal.span {x - 3 * s, y - 3 * s} := by
    rw [← Ideal.mul_eq_inf_of_isCoprime k12, ← Ideal.mul_eq_inf_of_isCoprime (k13.mul_left k23),
      ← Ideal.mul_eq_inf_of_isCoprime ((k14.mul_left k24).mul_left k34)]
  -- J lies in the intersection
  have hle : J ≤ Ideal.span {x, y} ⊓ Ideal.span {x, y + 3 * s} ⊓ Ideal.span {x + 3 * s, y} ⊓
      Ideal.span {x - 3 * s, y - 3 * s} := by
    rw [hJ, Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    simp only [SetLike.mem_coe, Ideal.mem_inf, Ideal.mem_span_pair]
    rcases hp with rfl | rfl
    · exact ⟨⟨⟨⟨2 * x - 4 * y + 1, 0, by ring⟩, ⟨2 * x - 4 * y + 1, 0, by ring⟩⟩,
        ⟨2 * x, -4 * x, by linear_combination x * hs⟩⟩,
        ⟨2 * x, -4 * x, by linear_combination x * hs⟩⟩
    · exact ⟨⟨⟨⟨0, 2 * y - 4 * x + 1, by ring⟩, ⟨-4 * y, 2 * y, by linear_combination y * hs⟩⟩,
        ⟨0, 2 * y - 4 * x + 1, by ring⟩⟩,
        ⟨-4 * y, 2 * y, by linear_combination y * hs⟩⟩
  exact ⟨le_antisymm (hinf ▸ hle) hprod, le_antisymm hle (hinf ▸ hprod)⟩

theorem main_proof : type_of% @OMA.S_arxiv_2510_00679.main := by
  refine ⟨?_, ?_⟩
  · intro a b
    simp only [p₁, p₂, map_mul, map_add, map_sub, map_one, eval_X, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inl ⟨h1, ?_⟩))
        linear_combination (1 / 2 : ℂ) * h2 + 2 * h1
      · refine Or.inr (Or.inl ⟨?_, h2⟩)
        linear_combination (1 / 2 : ℂ) * h1 + 2 * h2
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
        · linear_combination (-1 / 6 : ℂ) * h1 - (1 / 3 : ℂ) * h2
        · linear_combination (-1 / 3 : ℂ) * h1 - (1 / 6 : ℂ) * h2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · have hs : (6 : MvPolynomial (Fin 2) ℂ) * C (1 / 6) = 1 := by
      rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 6, ← C_mul]
      norm_num
    have hc : (C (1 / 2) : MvPolynomial (Fin 2) ℂ) = 3 * C (1 / 6) := by
      rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 3, ← C_mul]
      norm_num
    have := key (X 0) (X 1) (C (1 / 6)) hs
    simpa only [p₁, p₂, I₁, I₂, I₃, I₄, hc] using this

end OMA.Proof_arxiv_2510_00679

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_00679.main :=
  OMA.Proof_arxiv_2510_00679.main_proof
