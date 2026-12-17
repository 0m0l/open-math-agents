import OMAStatements.S_mo_374265
import Mathlib

open Complex Set
open OMA.S_mo_374265

theorem OMA.solution : type_of% @OMA.S_mo_374265.main := by
  have hF : Differentiable ℂ F := by
    change Differentiable ℂ (fun z : ℂ => z ^ 2)
    exact differentiable_id.pow 2
  have hS : S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} := by
    ext z
    change (z.re = 0 ∧ (1 + z ^ 2).re > 0) ↔
      (z.re = 0 ∧ |z.im| < 1)
    constructor
    · rintro ⟨hre, hpos⟩
      refine ⟨hre, ?_⟩
      have hcalc : (1 + z ^ 2).re = 1 - z.im ^ 2 := by
        simp [pow_two, hre, sub_eq_add_neg]
      rw [hcalc] at hpos
      rw [abs_lt]
      constructor
      · nlinarith [sq_nonneg (z.im + 1)]
      · nlinarith [sq_nonneg (z.im - 1)]
    · rintro ⟨hre, habs⟩
      refine ⟨hre, ?_⟩
      have hcalc : (1 + z ^ 2).re = 1 - z.im ^ 2 := by
        simp [pow_two, hre, sub_eq_add_neg]
      rw [hcalc]
      have hy : -1 < z.im ∧ z.im < 1 := abs_lt.mp habs
      have hprod : 0 < (1 - z.im) * (1 + z.im) := by
        exact mul_pos (sub_pos.mpr hy.2) (by linarith [hy.1])
      nlinarith
  let e : ℝ → ℂ := fun y => (y : ℂ) * I
  have he : Continuous e := by
    exact Complex.continuous_ofReal.mul continuous_const
  have himage_open : e '' Ioo (-1 : ℝ) 1 = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hS]
      constructor
      · simp [e]
      · simpa [e, abs_lt] using hy
    · intro hz
      rw [hS] at hz
      refine ⟨z.im, ?_, ?_⟩
      · simpa [abs_lt] using hz.2
      · apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
  have hTclosed : IsClosed {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    apply IsClosed.inter
    · exact isClosed_eq continuous_re continuous_const
    · exact isClosed_le (continuous_abs.comp continuous_im) continuous_const
  have hST : S ⊆ {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    intro z hz
    rw [hS] at hz
    exact ⟨hz.1, hz.2.le⟩
  have himage_closed :
      e '' Icc (-1 : ℝ) 1 = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · simp [e]
      · simpa [e, abs_le] using hy
    · intro hz
      refine ⟨z.im, ?_, ?_⟩
      · simpa [abs_le] using hz.2
      · apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
  have hclosure : closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    apply Subset.antisymm
    · exact closure_minimal hST hTclosed
    · intro z hz
      have hyI : z.im ∈ Icc (-1 : ℝ) 1 := by
        simpa [abs_le] using hz.2
      have hy_cl : z.im ∈ closure (Ioo (-1 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
        exact hyI
      have hm : e z.im ∈ closure (e '' Ioo (-1 : ℝ) 1) :=
        image_closure_subset_closure_image he ⟨z.im, hy_cl, rfl⟩
      rw [himage_open] at hm
      have heq : e z.im = z := by
        apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
      rwa [heq] at hm
  have hcompact : IsCompact (closure S) := by
    rw [hclosure, ← himage_closed]
    exact isCompact_Icc.image he
  have hzeroS : (0 : ℂ) ∈ S := by
    rw [hS]
    norm_num
  have huzero : u 0 = 0 := by
    norm_num [u, F]
  have hmax : ∀ z ∈ closure S, u z ≤ u 0 := by
    intro z hz
    rw [hclosure] at hz
    have huz : u z = -z.im ^ 2 := by
      simp [u, F, pow_two, hz.1]
    rw [huz, huzero]
    exact neg_nonpos.mpr (sq_nonneg z.im)
  have hnonconst : ∃ z ∈ S, u z ≠ u 0 := by
    refine ⟨(⟨0, 1 / 2⟩ : ℂ), ?_, ?_⟩
    · rw [hS]
      norm_num
    · norm_num [u, F, pow_two]
  exact ⟨isOpen_univ, hF, hS, hclosure, hcompact, subset_univ _,
    hzeroS, huzero, hmax, hnonconst⟩
