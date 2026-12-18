import OMAStatements.S_mo_309906
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

-- Problem: mo-309906 (statement written in this run, statements/mo-309906.lean)
-- Credit: @julianibarz

open Matrix OMA.S_mo_309906
open scoped Matrix

namespace OMA.Mo309906

abbrev proj (a : Fin 3 → ℝ) := vecMulVec a a

lemma skew_sq (a : Fin 3 → ℝ) :
    skew3 a * skew3 a = proj a - dotProduct a a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, vecMulVec_apply] <;> ring

lemma proj_sq (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) : proj a * proj a = proj a := by
  simp [vecMulVec_mul_vecMulVec, ha]

lemma proj_skew (a : Fin 3 → ℝ) : proj a * skew3 a = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply] <;> ring

lemma skew_proj (a : Fin 3 → ℝ) : skew3 a * proj a = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply] <;> ring

lemma rod_zero (a : Fin 3 → ℝ) : rodrigues a 0 = 1 := by
  simp [rodrigues]

lemma rod_add (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) (x y : ℝ) :
    rodrigues a (x + y) = rodrigues a x * rodrigues a y := by
  have hk : skew3 a * skew3 a = proj a - 1 := by simpa [ha] using skew_sq a
  simp only [rodrigues, Real.cos_add, Real.sin_add, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, Matrix.mul_one, Matrix.one_mul, proj_sq a ha, proj_skew, skew_proj,
    hk, smul_zero, add_zero]
  module

lemma rod_neg_axis (a : Fin 3 → ℝ) (x : ℝ) :
    rodrigues (-a) x = rodrigues a (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rodrigues, skew3, vecMulVec_apply, smul_eq_mul]

lemma rod_transpose (a : Fin 3 → ℝ) (x : ℝ) :
    (rodrigues a x)ᵀ = rodrigues a (-x) := by
  have hk : (skew3 a)ᵀ = -skew3 a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew3]
  simp [rodrigues, transpose_vecMulVec, hk]

lemma rod_det (a : Fin 3 → ℝ) (x : ℝ) :
    (rodrigues a x).det = (Real.cos x + (1 - Real.cos x) * dotProduct a a) *
      (Real.cos x ^ 2 + Real.sin x ^ 2 * dotProduct a a) := by
  simp [Matrix.det_fin_three, rodrigues, skew3, vecMulVec_apply,
    smul_eq_mul, dotProduct, Fin.sum_univ_three]
  ring

lemma rod_isSO (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) (x : ℝ) :
    IsSO (rodrigues a x) := by
  refine ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [rod_transpose, ← rod_add a ha, add_neg_cancel, rod_zero]
  · rw [rod_det, ha, mul_one, mul_one, add_sub_cancel, one_mul, add_comm]
    exact Real.sin_sq_add_cos_sq x

-- Opposite quarter-turns cancel the part of Rodrigues' formula that is even in the angle.
lemma rod_diff (a : Fin 3 → ℝ) :
    rodrigues a (Real.pi / 2) - rodrigues a (-(Real.pi / 2)) = (2 : ℝ) • skew3 a := by
  simp only [rodrigues, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, sub_zero, one_smul, zero_add]
  module

lemma skew_axis (a : Fin 3 → ℝ) : skew3 a *ᵥ a = 0 := by
  ext i
  fin_cases i <;>
    simp [skew3, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma dot_skew (a v : Fin 3 → ℝ) : dotProduct (skew3 a *ᵥ v) v = 0 := by
  simp [skew3, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma skew_ker (a v : Fin 3 → ℝ) (ha : dotProduct a a = 1) (hv : skew3 a *ᵥ v = 0) :
    v = (dotProduct a v) • a := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M *ᵥ v) (skew_sq a)
  simpa [ha, ← mulVec_mulVec, hv, sub_mulVec, vecMulVec_mulVec, sub_eq_zero,
    eq_comm] using h

lemma rod_axis (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) (x : ℝ) :
    rodrigues a x *ᵥ a = a := by
  simp only [rodrigues, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, ha, show MulOpposite.op (1 : ℝ) = 1 from rfl, one_smul,
    skew_axis, smul_zero, add_zero, ← add_smul, add_sub_cancel]

-- A skew-symmetric matrix can only have zero as a real eigenvalue.
lemma skew_of_eigen (a v : Fin 3 → ℝ) (hv : v ≠ 0)
    (h : ∀ x : ℝ, ∃ l : ℝ, (rodrigues a x + 1) *ᵥ v = l • v) :
    skew3 a *ᵥ v = 0 := by
  obtain ⟨l, hl⟩ := h (Real.pi / 2)
  obtain ⟨m, hm⟩ := h (-(Real.pi / 2))
  have he : (2 : ℝ) • (skew3 a *ᵥ v) = (l - m) • v := by
    rw [← smul_mulVec, ← rod_diff, sub_mulVec, sub_smul]
    simp only [add_mulVec, one_mulVec] at hl hm
    rw [← hl, ← hm]
    abel
  have hh := congrArg (fun w : Fin 3 → ℝ => dotProduct w v) he
  simp only [smul_dotProduct, dot_skew, smul_eq_mul, mul_zero] at hh
  have hdiff : l - m = 0 :=
    (mul_eq_zero.mp hh.symm).resolve_right (fun hz => hv (dotProduct_self_eq_zero.mp hz))
  simpa [hdiff, smul_eq_zero, show (2 : ℝ) ≠ 0 by norm_num] using he

lemma units_parallel (a b v : Fin 3 → ℝ) (ha : dotProduct a a = 1)
    (hb : dotProduct b b = 1) (hv : v ≠ 0)
    (hva : skew3 a *ᵥ v = 0) (hvb : skew3 b *ᵥ v = 0) : b = a ∨ b = -a := by
  have h₁ := skew_ker a v ha hva
  have h₂ := skew_ker b v hb hvb
  have hn : dotProduct b v ≠ 0 := fun h => hv (by simpa [h] using h₂)
  let t := (dotProduct b v)⁻¹ * dotProduct a v
  have ht : b = t • a := by
    have h := congrArg (fun w : Fin 3 → ℝ => (dotProduct b v)⁻¹ • w) (h₂.symm.trans h₁)
    simpa [t, smul_smul, hn] using h
  have hs : t * t = 1 := by
    simpa [ht, dotProduct_smul, smul_dotProduct, ha] using hb
  rcases mul_self_eq_one_iff.mp hs with h | h
  · left
    simpa [h] using ht
  · right
    simpa [h] using ht

lemma skew_commute (a b : Fin 3 → ℝ)
    (h : ∀ x y : ℝ, rodrigues a x * rodrigues b y = rodrigues b y * rodrigues a x) :
    Commute (skew3 a) (skew3 b) := by
  have hh : Commute ((2 : ℝ) • skew3 a) ((2 : ℝ) • skew3 b) := by
    rw [← rod_diff, ← rod_diff]
    have hc (x y : ℝ) : Commute (rodrigues a x) (rodrigues b y) := h x y
    exact (Commute.sub_right (hc _ _) (hc _ _)).sub_left
      (Commute.sub_right (hc _ _) (hc _ _))
  rw [Commute, SemiconjBy] at hh ⊢
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at hh
  exact (smul_right_injective _ (by norm_num : (2 : ℝ) * 2 ≠ 0)) hh

lemma skew_commute_axis (a b : Fin 3 → ℝ) (h : Commute (skew3 a) (skew3 b)) :
    skew3 b *ᵥ a = 0 := by
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) h.eq
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h.eq
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h.eq
  simp [Matrix.mul_apply, Fin.sum_univ_three, skew3] at h0 h1 h2
  ext i
  fin_cases i <;> simp [skew3, mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2

lemma axis_nonzero (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) : a ≠ 0 := by
  rintro rfl
  simp at ha

-- Extend a three-dimensional rotation by the identity on the remaining coordinates.
noncomputable def pad {k : ℕ} (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin k) (Fin 3 ⊕ Fin k) ℝ :=
  fromBlocks M 0 0 1

noncomputable def extend {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  reindexRingEquiv ℝ e (pad M)

lemma extend_one {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n) : extend e 1 = 1 := by
  rw [extend, pad, fromBlocks_one, map_one]

lemma extend_mul {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n)
    (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    extend e (M * N) = extend e M * extend e N := by
  simp [extend, pad, fromBlocks_multiply]

lemma extend_transpose {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : (extend e M)ᵀ = extend e Mᵀ := by
  simp [extend, pad, fromBlocks_transpose]

lemma extend_injective {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n) :
    Function.Injective (extend e) := by
  intro M N h
  have hh := (reindexRingEquiv ℝ e).injective h
  exact congrArg toBlocks₁₁ hh

lemma extend_isSO {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (h : IsSO M) : IsSO (extend e M) := by
  obtain ⟨ho, hd⟩ := h
  refine ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [extend_transpose, ← extend_mul, (mem_orthogonalGroup_iff _ _).1 ho, extend_one]
  · simpa [extend, pad, det_reindex_self, det_fromBlocks_zero₂₁] using hd

lemma extend_fixed {k n : ℕ} (e : Fin 3 ⊕ Fin k ≃ Fin n)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin k) :
    extend e M *ᵥ (Pi.single (e (Sum.inr j)) (1 : ℝ)) = Pi.single (e (Sum.inr j)) 1 := by
  rw [mulVec_single_one]
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i <;> simp [extend, pad, Matrix.col, reindex_apply, Pi.single_apply, Matrix.one_apply]

lemma commute_iff_parallel (a b : Fin 3 → ℝ)
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) :
    (∀ x y : ℝ, rodrigues a x * rodrigues b y = rodrigues b y * rodrigues a x) ↔
      (b = a ∨ b = -a) := by
  constructor
  · intro h
    exact units_parallel a b a ha hb (axis_nonzero a ha) (skew_axis a)
      (skew_commute_axis a b (skew_commute a b h))
  · intro h x y
    have same (u v : ℝ) : rodrigues a u * rodrigues a v =
        rodrigues a v * rodrigues a u := by
      rw [← rod_add a ha, ← rod_add a ha, add_comm]
    rcases h with rfl | rfl
    · exact same x y
    · rw [rod_neg_axis]
      exact same x (-y)

end OMA.Mo309906

open OMA.Mo309906

theorem OMA.solution : type_of% @OMA.S_mo_309906.main := by
  constructor
  · intro a b ha hb
    refine ⟨rod_isSO a ha, ?_, commute_iff_parallel a b ha hb⟩
    constructor
    · rintro ⟨v, hv, h⟩
      apply (commute_iff_parallel a b ha hb).2
      apply units_parallel a b v ha hb hv
      · apply skew_of_eigen a v hv
        intro x
        simpa only [rod_zero] using h x 0
      · apply skew_of_eigen b v hv
        intro y
        simpa only [rod_zero, add_comm (1 : Matrix (Fin 3) (Fin 3) ℝ)] using h 0 y
    · intro h
      refine ⟨a, axis_nonzero a ha, fun x y => ⟨2, ?_⟩⟩
      have hy : rodrigues b y *ᵥ a = a := by
        rcases (commute_iff_parallel a b ha hb).1 h with hh | hh
        · rw [hh]
          exact rod_axis a ha y
        · rw [hh, rod_neg_axis]
          exact rod_axis a ha (-y)
      rw [add_mulVec, rod_axis a ha, hy]
      module
  · intro n hn
    let a : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    let b : Fin 3 → ℝ := fun i => if i = 1 then 1 else 0
    have ha : dotProduct a a = 1 := by norm_num [a, dotProduct, Fin.sum_univ_three]
    have hb : dotProduct b b = 1 := by norm_num [b, dotProduct, Fin.sum_univ_three]
    let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let j : Fin (n - 3) := ⟨0, by omega⟩
    refine ⟨fun x => extend e (rodrigues a x), fun y => extend e (rodrigues b y),
      fun x => ⟨extend_isSO e _ (rod_isSO a ha x), extend_isSO e _ (rod_isSO b hb x)⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [rod_zero, extend_one]
    · intro x y
      simp only [rod_add a ha, extend_mul]
    · simp only [rod_zero, extend_one]
    · intro x y
      simp only [rod_add b hb, extend_mul]
    · by_contra! h
      have hc (x y : ℝ) : rodrigues a x * rodrigues b y = rodrigues b y * rodrigues a x :=
        extend_injective e (by simpa only [extend_mul] using h x y)
      rcases (commute_iff_parallel a b ha hb).1 hc with hp | hp
      · have hh := congrFun hp (0 : Fin 3)
        norm_num [a, b] at hh
      · have hh := congrFun hp (0 : Fin 3)
        norm_num [a, b] at hh
    · let v : Fin n → ℝ := Pi.single (e (Sum.inr j)) 1
      refine ⟨v, ?_, fun x y => ⟨2, ?_⟩⟩
      · intro hv
        have hh := congrFun hv (e (Sum.inr j))
        simp [v] at hh
      · simp only [v, add_mulVec, extend_fixed e _ j]
        module
