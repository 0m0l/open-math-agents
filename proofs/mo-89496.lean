import OMAStatements.S_mo_89496
import Mathlib

open scoped lp

namespace MO89496Aux
open OMA.S_mo_89496

lemma part1 : ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ),
      IsSelfAdjoint T → (∀ i, T (b i) = a i • b i) →
      (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  intro E ι _ _ _ T b a hT hb
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    apply Submodule.mem_iSup_of_mem ⟨a i, hi⟩
    simp [LinearMap.mem_ker, hb i]
  · rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply iSup_le
    rintro ⟨l, hl⟩ x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero] at hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← b.tsum_inner_mul_inner y x]
    have key : ∀ i, inner ℝ y (b i) * inner ℝ (b i) x = 0 := by
      intro i
      by_cases hi : 0 < a i
      · have : b i ∈ Submodule.span ℝ (b '' {i | 0 < a i}) :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have h0 := (Submodule.mem_orthogonal _ _).mp hy _ this
        rw [real_inner_comm] at h0
        simp [h0]
      · have h1 : inner ℝ (T (b i)) x = inner ℝ (b i) (T x) := hT.isSymmetric _ _
        rw [hb i, hx, inner_smul_left, inner_smul_right] at h1
        simp at h1
        rcases h1 with h | h
        · exfalso; linarith [not_lt.mp hi]
        · simp [h]
    simp [key]

noncomputable def std : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

lemma memw : Memℓp (fun n : ℕ => (1/2 : ℝ) ^ n) 2 := by
  apply memℓp_gen
  have : (fun n : ℕ => ‖(1/2 : ℝ) ^ n‖ ^ (2 : ENNReal).toReal) = fun n => (1/4 : ℝ) ^ n := by
    ext n
    rw [show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast]
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num), ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [this]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

noncomputable def w : ℓ²(ℕ, ℝ) := ⟨fun n : ℕ => (1/2 : ℝ) ^ n, memw⟩

lemma w_not_mem : w ∉ Submodule.span ℝ (Set.range std) := by
  intro h
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset c.support
  have h1 := std.orthonormal.inner_right_finsupp c N
  rw [Finsupp.linearCombination_apply, hc, ← std.repr_apply_apply] at h1
  rw [Finsupp.notMem_support_iff] at hN
  rw [hN] at h1
  have : std.repr w N = (1/2 : ℝ) ^ N := rfl
  rw [this] at h1
  have : (0 : ℝ) < (1/2) ^ N := by positivity
  linarith

lemma w_ne : w ≠ 0 := by
  intro h
  have : (w : ℕ → ℝ) 0 = 0 := by rw [h]; rfl
  have h2 : (w : ℕ → ℝ) 0 = 1 := by show (1/2 : ℝ) ^ 0 = 1; simp
  rw [h2] at this; norm_num at this

noncomputable def v : ℓ²(ℕ, ℝ) := ‖w‖⁻¹ • w

lemma v_norm : ‖std 0‖ = ‖v‖ := by
  rw [std.orthonormal.1 0, v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w_ne)]

noncomputable def R : ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ) := (ℝ ∙ (std 0 - v))ᗮ.reflection

noncomputable def b' : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (R.trans std.repr)

lemma b'0 : b' 0 = v := by
  classical
  rw [← b'.repr_symm_single]
  show (R.trans std.repr).symm (lp.single 2 0 1) = v
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, std.repr_symm_single, R, Submodule.reflection_symm]
  exact Submodule.reflection_sub v_norm

lemma part2 : ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  refine ⟨ℕ, ℕ, std, b', fun h => w_not_mem ?_⟩
  have hv : v ∈ Submodule.span ℝ (Set.range b') := Submodule.subset_span ⟨0, b'0⟩
  rw [← h] at hv
  have : w = ‖w‖ • v := by
    rw [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr w_ne), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hv

end MO89496Aux

theorem OMA.solution : type_of% @OMA.S_mo_89496.main :=
  ⟨MO89496Aux.part1, MO89496Aux.part2⟩
