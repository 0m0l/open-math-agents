import OMAStatements.S_mo_512332
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OMA.S_mo_512332_Aux

open Module Set Filter Topology OMA.S_mo_512332
open scoped Manifold ContDiff

private lemma exists_smooth_zero_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (C : Set M) (hC : IsClosed C) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, f x = 0 ↔ x ∈ C := by
  obtain ⟨f, hf, -, h0, -⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed (I := I) hC isClosed_empty (disjoint_empty C)
  exact ⟨f, hf, fun x => (h0 x).symm⟩

private lemma upperSemicontinuous_finrank_hzero {M : Type*} [TopologicalSpace M] {n : ℕ}
    {D : M → EndSpace n} (hD : Continuous D) :
    UpperSemicontinuous (fun x => finrank ℝ (Hzero (D x))) := by
  intro x a ha
  let R := LinearMap.range (D x).toLinearMap
  obtain ⟨s, hs⟩ := (D x).toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (D x).toLinearMap.range_rangeRestrict
  let U : R →L[ℝ] (Fin n → ℝ) := s.toContinuousLinearMap
  have hc : Continuous (fun y => (D y).comp U) :=
    ((ContinuousLinearMap.compL ℝ R (Fin n → ℝ) (Fin n → ℝ)).flip U).continuous.comp hD
  have hi : Function.Injective ((D x).comp U) := by
    intro v w h
    have he : ∀ z : R, D x (U z) = z.val := fun z =>
      congrArg Subtype.val (LinearMap.congr_fun hs z)
    exact Subtype.ext ((he v).symm.trans (h.trans (he w)))
  have hev : ∀ᶠ y in 𝓝 x, Function.Injective ((D y).comp U) :=
    hc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  filter_upwards [hev] with y hy
  have hinj : Function.Injective ((D y).toLinearMap.rangeRestrict.comp U.toLinearMap) := by
    intro v w h
    exact hy (congrArg Subtype.val h)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  refine lt_of_le_of_lt ?_ ha
  change finrank ℝ (LinearMap.ker (D y).toLinearMap) ≤ finrank ℝ (LinearMap.ker (D x).toLinearMap)
  apply Nat.le_of_add_le_add_left (a := finrank ℝ R)
  exact (Nat.add_le_add_right hr _).trans_eq
    ((D y).toLinearMap.finrank_range_add_finrank_ker.trans
      (D x).toLinearMap.finrank_range_add_finrank_ker.symm)

private noncomputable def diagCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EndSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c =>
        ∑ i : Fin n, c i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (Pi.single i 1))
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [mul_smul, Finset.smul_sum] }

private lemma diagCLM_apply {n : ℕ} (c v : Fin n → ℝ) (j : Fin n) :
    diagCLM n c v j = c j * v j := by
  simp [diagCLM, Pi.single_apply]

private lemma finrank_hzero_diagCLM {n m : ℕ} (hm : m ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i : Fin n, c i = 0 ↔ i.val + 1 ≤ m) :
    finrank ℝ (Hzero (diagCLM n c)) = m := by
  let e : Hzero (diagCLM n c) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v j => v.val ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun i => if h : i.val < m then w ⟨i.val, h⟩ else 0, by
          rw [LinearMap.mem_ker]
          ext j
          change diagCLM n c _ j = 0
          rw [diagCLM_apply]
          by_cases hj : j.val < m
          · have hcj : c j = 0 := (hc j).mpr hj
            simp [hcj]
          · simp [hj]⟩
      left_inv := fun v => by
        ext i
        by_cases hi : i.val < m
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hv : diagCLM n c v.val i = 0 := by
            have := v.property
            rw [LinearMap.mem_ker] at this
            exact congrFun this i
          rw [diagCLM_apply] at hv
          have hci : c i ≠ 0 := fun h0 => hi ((hc i).mp h0)
          exact ((mul_eq_zero.mp hv).resolve_left hci).symm
      right_inv := fun w => by
        ext j
        simp [j.isLt] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end OMA.S_mo_512332_Aux

open Module Set Filter Topology OMA.S_mo_512332 OMA.S_mo_512332_Aux
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_512332.main := by
  classical
  intro E H M _ _ _ _ I _ _ _ _ _
  have hpart1 : ∀ (n : ℕ) (k : M → ℕ),
      (∃ D : M → EndSpace n, ContMDiff I 𝓘(ℝ, EndSpace n) ∞ D ∧
        ∀ x, finrank ℝ (Hzero (D x)) = k x) ↔
      (∀ x, k x ≤ n) ∧ UpperSemicontinuous k := by
    intro n k
    constructor
    · rintro ⟨D, hD, hk⟩
      refine ⟨fun x => ?_, ?_⟩
      · rw [← hk x]
        simpa using Submodule.finrank_le (Hzero (D x))
      · simpa [hk] using upperSemicontinuous_finrank_hzero hD.continuous
    · rintro ⟨hk_le, hk_usc⟩
      have hex : ∀ i : Fin n, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
          ∀ x, f x = 0 ↔ i.val + 1 ≤ k x := fun i =>
        exists_smooth_zero_iff I {x | i.val + 1 ≤ k x} (hk_usc.isClosed_preimage (i.val + 1))
      choose f hf hf0 using hex
      refine ⟨fun x => diagCLM n (fun i => f i x), ?_, ?_⟩
      · have hpi : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (fun x i => f i x) :=
          contMDiff_pi_space.mpr hf
        exact (diagCLM n).contDiff.comp_contMDiff hpi
      · intro x
        exact finrank_hzero_diagCLM (hk_le x) (fun i => f i x) (fun i => hf0 i x)
  refine ⟨hpart1, ?_⟩
  intro C hC hC_not_open
  let k : M → ℕ := fun x => if x ∈ C then 1 else 0
  have hk_le : ∀ x, k x ≤ 1 := by
    intro x
    by_cases hx : x ∈ C <;> simp [k, hx]
  have hk_usc : UpperSemicontinuous k := by
    intro x a ha
    by_cases hx : x ∈ C
    · rw [show k x = 1 by simp [k, hx]] at ha
      exact Eventually.of_forall fun y => lt_of_le_of_lt (hk_le y) ha
    · filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      simpa [k, hx, show y ∉ C from hy] using ha
  obtain ⟨D, hD, hDk⟩ := (hpart1 1 k).mpr ⟨hk_le, hk_usc⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · intro x hx
    simp [hDk, k, hx]
  · intro x hx
    simp [hDk, k, hx]
  · intro hloc
    apply hC_not_open
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hloc x] with y hy
    obtain ⟨e⟩ := hy
    have hdim := e.finrank_eq
    rw [hDk y, hDk x] at hdim
    by_contra hyC
    simp [k, hx, hyC] at hdim
