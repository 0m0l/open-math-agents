import OMAStatements.S_mo_478118
import Mathlib

namespace OMA.W213

open OMA.S_mo_478118

instance instNonemptyInv (n : ℕ) : Nonempty (InvertibleMatrix n) :=
  ⟨⟨1, by simp⟩⟩

instance instMulActionInv (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

lemma smul_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    (σ • A).val = A.val.submatrix σ.symm id := rfl

instance instContSMulInv (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  continuous_const_smul σ := by
    apply Continuous.subtype_mk
    show Continuous fun A : InvertibleMatrix n => A.val.submatrix σ.symm id
    exact (continuous_subtype_val).matrix_submatrix _ _

lemma isOpen_inv (n : ℕ) : IsOpen {A : Mat n | A.det ≠ 0} :=
  isOpen_ne_fun (continuous_id.matrix_det) continuous_const

instance instLCMat (n : ℕ) : LocallyCompactSpace (Mat n) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))

instance instSCMat (n : ℕ) : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance instSCInv (n : ℕ) : SecondCountableTopology (InvertibleMatrix n) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instLCInv (n : ℕ) : LocallyCompactSpace (InvertibleMatrix n) :=
  (isOpen_inv n).locallyCompactSpace

instance instCancelInv (n : ℕ) : IsCancelSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  left_cancel' σ A B h := by
    have := congrArg (σ⁻¹ • ·) h
    simpa using this
  right_cancel' σ τ A h := by
    by_contra hne
    have : ∃ i, σ.symm i ≠ τ.symm i := by
      by_contra hc
      push Not at hc
      apply hne
      have : σ.symm = τ.symm := Equiv.ext hc
      simpa using congrArg Equiv.symm this
    obtain ⟨i, hi⟩ := this
    have hv := congrArg Subtype.val h
    rw [smul_val, smul_val] at hv
    have hrow : A.val (σ.symm i) = A.val (τ.symm i) := by
      funext j
      have := congrFun (congrFun hv i) j
      simpa using this
    exact A.property (Matrix.det_zero_of_row_eq hi hrow)

lemma setoid_eq (n : ℕ) : rowSetoid n = MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  apply Setoid.ext
  intro a b
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, inv_smul_smul σ a⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, inv_smul_smul σ b⟩

end OMA.W213

open OMA.W213 OMA.S_mo_478118 in
open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  rw [setoid_eq n]
  set G := Equiv.Perm (Fin n)
  set X := OMA.S_mo_478118.InvertibleMatrix n
  have hcov : IsCoveringMap (Quotient.mk (MulAction.orbitRel G X)) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)).isCoveringMap
  refine ⟨hcov, inferInstance, ContinuousConstSMul.secondCountableTopology, by rw [Module.finrank_matrix]; simp, ?_⟩
  choose φ hφs hφe using hcov.isLocalHomeomorph
  have hemb : Topology.IsOpenEmbedding (Subtype.val : X → Mat n) :=
    (isOpen_inv n).isOpenEmbedding_subtypeVal
  let ι : OpenPartialHomeomorph X (Mat n) := hemb.toOpenPartialHomeomorph Subtype.val
  have hι : ∀ c : X, ι.symm c.val = c := fun c => hemb.toOpenPartialHomeomorph_left_inv
  refine ⟨{ atlas := Set.range fun A : X => (φ A).symm.trans ι
            chartAt := fun y => (φ y.out).symm.trans ι
            mem_chart_source := ?_
            chart_mem_atlas := fun y => ⟨y.out, rfl⟩ }, ?_⟩
  · intro y
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, by simp [ι]⟩
    have : y = φ y.out y.out := by rw [← hφe]; exact (Quotient.out_eq y).symm
    have h2 := (φ y.out).map_source (hφs y.out)
    rw [← this] at h2
    simpa using h2
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    intro M hM
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, Set.mem_inter_iff, Set.mem_preimage,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, OpenPartialHomeomorph.symm_source] at hM
    obtain ⟨⟨hMt, haA⟩, hpB, -⟩ := hM
    have hMr : M ∈ Set.range (Subtype.val : X → Mat n) := by
      simpa only [ι, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using hMt
    obtain ⟨a, rfl⟩ := hMr
    rw [hι] at haA hpB
    have hbB : (φ B).symm (φ A a) ∈ (φ B).source := (φ B).map_target hpB
    have hpb : (φ B) ((φ B).symm (φ A a)) = φ A a := (φ B).right_inv hpB
    have hq : Quotient.mk (MulAction.orbitRel G X) ((φ B).symm (φ A a)) =
        Quotient.mk (MulAction.orbitRel G X) a := by
      have h1 := congrFun (hφe B) ((φ B).symm (φ A a))
      have h2 := congrFun (hφe A) a
      rw [h1, h2]
      exact hpb
    obtain ⟨σ, hσ⟩ := Quotient.exact hq
    let L : Mat n → Mat n := fun N => N.submatrix σ.symm id
    have hL : ContDiff ℝ ⊤ L := by
      first
      | fun_prop
      | exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_apply_apply ℝ ℝ (σ.symm i) j
    let O : Set X := (φ A).source ∩ (σ • ·) ⁻¹' (φ B).source
    have hOo : IsOpen O :=
      (φ A).open_source.inter ((φ B).open_source.preimage (continuous_const_smul σ))
    have ha : a ∈ O := ⟨haA, by show σ • a ∈ (φ B).source; rw [show σ • a = _ from hσ]; exact hbB⟩
    have hO : Subtype.val '' O ∈ nhds a.val := (hemb.isOpenMap O hOo).mem_nhds ⟨a, ha, rfl⟩
    have key : ∀ c ∈ O,
        (((φ A).symm.trans ι).symm.trans ((φ B).symm.trans ι)) c.val = L c.val := by
      intro c hc
      simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [hι]
      have h3 : (φ A) c = (φ B) (σ • c) := by
        rw [← congrFun (hφe A) c, ← congrFun (hφe B) (σ • c)]
        exact (Quotient.sound (MulAction.mem_orbit c σ)).symm
      rw [h3, (φ B).left_inv hc.2]
      rfl
    show ContDiffWithinAt ℝ ⊤ (((φ A).symm.trans ι).symm.trans ((φ B).symm.trans ι)) _ a.val
    refine (hL.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ (key a ha)
    exact eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset hO (by rintro _ ⟨c, hc, rfl⟩; exact key c hc))
