import OMAStatements.S_mo_139101

open OMA.S_mo_139101
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace OMA.P_mo_139101

universe u v

variable {G : Type u} [Group G]

private noncomputable def evaluation {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : G →* (H →L[ℂ] H)) (v : H) :
    GroupAlgebra G →ₗ[ℂ] H :=
  (ContinuousLinearMap.apply ℂ H v).toLinearMap.comp
    (MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π).toLinearMap

private lemma evaluation_translate {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : G →* (H →L[ℂ] H)) (v : H) (h : G) (x : GroupAlgebra G) :
    evaluation π v (delta h * x) = π h (evaluation π v x) := by
  simp [evaluation, delta]

private lemma evaluation_sub_translate {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : G →* (H →L[ℂ] H)) (v : H) (h : G) (x : GroupAlgebra G) :
    evaluation π v ((delta h - 1) * x) = (π h - 1) (evaluation π v x) := by
  simp [sub_mul, evaluation_translate]

private lemma complex_inner_self {H : Type v} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private noncomputable abbrev coefficientForm {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : GroupAlgebra G →ₗ[ℂ] H) :
    PreInnerProductSpace.Core ℂ (GroupAlgebra G) where
  inner x y := ⟪T x, T y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

private lemma scalar_of_rep [TopologicalSpace G] :
    HasSeparatingRepresentations G → ScalarCriterion G := by
  intro h g hg
  obtain ⟨H, _, _, _, π, hπ, hiso, hsep⟩ := h g hg
  have hex : ∃ v : H, π g v ≠ v := by
    by_contra! he
    apply hsep
    ext v
    simpa using he v
  obtain ⟨v, hv⟩ := hex
  let T := evaluation π v
  refine ⟨coefficientForm T, ?_, ?_, ?_⟩
  · intro h x y
    change ⟪evaluation π v (delta h * x), evaluation π v (delta h * y)⟫_ℂ = _
    rw [evaluation_translate, evaluation_translate]
    exact (LinearMap.norm_map_iff_inner_map_map (π h)).mp (hiso h) _ _
  · intro ε hε
    have ht : Tendsto (fun h : G => π h) (𝓝 1) (𝓝 (1 : H →L[ℂ] H)) := by
      simpa only [map_one] using (hπ.continuousAt (x := (1 : G))).tendsto
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with h hh x
    have hd : ‖π h - 1‖ ≤ ε := (by simpa only [dist_eq_norm] using hh.le)
    have hnorm : ‖(π h - 1) (T x)‖ ≤ ε * ‖T x‖ :=
      (le_opNorm (π h - 1) (T x)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    change (⟪T ((delta h - 1) * x), T ((delta h - 1) * x)⟫_ℂ).re ≤
      ε ^ 2 * (⟪T x, T x⟫_ℂ).re
    simp only [T, evaluation_sub_translate, complex_inner_self]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  · change 0 < (⟪T (delta g - 1), T (delta g - 1)⟫_ℂ).re
    have hne : T (delta g - 1) ≠ 0 := by
      simpa [T, evaluation, delta, sub_eq_zero] using hv
    rw [complex_inner_self]
    exact pow_pos (norm_pos_iff.mpr hne) _

private def FormSpace (_B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) := GroupAlgebra G

private noncomputable instance (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :
    AddCommGroup (FormSpace B) := inferInstanceAs (AddCommGroup (GroupAlgebra G))

private noncomputable instance (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :
    Module ℂ (FormSpace B) := inferInstanceAs (Module ℂ (GroupAlgebra G))

private noncomputable abbrev formCore (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :
    PreInnerProductSpace.Core ℂ (FormSpace B) where
  inner x y := B.inner x y
  conj_inner_symm := B.conj_inner_symm
  re_inner_nonneg := B.re_inner_nonneg
  add_left := B.add_left
  smul_left := B.smul_left

private noncomputable instance (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :
    SeminormedAddCommGroup (FormSpace B) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := formCore B)

private noncomputable instance (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :
    InnerProductSpace ℂ (FormSpace B) := InnerProductSpace.ofCore (formCore B)

omit [Group G] in
private lemma form_norm_sq (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G))
    (x : FormSpace B) : ‖x‖ ^ 2 = (B.inner x x).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

open UniformSpace

private abbrev HilbertForm (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G)) :=
  Completion (FormSpace B)

variable (B : PreInnerProductSpace.Core ℂ (GroupAlgebra G))

private abbrev toForm (x : GroupAlgebra G) : FormSpace B := x

private abbrev fromForm (x : FormSpace B) : GroupAlgebra G := x

private noncomputable def translateLinear (h : G) : FormSpace B →ₗ[ℂ] FormSpace B where
  toFun x := toForm B (delta h * fromForm B x)
  map_add' x y := mul_add (delta h) (fromForm B x) (fromForm B y)
  map_smul' r x := mul_smul_comm r (delta h) (fromForm B x)

variable (hinv : ∀ h : G, ∀ x y, B.inner (delta h * x) (delta h * y) = B.inner x y)

include hinv in
private lemma translateLinear_norm (h : G) (x : FormSpace B) :
    ‖translateLinear B h x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [form_norm_sq, form_norm_sq]
  exact congrArg Complex.re (hinv h x x)

private noncomputable def translate (h : G) : FormSpace B →L[ℂ] FormSpace B :=
  (translateLinear B h).mkContinuous 1 fun x => by
    rw [translateLinear_norm B hinv, one_mul]

private lemma translate_apply (h : G) (x : FormSpace B) :
    translate B hinv h x = toForm B (delta h * fromForm B x) := rfl

private noncomputable def formRep : G →* (HilbertForm B →L[ℂ] HilbertForm B) where
  toFun h := (translate B hinv h).completion
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [completion_apply_coe, translate_apply, one_apply_eq_self]
      congr 1
      change delta (1 : G) * fromForm B x = fromForm B x
      simp only [delta, map_one, one_mul]
  map_mul' h k := by
    apply ContinuousLinearMap.ext
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [mul_apply_eq_comp, completion_apply_coe, translate_apply]
      congr 1
      change delta (h * k) * fromForm B x = delta h * (delta k * fromForm B x)
      simp only [delta, map_mul, mul_assoc]

private lemma formRep_on_coe (h : G) (x : FormSpace B) :
    formRep B hinv h (x : HilbertForm B) = (toForm B (delta h * fromForm B x) : HilbertForm B) := by
  exact completion_apply_coe (translate B hinv h) x

private lemma formRep_isometric (h : G) (x : HilbertForm B) :
    ‖formRep B hinv h x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    simp only [formRep_on_coe, Completion.norm_coe]
    exact translateLinear_norm B hinv h x

private lemma formRep_sub_on_coe (h : G) (x : FormSpace B) :
    (formRep B hinv h - 1) (x : HilbertForm B) =
      (toForm B ((delta h - 1) * fromForm B x) : HilbertForm B) := by
  simp only [sub_apply, formRep_on_coe, one_apply_eq_self, ← Completion.coe_sub]
  congr 1
  change delta h * fromForm B x - fromForm B x = (delta h - 1) * fromForm B x
  rw [sub_mul, one_mul]

private lemma formRep_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (hlocal : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ x,
      (B.inner ((delta h - 1) * x) ((delta h - 1) * x)).re ≤
        ε ^ 2 * (B.inner x x).re) :
    Continuous (formRep B hinv) := by
  apply continuous_of_tendsto_nhds_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [hlocal (ε / 2) hhalf] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (opNorm_le_bound _ hhalf.le ?_) (by linarith)
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [formRep_sub_on_coe, Completion.norm_coe, Completion.norm_coe]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hhalf.le (norm_nonneg _))).mp
    rw [mul_pow, form_norm_sq, form_norm_sq]
    exact hh x

private lemma rep_of_scalar [TopologicalSpace G] [IsTopologicalGroup G] :
    ScalarCriterion G → HasSeparatingRepresentations G := by
  intro h g hg
  obtain ⟨B, hinv, hlocal, hdetect⟩ := h g hg
  refine ⟨HilbertForm B, inferInstance, inferInstance, inferInstance, formRep B hinv,
    formRep_continuous B hinv hlocal, formRep_isometric B hinv, ?_⟩
  intro he
  have hz : (formRep B hinv g - 1) (toForm B 1 : HilbertForm B) = 0 := by
    simp [he]
  have hzero := congrArg (fun z : HilbertForm B => ‖z‖) hz
  simp only [formRep_sub_on_coe, Completion.norm_coe, norm_zero] at hzero
  have hs := form_norm_sq B (toForm B ((delta g - 1) * 1))
  rw [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hs
  exact (ne_of_gt hdetect) (by simpa only [mul_one] using hs.symm)

section Counterexample

private abbrev SmallPerm := Equiv.Perm (Fin 3)

local instance : TopologicalSpace SmallPerm := ⊥
local instance : DiscreteTopology SmallPerm := ⟨rfl⟩

local instance : IsTopologicalGroup SmallPerm where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private def stabilizerZero : Subgroup SmallPerm where
  carrier := {p | p 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a 0 = 0 at ha
    change b 0 = 0 at hb
    exact (congrArg a hb).trans ha
  inv_mem' {a} ha := by
    change a 0 = 0 at ha
    change a.symm 0 = 0
    apply a.injective
    simpa only [Equiv.apply_symm_apply] using ha.symm

private abbrev stabilizers (_ : ℕ) : Subgroup SmallPerm := stabilizerZero

private abbrev RestrictedGroup :=
  RestrictedProduct (fun _ : ℕ => SmallPerm) (fun n => (stabilizers n : Set SmallPerm))
    Filter.cofinite

private lemma stabilizer_open (i : ℕ) : IsOpen (stabilizers i : Set SmallPerm) :=
  isOpen_discrete _

local instance : Fact (∀ i : ℕ, IsOpen (stabilizers i : Set SmallPerm)) :=
  ⟨stabilizer_open⟩

local instance (i : ℕ) : CompactSpace (stabilizers i) :=
  isCompact_iff_compactSpace.mp (Set.toFinite _).isCompact

private abbrev RegularSpace := EuclideanSpace ℂ SmallPerm

private noncomputable def regularShift (h : SmallPerm) : RegularSpace ≃ₗᵢ[ℂ] RegularSpace :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft h)

private lemma regularShift_apply (h : SmallPerm) (v : RegularSpace) (i : SmallPerm) :
    (regularShift h v).ofLp i = v.ofLp (h⁻¹ * i) := rfl

private noncomputable def regularRep : SmallPerm →* (RegularSpace →L[ℂ] RegularSpace) where
  toFun h := (regularShift h).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    apply (WithLp.ext_iff 2).2
    funext i
    change (regularShift 1 v).ofLp i = v.ofLp i
    simp [regularShift_apply]
  map_mul' h k := by
    apply ContinuousLinearMap.ext
    intro v
    apply (WithLp.ext_iff 2).2
    funext i
    change (regularShift (h * k) v).ofLp i = (regularShift h (regularShift k v)).ofLp i
    simp [regularShift_apply, mul_assoc]

private lemma regularRep_separates {h : SmallPerm} (hh : h ≠ 1) : regularRep h ≠ 1 := by
  classical
  intro he
  let v : RegularSpace := WithLp.toLp 2 (fun i : SmallPerm => if i = 1 then (1 : ℂ) else 0)
  have hc := congrArg (fun f : RegularSpace →L[ℂ] RegularSpace => (f v).ofLp h) he
  change (regularShift h v).ofLp h = v.ofLp h at hc
  simp [regularShift_apply, v, hh] at hc

private lemma restrictedGroup_separates : HasSeparatingRepresentations RestrictedGroup := by
  intro g hg
  obtain ⟨i, hi⟩ : ∃ i : ℕ, g i ≠ 1 := by
    by_contra! h
    exact hg (RestrictedProduct.ext _ _ fun i => h i)
  let ev : RestrictedGroup →* SmallPerm := RestrictedProduct.evalMonoidHom _ (B := stabilizers) i
  refine ⟨RegularSpace, inferInstance, inferInstance, inferInstance, regularRep.comp ev,
    ?_, ?_, regularRep_separates hi⟩
  · exact (continuous_of_discreteTopology (f := regularRep)).comp
      (RestrictedProduct.continuous_eval i)
  · intro h v
    exact (regularShift (ev h)).norm_map v

private def flipOther : SmallPerm := Equiv.swap 1 2

private def flipZero : SmallPerm := Equiv.swap 0 1

private lemma flipOther_mem : flipOther ∈ stabilizerZero := by
  change flipOther 0 = 0
  decide

private lemma flipped_not_mem : flipZero * flipOther * flipZero⁻¹ ∉ stabilizerZero := by
  change (flipZero * flipOther * flipZero⁻¹) 0 ≠ 0
  decide

private lemma restrictedGroup_not_sin : ¬ HasSmallInvariantNeighborhoods RestrictedGroup := by
  intro h
  let U : Set RestrictedGroup := {x | ∀ i, x i ∈ stabilizers i}
  have hU : U ∈ 𝓝 (1 : RestrictedGroup) :=
    (RestrictedProduct.isOpen_forall_mem stabilizer_open).mem_nhds (fun i => (stabilizers i).one_mem)
  obtain ⟨V, hV, hVU, hconj⟩ := h U hU
  let s (n : ℕ) : ∀ i : ℕ, stabilizers i := Pi.mulSingle n ⟨flipOther, flipOther_mem⟩
  let e : (∀ i : ℕ, stabilizers i) → RestrictedGroup := RestrictedProduct.structureMap _ _ cofinite
  have hs : Tendsto s atTop (𝓝 (1 : ∀ i : ℕ, stabilizers i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop i] with n hni
    exact (Pi.mulSingle_eq_of_ne (M := fun j : ℕ => ↥(stabilizers j)) hni.symm
      (⟨flipOther, flipOther_mem⟩ : stabilizers n)).symm
  have he : Continuous e := (RestrictedProduct.isOpenEmbedding_structureMap stabilizer_open).continuous
  have hE : Tendsto e (𝓝 (1 : ∀ i : ℕ, stabilizers i)) (𝓝 (1 : RestrictedGroup)) :=
    he.continuousAt.tendsto
  have hsee : Tendsto (e ∘ s) atTop (𝓝 (1 : RestrictedGroup)) := hE.comp hs
  obtain ⟨n, hn⟩ := (hsee.eventually hV).exists
  let a : RestrictedGroup := RestrictedProduct.mulSingle stabilizers n flipZero
  have hmem := hVU (hconj a (e (s n)) hn) n
  apply flipped_not_mem
  simpa only [a, e, s, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
    RestrictedProduct.mulSingle_eq_same, RestrictedProduct.structureMap_apply,
    Pi.mulSingle_eq_same, Subtype.coe_mk] using hmem

private lemma sin_gap : HasSeparatingNonSINExample :=
  ⟨RestrictedGroup, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    restrictedGroup_separates, restrictedGroup_not_sin⟩

end Counterexample

end OMA.P_mo_139101

theorem OMA.solution : type_of% @OMA.S_mo_139101.main := by
  refine ⟨?_, OMA.P_mo_139101.sin_gap⟩
  intro G _ _ _ _ _
  exact ⟨OMA.P_mo_139101.scalar_of_rep, OMA.P_mo_139101.rep_of_scalar⟩
