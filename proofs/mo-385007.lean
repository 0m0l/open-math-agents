import OMAStatements.S_mo_385007

open OMA.S_mo_385007
open Bundle Filter Function
open scoped Manifold ContDiff Bundle Topology

namespace OMA.P_mo_385007

section Covectors

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X]
  {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
  {J : ModelWithCorners ℂ F K} [IsManifold J ∞ Y]

private noncomputable abbrev tangentTriv (I : ModelWithCorners ℂ E H) [IsManifold I 1 X] (x : X) :=
  trivializationAt E (TangentSpace I) x

private lemma trivial_clm (y z : Y) :
    (trivializationAt ℂ (Bundle.Trivial Y ℂ) y).continuousLinearMapAt ℂ z =
      ContinuousLinearMap.id ℂ ℂ :=
  Bundle.Trivial.continuousLinearMapAt_trivialization ℂ Y ℂ z

omit [IsManifold I ∞ X] in
private lemma covector_components {b : X → Cotangent J Y} {x : X} :
    ContMDiffAt I (cotModel J) ∞ b x ↔
      ContMDiffAt I J ∞ (fun z ↦ (b z).1) x ∧
      ContMDiffAt I 𝓘(ℂ, F →L[ℂ] ℂ) ∞
        (fun z ↦ ContinuousLinearMap.inCoordinates F (TangentSpace J)
          ℂ (Bundle.Trivial Y ℂ) (b x).1 (b z).1 (b x).1 (b z).1 (b z).2) x :=
  contMDiffAt_hom_bundle (IB := J) (IM := I) (n := ∞) b (x₀ := x)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma holomorphic_comp_covector {f : X → Y}
    {b : (x : X) → TangentSpace J (f x) →L[ℂ] ℂ}
    (hf : ContMDiff I J ∞ f)
    (hb : ContMDiff I (cotModel J) ∞ (fun x ↦ (⟨f x, b x⟩ : Cotangent J Y))) :
    HolomorphicOne I (fun x ↦ (b x).comp (mfderiv I J f x)) := by
  intro x
  refine (covector_components (I := I) (J := I)).2 ⟨contMDiffAt_id, ?_⟩
  have ha := ((covector_components (I := I) (J := J)).1 (hb x)).2
  have hd : ContMDiffAt I 𝓘(ℂ, E →L[ℂ] F) ∞
      (inTangentCoordinates I J id f (mfderiv I J f) x) x :=
    (hf x).mfderiv_const (by simp)
  refine (ha.clm_comp hd).congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ z in 𝓝 x, f z ∈ (tangentTriv J (f x)).baseSet :=
    (hf x).continuousAt ((tangentTriv J (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F (TangentSpace J) (f x)))
  filter_upwards [hmem] with z hz
  ext1 v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    trivial_clm, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply, id_eq]
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt _ hz]

lemma holomorphic_pull {f : X → Y} {a : OneForm (X := Y) J}
    (hf : ContMDiff I J ∞ f) (ha : HolomorphicOne J a) :
    HolomorphicOne I (pull I J f a) :=
  holomorphic_comp_covector hf (ha.comp hf)

end Covectors

section Canonical

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X]

private lemma holomorphic_proj :
    ContMDiff (cotModel I) I ∞ (Bundle.TotalSpace.proj : Cotangent I X → X) :=
  contMDiff_proj (fun x : X ↦ TangentSpace I x →L[ℂ] Bundle.Trivial X ℂ x)

lemma holomorphic_tautological :
    HolomorphicOne (cotModel I) (tautological (X := X) I) := by
  apply holomorphic_comp_covector (I := cotModel I) (J := I) holomorphic_proj
  exact contMDiff_id

private lemma holomorphic_dz :
    HolomorphicOne 𝓘(ℂ, ℂ) (X := ℂ) (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) := by
  intro x
  refine (covector_components (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ))).2 ⟨contMDiffAt_id, ?_⟩
  simp only [ContinuousLinearMap.inCoordinates, trivial_clm, TangentBundle.symmL_model_space,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  exact contMDiffAt_const (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ →L[ℂ] ℂ))
    (n := ∞) (x := x) (c := ContinuousLinearMap.id ℂ ℂ)

set_option synthInstance.maxHeartbeats 120000 in
lemma holomorphic_normalizedContact :
    HolomorphicOne (contactModel I) (normalizedContact (X := X) I) := by
  have hfst : HolomorphicOne (contactModel I)
      (pull (contactModel I) (cotModel I) (@Prod.fst (Cotangent I X) ℂ)
        (tautological (X := X) I)) :=
    holomorphic_pull contMDiff_fst holomorphic_tautological
  have hsnd : HolomorphicOne (contactModel I)
      (pull (contactModel I) 𝓘(ℂ, ℂ) (@Prod.snd (Cotangent I X) ℂ)
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)) :=
    holomorphic_pull contMDiff_snd holomorphic_dz
  intro q
  refine (covector_components (I := contactModel I) (J := contactModel I)).2
    ⟨contMDiffAt_id, ?_⟩
  have h₁ := ((covector_components (I := contactModel I) (J := contactModel I)).1 (hfst q)).2
  have h₂ := ((covector_components (I := contactModel I) (J := contactModel I)).1 (hsnd q)).2
  refine (h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Pi.add_apply, add_apply, normalizedContact, map_add]

end Canonical

section Embeddings

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X]
  {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
  {J : ModelWithCorners ℂ F K} [IsManifold J ∞ Y]
  {G L Z : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace L] [TopologicalSpace Z] [ChartedSpace L Z]
  {K' : ModelWithCorners ℂ G L} [IsManifold K' ∞ Z]

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] [IsManifold K' ∞ Z] in
private lemma pull_comp {f : X → Y} {g : Y → Z}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J K' ∞ g)
    (a : OneForm (X := Z) K') :
    pull I J f (pull J K' g a) = pull I K' (g ∘ f) a := by
  funext x
  rw [pull, pull, pull, mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  rfl

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
private lemma derivative_leftInverse {f : X → Y} {g : Y → X}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g) (h : LeftInverse g f) (x : X) :
    LeftInverse (mfderiv J I g (f x)) (mfderiv I J f x) := by
  intro v
  have hc := mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  rw [h.comp_eq_id, mfderiv_id] at hc
  exact hc.symm

lemma realizes_exact {w : Form (X := X) I 2} {a : OneForm (X := Y) J}
    (ha : HolomorphicOne J a) (hr : Realizes I J w a) : Exact I w := by
  obtain ⟨f, hf, _, _, heq⟩ := hr
  exact ⟨pull I J f a, holomorphic_pull hf ha, heq⟩

end Embeddings

section Construction

variable {n : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Space n) W]
  [IsManifold 𝓘(ℂ, Space n) ∞ W]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma graph_embeddings (k : ℕ) {w : Form (X := W) 𝓘(ℂ, Space n) 2}
    (hw : Exact 𝓘(ℂ, Space n) w) :
    let I := (𝓘(ℂ, Space n)).prod 𝓘(ℂ, Space k)
    Realizes 𝓘(ℂ, Space n) (cotModel I) w (tautological (X := W × Space k) I) ∧
    Realizes 𝓘(ℂ, Space n) (contactModel I) w (normalizedContact (X := W × Space k) I) := by
  obtain ⟨a, ha, hda⟩ := hw
  let J := 𝓘(ℂ, Space n)
  let I := J.prod 𝓘(ℂ, Space k)
  let r : W × Space k → W := Prod.fst
  let i : W → W × Space k := fun x ↦ (x, 0)
  have hr : ContMDiff I J ∞ r := contMDiff_fst
  have hi : ContMDiff J I ∞ i := contMDiff_id.prodMk contMDiff_const
  let b := pull I J r a
  have hb : HolomorphicOne I b := holomorphic_pull hr ha
  let s : W × Space k → Cotangent I (W × Space k) := fun x ↦ ⟨x, b x⟩
  let p : Cotangent I (W × Space k) → W × Space k := Bundle.TotalSpace.proj
  have hs : ContMDiff I (cotModel I) ∞ s := hb
  have hp : ContMDiff (cotModel I) I ∞ p := holomorphic_proj
  let g := s ∘ i
  have hg : ContMDiff J (cotModel I) ∞ g := hs.comp hi
  have hrg : LeftInverse (r ∘ p) g := fun _ ↦ rfl
  have htaut : pull J (cotModel I) g (tautological I) = a := by
    have hd (x : W) :
        (mfderiv I J r (i x)).comp
          ((mfderiv (cotModel I) I p (g x)).comp (mfderiv J (cotModel I) g x)) =
            ContinuousLinearMap.id ℂ (TangentSpace J x) := by
      rw [← mfderiv_comp x (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
      change (mfderiv I J r ((p ∘ g) x)).comp _ = _
      rw [← mfderiv_comp x (hr.mdifferentiableAt (by simp))
        ((hp.comp hg).mdifferentiableAt (by simp))]
      exact mfderiv_id
    funext x
    ext1 v
    have h := DFunLike.congr_fun (hd x) v
    change a x ((mfderiv I J r (i x)) ((mfderiv (cotModel I) I p (g x))
      ((mfderiv J (cotModel I) g x) v))) = a x v
    exact congrArg (a x) h
  let j : W → ContactChart I (W × Space k) := fun x ↦ (g x, 0)
  have hj : ContMDiff J (contactModel I) ∞ j := hg.prodMk contMDiff_const
  have hf : ContMDiff (contactModel I) (cotModel I) ∞
      (@Prod.fst (Cotangent I (W × Space k)) ℂ) := contMDiff_fst
  have ht : ContMDiff (contactModel I) 𝓘(ℂ, ℂ) ∞
      (@Prod.snd (Cotangent I (W × Space k)) ℂ) := contMDiff_snd
  have hcontact : pull J (contactModel I) j (normalizedContact I) = a := by
    have h₁ := pull_comp hj hf (tautological (X := W × Space k) I)
    have h₂ := pull_comp hj ht (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)
    funext x
    ext1 v
    change
      (pull J (contactModel I) j
        (pull (contactModel I) (cotModel I) Prod.fst (tautological I))) x v +
      (pull J (contactModel I) j
        (pull (contactModel I) 𝓘(ℂ, ℂ) Prod.snd (fun _ ↦ ContinuousLinearMap.id ℂ ℂ))) x v =
      a x v
    rw [h₁, h₂]
    change (pull J (cotModel I) g (tautological I)) x v +
      (pull J 𝓘(ℂ, ℂ) (fun _ : W ↦ (0 : ℂ)) (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)) x v = a x v
    rw [htaut]
    simp [pull]
    rfl
  have hlj : LeftInverse ((r ∘ p) ∘ (@Prod.fst (Cotangent I (W × Space k)) ℂ)) j :=
    fun _ ↦ rfl
  refine ⟨⟨g, hg, hrg.isEmbedding (hr.comp hp).continuous hg.continuous,
      fun x ↦ (derivative_leftInverse hg (hr.comp hp) hrg x).injective, ?_⟩,
    ⟨j, hj, hlj.isEmbedding ((hr.comp hp).comp hf).continuous hj.continuous,
      fun x ↦ (derivative_leftInverse hj ((hr.comp hp).comp hf) hlj x).injective, ?_⟩⟩
  · rw [htaut, hda]
  · rw [hcontact, hda]

end Construction

end OMA.P_mo_385007

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem OMA.solution : type_of% @OMA.S_mo_385007.main := by
  intro n W _ _ _ _ _ w _
  constructor
  · intro k
    dsimp only
    exact ⟨⟨fun hw ↦ (OMA.P_mo_385007.graph_embeddings k hw).1,
        OMA.P_mo_385007.realizes_exact OMA.P_mo_385007.holomorphic_tautological⟩,
      ⟨fun hw ↦ (OMA.P_mo_385007.graph_embeddings k hw).2,
        OMA.P_mo_385007.realizes_exact OMA.P_mo_385007.holomorphic_normalizedContact⟩⟩
  · intro E _ _ _ Y _ _ _ _ _ a ha h
    exact OMA.P_mo_385007.realizes_exact ha h
