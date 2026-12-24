import OMAStatements.S_mo_385007

namespace OMA.S_mo_385007.Helper

open scoped Manifold ContDiff Bundle
open Bundle ContinuousLinearMap

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {F K Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
  {G L Z : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace L] [TopologicalSpace Z] [ChartedSpace L Z]
  {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ F K}
  {D : ModelWithCorners ℂ G L}

private lemma trivial_coord (x₀ x : X) (v : Trivial X ℂ x) :
    (trivializationAt ℂ (Trivial X ℂ) x₀).continuousLinearMapAt ℂ x v = v := by
  have hx : x ∈ (trivializationAt ℂ (Trivial X ℂ) x₀).baseSet := Set.mem_univ _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx]
  rfl

section Smooth

variable [IsManifold I 1 X] [IsManifold J 1 Y]

private lemma coord_comp (x₀ x : X) (y₀ y : Y)
    (hy : y ∈ (trivializationAt F (TangentSpace J) y₀).baseSet)
    (a : TangentSpace J y →L[ℂ] ℂ) (b : TangentSpace I x →L[ℂ] TangentSpace J y) :
    inCoordinates E (TangentSpace I) ℂ (Trivial X ℂ) x₀ x x₀ x (a.comp b) =
    (inCoordinates F (TangentSpace J) ℂ (Trivial Y ℂ) y₀ y y₀ y a).comp
      (inCoordinates E (TangentSpace I) F (TangentSpace J) x₀ x y₀ y b) := by
  ext v
  simp only [inCoordinates, comp_apply, trivial_coord,
    Trivialization.symmL_continuousLinearMapAt _ hy]

private lemma smooth_lift (f : X → Y) (a : ∀ x, TangentSpace J (f x) →L[ℂ] ℂ)
    (ha : ContMDiff I (cotModel J) ∞ (fun x ↦ (⟨f x, a x⟩ : Cotangent J Y))) :
    HolomorphicOne I (fun x ↦ (a x).comp (mfderiv I J f x)) := by
  intro x₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have h := (contMDiffAt_hom_bundle _).mp (ha x₀)
  have hf : ContMDiffAt I J ∞ f x₀ := h.1
  have hd := hf.contMDiffWithinAt.mfderivWithin_const (s := Set.univ)
    (m := ∞) (by simp) (Set.mem_univ _) uniqueMDiffOn_univ
  rw [mfderivWithin_univ, contMDiffWithinAt_univ] at hd
  apply (h.2.clm_comp hd).congr_of_eventuallyEq
  have hy := (trivializationAt F (TangentSpace J) (f x₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [hf.continuousAt hy] with x hx
  exact coord_comp x₀ x (f x₀) (f x) hx (a x) (mfderiv I J f x)

private lemma smooth_pull {f : X → Y} {a : OneForm (X := Y) J}
    (hf : ContMDiff I J ∞ f) (ha : HolomorphicOne J a) :
    HolomorphicOne I (pull I J f a) := by
  unfold HolomorphicOne at ha
  exact smooth_lift f (fun x ↦ a (f x)) (ha.comp hf)

private lemma smooth_dz :
    HolomorphicOne (X := ℂ) 𝓘(ℂ, ℂ) (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) := by
  intro z
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℂ ℂ)).congr_of_eventuallyEq
  filter_upwards with x
  ext
  simp only [inCoordinates, comp_apply, trivial_coord, TangentBundle.symmL_model_space]
  rfl

private lemma smooth_taut [IsManifold I ∞ X] :
    HolomorphicOne (cotModel I) (tautological (X := X) I) := by
  exact smooth_lift (fun p : Cotangent I X ↦ p.1) (fun p ↦ p.2) contMDiff_id

private lemma smooth_add {a b : OneForm (X := X) I}
    (ha : HolomorphicOne I a) (hb : HolomorphicOne I b) :
    HolomorphicOne I (fun x ↦ a x + b x) := by
  exact ContMDiff.add_section (F := E →L[ℂ] ℂ)
    (V := fun x : X ↦ TangentSpace I x →L[ℂ] Trivial X ℂ x) (s := a) (t := b) ha hb

private lemma smooth_contact [IsManifold I ∞ X] :
    HolomorphicOne (contactModel I) (normalizedContact (X := X) I) := by
  exact smooth_add (smooth_pull contMDiff_fst (smooth_taut (X := X) (I := I)))
    (smooth_pull contMDiff_snd smooth_dz)

private lemma necessity {w : Form (X := X) I 2} {a : OneForm (X := Y) J}
    (ha : HolomorphicOne J a) (hr : Realizes I J w a) : Exact I w := by
  obtain ⟨f, hf, _, _, he⟩ := hr
  exact ⟨_, smooth_pull hf ha, he⟩

end Smooth

private lemma pull_comp {f : X → Y} {g : Y → Z} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J D ∞ g) (a : OneForm (X := Z) D) :
    pull I J f (pull J D g a) = pull I D (g ∘ f) a := by
  funext x
  unfold pull
  rw [mfderiv_comp x (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  rfl

private lemma pull_id (a : OneForm (X := X) I) : pull I I id a = a := by
  funext x
  unfold pull
  rw [mfderiv_id]
  rfl

private lemma section_inj {f : X → Y} {r : Y → X} (hf : ContMDiff I J ∞ f)
    (hr : ContMDiff J I ∞ r) (h : r ∘ f = id) (x : X) :
    Function.Injective (mfderiv I J f x) := by
  have hi : Function.Injective (mfderiv I I (r ∘ f) x) := by
    rw [h, mfderiv_id]
    exact Function.injective_id
  rw [mfderiv_comp x (hr.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)] at hi
  exact fun v u e ↦ hi (congrArg (mfderiv J I r (f x)) e)

private lemma extend {w : Form (X := X) I 2} {a : OneForm (X := Y) J}
    {b : OneForm (X := Z) D} {s : Y → Z} {r : Z → Y}
    (hs : ContMDiff J D ∞ s) (hr : ContMDiff D J ∞ r) (h : r ∘ s = id)
    (hab : pull J D s b = a) (hw : Realizes I J w a) :
    Realizes I D w b := by
  obtain ⟨f, hf, he, hi, hw⟩ := hw
  have hl : Function.LeftInverse r s := fun y ↦ congrFun h y
  refine ⟨s ∘ f, hs.comp hf, (hl.isEmbedding hr.continuous hs.continuous).comp he, ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x (hs.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
    exact (section_inj hs hr h (f x)).comp (hi x)
  · rw [← pull_comp hf hs, hab, hw]

variable [IsManifold J 1 Y]

private lemma graph_pull {a : OneForm (X := Y) J} (ha : HolomorphicOne J a) :
    pull J (cotModel J) (fun y ↦ (⟨y, a y⟩ : Cotangent J Y)) (tautological J) = a := by
  let s : Y → Cotangent J Y := fun y ↦ ⟨y, a y⟩
  have hs : ContMDiff J (cotModel J) ∞ s := ha
  have hp : ContMDiff (cotModel J) J ∞ (TotalSpace.proj : Cotangent J Y → Y) :=
    contMDiff_proj _
  have h := pull_comp hs hp a
  change pull J (cotModel J) s (pull (cotModel J) J TotalSpace.proj a) = pull J J id a at h
  rw [pull_id] at h
  exact h

private lemma contact_pull :
    pull (cotModel J) (contactModel J) (fun p : Cotangent J Y ↦ (p, (0 : ℂ)))
      (normalizedContact J) = tautological J := by
  let s : Cotangent J Y → ContactChart J Y := fun p ↦ (p, 0)
  have hs : ContMDiff (cotModel J) (contactModel J) ∞ s :=
    contMDiff_id.prodMk contMDiff_const
  have h₁ := pull_comp hs contMDiff_fst (tautological J)
  have h₂ := pull_comp hs contMDiff_snd (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)
  change pull (cotModel J) (contactModel J) s _ = pull (cotModel J) (cotModel J) id _ at h₁
  rw [pull_id] at h₁
  funext p
  apply ContinuousLinearMap.ext
  intro v
  have e₁ := DFunLike.congr_fun (congrFun h₁ p) v
  have e₂ := DFunLike.congr_fun (congrFun h₂ p) v
  change _ = mfderiv (cotModel J) 𝓘(ℂ, ℂ) (fun _ : Cotangent J Y ↦ (0 : ℂ)) p v at e₂
  rw [mfderiv_const, zero_apply] at e₂
  change _ = (0 : ℂ) at e₂
  exact (congrArg₂ (· + ·) e₁ e₂).trans (add_zero _)

private lemma cotangent_of_exact [IsManifold I 1 X] {w : Form (X := X) I 2}
    {f : X → Y} {r : Y → X} (hf : ContMDiff I J ∞ f) (hr : ContMDiff J I ∞ r)
    (h : r ∘ f = id) (hw : Exact I w) :
    Realizes I (cotModel J) w (tautological (X := Y) J) := by
  obtain ⟨a, ha, he⟩ := hw
  have hb := smooth_pull hr ha
  have hp : ContMDiff (cotModel J) J ∞ (TotalSpace.proj : Cotangent J Y → Y) :=
    contMDiff_proj _
  refine extend (s := fun y ↦ (⟨y, pull J I r a y⟩ : Cotangent J Y)) hb hp rfl
    (graph_pull hb) ?_
  have hl : Function.LeftInverse r f := fun x ↦ congrFun h x
  refine ⟨f, hf, hl.isEmbedding hr.continuous hf.continuous, section_inj hf hr h, ?_⟩
  rw [pull_comp hf hr, h, pull_id, he]

private lemma contact_of_cotangent {w : Form (X := X) I 2}
    (hw : Realizes I (cotModel J) w (tautological (X := Y) J)) :
    Realizes I (contactModel J) w (normalizedContact (X := Y) J) := by
  exact extend (s := fun p : Cotangent J Y ↦ (p, (0 : ℂ)))
    (contMDiff_id.prodMk contMDiff_const) contMDiff_fst rfl contact_pull hw

end OMA.S_mo_385007.Helper

open scoped Manifold ContDiff
open OMA.S_mo_385007 OMA.S_mo_385007.Helper

theorem OMA.solution : type_of% @OMA.S_mo_385007.main := by
  intro n W _ _ _ _ _ w _
  constructor
  · intro k
    let I := (𝓘(ℂ, Space n)).prod 𝓘(ℂ, Space k)
    have hf : ContMDiff 𝓘(ℂ, Space n) I ∞ (fun x : W ↦ (x, (0 : Space k))) :=
      contMDiff_id.prodMk contMDiff_const
    have hc := cotangent_of_exact (w := w) hf contMDiff_fst rfl
    exact ⟨⟨hc, necessity smooth_taut⟩,
      ⟨fun h ↦ contact_of_cotangent (hc h), necessity smooth_contact⟩⟩
  · intro E _ _ _ Y _ _ _ _ _ a ha
    exact necessity ha
