import OMAStatements.S_mo_495395

/-!
Credit: @bigdegenenergy

For a pair with global smooth real coordinates, replace the given isotopy by
straight-line interpolation in those coordinates. A continuous injection of the
line is strictly monotone in one of the two directions, so the endpoint is chosen
to be the identity or reflection, with the same orientation as the initial map.
This also covers nonsurjective embeddings and embeddings with corners. In this
case no pre-existing isotopy is needed. The complementary problem is left open.
-/

namespace OMA.R_mo_495395_R1

open scoped Manifold ContDiff
open OMA.S_mo_495395 (IsSmoothingIsotopy)

private lemma interpolate_lt (t : unitInterval) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    (1 - (t : ℝ)) * a + (t : ℝ) * c < (1 - (t : ℝ)) * b + (t : ℝ) * d := by
  by_cases ht : (t : ℝ) = 1
  · simpa [ht] using hcd
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hab (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)))
      (mul_le_mul_of_nonneg_left hcd.le t.property.1)

/-- On the real line one can interpolate to a linear equivalence while retaining
an embedding at every time. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Injective f →
    ∃ e : ℝ ≃L[ℝ] ℝ, ∀ t : unitInterval,
      Topology.IsEmbedding (fun x => (1 - (t : ℝ)) * f x + (t : ℝ) * e x)

/-- The straight-line hypothesis, proved for both possible orders on the image. -/
theorem realLineInterpolation : H1 := by
  intro f hf hinj
  rcases hf.strictMono_of_inj hinj with hmono | hanti
  · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, fun t => ?_⟩
    change Topology.IsEmbedding (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * x)
    have hct : Continuous (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * x) := by
      fun_prop
    apply StrictMono.isEmbedding_of_ordConnected _ (isPreconnected_range hct).ordConnected
    exact fun _ _ hxy => interpolate_lt t (hmono hxy) hxy
  · refine ⟨ContinuousLinearEquiv.neg ℝ, fun t => ?_⟩
    change Topology.IsEmbedding (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * (-x))
    have hct : Continuous (fun x : ℝ => (1 - (t : ℝ)) * f x + (t : ℝ) * (-x)) := by
      fun_prop
    apply StrictMono.isEmbedding_of_ordConnected (β := ℝᵒᵈ)
    · exact fun _ _ hxy => interpolate_lt t (hanti hxy) (neg_lt_neg hxy)
    · exact (isPreconnected_range (β := ℝᵒᵈ) hct).ordConnected

private lemma globalChart_mem {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (q : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    q.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact q.contMDiff.contMDiffOn
  · exact q.symm.contMDiff.contMDiffOn

private lemma linearInGlobalCharts {E V X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    (a : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (b : Y ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V)
    (e : E ≃L[ℝ] V) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun x => b.symm (e (a x))) := by
  refine ⟨?_, b.symm.toHomeomorph.isEmbedding.comp
    (e.toHomeomorph.isEmbedding.comp a.toHomeomorph.isEmbedding)⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := PUnit)
  intro x
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ E PUnit).trans e)
    a.toHomeomorph.toOpenPartialHomeomorph b.toHomeomorph.toOpenPartialHomeomorph
    (by simp) (by simp) (globalChart_mem a) (globalChart_mem b) (by simp) ?_
  intro u _
  change b (b.symm (e (a (a.symm u)))) = e u
  simp

-- Use small copies for the open case, so its formulation does not depend on the
-- universes of the original manifolds. The atlases on the copies are transported.
private lemma smallManifold {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    ∃ (Y : Type) (t : TopologicalSpace Y) (c : @ChartedSpace E inferInstance Y t),
      letI := t
      letI := c
      IsManifold 𝓘(ℝ, E) ∞ Y ∧ Nonempty (X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Y) := by
  let lc : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let metric : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let Y : Type := Set.range f
  let q : X ≃ₜ Y := hf.toHomeomorph
  let C : ChartedSpace E Y :=
    { atlas := (fun c => q.symm.transOpenPartialHomeomorph c) '' atlas E X
      chartAt := fun y => q.symm.transOpenPartialHomeomorph (chartAt E (q.symm y))
      mem_chart_source := fun y => mem_chart_source E (q.symm y)
      chart_mem_atlas := fun y => ⟨_, chart_mem_atlas E (q.symm y), rfl⟩ }
  let grp : HasGroupoid Y (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    constructor
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    simp only [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, Homeomorph.symm_symm,
      ← OpenPartialHomeomorph.trans_assoc]
    rw [OpenPartialHomeomorph.trans_assoc c.symm q.toOpenPartialHomeomorph
      q.symm.toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.self_trans_symm, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_refl]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc hd
  let S : IsManifold 𝓘(ℝ, E) ∞ Y := IsManifold.mk' 𝓘(ℝ, E) ∞ Y
  refine ⟨Y, inferInstance, C, S, ⟨⟨q.toEquiv, ?_, ?_⟩⟩⟩
  · intro x
    let a : OpenPartialHomeomorph X E := chartAt E x
    let b : OpenPartialHomeomorph Y E := q.symm.transOpenPartialHomeomorph a
    have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
      (contDiffGroupoid ∞ 𝓘(ℝ, E)).subset_maximalAtlas (chart_mem_atlas E x)
    have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y :=
      (contDiffGroupoid ∞ 𝓘(ℝ, E)).subset_maximalAtlas ⟨a, chart_mem_atlas E x, rfl⟩
    have hx : x ∈ a.source := mem_chart_source E x
    have hy : q x ∈ b.source := by
      change q.symm (q x) ∈ a.source
      simpa using hx
    apply (contMDiffAt_iff_of_mem_maximalAtlas (f := (q : X → Y)) ha hb hx hy).2
    refine ⟨q.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun z => a (q.symm (q (a.symm z)))) _ (a x)
    have eq : (fun z => a (q.symm (q (a.symm z)))) =ᶠ[nhds (a x)] id := by
      filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
      simp [a.right_inv hz]
    exact (contDiffAt_id.congr_of_eventuallyEq eq).contDiffWithinAt
  · intro y
    let a : OpenPartialHomeomorph X E := chartAt E (q.symm y)
    let b : OpenPartialHomeomorph Y E := q.symm.transOpenPartialHomeomorph a
    have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
      (contDiffGroupoid ∞ 𝓘(ℝ, E)).subset_maximalAtlas (chart_mem_atlas E (q.symm y))
    have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y :=
      (contDiffGroupoid ∞ 𝓘(ℝ, E)).subset_maximalAtlas ⟨a, chart_mem_atlas E (q.symm y), rfl⟩
    have hx : q.symm y ∈ a.source := mem_chart_source E (q.symm y)
    have hy : y ∈ b.source := hx
    apply (contMDiffAt_iff_of_mem_maximalAtlas (f := (q.symm : Y → X)) hb ha hy hx).2
    refine ⟨q.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun z => a (q.symm (q (a.symm z)))) _ (a (q.symm y))
    have eq : (fun z => a (q.symm (q (a.symm z)))) =ᶠ[nhds (a (q.symm y))] id := by
      filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
      simp [a.right_inv hz]
    exact (contDiffAt_id.congr_of_eventuallyEq eq).contDiffWithinAt

private lemma pullChart_mem {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (q : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Y) (c : OpenPartialHomeomorph Y E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y) :
    q.toHomeomorph.transOpenPartialHomeomorph c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp q.contMDiff.contMDiffOn (fun _ hx => hx)
  · exact q.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)

private lemma transportSmoothEmbedding {E V X X' Y Y' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    [TopologicalSpace Y'] [ChartedSpace V Y'] [IsManifold 𝓘(ℝ, V) ∞ Y']
    (a : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X') (b : Y ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ Y')
    {f : X' → Y'} (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun x => b.symm (f (a x))) := by
  refine ⟨?_, b.symm.toHomeomorph.isEmbedding.comp
    (hf.isEmbedding.comp a.toHomeomorph.isEmbedding)⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := hf.isImmersion.complement)
  intro x
  have h := hf.isImmersion.isImmersionOfComplement_complement.isImmersionAt (a x)
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts h.equiv
    (a.toHomeomorph.transOpenPartialHomeomorph h.domChart)
    (b.toHomeomorph.transOpenPartialHomeomorph h.codChart)
    h.mem_domChart_source (by simpa using h.mem_codChart_source)
    (pullChart_mem a _ h.domChart_mem_maximalAtlas)
    (pullChart_mem b _ h.codChart_mem_maximalAtlas) ?_ ?_
  · intro z hz
    change b (b.symm (f (a z))) ∈ h.codChart.source
    simpa using h.mapsto_domChart_source_codChart_source hz
  · intro z hz
    have hz' : z ∈ (h.domChart.extend 𝓘(ℝ, E)).target := hz
    have hw := h.writtenInCharts hz'
    change h.codChart (f (h.domChart.symm z)) = _ at hw
    change h.codChart (b (b.symm (f (a (a.symm (h.domChart.symm z)))))) = _
    simpa only [Diffeomorph.apply_symm_apply] using hw

private lemma transportIsotopy {n m : ℕ} {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y']
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X']
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Y']
    (a : X ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ X')
    (b : Y ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯ Y')
    {h : X' → Y'} {F : X' × unitInterval → Y'} (hF : IsSmoothingIsotopy n m h F) :
    IsSmoothingIsotopy n m (fun x => b.symm (h (a x)))
      (fun p => b.symm (F (a p.1, p.2))) := by
  refine ⟨b.symm.continuous.comp (hF.1.comp
    ((a.continuous.comp continuous_fst).prodMk continuous_snd)), ?_, ?_, ?_⟩
  · intro t
    exact b.symm.toHomeomorph.isEmbedding.comp ((hF.2.1 t).comp a.toHomeomorph.isEmbedding)
  · intro x
    exact congrArg b.symm (hF.2.2.1 (a x))
  · exact transportSmoothEmbedding a b hF.2.2.2

/-- The remaining pairs, stated for small copies: at least one manifold lacks
    global smooth real coordinates. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (N M : Type)
    [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
    [SecondCountableTopology N] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    (h : N → M),
    ¬ (Nonempty (N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, ℝ)⟯ ℝ) ∧
       Nonempty (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, ℝ)⟯ ℝ)) →
    Topology.IsEmbedding h →
    (∃ F : N × unitInterval → M, IsSmoothingIsotopy n m h F) →
    ∃ G : N × unitInterval → M, IsSmoothingIsotopy n m h G ∧
      ∀ x : N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (fun t => G (x, Set.projIcc 0 1 zero_le_one t)) unitInterval

theorem main : H1 → H2 → type_of% @OMA.S_mo_495395.main := by
  classical
  intro line rest n m N M _ _ _ _ _ _ _ _ _ _ h hh old
  by_cases coords :
    Nonempty (N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, ℝ)⟯ ℝ) ∧
    Nonempty (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, ℝ)⟯ ℝ)
  · rcases coords with ⟨⟨a⟩, ⟨b⟩⟩
    let f : ℝ → ℝ := fun u => b (h (a.symm u))
    have hf : Continuous f := b.continuous.comp (hh.continuous.comp a.symm.continuous)
    have hi : Function.Injective f := b.toEquiv.injective.comp
      (hh.injective.comp a.symm.toEquiv.injective)
    obtain ⟨e, he⟩ := line f hf hi
    let G : N × unitInterval → M := fun p =>
      b.symm ((1 - (p.2 : ℝ)) * f (a p.1) + (p.2 : ℝ) * e (a p.1))
    refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have ht : Continuous (fun p : N × unitInterval => (p.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact b.symm.continuous.comp (((continuous_const.sub ht).mul
        (hf.comp (a.continuous.comp continuous_fst))).add
        (ht.mul (e.continuous.comp (a.continuous.comp continuous_fst))))
    · intro t
      exact b.symm.toHomeomorph.isEmbedding.comp ((he t).comp a.toHomeomorph.isEmbedding)
    · intro x
      simp [G, f]
    · -- Identify the endpoint with a linear equivalence in full model-space charts.
      let c : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
        a.symm.mfderivToContinuousLinearEquiv (by simp) 0
      let d : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
        b.symm.mfderivToContinuousLinearEquiv (by simp) 0
      have hend := linearInGlobalCharts (a.trans c.toDiffeomorph) (b.trans d.toDiffeomorph)
        ((c.symm.trans e).trans d)
      have eq : (fun x => (b.trans d.toDiffeomorph).symm
          (((c.symm.trans e).trans d) ((a.trans c.toDiffeomorph) x))) =
          (fun x => G (x, 1)) := by
        funext x
        simp [G, Diffeomorph.coe_trans, ContinuousLinearEquiv.trans_apply,
          ← ContinuousLinearEquiv.symm_toDiffeomorph]
      rwa [← eq]
    · intro x
      let track : ℝ → ℝ := fun t => (1 - t) * f (a x) + t * e (a x)
      have hs : ContDiff ℝ ∞ track := by
        dsimp [track]
        fun_prop
      refine (b.symm.contMDiff.comp hs.contMDiff).contMDiffOn.congr ?_
      intro t ht
      simp [G, track, Set.projIcc_of_mem zero_le_one ht]
  · obtain ⟨N', tN, cN, sN, ⟨a⟩⟩ := smallManifold (E := EuclideanSpace ℝ (Fin n)) (X := N)
    obtain ⟨M', tM, cM, sM, ⟨b⟩⟩ := smallManifold (E := EuclideanSpace ℝ (Fin m)) (X := M)
    let tn := tN
    let tm := tM
    let cn := cN
    let cm := cM
    let sn := sN
    let sm := sM
    let tn2 := a.toHomeomorph.t2Space
    let tm2 := b.toHomeomorph.t2Space
    let snc := a.symm.toHomeomorph.secondCountableTopology
    let smc := b.symm.toHomeomorph.secondCountableTopology
    let h' : N' → M' := fun x => b (h (a.symm x))
    have hcoords : ¬ (Nonempty (N' ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, ℝ)⟯ ℝ) ∧
        Nonempty (M' ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, ℝ)⟯ ℝ)) := by
      rintro ⟨⟨p⟩, ⟨q⟩⟩
      exact coords ⟨⟨a.trans p⟩, ⟨b.trans q⟩⟩
    have hh' : Topology.IsEmbedding h' := b.toHomeomorph.isEmbedding.comp
      (hh.comp a.symm.toHomeomorph.isEmbedding)
    have old' : ∃ F' : N' × unitInterval → M', IsSmoothingIsotopy n m h' F' := by
      obtain ⟨F, hF⟩ := old
      exact ⟨_, transportIsotopy a.symm b.symm hF⟩
    obtain ⟨G', hG', hs⟩ := rest n m N' M' h' hcoords hh' old'
    refine ⟨fun p => b.symm (G' (a p.1, p.2)), ?_, ?_⟩
    · have hback : (fun x => b.symm (h' (a x))) = h := by
        funext x
        simp [h']
      simpa only [hback] using transportIsotopy a b hG'
    · intro x
      exact b.symm.contMDiff.comp_contMDiffOn (hs (a x))

end OMA.R_mo_495395_R1
