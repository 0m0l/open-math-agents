import OMAStatements.S_mo_299195

open OMA.S_mo_299195
open scoped OMA.S_mo_299195 Topology
open Filter Function Topology

namespace OMA.P_mo_299195

private theorem traceZero_ext {u v : TraceZero} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem trace_algebraMap (q : ℚ) : trace (algebraMap ℚ Qbar q) = q := by
  unfold trace
  rw [Algebra.normalizedTrace_algebraMap_apply ℚ ℚ Qbar, Algebra.normalizedTrace_self_apply]

private theorem trace_galois (g : GaloisGroup) (x : Qbar) : trace (g x) = trace x :=
  Algebra.normalizedTrace_map ℚ Qbar g.toAlgHom x

private theorem coordinates_recover (x : Qbar) :
    (coordinates x).2.val + algebraMap ℚ Qbar (coordinates x).1 = x := by
  exact sub_add_cancel x _

private theorem coordinates_injective : Injective coordinates := by
  intro x y h
  rw [← coordinates_recover x, ← coordinates_recover y, h]

private theorem coordinates_surjective : Surjective coordinates := by
  rintro ⟨q, y⟩
  have h : trace (y.val + algebraMap ℚ Qbar q) = q := by
    rw [map_add, y.trace_val, trace_algebraMap, zero_add]
  refine ⟨y.val + algebraMap ℚ Qbar q, Prod.ext h ?_⟩
  apply traceZero_ext
  change y.val + algebraMap ℚ Qbar q - algebraMap ℚ Qbar (trace _) = y.val
  rw [h, add_sub_cancel_right]

private theorem realProductEmbedding :
    IsUniformEmbedding (fun p : ℚ × TraceZero => ((p.1 : ℝ), p.2)) :=
  Rat.isUniformEmbedding_coe_real.prod ⟨IsUniformInducing.id, injective_id⟩

private theorem completionMap_embedding : IsUniformEmbedding completionMap :=
  isUniformEmbedding_comap (realProductEmbedding.injective.comp coordinates_injective)

private theorem coordinates_embedding : IsUniformEmbedding coordinates :=
  realProductEmbedding.of_comp_iff.mp completionMap_embedding

private theorem completionMap_dense : DenseRange completionMap :=
  (Rat.denseRange_cast.prodMap (surjective_id.denseRange : DenseRange (id : TraceZero → TraceZero))).comp
    coordinates_surjective.denseRange realProductEmbedding.isEmbedding.continuous

private theorem nondiscrete : ¬ DiscreteTopology Qbar := by
  intro h
  letI := h
  let z : TraceZero := ⟨0, map_zero trace⟩
  have he : coordinates ∘ algebraMap ℚ Qbar = fun q => (q, z) := by
    funext q
    refine Prod.ext (trace_algebraMap q) (traceZero_ext ?_)
    change algebraMap ℚ Qbar q - algebraMap ℚ Qbar (trace (algebraMap ℚ Qbar q)) = 0
    rw [trace_algebraMap, sub_self]
  have hr : IsEmbedding (algebraMap ℚ Qbar) :=
    coordinates_embedding.isEmbedding.of_comp_iff.mp (he.symm ▸ isEmbedding_prodMkLeft z)
  letI : DiscreteTopology ℚ := hr.discreteTopology
  letI : Subsingleton ℚ := DenselyOrdered.subsingleton_of_discreteTopology
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

private theorem continuous_trace_action : Continuous actOnTraceZero := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply Filter.EventuallyEq.continuousAt (y := actOnTraceZero p)
  have hopen := stabilizer_isOpen_of_isIntegral (K := ℚ) p.2.val
  have hg : ∀ᶠ q : GaloisGroup × TraceZero in 𝓝 p,
      p.1⁻¹ * q.1 ∈ MulAction.stabilizer GaloisGroup p.2.val :=
    (hopen.preimage (continuous_const.mul continuous_fst)).mem_nhds (by simp)
  have hx : ∀ᶠ q : GaloisGroup × TraceZero in 𝓝 p, q.2 = p.2 :=
    ((isOpen_discrete {p.2}).preimage continuous_snd).mem_nhds (by simp)
  filter_upwards [hg, hx] with q hq he
  apply traceZero_ext
  change q.1 q.2.val = p.1 p.2.val
  rw [he]
  change (p.1⁻¹ * q.1) p.2.val = p.2.val at hq
  have hgq := congrArg (fun x : Qbar => p.1 x) hq
  simpa [AlgEquiv.mul_apply] using hgq

private theorem continuous_completion_action : Continuous actOnCompletion :=
  (continuous_fst.comp continuous_snd).prodMk
    (continuous_trace_action.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

private theorem completion_equivariant (g : GaloisGroup) (x : Qbar) :
    completionMap (g x) = actOnCompletion (g, completionMap x) := by
  apply Prod.ext
  · change (trace (g x) : ℝ) = (trace x : ℝ)
    rw [trace_galois]
  · apply traceZero_ext
    change g x - algebraMap ℚ Qbar (trace (g x)) = g (x - algebraMap ℚ Qbar (trace x))
    rw [trace_galois, map_sub, g.commutes]

private theorem continuous_galois : Continuous (fun p : GaloisGroup × Qbar => p.1 p.2) := by
  apply completionMap_embedding.isUniformInducing.isInducing.continuous_iff.mpr
  change Continuous (fun p : GaloisGroup × Qbar => completionMap (p.1 p.2))
  simp_rw [completion_equivariant]
  exact continuous_completion_action.comp
    (continuous_fst.prodMk (completionMap_embedding.isEmbedding.continuous.comp continuous_snd))

private noncomputable def realProductCompletion : AbstractCompletion Qbar where
  space := ℝ × TraceZero
  coe := completionMap
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := completionMap_embedding.isUniformInducing
  dense := completionMap_dense

end OMA.P_mo_299195

open OMA.P_mo_299195

theorem OMA.solution : type_of% @OMA.S_mo_299195.main := by
  refine ⟨completionMap_embedding.isEmbedding.t2Space, nondiscrete, coordinates_embedding,
    coordinates_surjective, continuous_galois, continuous_completion_action,
    completion_equivariant, UniformSpace.Completion.cPkg.compareEquiv realProductCompletion,
    ?_⟩
  intro x
  exact UniformSpace.Completion.cPkg.compare_coe realProductCompletion x
