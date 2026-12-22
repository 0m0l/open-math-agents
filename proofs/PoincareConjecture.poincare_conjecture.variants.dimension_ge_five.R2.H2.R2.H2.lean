import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R2

-- Credit: @Namedx2

open ContinuousMap

namespace PuncturedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At time t, push each nonzero point to at least radius t r along its ray. -/
noncomputable def push (r : ℝ) (t : unitInterval) (x : {v : E // v ≠ 0}) :
    {v : E // v ≠ 0} :=
  ⟨max 1 ((t : ℝ) * r / ‖(x : E)‖) • (x : E),
    smul_ne_zero (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' x.property⟩

theorem push_continuous (r : ℝ) :
    Continuous (fun z : unitInterval × {v : E // v ≠ 0} => push r z.1 z.2) := by
  have ht : Continuous (fun z : unitInterval × {v : E // v ≠ 0} => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : unitInterval × {v : E // v ≠ 0} => (z.2 : E)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.max ((ht.mul continuous_const).div hx.norm
    (fun z => (norm_pos_iff.mpr z.2.property).ne'))).smul hx).subtype_mk _

theorem push_zero (r : ℝ) (x : {v : E // v ≠ 0}) : push r 0 x = x := by
  apply Subtype.ext
  simp [push]

theorem push_radius (r : ℝ) (t : unitInterval) (x : {v : E // v ≠ 0}) :
    (t : ℝ) * r ≤ ‖(push r t x : E)‖ := by
  have hpos := norm_pos_iff.mpr x.property
  have hmax : 0 ≤ max 1 ((t : ℝ) * r / ‖(x : E)‖) :=
    le_trans zero_le_one (le_max_left _ _)
  calc
    _ = ((t : ℝ) * r / ‖(x : E)‖) * ‖(x : E)‖ := (div_mul_cancel₀ _ hpos.ne').symm
    _ ≤ max 1 ((t : ℝ) * r / ‖(x : E)‖) * ‖(x : E)‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    _ = _ := by simp [push, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]

theorem push_fixed {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) (x : {v : E // v ≠ 0})
    (hx : r ≤ ‖(x : E)‖) : push r t x = x := by
  have h : (t : ℝ) * r / ‖(x : E)‖ ≤ 1 := by
    apply (div_le_iff₀ (norm_pos_iff.mpr x.property)).mpr
    simpa using (mul_le_mul_of_nonneg_right t.property.2 hr).trans (by simpa using hx)
  apply Subtype.ext
  simp [push, max_eq_left h]

section Pasting

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- Extend a continuous family on an open set by the identity when its support is closed
in the ambient space and contained in the open set. -/
theorem extend_family {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (f : C(T × U, X)) (hfix : ∀ t (u : U), u.val ∉ K → f (t, u) = u.val) :
    ∃ g : C(T × X, X), (∀ t (u : U), g (t, u.val) = f (t, u)) ∧
      ∀ t x, x ∉ K → g (t, x) = x := by
  classical
  let g (z : T × X) := if h : z.2 ∈ U then f (z.1, ⟨z.2, h⟩) else z.2
  have inside (t : T) (u : U) : g (t, u.val) = f (t, u) := by simp [g, u.property]
  have outside (t : T) (x : X) (hx : x ∉ K) : g (t, x) = x := by
    by_cases hu : x ∈ U
    · exact (inside t ⟨x, hu⟩).trans (hfix t ⟨x, hu⟩ hx)
    · simp [g, hu]
  let A : Set (T × X) := Prod.snd ⁻¹' U
  let B : Set (T × X) := Prod.snd ⁻¹' Kᶜ
  have hA : ContinuousOn g A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hx : Continuous (fun z : A => (⟨z.val.2, z.property⟩ : U)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact (f.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk hx)).congr
      (fun z => (inside z.val.1 ⟨z.val.2, z.property⟩).symm)
  have hB : ContinuousOn g B := continuous_snd.continuousOn.congr (fun z hz => outside _ _ hz)
  have cover : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun z => by
    by_cases hz : z.2 ∈ K
    · exact Or.inl (hKU hz)
    · exact Or.inr hz)
  have h := hA.union_of_isOpen hB (hU.preimage continuous_snd) (hK.isOpen_compl.preimage continuous_snd)
  rw [cover, continuousOn_univ] at h
  exact ⟨⟨g, h⟩, inside, outside⟩

end Pasting

variable {X : Type*} [TopologicalSpace X]

/-- Push out a punctured chart inside an ambient space. Closedness of the chart's closed
ball in the ambient punctured space ensures that the deformation extends across the chart. -/
theorem chart_exterior {U : Set X} (hU : IsOpen U) (e : {v : E // v ≠ 0} ≃ₜ U)
    (r : ℝ) (hr : 0 < r)
    (hK : IsClosed ((fun z => (e z : X)) '' {z | ‖(z : E)‖ ≤ r})) :
    Nonempty (X ≃ₕ ↥(((fun z => (e z : X)) '' {z | ‖(z : E)‖ < r})ᶜ)) := by
  classical
  let K : Set X := (fun z => (e z : X)) '' {z | ‖(z : E)‖ ≤ r}
  let S : Set X := (fun z => (e z : X)) '' {z | ‖(z : E)‖ < r}
  have hKU : K ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact (e z).property
  have hSU : S ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact (e z).property
  let f : C(unitInterval × U, X) :=
    ⟨fun z => (e (push r z.1 (e.symm z.2)) : X), continuous_subtype_val.comp (e.continuous.comp
      ((push_continuous r).comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))⟩
  have local_fixed (t : unitInterval) (u : U) (hu : r ≤ ‖(e.symm u : E)‖) :
      f (t, u) = u.val := by simp [f, push_fixed hr.le t _ hu]
  have offK (t : unitInterval) (u : U) (hu : u.val ∉ K) : f (t, u) = u.val := by
    apply local_fixed
    by_contra! h
    exact hu ⟨e.symm u, h.le, congrArg Subtype.val (e.apply_symm_apply u)⟩
  obtain ⟨g, hin, hout⟩ := extend_family hU hK hKU f offK
  have start (x : X) : g (0, x) = x := by
    by_cases hu : x ∈ U
    · exact (hin 0 ⟨x, hu⟩).trans (by simp [f, push_zero])
    · exact hout 0 x (fun h => hu (hKU h))
  have finish (x : X) : g (1, x) ∉ S := by
    by_cases hu : x ∈ U
    · let u : U := ⟨x, hu⟩
      change g (1, u.val) ∉ S
      rw [hin 1 u]
      rintro ⟨z, hz, he⟩
      have heq : z = push r 1 (e.symm u) := e.injective (Subtype.ext he)
      have hge : r ≤ ‖(push r 1 (e.symm u) : E)‖ := by simpa using push_radius r 1 (e.symm u)
      exact hz.not_ge (heq ▸ hge)
    · rw [hout 1 x (fun h => hu (hKU h))]
      exact fun h => hu (hSU h)
  have fixed (t : unitInterval) (x : X) (hx : x ∉ S) : g (t, x) = x := by
    by_cases hu : x ∈ U
    · let u : U := ⟨x, hu⟩
      apply (hin t u).trans
      apply local_fixed
      by_contra! h
      exact hx ⟨e.symm u, h, congrArg Subtype.val (e.apply_symm_apply u)⟩
    · exact hout t x (fun h => hu (hKU h))
  let incl : C(↥Sᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let retr : C(X, ↥Sᶜ) := ⟨fun x => ⟨g (1, x), finish x⟩,
    (g.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk finish⟩
  refine ⟨⟨retr, incl, ?_, ?_⟩⟩
  · apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := g
             continuous_toFun := g.continuous
             map_zero_left := start
             map_one_left := fun _ => rfl }⟩
  · have h : retr.comp incl = ContinuousMap.id _ := by
      ext x
      exact fixed 1 x.val x.property
    rw [h]

/-- Removing the centre of an embedded Euclidean chart has the same homotopy type
as removing the entire open chart ball. -/
theorem puncture_chart_ball [ProperSpace E] [T2Space X] (j : E → X)
    (hj : Topology.IsOpenEmbedding j) (r : ℝ) (hr : 0 < r) :
    Nonempty ({x : X // x ≠ j 0} ≃ₕ ↥((j '' Metric.ball (0 : E) r)ᶜ)) := by
  let Q := {v : E // v ≠ 0}
  let P := {x : X // x ≠ j 0}
  let j' (v : Q) : P := ⟨j v.val, fun h => v.property (hj.injective h)⟩
  have hE : Topology.IsOpenEmbedding (Subtype.val : Q → E) :=
    (isClosed_singleton (x := (0 : E))).isOpen_compl.isOpenEmbedding_subtypeVal
  have hX : Topology.IsOpenEmbedding (Subtype.val : P → X) :=
    (isClosed_singleton (x := j 0)).isOpen_compl.isOpenEmbedding_subtypeVal
  have h' : Topology.IsOpenEmbedding j' :=
    (Topology.IsOpenEmbedding.of_comp_iff j' hX).mp (hj.comp hE)
  let e := h'.isEmbedding.toHomeomorph
  have lift (A : Set E) : (fun z : Q => (e z : P)) '' ((Subtype.val : Q → E) ⁻¹' A) =
      (Subtype.val : P → X) ⁻¹' (j '' A) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.val, hv, rfl⟩
    · rintro ⟨v, hv, heq⟩
      have hn : v ≠ 0 := fun h => x.property (heq.symm.trans (congrArg j h))
      exact ⟨⟨v, hn⟩, hv, Subtype.ext heq⟩
  have hK := ((isCompact_closedBall (0 : E) r).image hj.continuous).isClosed.preimage
    (continuous_subtype_val : Continuous (Subtype.val : P → X))
  rw [← lift] at hK
  obtain ⟨q⟩ := chart_exterior h'.isOpen_range e r hr (by simpa [Metric.closedBall] using hK)
  have small : (fun z : Q => (e z : P)) '' {z | ‖(z : E)‖ < r} =
      (Subtype.val : P → X) ⁻¹' (j '' Metric.ball (0 : E) r) := by
    simpa [Metric.ball] using lift (Metric.ball (0 : E) r)
  have subset : (j '' Metric.ball (0 : E) r)ᶜ ⊆ Set.range (Subtype.val : P → X) := by
    intro x hx
    refine ⟨⟨x, fun heq => hx ⟨0, by simpa using hr, heq.symm⟩⟩, rfl⟩
  let identify := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange subset
  exact ⟨q.trans (((Homeomorph.setCongr (congrArg Set.compl small)).trans identify).toHomotopyEquiv)⟩

/-- A puncture in a compact manifold has the homotopy type of a compact subset missing
the puncture. No assumption on the homology or homotopy type of the manifold is needed. -/
theorem compact_model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [T2Space X] [CompactSpace X] [ChartedSpace E X] (p : X) :
    ∃ K : Set X, IsCompact K ∧ p ∉ K ∧ Nonempty ({x : X // x ≠ p} ≃ₕ K) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let b : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (e p) s
  let j := b.trans e.symm
  have hj : Topology.IsOpenEmbedding j := j.isOpenEmbedding (Set.eq_univ_of_forall (fun x => by
    rw [OpenPartialHomeomorph.trans_source]
    have hx : x ∈ b.source := by simp [b]
    refine ⟨hx, hball ?_⟩
    have hbx := b.map_source hx
    rwa [show b.target = Metric.ball (e p) s from OpenPartialHomeomorph.univBall_target _ hs] at hbx))
  have center : j 0 = p := by
    change e.symm (OpenPartialHomeomorph.univBall (e p) s 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hp]
  have he := puncture_chart_ball (j : E → X) hj 1 zero_lt_one
  rw [center] at he
  refine ⟨(j '' Metric.ball (0 : E) 1)ᶜ, (hj.isOpenMap _ Metric.isOpen_ball).isClosed_compl.isCompact,
    ?_, he⟩
  exact fun h => h ⟨0, Metric.mem_ball_self zero_lt_one, center⟩

end PuncturedChart

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R2.H2 := by
  intro n M _ _ _ _ p
  obtain ⟨K, hK, _, he⟩ := PuncturedChart.compact_model (EuclideanSpace ℝ (Fin n)) p
  exact ⟨K, hK, he⟩
