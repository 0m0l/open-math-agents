import OMAStatements.S_mo_309388
import Mathlib

open scoped Manifold ContDiff Topology
open Bundle Filter Set

namespace OMA_H_S

variable {n : ℕ} {V : Type} [TopologicalSpace V] [ChartedSpace (Fin n → ℂ) V]
  [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) V]

theorem realMfd : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ V := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (contDiffGroupoid (⊤ : WithTop ℕ∞) 𝓘(ℂ, Fin n → ℂ)).compatible he he'
  have h1 := h.1
  simp only [contDiffPregroupoid] at h1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at h1 ⊢
  exact (h1.restrict_scalars ℝ).of_le le_top

theorem toReal (f : TangentBundle 𝓘(ℂ, Fin n → ℂ) V → (Fin n → ℂ))
    (p : TangentBundle 𝓘(ℂ, Fin n → ℂ) V)
    (h : ContMDiffAt (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin n → ℂ) ∞ f p) :
    ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ f p := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [ModelWithCorners.range_eq_univ] at h2 ⊢
  exact h2.restrict_scalars ℝ

theorem projReal (p : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) :
    ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V => q.proj) p := by
  have h : ContMDiffAt (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin n → ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V => q.proj) p :=
    Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℂ, Fin n → ℂ))
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [ModelWithCorners.range_eq_univ] at h2 ⊢
  exact h2.restrict_scalars ℝ

noncomputable def w (x : V) (q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) : Fin n → ℂ :=
  (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x q).2

theorem wReal (x : V) (p : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) (hp : p.proj ∈ (chartAt (Fin n → ℂ) x).source) :
    ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (w x) p := by
  apply toReal
  have hs : p ∈ (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x).source := by
    rw [Trivialization.mem_source]; exact hp
  have h := (Trivialization.contMDiffOn (IB := 𝓘(ℂ, Fin n → ℂ)) (n := ∞)
    (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x)).contMDiffAt
    ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x).open_source.mem_nhds hs)
  exact h.snd

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_309388.main := by
  intro n V _ _ _ _ _
  classical
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ V := realMfd
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, Fin n → ℂ) V
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let st : V → TangentBundle 𝓘(ℂ, Fin n → ℂ) V → V → V := fun x q z =>
    if q.proj ∈ tsupport (ρ x) then
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (extChartAt 𝓘(ℂ, Fin n → ℂ) x z + ρ x q.proj • w x q)
    else z
  let F : List V → TangentBundle 𝓘(ℂ, Fin n → ℂ) V → V := fun L q =>
    L.foldr (fun x z => st x q z) q.proj
  have hF : ∀ x L q, F (x :: L) q = st x q (F L q) := fun _ _ _ => rfl
  have hsrc : ∀ x y, y ∈ tsupport (ρ x) → y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source := by
    intro x y hy
    rw [extChartAt_source]; exact hρ x hy
  have hw0 : ∀ (x y : V), w x (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) = 0 := by
    intro x y
    change (tangentBundleCore 𝓘(ℂ, Fin n → ℂ) V).coordChange (achart _ y) (achart _ x) y 0 = 0
    exact map_zero _
  have h0 : ∀ L y, F L (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) = y := by
    intro L y
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [hF, ih]
      simp only [st]
      split_ifs with h
      · rw [hw0, smul_zero, add_zero]
        exact (extChartAt _ x).left_inv (hsrc x y h)
      · rfl
  have hsm : ∀ L y, ∀ᶠ q in 𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V),
      ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (F L) q := by
    intro L y
    induction L with
    | nil => exact Eventually.of_forall fun q => projReal q
    | cons x L ih =>
      have hpc : ContinuousAt (fun q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V => q.proj) ⟨y, 0⟩ :=
        (projReal _).continuousAt
      by_cases hy : y ∈ tsupport (ρ x)
      · have hys := hsrc x y hy
        have hFc : ContinuousAt (F L) ⟨y, 0⟩ := ih.self_of_nhds.continuousAt
        have e1 : ∀ᶠ q in 𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V),
            q.proj ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source :=
          hpc.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hys)
        have e2 : ∀ᶠ q in 𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V),
            F L q ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source :=
          hFc.eventually_mem (by rw [h0]; exact (isOpen_extChartAt_source x).mem_nhds hys)
        let A : TangentBundle 𝓘(ℂ, Fin n → ℂ) V → (Fin n → ℂ) := fun q =>
          extChartAt 𝓘(ℂ, Fin n → ℂ) x (F L q) + ρ x q.proj • w x q
        have hA : ∀ q, q.proj ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source →
            F L q ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source →
            ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (F L) q →
            ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ A q := by
          intro q q1 q2 q3
          rw [extChartAt_source] at q1 q2
          have a : ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
              (fun r => extChartAt 𝓘(ℝ, Fin n → ℂ) x (F L r)) q :=
            (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Fin n → ℂ)) q2).comp q q3
          have b : ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ) ∞
              (fun r : TangentBundle 𝓘(ℂ, Fin n → ℂ) V => ρ x r.proj) q :=
            ((ρ x).contMDiff.contMDiffAt).comp q (projReal q)
          exact a.add (b.smul (wReal x q q1))
        have e3 : ∀ᶠ q in 𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V),
            A q ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target := by
          have hc := (hA _ e1.self_of_nhds e2.self_of_nhds ih.self_of_nhds).continuousAt
          refine hc.eventually_mem ((isOpen_extChartAt_target x).mem_nhds ?_)
          have : A ⟨y, 0⟩ = extChartAt 𝓘(ℂ, Fin n → ℂ) x y := by
            simp only [A, h0, hw0, smul_zero, add_zero]
          rw [this]
          exact (extChartAt _ x).map_source hys
        have eg : F (x :: L) =ᶠ[𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V)]
            fun q => (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (A q) := by
          filter_upwards [e2] with q q2
          rw [hF]
          simp only [st, A]
          split_ifs with h
          · rfl
          · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, add_zero]
            exact ((extChartAt _ x).left_inv q2).symm
        filter_upwards [e1, e2, e3, ih, eg.eventuallyEq_nhds] with q q1 q2 q3 q4 q5
        refine ContMDiffAt.congr_of_eventuallyEq ?_ q5
        have s : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
            (extChartAt 𝓘(ℝ, Fin n → ℂ) x).symm (A q) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin n → ℂ)) x).contMDiffAt
            ((isOpen_extChartAt_target (I := 𝓘(ℝ, Fin n → ℂ)) x).mem_nhds q3)
        exact s.comp q (hA q q1 q2 q4)
      · have e1 : ∀ᶠ q in 𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V),
            q.proj ∉ tsupport (ρ x) :=
          hpc.eventually_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
        have eg : F (x :: L) =ᶠ[𝓝 (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V)] F L := by
          filter_upwards [e1] with q q1
          rw [hF]
          simp only [st, if_neg q1]
        filter_upwards [ih, eg.eventuallyEq_nhds] with q q1 q2
        exact q1.congr_of_eventuallyEq q2
  have hol : ∀ (y : V) L,
      (∀ᶠ v in 𝓝 (0 : Fin n → ℂ), ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤
        (fun v : Fin n → ℂ => F L ⟨y, v⟩) v) ∧
      HasFDerivAt (fun v : Fin n → ℂ => extChartAt 𝓘(ℂ, Fin n → ℂ) y (F L ⟨y, v⟩))
        ((L.map fun x => ρ x y).sum • ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 := by
    intro y L
    induction L with
    | nil =>
      refine ⟨Eventually.of_forall fun v => contMDiffAt_const, ?_⟩
      have z := hasFDerivAt_const (𝕜 := ℂ) (extChartAt 𝓘(ℂ, Fin n → ℂ) y y) (0 : Fin n → ℂ)
      refine z.congr_fderiv ?_
      ext u i
      simp
    | cons x L ih =>
      obtain ⟨ih1, ih2⟩ := ih
      by_cases hy : y ∈ tsupport (ρ x)
      swap
      · have eg : ∀ v : Fin n → ℂ, F (x :: L) ⟨y, v⟩ = F L ⟨y, v⟩ := by
          intro v
          rw [hF]
          exact if_neg hy
        simp only [eg, List.map_cons, List.sum_cons, image_eq_zero_of_notMem_tsupport hy, zero_add]
        exact ⟨ih1, ih2⟩
      have hys := hsrc x y hy
      have hyy : y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) y).source := mem_extChartAt_source y
      let T := tangentBundleCore 𝓘(ℂ, Fin n → ℂ) V
      let P : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := T.coordChange (achart _ y) (achart _ x) y
      let Q : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := T.coordChange (achart _ x) (achart _ y) y
      have hQP : ∀ u, Q (P u) = u := by
        intro u
        have m1 : y ∈ T.baseSet (achart _ y) := mem_chart_source _ y
        have m2 : y ∈ T.baseSet (achart _ x) := by
          rw [extChartAt_source] at hys; exact hys
        have := T.coordChange_comp (achart _ y) (achart _ x) (achart _ y) y ⟨⟨m1, m2⟩, m1⟩ u
        rw [T.coordChange_self _ _ m1] at this
        exact this
      have hw : ∀ v : Fin n → ℂ, w x (⟨y, v⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) = P v :=
        fun v => rfl
      let G : (Fin n → ℂ) → V := fun v => F L ⟨y, v⟩
      have hG0 : G 0 = y := h0 L y
      let A : (Fin n → ℂ) → (Fin n → ℂ) := fun v =>
        extChartAt 𝓘(ℂ, Fin n → ℂ) x (G v) + ρ x y • P v
      have eg : ∀ v : Fin n → ℂ, F (x :: L) ⟨y, v⟩ = (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (A v) := by
        intro v
        rw [hF]
        exact if_pos hy
      have hGc : ContinuousAt G 0 := ih1.self_of_nhds.continuousAt
      have e2 : ∀ᶠ v in 𝓝 (0 : Fin n → ℂ), G v ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source :=
        hGc.eventually_mem (by rw [hG0]; exact (isOpen_extChartAt_source x).mem_nhds hys)
      have e4 : ∀ᶠ v in 𝓝 (0 : Fin n → ℂ), G v ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) y).source :=
        hGc.eventually_mem (by rw [hG0]; exact (isOpen_extChartAt_source y).mem_nhds hyy)
      have hA : ∀ v, G v ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source →
          ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤ G v →
          ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤ A v := by
        intro v q2 q3
        rw [extChartAt_source] at q2
        have a : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤
            (fun r => extChartAt 𝓘(ℂ, Fin n → ℂ) x (G r)) v :=
          (contMDiffAt_extChartAt' (I := 𝓘(ℂ, Fin n → ℂ)) q2).comp v q3
        exact a.add ((ρ x y • P).contDiff.contMDiff.contMDiffAt)
      have hA0 : A 0 = extChartAt 𝓘(ℂ, Fin n → ℂ) x y := by
        simp only [A, hG0, map_zero, smul_zero, add_zero]
      have e3 : ∀ᶠ v in 𝓝 (0 : Fin n → ℂ), A v ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target := by
        have hc := (hA 0 e2.self_of_nhds ih1.self_of_nhds).continuousAt
        refine hc.eventually_mem ((isOpen_extChartAt_target x).mem_nhds ?_)
        rw [hA0]
        exact (extChartAt _ x).map_source hys
      constructor
      · simp only [eg]
        filter_upwards [ih1, e2, e3] with v q1 q2 q3
        have s : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ⊤
            (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (A v) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x).contMDiffAt
            ((isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds q3)
        exact s.comp v (hA v q2 q1)
      · simp only [eg]
        have tr : ∀ (a b : V), y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) a).source →
            y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) b).source →
            HasFDerivAt (extChartAt 𝓘(ℂ, Fin n → ℂ) b ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) a).symm)
              (T.coordChange (achart _ a) (achart _ b) y) (extChartAt 𝓘(ℂ, Fin n → ℂ) a y) := by
          intro a b ha hb
          have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, Fin n → ℂ)) (x := a) (y := b)
            (z := y) ⟨ha, hb⟩
          rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
          exact h
        have d1 : HasFDerivAt (fun v => extChartAt 𝓘(ℂ, Fin n → ℂ) x (G v))
            ((L.map fun x => ρ x y).sum • P) 0 := by
          have t := tr y x hyy hys
          have pt : extChartAt 𝓘(ℂ, Fin n → ℂ) y (G 0) = extChartAt 𝓘(ℂ, Fin n → ℂ) y y := by
            rw [hG0]
          rw [← pt] at t
          have c := t.comp (0 : Fin n → ℂ) ih2
          have c' : HasFDerivAt (fun v => extChartAt 𝓘(ℂ, Fin n → ℂ) x (G v))
              (P.comp ((L.map fun x => ρ x y).sum • ContinuousLinearMap.id ℂ (Fin n → ℂ))) 0 := by
            refine c.congr_of_eventuallyEq ?_
            filter_upwards [e4] with v hv
            show extChartAt 𝓘(ℂ, Fin n → ℂ) x (G v) = extChartAt 𝓘(ℂ, Fin n → ℂ) x
              ((extChartAt 𝓘(ℂ, Fin n → ℂ) y).symm (extChartAt 𝓘(ℂ, Fin n → ℂ) y (G v)))
            rw [(extChartAt 𝓘(ℂ, Fin n → ℂ) y).left_inv hv]
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at c'
          exact c'
        have d2 : HasFDerivAt A ((L.map fun x => ρ x y).sum • P + ρ x y • P) 0 :=
          d1.add (ρ x y • P).hasFDerivAt
        have t := tr x y hys hyy
        rw [← hA0] at t
        have c := t.comp (0 : Fin n → ℂ) d2
        have : (((x :: L).map fun x => ρ x y).sum • ContinuousLinearMap.id ℂ (Fin n → ℂ))
            = Q.comp ((L.map fun x => ρ x y).sum • P + ρ x y • P) := by
          ext1 u
          simp only [List.map_cons, List.sum_cons, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, map_add, Q.map_smul_of_tower, hQP]
          rw [add_smul, add_comm]
        rw [this]
        exact c
  let l := hfin.toFinset.toList
  have hsum : ∀ y, (l.map fun x => ρ x y).sum = 1 := by
    intro y
    rw [Finset.sum_map_toList, ← ρ.sum_eq_one (mem_univ y)]
    symm
    apply finsum_eq_sum_of_support_subset
    intro i hi
    rw [Finite.coe_toFinset]
    exact ⟨y, hi⟩
  let U := interior {q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V |
    ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (F l) q}
  have hU : ∀ y : V, (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) ∈ U := fun y =>
    mem_interior_iff_mem_nhds.2 (hsm l y)
  refine ⟨U, F l, isOpen_interior, hU, ?_, h0 l, ?_⟩
  · intro q hq
    have h := interior_subset hq
    exact h.contMDiffWithinAt
  · intro y
    have hc : Continuous (fun v : Fin n → ℂ => (⟨y, v⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V)) :=
      FiberBundle.continuous_totalSpaceMk (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) y
    have e1 : ∀ᶠ v in 𝓝 (0 : Fin n → ℂ), (⟨y, v⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) ∈ U :=
      hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (hU y))
    obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 (e1.and (hol y l).1)
    refine ⟨W, hWo, hW0, fun v hv => (hW v hv).1, fun v hv => (hW v hv).2.contMDiffWithinAt, ?_⟩
    have h := (hol y l).2
    rw [hsum, one_smul] at h
    exact h.fderiv
