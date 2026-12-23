import OMAStatements.S_mo_506862

open OMA.S_mo_506862
open MeasureTheory Set Filter
open scoped Pointwise Topology

namespace OMA.P_mo_506862

theorem nonnull : ∃ S : Set ℝ, ¬ NullMeasurableSet S (volume : Measure ℝ).toFinite := by
  classical
  let r : Setoid ℝ :=
    { r := fun x y => ∃ q : ℚ, x - y = (q : ℝ)
      iseqv := ⟨fun x => ⟨0, by simp⟩, by
        rintro x y ⟨q,hq⟩
        exact ⟨-q, by push_cast; linarith⟩, by
        rintro x y z ⟨q,hq⟩ ⟨p,hp⟩
        exact ⟨q+p, by push_cast; linarith⟩⟩ }
  let S : Set ℝ := range (Quotient.out : Quotient r → ℝ)
  have hu : ∀ x ∈ S, ∀ y ∈ S, (∃ q : ℚ, x - y = (q : ℝ)) → x = y := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    have he : Quotient.mk r a.out = Quotient.mk r b.out := Quotient.sound h
    rw [Quotient.out_eq, Quotient.out_eq] at he
    rw [he]
  refine ⟨S, fun hs => ?_⟩
  have hs' : NullMeasurableSet S (volume : Measure ℝ) := by
    exact hs.mono_ac (absolutelyContinuous_toFinite volume)
  obtain ⟨T,hTS,hTm,hTe⟩ := hs'.exists_measurable_subset_ae_eq
  have hzero : (volume : Measure ℝ) T = 0 := by
    by_contra h
    have hn : T - T ∈ 𝓝 (0 : ℝ) :=
      Measure.sub_mem_nhds_zero_of_addHaar_pos volume T hTm (pos_iff_ne_zero.mpr h)
    obtain ⟨l,u,hlu,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q,hq0,hqu⟩ := exists_rat_btwn hlu.2
    have hq : (q : ℝ) ∈ T - T := hi ⟨lt_trans hlu.1 hq0,hqu⟩
    rcases hq with ⟨x,hx,y,hy,hxy⟩
    have e := hu x (hTS hx) y (hTS hy) ⟨q,hxy⟩
    change x - y = (q : ℝ) at hxy
    linarith
  have hz : (volume : Measure ℝ) S = 0 := (measure_congr hTe).symm.trans hzero
  have hc : (⋃ q : ℚ, (fun x : ℝ => x + (q : ℝ)) ⁻¹' S) = univ := by
    apply eq_univ_of_forall
    intro x
    let a := Quotient.mk r x
    have he : Quotient.mk r a.out = Quotient.mk r x := Quotient.out_eq a
    obtain ⟨q,hq⟩ := Quotient.exact he
    change a.out - x = (q : ℝ) at hq
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    change x + (q : ℝ) ∈ S
    have e : x + (q : ℝ) = a.out := by linarith
    rw [e]
    exact ⟨a,rfl⟩
  have h := measure_iUnion_null (μ := (volume : Measure ℝ))
    (s := fun q : ℚ => (fun x : ℝ => x + (q : ℝ)) ⁻¹' S)
    (fun q => (measure_preimage_add_right volume (q : ℝ) S).trans hz)
  rw [hc] at h
  simp at h

def mom (t : ℝ) : ℕ → ℝ := fun n => t ^ n

theorem mom_indep : LinearIndependent ℝ mom := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := (Fintype.equivFin s).symm
  rw [← linearIndependent_equiv e]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : Function.Injective (fun j => (e j : ℝ)) := Subtype.val_injective.comp e.injective
  have hz : g = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi (fun j => by
    have h := congrFun hg (j : ℕ)
    simpa [mom, Function.comp_def, Finset.sum_apply, smul_eq_mul] using h)
  rw [hz]
  rfl

theorem cyl_meas {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (f : X →L[ℝ] ℝ) : @Measurable X ℝ (cylindrical X) inferInstance f := by
  apply Measurable.of_comap_le
  exact le_iSup (fun g : X →L[ℝ] ℝ => MeasurableSpace.comap g inferInstance) f

end OMA.P_mo_506862

open OMA.P_mo_506862

theorem OMA.solution : type_of% @OMA.S_mo_506862.main := by
  classical
  obtain ⟨S,hS⟩ := nonnull
  let V := Submodule.span ℝ (mom '' S)
  let X := (ℕ → ℝ) × V
  refine ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  letI : MeasurableSpace X := cylindrical X
  let F : ℝ → X := fun t => (mom t,0)
  have hF : Measurable F := by
    apply Measurable.of_comap_le
    change (cylindrical X).comap F ≤ _
    rw [cylindrical,MeasurableSpace.comap_iSup,iSup_le_iff]
    intro g
    rw [MeasurableSpace.comap_comp]
    apply Measurable.comap_le
    apply Continuous.measurable
    apply g.continuous.comp
    exact (continuous_pi fun n => continuous_id.pow n).prodMk continuous_const
  let μ := (volume : Measure ℝ).toFinite.map F
  have hMP : MeasurePreserving F (volume : Measure ℝ).toFinite μ := ⟨hF,rfl⟩
  let A : Set X := {x | x.1 = x.2.val} ∪ {x | x.1 = -x.2.val}
  let P : Submodule ℝ X := V.comap (LinearMap.fst ℝ (ℕ → ℝ) V)
  have haP : A ⊆ P := by
    rintro x (h|h)
    change x.1 ∈ V
    · rw [show x.1 = x.2.val from h]
      exact x.2.property
    · change x.1 ∈ V
      rw [show x.1 = -x.2.val from h]
      exact V.neg_mem x.2.property
  have h1 (n : ℕ) : Measurable (fun x : X => x.1 n) :=
    cyl_meas ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) V))
  have h2 (n : ℕ) : Measurable (fun x : X => x.2.val n) :=
    cyl_meas ((ContinuousLinearMap.proj n).comp (V.subtypeL.comp (ContinuousLinearMap.snd ℝ (ℕ → ℝ) V)))
  have hA : MeasurableSet A := by
    apply MeasurableSet.union
    · rw [show {x : X | x.1 = x.2.val} = ⋂ n : ℕ, {x : X | x.1 n = x.2.val n} by ext x; simp [funext_iff]]
      exact MeasurableSet.iInter fun n => measurableSet_eq_fun (h1 n) (h2 n)
    · rw [show {x : X | x.1 = -x.2.val} = ⋂ n : ℕ, {x : X | x.1 n = -x.2.val n} by ext x; simp [funext_iff]]
      exact MeasurableSet.iInter fun n => measurableSet_eq_fun (h1 n) (h2 n).neg
  have hm (t : ℝ) : F t ∈ P ↔ t ∈ S := by
    change mom t ∈ Submodule.span ℝ (mom '' S) ↔ t ∈ S
    rw [(mom_indep.linearIndepOn S).mem_span_iff]
    exact ⟨fun h => h (mom_indep.linearIndepOn _), fun h _ => h⟩
  have hw (t : ℝ) (ht : t ∈ S) :
      F t ∈ convexHull ℝ A ∧ F t ∈ absoluteHull A ∧ F t ∈ Submodule.span ℝ A := by
    let v : V := ⟨mom t, Submodule.subset_span ⟨t,ht,rfl⟩⟩
    let z : Fin 2 → X := ![(mom t,v),(mom t,-v)]
    let c : Fin 2 → ℝ := fun _ => 1/2
    have hz : ∀ i, z i ∈ A := by
      intro i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (by simp [z,v])
    have hc : ∑ i, c i • z i = F t := by
      apply Prod.ext
      · funext n
        simp [Fin.sum_univ_two,c,z,F]
        change (2:ℝ)⁻¹ * mom t n + (2:ℝ)⁻¹ * mom t n = mom t n
        ring
      · apply Subtype.ext
        funext n
        simp [Fin.sum_univ_two,c,z,F,v]
        change (2:ℝ)⁻¹ * mom t n + (2:ℝ)⁻¹ * (-mom t n) = 0
        ring
    have hcv := mem_convexHull_of_exists_fintype c z (by intro i; norm_num [c])
      (by norm_num [Fin.sum_univ_two,c]) hz hc
    exact ⟨hcv, ⟨2,c,z,hz,by norm_num [Fin.sum_univ_two,c],hc⟩,
      (convexHull_min Submodule.subset_span (Submodule.convex _)) hcv⟩
  have hp (B : Set X) (hb : B ⊆ P) (hcover : ∀ t ∈ S, F t ∈ B) : ¬ NullMeasurableSet B μ := by
    intro h
    apply hS
    have he : F ⁻¹' B = S := by
      ext t
      exact ⟨fun ht => (hm t).mp (hb ht), hcover t⟩
    rw [← he]
    exact h.preimage hMP.quasiMeasurePreserving
  refine ⟨μ,A,inferInstance,hA,⟨0,Or.inl rfl⟩,?_,?_,?_⟩
  · exact hp _ (convexHull_min haP P.convex) (fun t ht => (hw t ht).1)
  · apply hp _ (fun x hx => ?_) (fun t ht => (hw t ht).2.1)
    rcases hx with ⟨n,c,y,hy,_,rfl⟩
    exact P.sum_mem fun i _ => P.smul_mem _ (haP (hy i))
  · exact hp _ (Submodule.span_le.mpr haP) (fun t ht => (hw t ht).2.2)
