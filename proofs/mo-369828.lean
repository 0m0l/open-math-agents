import OMAStatements.S_mo_369828
import Mathlib

-- Problem: mo-369828
-- Upstream: https://mathoverflow.net/questions/369828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_369828
open OMA.S_mo_369828 Topology

lemma retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {m : ℝ × X → X}
    (hf : Continuous f) (hg : Continuous g) (hm : Continuous m)
    (h : ∀ y, f (g y) = y) (hz : ∀ x, m (0,x) = g (f x)) (ho : ∀ x, m (1,x) = x) :
    Nonempty (ContinuousMap.HomotopyEquiv X Y) ∧ (ConnectedSpace X ↔ ConnectedSpace Y) := by
  constructor
  · refine ⟨⟨⟨f,hf⟩, ⟨g,hg⟩, ⟨⟨⟨fun p => m (p.1.val,p.2), ?_⟩, hz, ho⟩⟩, ?_⟩⟩
    · exact hm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · refine ⟨⟨⟨fun p => p.2, continuous_snd⟩, fun y => (h y).symm, fun _ => rfl⟩⟩
  constructor
  · intro _
    exact (show Function.Surjective f from fun y => ⟨g y,h y⟩).connectedSpace hf
  intro hy
  obtain ⟨y⟩ := hy.toNonempty
  refine connectedSpace_iff_connectedComponent.mpr ⟨g y, Set.eq_univ_of_forall fun x => ?_⟩
  have ha : g (f x) ∈ connectedComponent (g y) :=
    (isConnected_range hg).subset_connectedComponent (Set.mem_range_self y) (Set.mem_range_self _)
  rw [connectedComponent_eq ha]
  have hc : Continuous fun t : ℝ => m (t,x) := hm.comp (continuous_id.prodMk continuous_const)
  exact (isConnected_range hc).subset_connectedComponent ⟨0,hz x⟩ ⟨1,ho x⟩

noncomputable def coord (t : ℝ) : MobiusTotal → ℝ :=
  Quotient.lift (fun p : ℝ × ℝ => Real.cos ((p.1 - t) * Real.pi) * p.2) (by
    intro a b ⟨k,h,k'⟩
    rw [h,k', show (a.1 + (k : ℝ) - t) * Real.pi =
      (a.1 - t) * Real.pi + k * Real.pi by ring, Real.cos_add_int_mul_pi,
      neg_one_zpow_eq_ite]
    split <;> ring)

lemma vanish (s : CircleBase → MobiusTotal) (hs : Continuous s)
    (hp : ∀ b, mobiusProj (s b) = b) : ∃ b, s b = mobiusZero b := by
  let f := fun t : ℝ => coord t (s (Quotient.mk circleSetoid t))
  have hc : Continuous fun q : ℝ × MobiusTotal => coord q.1 q.2 := by
    apply (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_lift_prod_right
    change Continuous fun q : ℝ × ℝ × ℝ => Real.cos ((q.2.1 - q.1) * Real.pi) * q.2.2
    fun_prop
  have hf : Continuous f := hc.comp (f := fun t : ℝ => (t,s (Quotient.mk circleSetoid t))) (continuous_id.prodMk (hs.comp (continuous_quotient_mk' (s := circleSetoid))))
  have he : f 1 = -f 0 := by
    unfold f
    rw [show Quotient.mk circleSetoid 1 = Quotient.mk circleSetoid 0 from
      Quotient.sound ⟨-1, by norm_num⟩]
    generalize s _ = x
    induction x using Quotient.inductionOn with
    | _ p =>
      change Real.cos ((p.1 - 1) * Real.pi) * p.2 = -(Real.cos ((p.1 - 0) * Real.pi) * p.2)
      rw [sub_mul, one_mul, Real.cos_sub_pi, sub_zero, neg_mul]
  have hr : 0 ∈ Set.range f := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_univ 0 1 hf ⟨h,by linarith⟩
    · exact intermediate_value_univ 1 0 hf ⟨by linarith,h⟩
  obtain ⟨t,ht⟩ := hr
  refine ⟨Quotient.mk circleSetoid t, ?_⟩
  specialize hp (Quotient.mk circleSetoid t)
  unfold f at ht
  generalize s _ = x at ht hp ⊢
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨k,hk⟩ := Quotient.exact hp
    change t = p.1 + (k : ℝ) at hk
    change Real.cos ((p.1 - t) * Real.pi) * p.2 = 0 at ht
    rw [show p.1 - t = -(k : ℝ) by linarith, neg_mul, Real.cos_neg,
      Real.cos_int_mul_pi] at ht
    have hv := (mul_eq_zero.mp ht).resolve_left (zpow_ne_zero _ (by norm_num))
    exact Quotient.sound ⟨k,hk,by simp [hv]⟩

end OMA.Aux_mo_369828

open OMA.Aux_mo_369828 OMA.S_mo_369828 Bundle FiberBundle Topology

theorem OMA.solution : type_of% @OMA.S_mo_369828.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F E _ _ _ _ _ _ _ _ _
    let m : ℝ × TotalSpace F E → TotalSpace F E := fun q => ⟨q.2.proj,q.1 • q.2.snd⟩
    have hm : Continuous m := by
      refine continuous_iff_continuousAt.mpr fun q => ?_
      have hc := (continuousAt_totalSpace F (Prod.snd : ℝ × TotalSpace F E → _) (x₀ := q)).mp
        continuous_snd.continuousAt
      refine (continuousAt_totalSpace F m).mpr ⟨hc.1, ?_⟩
      apply (continuous_fst.continuousAt.smul hc.2).congr_of_eventuallyEq
      let e := trivializationAt F E q.2.proj
      filter_upwards [hc.1.preimage_mem_nhds (e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F E q.2.proj))] with p hp
      exact (e.linear ℝ hp).map_smul p.1 p.2.snd
    have hz : ∀ x : TotalSpace F E, m (0,x) = zeroSection F E x.proj := by
      intro x
      simp [m,zeroSection]
    have ho : ∀ x, m (1,x) = x := by intro x; simp [m]
    have hg : Continuous (zeroSection F E) := Trivialization.continuous_zeroSection ℝ
    obtain ⟨a,b⟩ := retract (continuous_proj F E) hg hm (fun _ => rfl) hz ho
    refine ⟨hg,a,b,hm,ho,?_,?_⟩
    · intro s t x
      simp [mul_smul]
    · ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.proj,(hz x).symm⟩
      · rintro ⟨x,rfl⟩
        exact ⟨zeroSection F E x,hz _⟩
  · intro B F E _ _ h _ _ _ _ _ _ _ _ _ _
    obtain ⟨b⟩ := h
    have := (totalSpaceMk_isClosedEmbedding F E b).compactSpace
    have := (homeomorphAt F E b).compactSpace
    exact NoncompactSpace.noncompact_univ (X := F) isCompact_univ
  · intro X _ m hm ho h
    let p := fun x : X => m (0,x)
    have hp : Continuous p := hm.comp (continuous_const.prodMk continuous_id)
    have hi : ∀ x, p (p x) = p x := by intro x; simp [p,h]
    refine ⟨hp,hi,?_⟩
    refine retract (f := Set.rangeFactorization p) (g := Subtype.val)
      (hp.subtype_mk _) continuous_subtype_val hm ?_ (fun _ => rfl) ho
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (hi x)
  · have hp : Continuous mobiusProj := by
      apply (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_iff.mpr
      exact (continuous_quotient_mk' (s := circleSetoid)).comp continuous_fst
    have hz : Continuous mobiusZero := by
      apply (isQuotientMap_quotient_mk' (s := circleSetoid)).continuous_iff.mpr
      exact (continuous_quotient_mk' (s := mobiusSetoid)).comp
        (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
    have hi : ∀ b, mobiusProj (mobiusZero b) = b := by
      intro b
      induction b using Quotient.inductionOn
      rfl
    have he : ∀ x, mobiusScale (0,x) = mobiusZero (mobiusProj x) := by
      intro x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1,0 * p.2) = Quotient.mk mobiusSetoid (p.1,0)
        rw [zero_mul]
    refine ⟨inferInstance,inferInstance,hp,hz,hi,?_,?_,?_,?_,?_,vanish⟩
    · apply (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_lift_prod_right
      exact (continuous_quotient_mk' (s := mobiusSetoid)).comp
        (f := fun q : ℝ × ℝ × ℝ => (q.2.1,q.1 * q.2.2)) (by fun_prop)
    · intro x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1,1 * p.2) = Quotient.mk mobiusSetoid p
        rw [one_mul]
    · intro s t x
      induction x using Quotient.inductionOn with
      | _ p =>
        change Quotient.mk mobiusSetoid (p.1,s * (t * p.2)) =
          Quotient.mk mobiusSetoid (p.1,s * t * p.2)
        rw [mul_assoc]
    · have hr : ∀ b, mobiusZero b ∈ Set.range (fun x => mobiusScale (0,x)) :=
        fun b => ⟨mobiusZero b, (he _).trans (congrArg mobiusZero (hi b))⟩
      refine ⟨⟨⟨fun x => mobiusProj x.val, fun b => ⟨mobiusZero b,hr b⟩, ?_, hi⟩,
        hp.comp continuous_subtype_val, hz.subtype_mk _⟩⟩
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change mobiusZero (mobiusProj (mobiusScale (0,x))) = mobiusScale (0,x)
      rw [he,hi]
    · exact ⟨fun b => (b,1),continuous_id.prodMk continuous_const,fun _ => rfl,fun _ => one_ne_zero⟩
