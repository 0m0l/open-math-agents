import OMAStatements.S_mo_303700
import Mathlib

theorem min0_303700 (s : unitInterval) : min s 0 = 0 := min_eq_right (unitInterval.nonneg' )
theorem min0'_303700 (s : unitInterval) : min 0 s = 0 := min_eq_left (unitInterval.nonneg')
theorem min1_303700 (s : unitInterval) : min s 1 = s := min_eq_left (unitInterval.le_one')
theorem min1'_303700 (s : unitInterval) : min 1 s = s := min_eq_right (unitInterval.le_one')

theorem OMA.solution : type_of% @OMA.S_mo_303700.main := by
  intro X Y _ _ f g
  let h : OMA.S_mo_303700.Raw X Y × unitInterval → OMA.S_mo_303700.Cone f := fun p =>
    match p with
    | (Sum.inl _, _) => OMA.S_mo_303700.point f
    | (Sum.inr (Sum.inl (x, s)), t) => OMA.S_mo_303700.segment f (g (f x)) (min s t)
    | (Sum.inr (Sum.inr y), t) => OMA.S_mo_303700.segment f (g y) t
  have hresp : ∀ a b, OMA.S_mo_303700.Glue f a b → ∀ t, h (a, t) = h (b, t) := by
    intro a b hab t
    cases hab with
    | bottom x =>
      show OMA.S_mo_303700.point f = OMA.S_mo_303700.segment f (g (f x)) (min 0 t)
      rw [min0'_303700]
      exact Quot.sound (OMA.S_mo_303700.Glue.bottom _)
    | top x =>
      show OMA.S_mo_303700.segment f (g (f x)) (min 1 t) = OMA.S_mo_303700.segment f (g (f x)) t
      rw [min1'_303700]
  let H : OMA.S_mo_303700.Cone f → unitInterval → OMA.S_mo_303700.Cone f := fun z t =>
    Quot.lift (fun r => h (r, t)) (fun a b hab => hresp a b hab t) z
  have hcont_h : Continuous h := by
    have e : h = (Sum.elim (fun _ => OMA.S_mo_303700.point f)
        (Sum.elim (fun q : (X × unitInterval) × unitInterval =>
            OMA.S_mo_303700.segment f (g (f q.1.1)) (min q.1.2 q.2))
          (fun q : Y × unitInterval => OMA.S_mo_303700.segment f (g q.1) q.2) ∘
          Homeomorph.sumProdDistrib)) ∘ Homeomorph.sumProdDistrib := by
      funext p
      rcases p with ⟨_ | _ | _, t⟩ <;> rfl
    rw [e]
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    refine continuous_sumElim.2 ⟨continuous_const, ?_⟩
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    refine continuous_sumElim.2 ⟨?_, ?_⟩
    · unfold OMA.S_mo_303700.segment
      refine continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp ?_))
      exact ((g.continuous.comp f.continuous).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).min continuous_snd)
    · unfold OMA.S_mo_303700.segment
      exact continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
        ((g.continuous.comp continuous_fst).prodMk continuous_snd)))
  have hcont : Continuous fun p : OMA.S_mo_303700.Cone f × unitInterval => H p.1 p.2 :=
    Topology.IsQuotientMap.continuous_lift_prod_left isQuotientMap_quot_mk (f := Quot.mk (OMA.S_mo_303700.Glue f))
      (g := fun p : OMA.S_mo_303700.Cone f × unitInterval => H p.1 p.2) hcont_h
  refine ⟨⟨fun p => H p.1 p.2, hcont⟩, fun t => rfl, fun x s t => rfl, fun y t => rfl, ?_, ?_, ?_⟩
  · intro z
    induction z using Quot.ind with
    | mk r =>
      rcases r with _ | ⟨x, s⟩ | y
      · rfl
      · show OMA.S_mo_303700.segment f (g (f x)) (min s 0) = OMA.S_mo_303700.point f
        rw [min0_303700]
        exact (Quot.sound (OMA.S_mo_303700.Glue.bottom _)).symm
      · show OMA.S_mo_303700.segment f (g y) 0 = OMA.S_mo_303700.point f
        exact (Quot.sound (OMA.S_mo_303700.Glue.bottom _)).symm
  · intro x s
    show OMA.S_mo_303700.segment f (g (f x)) (min s 1) = _
    rw [min1_303700]
  · intro y
    show OMA.S_mo_303700.segment f (g y) 1 = _
    exact Quot.sound (OMA.S_mo_303700.Glue.top _)
