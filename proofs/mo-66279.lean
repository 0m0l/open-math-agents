import OMAStatements.S_mo_66279
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_66279 in
theorem OMA.solution : type_of% @OMA.S_mo_66279.main := by
  intro A _ I
  have hker : ∀ s : Cofork (pullback.fst (q A I) (q A I)) (pullback.snd (q A I) (q A I)),
      ∀ a ∈ I, s.π.hom a = 0 := by
    intro s a ha
    let P := CommRingCat.pullbackCone (q A I) (q A I)
    let l : P.pt ⟶ pullback (q A I) (q A I) := pullback.lift P.fst P.snd P.condition
    have hmem : ((a, 0) : A × A) ∈ RingHom.eqLocus ((q A I).hom.comp (RingHom.fst A A))
        ((q A I).hom.comp (RingHom.snd A A)) := by
      simp [q, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    let x0 : P.pt := ⟨(a, 0), hmem⟩
    have h1 : (pullback.fst (q A I) (q A I)).hom (l.hom x0) = a := by
      have := congrArg (fun f => f.hom x0) (pullback.lift_fst P.fst P.snd P.condition)
      have e : P.fst.hom x0 = a := rfl
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      exact this.trans e
    have h2 : (pullback.snd (q A I) (q A I)).hom (l.hom x0) = 0 := by
      have := congrArg (fun f => f.hom x0) (pullback.lift_snd P.fst P.snd P.condition)
      have e : P.snd.hom x0 = 0 := rfl
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      exact this.trans e
    have hc := congrArg (fun f => f.hom (l.hom x0)) s.condition
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hc
    rw [h1, h2, map_zero] at hc
    exact hc
  refine ⟨Cofork.IsColimit.mk _
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift I s.π.hom (hker s))) (fun s => ?_)
    (fun s m hm => ?_)⟩
  · ext x
    simp [q]
  · ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := congrArg (fun f => f.hom a) hm
    simpa [q] using this
