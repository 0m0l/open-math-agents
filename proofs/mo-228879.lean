import OMAStatements.S_mo_228879

open OMA.S_mo_228879
open LinearMap Submodule Module

namespace OMA.P_mo_228879

universe u

variable {R X Y Z : Type u} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

theorem retraction (P : Submodule R X) [Free R (X ⧸ P)] :
    ∃ r : X →ₗ[R] P, ∀ x : P, r x = x := by
  obtain ⟨s, hs⟩ := P.mkQ.exists_rightInverse_of_surjective P.range_mkQ
  have hs' (x : X ⧸ P) : P.mkQ (s x) = x := LinearMap.congr_fun hs x
  let d : X →ₗ[R] X := LinearMap.id - s.comp P.mkQ
  have hd (x : X) : d x ∈ P := by
    rw [← P.ker_mkQ, LinearMap.mem_ker]
    change P.mkQ (x - s (P.mkQ x)) = 0
    rw [map_sub, hs', sub_self]
  refine ⟨d.codRestrict P hd, fun x => Subtype.ext ?_⟩
  change (x : X) - s (P.mkQ x) = x
  have hx : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr x.property
  rw [hx, map_zero, sub_zero]

theorem dualRange (k : X →ₗ[R] Y) [Free R (Y ⧸ range k)] :
    range k.dualMap = (ker k).dualAnnihilator := by
  apply k.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
  obtain ⟨r, hr⟩ := retraction (range k)
  intro φ
  refine ⟨φ.comp r, ?_⟩
  ext x
  change φ (r x) = φ x
  rw [hr]

noncomputable def selfDual [Free R X] [Module.Finite R X] : X ≃ₗ[R] Dual R X := by
  classical
  exact (Free.chooseBasis R X).toDualEquiv

theorem middleDual (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (h : g.comp f = 0)
    (hd : f.dualMap.comp g.dualMap = 0)
    [Free R (Y ⧸ ker g)] [Free R (Z ⧸ range g)] :
    Nonempty (Middle g.dualMap f.dualMap hd ≃ₗ[R] Dual R (Middle f g h)) := by
  let P := range (toCycles f g h)
  have vanish (φ : ker f.dualMap) : P ≤ ker ((φ : Dual R Y).comp (ker g).subtype) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun φ.property x
  let L : ker f.dualMap →ₗ[R] Dual R (Middle f g h) :=
    { toFun := fun φ => P.liftQ ((φ : Dual R Y).comp (ker g).subtype) (vanish φ)
      map_add' := by
        intro a b
        ext q
        rfl
      map_smul' := by
        intro a b
        ext q
        rfl }
  obtain ⟨r, hr⟩ := retraction (ker g)
  have surj : Function.Surjective L := by
    intro ψ
    let φ : Dual R Y := ψ.comp (P.mkQ.comp r)
    have hf : φ ∈ ker f.dualMap := by
      rw [LinearMap.mem_ker]
      ext x
      change ψ (P.mkQ (r (f x))) = 0
      have hx : r (f x) = toCycles f g h x := hr (toCycles f g h x)
      rw [hx, show P.mkQ (toCycles f g h x) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩, map_zero]
    refine ⟨⟨φ, hf⟩, ?_⟩
    ext x
    change ψ (P.mkQ (r x)) = ψ (P.mkQ x)
    rw [hr]
  have kerL : ker L = range (toCycles g.dualMap f.dualMap hd) := by
    ext φ
    constructor
    · intro hφ
      have hz : (φ : Dual R Y) ∈ (ker g).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro y hy
        exact LinearMap.congr_fun hφ (P.mkQ ⟨y, hy⟩)
      rw [← dualRange g] at hz
      obtain ⟨ψ, hψ⟩ := hz
      exact ⟨ψ, Subtype.ext hψ⟩
    · rintro ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      ext x
      change ψ (g x) = 0
      rw [show g x = 0 from x.property, map_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ kerL.symm).trans (L.quotKerEquivOfSurjective surj)⟩

end OMA.P_mo_228879

open OMA.P_mo_228879

theorem OMA.solution : type_of% @OMA.S_mo_228879.main := by
  classical
  intro R A B C _ _ _ _ _ _ _ f g h
  have eC : Dual R (C ⧸ range g) ≃ₗ[R] ker g.dualMap :=
    ((range g).dualQuotEquivDualAnnihilator).trans
      (LinearEquiv.ofEq _ _ g.ker_dualMap_eq_dualAnnihilator_range.symm)
  constructor
  · intro hp x hx
    obtain ⟨e⟩ := hp.2.2
    have hn : (e x : Dual R C) ≠ 0 := fun he => hx (e.injective (Subtype.ext (by simpa using he)))
    obtain ⟨y, hy⟩ : ∃ y : C, (e x : Dual R C) y ≠ 0 := by
      by_contra H
      push_neg at H
      exact hn (LinearMap.ext fun y => H y)
    exact ⟨(Dual.eval R C y).comp ((ker g.dualMap).subtype.comp e.toLinearMap), hy⟩
  · intro _ _ _ _ _ _ _ _ _
    constructor
    · intro hp
      obtain ⟨e⟩ := hp.2.2
      exact ⟨e.injective.moduleIsTorsionFree e (fun a b => map_smul e a b),
        (selfDual (R := R) (X := C ⧸ range g)).finrank_eq.trans
          (eC.finrank_eq.trans e.finrank_eq.symm)⟩
    · rintro ⟨ht, hr⟩
      letI := ht
      let P := range (toCycles f g h)
      have hd : f.dualMap.comp g.dualMap = 0 := by
        ext φ x
        change φ (g (f x)) = 0
        rw [show g (f x) = 0 from LinearMap.congr_fun h x, map_zero]
      haveI : Free R (B ⧸ ker g) := Free.of_equiv g.quotKerEquivRange.symm
      let j : Middle f g h →ₗ[R] B ⧸ range f :=
        P.liftQ ((range f).mkQ.comp (ker g).subtype) (by
          rintro _ ⟨x, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
      have hj : Function.Injective j := by
        apply LinearMap.ker_eq_bot.mp
        rw [Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := P.mkQ_surjective q
        have hx : (x : B) ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp hq
        obtain ⟨y, hy⟩ := hx
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext hy⟩
      haveI : Module.IsTorsionFree R (Middle f g h) :=
        hj.moduleIsTorsionFree j (fun a b => map_smul j a b)
      obtain ⟨em⟩ := middleDual f g h hd
      haveI : Free R (A ⧸ ker f) := Free.of_equiv f.quotKerEquivRange.symm
      let eA : (Dual R A ⧸ range f.dualMap) ≃ₗ[R] Dual R (ker f) :=
        (Submodule.quotEquivOfEq _ _ ((dualRange f).trans (ker f).dualRestrict_ker_eq_dualAnnihilator.symm)).trans
          ((ker f).dualRestrict.quotKerEquivOfSurjective (by
            obtain ⟨r, hre⟩ := retraction (ker f)
            intro φ
            exact ⟨φ.comp r, LinearMap.ext fun x => congrArg φ (hre x)⟩))
      let e : (C ⧸ range g) ≃ₗ[R] ker f := LinearEquiv.ofFinrankEq _ _ hr
      exact ⟨⟨e.trans (selfDual.trans eA.symm)⟩, ⟨selfDual.trans em.symm⟩,
        ⟨e.symm.trans (selfDual.trans eC)⟩⟩
