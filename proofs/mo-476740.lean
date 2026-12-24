import OMAStatements.S_mo_476740
import Mathlib

namespace OMA.W2596

open CategoryTheory CategoryTheory.Limits MorphismProperty Simplicial SSet Opposite
open OMA.S_mo_476740
open SSet.modelCategoryQuillen

universe u v

lemma emp_of_hom {W E : SSet.{u}} (f : W ⟶ E) (h : ¬ E.Nonempty) : ¬ W.Nonempty :=
  fun _ => h (nonempty_of_hom f)

lemma fib_of_emp {E T : SSet.{u}} (f : E ⟶ T) (h : ¬ E.Nonempty) : kanFibrations f := by
  intro A B i hi
  simp only [modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  exfalso
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2), k ≠ j := exists_ne j
  exact h (nonempty_of_hom (horn.ι j k hk ≫ t))

lemma tfib_of_emp {W E : SSet.{u}} (f : W ⟶ E) (h : ¬ E.Nonempty) :
    kanTrivialFibrations f := by
  intro A B i hi
  obtain ⟨n⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  exfalso
  exact h (nonempty_of_hom b)

lemma tfib_id (A : SSet.{u}) : kanTrivialFibrations (𝟙 A) := rlp_of_isIso _ _

lemma weak_of_anodyne {A B : SSet.{u}} (i : A ⟶ B) (hi : modelCategoryQuillen.J.rlp.llp i) :
    kanWeakEquivalences i := ⟨B, i, 𝟙 B, by simp, hi, tfib_id B⟩

lemma weak_of_emp {W E : SSet.{u}} (f : W ⟶ E) (h : ¬ E.Nonempty) :
    kanWeakEquivalences f :=
  ⟨W, 𝟙 W, f, by simp, llp_of_isIso _ _, tfib_of_emp f h⟩

lemma bd0_emp : ¬ ((∂Δ[0] : SSet.{u})).Nonempty := by
  rintro ⟨x⟩
  have hx := x.2
  simp [boundary_zero] at hx

lemma emp_of_weak {Y W : SSet.{u}} (f : Y ⟶ W) (hY : ¬ Y.Nonempty)
    (hf : kanWeakEquivalences f) : ¬ W.Nonempty := by
  obtain ⟨M, i, p, rfl, hi, hp⟩ := hf
  have hM : ¬ M.Nonempty := by
    have := hi (terminal.from Y) (fib_of_emp _ hY)
    have sq : CommSq (𝟙 Y) i (terminal.from Y) (terminal.from M) := ⟨by simp⟩
    exact emp_of_hom sq.lift hY
  rintro ⟨w⟩
  have := hp _ (modelCategoryQuillen.boundary_ι_mem_I 0)
  have sq : CommSq ((isInitialOfNotNonempty bd0_emp).to M) (boundary.{u} 0).ι p
      (yonedaEquiv.symm w) := ⟨boundary.hom_ext₀⟩
  exact hM (nonempty_of_hom sq.lift)

lemma fib_of_sub {E T : SSet.{u}} (f : E ⟶ T) (hE : ∀ n, Subsingleton (E.obj n))
    (hT : ∀ n, Subsingleton (T.obj n)) : kanFibrations f := by
  intro A B i hi
  simp only [modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2), k ≠ j := exists_ne j
  have hne : E.Nonempty := nonempty_of_hom (horn.ι j k hk ≫ t)
  obtain ⟨e⟩ : Nonempty (E.obj (op ⦋n + 1⦌)) := inferInstance
  refine ⟨⟨⟨yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
  · ext m x
    exact (hE m).elim _ _
  · ext m x
    exact (hT m).elim _ _

lemma sect {E : SSet.{u}} (p : E ⟶ Δ[1]) (hp : kanFibrations p) (hE : E.Nonempty) :
    ∃ s : Δ[1] ⟶ E, s ≫ p = 𝟙 _ := by
  obtain ⟨e⟩ := hE
  have : HomotopicalAlgebra.Fibration p := (modelCategoryQuillen.fibration_iff p).2 hp
  have hc : (SSet.const e : Δ[0] ⟶ E) ≫ p = SSet.const (p.app _ e) := by simp
  obtain ⟨k, hk⟩ : ∃ k, p.app _ e = stdSimplex.obj₀Equiv.symm k :=
    ⟨stdSimplex.obj₀Equiv (p.app _ e), (Equiv.symm_apply_apply _ _).symm⟩
  rw [hk] at hc
  have key : ∃ i : Fin 2, ∀ j, j ≠ i → (SSet.const e : Δ[0] ⟶ E) ≫ p = stdSimplex.δ j ≫ 𝟙 _ := by
    fin_cases k
    · refine ⟨0, fun j hj => ?_⟩
      obtain rfl : j = 1 := by omega
      rw [hc, Category.comp_id, stdSimplex.δ_one_eq_const]; rfl
    · refine ⟨1, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [hc, Category.comp_id, stdSimplex.δ_zero_eq_const]; rfl
  obtain ⟨i, hi⟩ := key
  have hf : horn.IsCompatible (i := i) (fun j _ => (SSet.const e : Δ[0] ⟶ E)) := trivial
  obtain ⟨φ, -, h2⟩ := hf.exists_lift p (𝟙 _) hi
  exact ⟨φ, h2⟩

abbrev C0 : Type u := Discrete PUnit.{u+1}

noncomputable abbrev X0 : SimplicialPresheaf.{u} C0.{u} := (Functor.const _).obj Δ[1]

abbrev DD : Type u := (Elements X0.{u})ᵒᵖ

abbrev pt : C0.{u}ᵒᵖ := op ⟨PUnit.unit⟩

abbrev sF : MorphismProperty (Over X0.{u}) :=
  (kanFibrations.functorCategory C0.{u}ᵒᵖ).inverseImage (Over.forget X0)
abbrev sT : MorphismProperty (Over X0.{u}) :=
  (kanTrivialFibrations.functorCategory C0.{u}ᵒᵖ).inverseImage (Over.forget X0)
abbrev sW : MorphismProperty (Over X0.{u}) :=
  (kanWeakEquivalences.functorCategory C0.{u}ᵒᵖ).inverseImage (Over.forget X0)
abbrev eF : MorphismProperty (DD.{u} ⥤ SSet.{max u v}) := kanFibrations.{max u v}.functorCategory DD.{u}
abbrev eT : MorphismProperty (DD.{u} ⥤ SSet.{max u v}) := kanTrivialFibrations.{max u v}.functorCategory DD.{u}
abbrev eW : MorphismProperty (DD.{u} ⥤ SSet.{max u v}) := kanWeakEquivalences.{max u v}.functorCategory DD.{u}

noncomputable def OS : Over X0.{u} :=
  Over.mk ((Functor.const _).map ((isInitialOfNotNonempty bd0_emp).to Δ[1]) :
    (Functor.const C0.{u}ᵒᵖ).obj (∂Δ[0] : SSet.{u}) ⟶ X0)

lemma bot_S_emp (c : C0.{u}ᵒᵖ) : ¬ ((⊥_ (Over X0.{u})).left.obj c).Nonempty :=
  emp_of_hom ((initial.to OS.{u}).left.app c) bd0_emp

lemma bot_D_emp (x : DD.{u}) : ¬ ((⊥_ (DD.{u} ⥤ SSet.{max u v})).obj x).Nonempty :=
  emp_of_hom ((initial.to ((Functor.const DD.{u}).obj (∂Δ[0] : SSet.{max u v}))).app x) bd0_emp

lemma isIso_hom_of_terminal {T : Over X0.{u}} (hT : IsTerminal T) : IsIso T.hom := by
  have e := hT.uniqueUpToIso Over.mkIdTerminal
  have h : T.hom = e.hom.left := by
    have := CategoryTheory.Over.w e.hom
    simpa using this.symm
  rw [h]
  exact inferInstanceAs (IsIso ((Over.forget X0).map e.hom))

lemma fib_hom_iff {Z T : Over X0.{u}} (hT : IsTerminal T) (g : Z ⟶ T) (c : C0.{u}ᵒᵖ) :
    kanFibrations (g.left.app c) ↔ kanFibrations (Z.hom.app c) := by
  have := isIso_hom_of_terminal hT
  have h : Z.hom.app c = g.left.app c ≫ T.hom.app c := by
    rw [← NatTrans.comp_app, CategoryTheory.Over.w]
  have h' : g.left.app c = Z.hom.app c ≫ inv (T.hom.app c) := by simp [h]
  constructor
  · intro hg
    rw [h]
    exact MorphismProperty.comp_mem (W := modelCategoryQuillen.J.rlp) _ _ hg (rlp_of_isIso _ _)
  · intro hg
    rw [h']
    exact MorphismProperty.comp_mem (W := modelCategoryQuillen.J.rlp) _ _ hg (rlp_of_isIso _ _)

lemma sectS (Z : Over X0.{u}) (hZ : kanFibrations (Z.hom.app pt))
    (hne : (Z.left.obj pt).Nonempty) : Nonempty (Over.mk (𝟙 X0.{u}) ⟶ Z) := by
  obtain ⟨s, hs⟩ := sect (Z.hom.app pt) hZ hne
  refine ⟨Over.homMk { app := fun c => s, naturality := ?_ } ?_⟩
  · rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · ext c : 2
    exact hs

noncomputable abbrev PP : (SimplexCategory × C0.{u})ᵒᵖ ⥤ Type u :=
  (prodOpEquiv (D := C0.{u}) SimplexCategory).functor ⋙ Functor.uncurry.obj X0.{u}.flip

abbrev w0 : (SimplexCategory × C0.{u})ᵒᵖ := op (⦋0⦌, ⟨PUnit.unit⟩)

noncomputable def vv (i : Fin 2) : DD.{u} :=
  op (op ⟨w0, (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)⟩)

lemma w0_ext {y : (SimplexCategory × C0.{u})ᵒᵖ} (f g : w0 ⟶ y) : f = g := by
  apply Quiver.Hom.unop_inj
  apply Prod.hom_ext
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact Subsingleton.elim _ _

lemma disj (x : DD.{u}) (a : vv 0 ⟶ x) (b : vv 1 ⟶ x) : False := by
  obtain ⟨⟨⟨y, s⟩⟩⟩ := x
  obtain ⟨f, hf⟩ := a.unop.unop
  obtain ⟨f', hf'⟩ := b.unop.unop
  obtain rfl : f = f' := w0_ext _ _
  obtain ⟨⟨n, ⟨⟨⟩⟩⟩⟩ := y
  let g : (op (n, (⟨PUnit.unit⟩ : C0.{u})) : (SimplexCategory × C0.{u})ᵒᵖ) ⟶ w0 :=
    Quiver.Hom.op (Prod.mkHom (SimplexCategory.const ⦋0⦌ n 0) (𝟙 _))
  have hfg : f ≫ g = 𝟙 _ := w0_ext _ _
  have e := hf.trans hf'.symm
  have e2 := congrArg (PP.{u}.map g) e
  simp only [← Functor.map_comp_apply, hfg] at e2
  have := stdSimplex.obj₀Equiv.symm.injective e2
  exact absurd this (by decide)

noncomputable def TT (i : Fin 2) : DD.{u} ⥤ Type (max u v) where
  obj x := ULift.{max u v} (PLift (Nonempty (vv i ⟶ x)))
  map f := ↾fun a => ⟨⟨a.down.down.map (fun g => g ≫ f)⟩⟩

noncomputable def ZZ (i : Fin 2) : DD.{u} ⥤ SSet.{max u v} :=
  TT i ⋙ (Functor.const SimplexCategoryᵒᵖ)

lemma ZZ_sub (i : Fin 2) (x : DD.{u}) (n) : Subsingleton (((ZZ.{u, v} i).obj x).obj n) :=
  inferInstanceAs (Subsingleton (ULift.{max u v} (PLift (Nonempty (vv i ⟶ x)))))

lemma ZZ_ne (i : Fin 2) : ((ZZ.{u, v} i).obj (vv i)).Nonempty := ⟨⟨⟨⟨𝟙 _⟩⟩⟩⟩

lemma ZZ_disj (x : DD.{u}) : ¬ ((ZZ.{u, v} 0).obj x).Nonempty ∨ ¬ ((ZZ.{u, v} 1).obj x).Nonempty := by
  by_contra h
  obtain ⟨h0, h1⟩ := not_or.1 h
  obtain ⟨⟨⟨⟨a⟩⟩⟩⟩ := not_not.1 h0
  obtain ⟨⟨⟨⟨b⟩⟩⟩⟩ := not_not.1 h1
  exact disj x a b

lemma top_sub (x : DD.{u}) (n) : Subsingleton (((⊤_ (DD.{u} ⥤ SSet.{max u v})).obj x).obj n) := by
  have hT : IsTerminal ((⊤_ (DD.{u} ⥤ SSet.{max u v})).obj x) :=
    IsTerminal.isTerminalObj ((evaluation _ _).obj x) _ terminalIsTerminal
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  refine ⟨fun a b => ?_⟩
  have := hT.hom_ext (yonedaEquiv.symm a) (yonedaEquiv.symm b)
  exact yonedaEquiv.symm.injective this

lemma ZZ_fib (i : Fin 2) : eF.{u, v} (terminal.from (ZZ.{u, v} i)) :=
  fun x => fib_of_sub _ (ZZ_sub i x) (top_sub x)


theorem dir1 (L : Over X0.{u} ⥤ (DD.{u} ⥤ SSet.{max u v})) (R : (DD.{u} ⥤ SSet.{max u v}) ⥤ Over X0.{u})
    (adj : L ⊣ R)
    (h1 : ∀ ⦃Y Z : DD.{u} ⥤ SSet.{max u v}⦄ (g : Y ⟶ Z), eF g → sF (R.map g))
    (h3 : ∀ ⦃Y : Over X0.{u}⦄ ⦃Z : DD.{u} ⥤ SSet.{max u v}⦄, sT.llp (initial.to Y) →
      eF (terminal.from Z) → ∀ f : L.obj Y ⟶ Z, eW f ↔ sW (adj.homEquiv Y Z f)) : False := by
  have cof : sT.llp (initial.to (⊥_ (Over X0.{u}))) := by
    rw [show initial.to (⊥_ (Over X0.{u})) = 𝟙 _ from Subsingleton.elim _ _]
    exact llp_of_isIso _ _
  have α : ∀ Z : DD.{u} ⥤ SSet.{max u v}, eF (terminal.from Z) → (∀ x, ¬ (Z.obj x).Nonempty) →
      ¬ ((R.obj Z).left.obj pt).Nonempty := by
    intro Z hZ hemp
    have := (h3 cof hZ ((adj.homEquiv _ _).symm (initial.to (R.obj Z)))).1
      (fun x => weak_of_emp _ (hemp x))
    rw [Equiv.apply_symm_apply] at this
    exact emp_of_weak _ (bot_S_emp pt) (this pt)
  have β : ∀ Z : DD.{u} ⥤ SSet.{max u v}, eF (terminal.from Z) →
      ¬ ((R.obj Z).left.obj pt).Nonempty → ∀ x, ¬ (Z.obj x).Nonempty := by
    intro Z hZ hR x
    have hw := (h3 cof hZ ((adj.homEquiv _ _).symm (initial.to (R.obj Z)))).2 (by
      rw [Equiv.apply_symm_apply]
      rintro ⟨⟨⟨⟩⟩⟩
      exact weak_of_emp _ hR)
    have hL : ¬ ((L.obj (⊥_ (Over X0.{u}))).obj x).Nonempty :=
      emp_of_hom (((adj.homEquiv _ _).symm (initial.to
        (R.obj ((Functor.const DD.{u}).obj (∂Δ[0] : SSet.{max u v}))))).app x) bd0_emp
    exact emp_of_weak _ hL (hw x)
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  have hT : IsTerminal (R.obj (⊤_ (DD.{u} ⥤ SSet.{max u v}))) :=
    IsTerminal.isTerminalObj R _ terminalIsTerminal
  have key : ∀ i : Fin 2, Nonempty (Over.mk (𝟙 X0.{u}) ⟶ R.obj (ZZ.{u, v} i)) := by
    intro i
    apply sectS
    · exact (fib_hom_iff hT (R.map (terminal.from (ZZ.{u, v} i))) pt).1 (h1 _ (ZZ_fib.{u, v} i) pt)
    · by_contra hne
      exact β _ (ZZ_fib.{u, v} i) hne (vv i) (ZZ_ne.{u, v} i)
  obtain ⟨s0⟩ := key 0
  obtain ⟨s1⟩ := key 1
  have hL1 : ∀ x, ¬ ((L.obj (Over.mk (𝟙 X0.{u}))).obj x).Nonempty := by
    intro x
    rcases ZZ_disj.{u, v} x with h | h
    · exact emp_of_hom (((adj.homEquiv _ _).symm s0).app x) h
    · exact emp_of_hom (((adj.homEquiv _ _).symm s1).app x) h
  have hR := α _ (fun x => fib_of_emp _ (hL1 x)) hL1
  have := emp_of_hom ((adj.unit.app (Over.mk (𝟙 X0.{u}))).left.app pt) hR
  exact this (inferInstanceAs ((Δ[1] : SSet.{u}).Nonempty))

noncomputable abbrev Y0 : DD.{u} ⥤ SSet.{max u v} :=
  (evaluationLeftAdjoint SSet.{max u v} (vv.{u} 0)).obj Δ[0]

lemma Y0_cof : eT.{u, v}.llp (initial.to Y0.{u, v}) := by
  intro E W q hq
  have h0 : HasLiftingProperty (boundary.{max u v} 0).ι (((evaluation _ _).obj (vv 0)).map q) :=
    hq (vv 0) _ (boundary_ι_mem_I 0)
  have h1 := ((evaluationAdjunctionRight SSet.{max u v} (vv.{u} 0)).hasLiftingProperty_iff _ _).2 h0
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (((evaluationAdjunctionRight SSet.{max u v} (vv.{u} 0)).homEquiv _ _).symm
      ((isInitialOfNotNonempty bd0_emp).to _))
      ((evaluationLeftAdjoint SSet.{max u v} (vv.{u} 0)).map (boundary.{max u v} 0).ι) q b :=
    ⟨by
      apply ((evaluationAdjunctionRight SSet.{max u v} (vv.{u} 0)).homEquiv _ _).injective
      exact (isInitialOfNotNonempty bd0_emp).hom_ext _ _⟩
  exact ⟨⟨⟨sq'.lift, Subsingleton.elim _ _, sq'.fac_right⟩⟩⟩

lemma Y0_ne : (Y0.{u, v}.obj (vv 0)).Nonempty :=
  nonempty_of_hom (Sigma.ι (fun _ : vv.{u} 0 ⟶ vv 0 => (Δ[0] : SSet.{max u v})) (𝟙 _))

lemma Y0_emp : ¬ (Y0.{u, v}.obj (vv 1)).Nonempty :=
  emp_of_hom (Sigma.desc (fun g : vv.{u} 0 ⟶ vv 1 => (disj _ g (𝟙 _)).elim) :
    (∐ fun _ : vv.{u} 0 ⟶ vv 1 => (Δ[0] : SSet.{max u v})) ⟶ (∂Δ[0] : SSet.{max u v})) bd0_emp

theorem dir2 (L : (DD.{u} ⥤ SSet.{max u v}) ⥤ Over X0.{u}) (R : Over X0.{u} ⥤ (DD.{u} ⥤ SSet.{max u v}))
    (adj : L ⊣ R)
    (h3 : ∀ ⦃Y : DD.{u} ⥤ SSet.{max u v}⦄ ⦃Z : Over X0.{u}⦄, eT.llp (initial.to Y) →
      sF (terminal.from Z) → ∀ f : L.obj Y ⟶ Z, sW f ↔ eW (adj.homEquiv Y Z f)) : False := by
  have cofb : eT.llp (initial.to (⊥_ (DD.{u} ⥤ SSet.{max u v}))) := by
    rw [show initial.to (⊥_ (DD.{u} ⥤ SSet.{max u v})) = 𝟙 _ from Subsingleton.elim _ _]
    exact llp_of_isIso _ _
  have α : ∀ Z : Over X0.{u}, sF (terminal.from Z) → ¬ (Z.left.obj pt).Nonempty →
      ∀ x, ¬ ((R.obj Z).obj x).Nonempty := by
    intro Z hZ hemp x
    have := (h3 cofb hZ ((adj.homEquiv _ _).symm (initial.to (R.obj Z)))).1 (by
      rintro ⟨⟨⟨⟩⟩⟩
      exact weak_of_emp _ hemp)
    rw [Equiv.apply_symm_apply] at this
    exact emp_of_weak _ (bot_D_emp x) (this x)
  let LY := L.obj Y0.{u, v}
  let fd := MorphismProperty.factorizationData (modelCategoryQuillen.J.{u}.rlp.llp)
    (modelCategoryQuillen.J.{u}.rlp) (LY.hom.app pt)
  let M : C0.{u}ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj fd.Z
  let ι : LY.left ⟶ M :=
    { app := fun c => fd.i
      naturality := by
        rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp }
  let π : M ⟶ X0.{u} := (Functor.const _).map fd.p
  let Z : Over X0.{u} := Over.mk π
  let φ : LY ⟶ Z := Over.homMk ι (by
    ext c : 2
    exact fd.fac)
  have hZf : sF (terminal.from Z) := by
    rintro ⟨⟨⟨⟩⟩⟩
    exact (fib_hom_iff terminalIsTerminal _ _).2 fd.hp
  have hφ : sW φ := by
    rintro ⟨⟨⟨⟩⟩⟩
    exact weak_of_anodyne _ fd.hi
  have hψ := (h3 Y0_cof hZf φ).1 hφ
  have h1 : ¬ ((R.obj Z).obj (vv 1)).Nonempty := emp_of_weak _ Y0_emp (hψ (vv 1))
  have h0 : ((R.obj Z).obj (vv 0)).Nonempty :=
    haveI := Y0_ne.{u, v}
    nonempty_of_hom ((adj.homEquiv _ _ φ).app (vv 0))
  by_cases hne : (Z.left.obj pt).Nonempty
  · obtain ⟨s⟩ := sectS Z fd.hp hne
    let K : DD.{u} ⥤ SSet.{max u v} := (Functor.const _).obj Δ[0]
    let g : L.obj K ⟶ Over.mk (𝟙 X0.{u}) := Over.homMk (L.obj K).hom (by simp)
    have : (K.obj (vv 1)).Nonempty := inferInstanceAs ((Δ[0] : SSet.{max u v}).Nonempty)
    have h2 : ((R.obj (Over.mk (𝟙 X0.{u}))).obj (vv 1)).Nonempty :=
      nonempty_of_hom ((adj.homEquiv _ _ g).app (vv 1))
    exact h1 (nonempty_of_hom ((R.map s).app (vv 1)))
  · exact α Z hZf hne (vv 0) h0

theorem aux.{w, w'} : ¬ (type_of% @OMA.S_mo_476740.main.{w, w'}) := by
  intro h
  rcases h C0.{w} X0.{w} with ⟨L, R, adj, h1, -, h3⟩ | ⟨L, R, adj, -, -, h3⟩
  · exact dir1.{w, w'} L R adj h1 h3
  · exact dir2.{w, w'} L R adj h3


end OMA.W2596

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476740.main) := OMA.W2596.aux

