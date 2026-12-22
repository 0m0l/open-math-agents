import OMAStatements.S_mo_344061

namespace OMA.S_mo_344061.Proof

open OMA.S_mo_344061

/-! ### Core lemma: Flat tensor product equality characterization -/

private def FlatRel {C : SmallCat} (P : Presheaf C) (F : Diagram C)
    (a b : Σ c : C.Obj, P.obj c × F.obj c) : Prop :=
  ∃ (d : C.Obj) (z : F.obj d) (f₁ : C.Hom d a.1) (f₂ : C.Hom d b.1),
    F.map f₁ z = a.2.2 ∧ F.map f₂ z = b.2.2 ∧ P.map f₁ a.2.1 = P.map f₂ b.2.1

private theorem flatRel_refl {C : SmallCat} (P : Presheaf C) (F : Diagram C)
    (a : Σ c : C.Obj, P.obj c × F.obj c) : FlatRel P F a a :=
  ⟨a.1, a.2.2, C.id a.1, C.id a.1, F.map_id _, F.map_id _, rfl⟩

private theorem flatRel_symm {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : Σ c : C.Obj, P.obj c × F.obj c} (h : FlatRel P F a b) : FlatRel P F b a := by
  rcases h with ⟨d, z, f₁, f₂, h1, h2, hp⟩
  exact ⟨d, z, f₂, f₁, h2, h1, hp.symm⟩

private theorem flatRel_trans {C : SmallCat} {P : Presheaf C} {F : Diagram C} (hF : IsFlat F)
    {a b c : Σ x : C.Obj, P.obj x × F.obj x}
    (hab : FlatRel P F a b) (hbc : FlatRel P F b c) : FlatRel P F a c := by
  rcases hab with ⟨d₁, z₁, f₁, f₂, hf₁, hf₂, hpa⟩
  rcases hbc with ⟨d₂, z₂, g₁, g₂, hg₁, hg₂, hpc⟩
  rcases hF.span z₁ z₂ with ⟨e, w, u₁, u₂, hu₁, hu₂⟩
  have heq_b : F.map (C.comp f₂ u₁) w = F.map (C.comp g₁ u₂) w := by
    rw [F.map_comp, F.map_comp, hu₁, hu₂, hf₂, hg₁]
  rcases hF.equalizer w (C.comp f₂ u₁) (C.comp g₁ u₂) heq_b with ⟨e', w', h, hw', hcomp⟩
  refine ⟨e', w', C.comp f₁ (C.comp u₁ h), C.comp g₂ (C.comp u₂ h), ?_, ?_, ?_⟩
  · rw [F.map_comp, F.map_comp, hw', hu₁, hf₁]
  · rw [F.map_comp, F.map_comp, hw', hu₂, hg₂]
  · rw [P.map_comp f₁, hpa, ← P.map_comp, ← C.comp_assoc, hcomp,
        C.comp_assoc, P.map_comp g₁, hpc, ← P.map_comp]

private theorem flatRel_of_step {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : Σ c : C.Obj, P.obj c × F.obj c} (h : TensorStep P F a b) : FlatRel P F a b := by
  cases h with
  | mk f p x =>
    exact ⟨_, x, C.id _, f, F.map_id _, rfl, P.map_id _⟩

private theorem tensor_mk_eq_of_flatRel {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : Σ c : C.Obj, P.obj c × F.obj c} (h : FlatRel P F a b) :
    Quot.mk (TensorStep P F) a = Quot.mk (TensorStep P F) b := by
  rcases h with ⟨d, z, f₁, f₂, h1, h2, hp⟩
  have ha : Quot.mk (TensorStep P F) ⟨d, (P.map f₁ a.2.1, z)⟩ = Quot.mk (TensorStep P F) a := by
    have hs := Quot.sound (TensorStep.mk (P := P) (F := F) f₁ a.2.1 z)
    rw [h1] at hs
    exact hs
  have hb : Quot.mk (TensorStep P F) ⟨d, (P.map f₂ b.2.1, z)⟩ = Quot.mk (TensorStep P F) b := by
    have hs := Quot.sound (TensorStep.mk (P := P) (F := F) f₂ b.2.1 z)
    rw [h2] at hs
    exact hs
  rw [← ha, ← hb, hp]

private theorem tensor_eq_iff {C : SmallCat} {P : Presheaf C} {F : Diagram C} (hF : IsFlat F)
    (a b : Σ c : C.Obj, P.obj c × F.obj c) :
    Quot.mk (TensorStep P F) a = Quot.mk (TensorStep P F) b ↔ FlatRel P F a b := by
  constructor
  · intro heq
    let pred : Tensor P F → Prop :=
      Quot.lift (fun x => FlatRel P F a x) fun x y hxy =>
        propext ⟨fun hax => flatRel_trans hF hax (flatRel_of_step hxy),
                 fun hay => flatRel_trans hF hay (flatRel_symm (flatRel_of_step hxy))⟩
    have ha : pred (Quot.mk (TensorStep P F) a) := flatRel_refl P F a
    rw [heq] at ha
    exact ha
  · exact tensor_mk_eq_of_flatRel

/-! ### Part 1: Yoneda evaluation & left-exactness of `(-) ⊗_C F` -/

private theorem yonedaEval_bijective (C : SmallCat) (F : Diagram C) (c : C.Obj) :
    IsBijective (yonedaEval c F) := by
  let inv : F.obj c → Tensor (yoneda C c) F :=
    fun y => Quot.mk (TensorStep (yoneda C c) F) ⟨c, (C.id c, y)⟩
  have hleft : ∀ q : Tensor (yoneda C c) F, inv (yonedaEval c F q) = q := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      rcases a with ⟨d, f, x⟩
      have hs := Quot.sound (TensorStep.mk (P := yoneda C c) (F := F) f (C.id c) x)
      have h1 : (yoneda C c).map f (C.id c) = f := C.id_comp f
      rw [h1] at hs
      exact hs.symm
  have hright : ∀ y : F.obj c, yonedaEval c F (inv y) = y := fun y => F.map_id y
  exact ⟨fun q₁ q₂ heq => by rw [← hleft q₁, ← hleft q₂, heq], fun y => ⟨inv y, hright y⟩⟩

private theorem terminal_singleton (C : SmallCat) (F : Diagram C) (hF : IsFlat F) :
    ∃ u : Tensor (terminalPresheaf C) F, ∀ v : Tensor (terminalPresheaf C) F, v = u := by
  rcases hF.inhabited with ⟨c0, x0, _⟩
  refine ⟨Quot.mk _ ⟨c0, (PUnit.unit, x0)⟩, fun v => ?_⟩
  induction v using Quot.ind with
  | _ a =>
    apply tensor_mk_eq_of_flatRel
    rcases hF.span a.2.2 x0 with ⟨d, z, f₁, f₂, h1, h2⟩
    exact ⟨d, z, f₁, f₂, h1, h2, rfl⟩

private theorem prodComparison_bijective (C : SmallCat) (F : Diagram C) (hF : IsFlat F)
    (P Q : Presheaf C) : IsBijective (prodComparison P Q F) := by
  constructor
  · intro q₁ q₂ heq
    induction q₁ using Quot.ind with
    | _ a =>
      induction q₂ using Quot.ind with
      | _ b =>
        have hp : Quot.mk (TensorStep P F) ⟨a.1, (a.2.1.1, a.2.2)⟩ =
            Quot.mk (TensorStep P F) ⟨b.1, (b.2.1.1, b.2.2)⟩ := congrArg Prod.fst heq
        have hq : Quot.mk (TensorStep Q F) ⟨a.1, (a.2.1.2, a.2.2)⟩ =
            Quot.mk (TensorStep Q F) ⟨b.1, (b.2.1.2, b.2.2)⟩ := congrArg Prod.snd heq
        rcases (tensor_eq_iff hF _ _).mp hp with ⟨d₁, z₁, f₁, f₂, hf₁, hf₂, hpeq⟩
        rcases (tensor_eq_iff hF _ _).mp hq with ⟨d₂, z₂, g₁, g₂, hg₁, hg₂, hqeq⟩
        rcases hF.span z₁ z₂ with ⟨e, w, u₁, u₂, hu₁, hu₂⟩
        have heq_a : F.map (C.comp f₁ u₁) w = F.map (C.comp g₁ u₂) w := by
          rw [F.map_comp, F.map_comp, hu₁, hu₂, hf₁, hg₁]
        rcases hF.equalizer w (C.comp f₁ u₁) (C.comp g₁ u₂) heq_a with ⟨e₁, w₁, h₁, hw₁, hca⟩
        have heq_b : F.map (C.comp f₂ (C.comp u₁ h₁)) w₁ = F.map (C.comp g₂ (C.comp u₂ h₁)) w₁ := by
          rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, hw₁, hu₁, hu₂, hf₂, hg₂]
        rcases hF.equalizer w₁ (C.comp f₂ (C.comp u₁ h₁)) (C.comp g₂ (C.comp u₂ h₁)) heq_b with
          ⟨e₂, w₂, h₂, hw₂, hcb⟩
        apply tensor_mk_eq_of_flatRel
        refine ⟨e₂, w₂, C.comp f₁ (C.comp u₁ (C.comp h₁ h₂)),
          C.comp f₂ (C.comp u₁ (C.comp h₁ h₂)), ?_, ?_, ?_⟩
        · rw [F.map_comp, F.map_comp, F.map_comp, hw₂, hw₁, hu₁, hf₁]
        · rw [F.map_comp, F.map_comp, F.map_comp, hw₂, hw₁, hu₁, hf₂]
        · apply Prod.ext
          · simp only [prodPresheaf]
            rw [P.map_comp f₁, hpeq, ← P.map_comp]
          · simp only [prodPresheaf]
            have h1' : C.comp f₁ (C.comp u₁ (C.comp h₁ h₂)) = C.comp g₁ (C.comp u₂ (C.comp h₁ h₂)) := by
              rw [← C.comp_assoc f₁, ← C.comp_assoc (C.comp f₁ u₁), hca, C.comp_assoc, C.comp_assoc]
            have h2' : C.comp f₂ (C.comp u₁ (C.comp h₁ h₂)) = C.comp g₂ (C.comp u₂ (C.comp h₁ h₂)) := by
              rw [← C.comp_assoc u₁, ← C.comp_assoc f₂, hcb, C.comp_assoc, C.comp_assoc]
            rw [h1', h2', Q.map_comp g₁, hqeq, ← Q.map_comp]
  · rintro ⟨qp, qq⟩
    induction qp using Quot.ind with
    | _ a =>
      induction qq using Quot.ind with
      | _ b =>
        rcases hF.span a.2.2 b.2.2 with ⟨d, z, f₁, f₂, h1, h2⟩
        refine ⟨Quot.mk _ ⟨d, ((P.map f₁ a.2.1, Q.map f₂ b.2.1), z)⟩, ?_⟩
        apply Prod.ext
        · have hs := Quot.sound (TensorStep.mk (P := P) (F := F) f₁ a.2.1 z)
          rw [h1] at hs; exact hs
        · have hs := Quot.sound (TensorStep.mk (P := Q) (F := F) f₂ b.2.1 z)
          rw [h2] at hs; exact hs

private theorem eqIncl_equalizer (C : SmallCat) (F : Diagram C) (hF : IsFlat F)
    (P Q : Presheaf C) (α β : PShHom P Q) :
    IsInjective (tensorMap (eqIncl α β) F) ∧
    ∀ q : Tensor P F,
      tensorMap α F q = tensorMap β F q ↔
      ∃ r : Tensor (eqPresheaf α β) F, tensorMap (eqIncl α β) F r = q := by
  constructor
  · intro r₁ r₂ heq
    induction r₁ using Quot.ind with
    | _ a =>
      induction r₂ using Quot.ind with
      | _ b =>
        rcases (tensor_eq_iff hF _ _).mp heq with ⟨d, z, f₁, f₂, h1, h2, hp⟩
        apply tensor_mk_eq_of_flatRel
        exact ⟨d, z, f₁, f₂, h1, h2, Subtype.ext hp⟩
  · intro q
    induction q using Quot.ind with
    | _ a =>
      constructor
      · intro heq
        rcases (tensor_eq_iff hF _ _).mp heq with ⟨d, z, f₁, f₂, h1, h2, hq⟩
        have heq_x : F.map f₁ z = F.map f₂ z := h1.trans h2.symm
        rcases hF.equalizer z f₁ f₂ heq_x with ⟨e, w, h, hw, hcomp⟩
        let g : C.Hom e a.1 := C.comp f₁ h
        have hαβ : α.app e (P.map g a.2.1) = β.app e (P.map g a.2.1) := by
          rw [α.nat, β.nat]
          have h1' : Q.map g (α.app a.1 a.2.1) = Q.map h (Q.map f₁ (α.app a.1 a.2.1)) :=
            Q.map_comp f₁ h _
          have h2' : Q.map g (β.app a.1 a.2.1) = Q.map h (Q.map f₂ (β.app a.1 a.2.1)) := by
            show Q.map (C.comp f₁ h) _ = _; rw [hcomp]; exact Q.map_comp f₂ h _
          rw [h1', h2', hq]
        refine ⟨Quot.mk _ ⟨e, (⟨P.map g a.2.1, hαβ⟩, w)⟩, ?_⟩
        have hs := Quot.sound (TensorStep.mk (P := P) (F := F) g a.2.1 w)
        have hgw : F.map g w = a.2.2 := by
          show F.map (C.comp f₁ h) w = a.2.2
          rw [F.map_comp, hw, h1]
        rw [hgw] at hs
        exact hs
      · rintro ⟨r, hr⟩
        rw [← hr]
        induction r using Quot.ind with
        | _ b =>
          show Quot.mk (TensorStep Q F) ⟨b.1, (α.app b.1 b.2.1.1, b.2.2)⟩ =
               Quot.mk (TensorStep Q F) ⟨b.1, (β.app b.1 b.2.1.1, b.2.2)⟩
          rw [b.2.1.2]

/-! ### Part 2: Automatic flatness monomorphism -/

private theorem part2 (C : SmallCat) (F : Diagram C) (hF : IsFlat F)
    (c : C.Obj) (R : Sieve C c) : IsInjective (sieveColimMap R F) := by
  intro q₁ q₂ heq
  induction q₁ using Quot.ind with
  | _ a =>
    induction q₂ using Quot.ind with
    | _ b =>
      rcases hF.span a.2.2 b.2.2 with ⟨e, z, g₁, g₂, hg₁, hg₂⟩
      have hfeq : F.map (C.comp a.2.1.1 g₁) z = F.map (C.comp b.2.1.1 g₂) z := by
        rw [F.map_comp, F.map_comp, hg₁, hg₂]
        exact heq
      rcases hF.equalizer z (C.comp a.2.1.1 g₁) (C.comp b.2.1.1 g₂) hfeq with ⟨e', w, h, hw, hcomp⟩
      apply tensor_mk_eq_of_flatRel
      refine ⟨e', w, C.comp g₁ h, C.comp g₂ h, ?_, ?_, ?_⟩
      · rw [F.map_comp, hw, hg₁]
      · rw [F.map_comp, hw, hg₂]
      · apply Subtype.ext
        simp only [sievePresheaf]
        rw [← C.comp_assoc, ← C.comp_assoc, hcomp]

/-! ### Part 3: Four-way characterization of internal flat continuity -/

private theorem part3 (C : SmallCat) (J : GrothendieckTopology C) (F : Diagram C) (hF : IsFlat F) :
    (IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsColimitingOverSieve R F) ∧
    (IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
        IsBijective (tensorMap (sieveIncl R) F)) ∧
    (IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
        IsBijective (sieveColimMap R F)) := by
  have hcont_iff_colimMap : IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsBijective (sieveColimMap R F) := by
    constructor
    · intro hcont c R hcov
      refine ⟨part2 C F hF c R, fun y => ?_⟩
      rcases hcont c R hcov y with ⟨d, f, hf, x, hfx⟩
      exact ⟨Quot.mk _ ⟨d, (⟨f, hf⟩, x)⟩, hfx⟩
    · intro hbij c R hcov y
      rcases (hbij c R hcov).2 y with ⟨q, hq⟩
      induction q using Quot.ind with
      | _ a =>
        exact ⟨a.1, a.2.1.1, a.2.1.2, a.2.2, hq⟩
  have hcolimMap_iff_incl :
      (∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsBijective (sieveColimMap R F)) ↔
      (∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsBijective (tensorMap (sieveIncl R) F)) := by
    constructor
    · intro h c R hcov
      have hy := yonedaEval_bijective C F c
      have hc := h c R hcov
      refine ⟨fun q₁ q₂ heq => hc.1 q₁ q₂ (congrArg (yonedaEval c F) heq), fun q => ?_⟩
      rcases hc.2 (yonedaEval c F q) with ⟨r, hr⟩
      exact ⟨r, hy.1 _ _ hr⟩
    · intro h c R hcov
      have hy := yonedaEval_bijective C F c
      have hi := h c R hcov
      refine ⟨fun q₁ q₂ heq => hi.1 q₁ q₂ (hy.1 _ _ heq), fun y => ?_⟩
      rcases hy.2 y with ⟨q, rfl⟩
      rcases hi.2 q with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  have hcont_iff_colimiting : IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsColimitingOverSieve R F := by
    constructor
    · intro hcont c R hcov Z φ hcompat
      have hbij := (hcont_iff_colimMap.mp hcont) c R hcov
      let φT : Tensor (sievePresheaf R) F → Z :=
        Quot.lift (fun a => φ a.2.1.1 a.2.1.2 a.2.2) fun _ _ hstep => by
          cases hstep with
          | mk g f x => exact hcompat f.1 f.2 g x
      let ψ : F.obj c → Z := fun y => φT (Classical.choose (hbij.2 y))
      refine ⟨ψ, ?_, ?_⟩
      · intro d f hf x
        have heq : Classical.choose (hbij.2 (F.map f x)) = Quot.mk _ ⟨d, (⟨f, hf⟩, x)⟩ :=
          hbij.1 _ _ (Classical.choose_spec (hbij.2 (F.map f x)))
        simp only [ψ, heq]
        rfl
      · intro ψ' hψ'
        funext y
        rcases hcont c R hcov y with ⟨d, f, hf, x, rfl⟩
        rw [hψ' f hf x]
        have heq : Classical.choose (hbij.2 (F.map f x)) = Quot.mk _ ⟨d, (⟨f, hf⟩, x)⟩ :=
          hbij.1 _ _ (Classical.choose_spec (hbij.2 (F.map f x)))
        simp only [ψ, heq]
        rfl
    · intro hcol c R hcov y
      rcases hcol c R hcov Bool (fun _ _ _ => true) (fun _ _ _ _ => rfl) with ⟨ψ, _, huniq⟩
      have h1 : (fun _ : F.obj c => true) = ψ := huniq (fun _ => true) (fun _ _ _ => rfl)
      let ψ2 : F.obj c → Bool := fun z =>
        @decide (∃ (d : C.Obj) (f : C.Hom d c), R.mem f ∧ ∃ x : F.obj d, F.map f x = z)
          (Classical.propDecidable _)
      have h2 : ψ2 = ψ := huniq ψ2 fun {d} f hf x =>
        @decide_eq_true _ (Classical.propDecidable _) ⟨d, f, hf, x, rfl⟩
      have heq : ψ2 y = true := congrFun (h2.trans h1.symm) y
      exact @of_decide_eq_true _ (Classical.propDecidable _) heq
  exact ⟨hcont_iff_colimiting, hcont_iff_colimMap.trans hcolimMap_iff_incl, hcont_iff_colimMap⟩

/-! ### Part 4: Nontrivial separation witness -/

private def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {X Y Z} g f := ⟨by
    rcases f.down with rfl | rfl
    · exact Or.inl rfl
    · rcases g.down with h | rfl
      · cases h
      · exact Or.inr rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def arrowTopo : GrothendieckTopology arrowCat where
  covers c R :=
    match c with
    | false => R.mem (arrowCat.id false)
    | true => R.mem (⟨Or.inl rfl⟩ : arrowCat.Hom false true)
  max_cover c := by cases c <;> trivial
  pullback_stable {c d} R g hcov := by
    cases c with
    | false =>
      cases d with
      | false => exact hcov
      | true => rcases g.down with h | h <;> cases h
    | true =>
      cases d with
      | false => exact hcov
      | true => exact hcov
  transitive {c} R S hR hS := by
    cases c with
    | false => exact hS (arrowCat.id false) hR
    | true => exact hS (⟨Or.inl rfl⟩ : arrowCat.Hom false true) hR

private def constUnitDiag : Diagram arrowCat where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ := rfl

private def nonContDiag : Diagram arrowCat where
  obj c := match c with | true => PUnit | false => PEmpty
  map {X Y} f x := by
    cases X with
    | false => exact PEmpty.elim x
    | true =>
      cases Y with
      | false =>
        have hfalse : False := by rcases f.down with h | h <;> cases h
        exact hfalse.elim
      | true => exact PUnit.unit
  map_id {X} x := by
    cases X with
    | false => exact PEmpty.elim x
    | true => cases x; rfl
  map_comp {X Y Z} g f x := by
    cases X with
    | false => exact PEmpty.elim x
    | true =>
      cases Y with
      | false =>
        have hfalse : False := by rcases f.down with h | h <;> cases h
        exact hfalse.elim
      | true =>
        cases Z with
        | false =>
          have hfalse : False := by rcases g.down with h | h <;> cases h
          exact hfalse.elim
        | true => rfl

private theorem part4 :
    ∃ (C : SmallCat) (J : GrothendieckTopology C) (F₁ F₂ : Diagram C),
      IsFlat F₁ ∧ IsContinuous J F₁ ∧ IsFlat F₂ ∧ ¬ IsContinuous J F₂ := by
  refine ⟨arrowCat, arrowTopo, constUnitDiag, nonContDiag, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨false, PUnit.unit, trivial⟩,
      fun _ _ => ⟨false, PUnit.unit, ⟨Or.inl rfl⟩, ⟨Or.inl rfl⟩, rfl, rfl⟩,
      fun _ _ _ _ => ⟨false, PUnit.unit, ⟨Or.inl rfl⟩, rfl, rfl⟩⟩
  · intro c R hcov y
    cases c with
    | false => exact ⟨false, arrowCat.id false, hcov, PUnit.unit, rfl⟩
    | true => exact ⟨false, ⟨Or.inl rfl⟩, hcov, PUnit.unit, rfl⟩
  · refine ⟨⟨true, PUnit.unit, trivial⟩, ?_, ?_⟩
    · intro c₁ c₂ x₁ x₂
      cases c₁ with
      | false => exact PEmpty.elim x₁
      | true =>
        cases c₂ with
        | false => exact PEmpty.elim x₂
        | true =>
          cases x₁; cases x₂
          exact ⟨true, PUnit.unit, arrowCat.id true, arrowCat.id true, rfl, rfl⟩
    · intro c₁ c₂ x f g _
      cases c₁ with
      | false => exact PEmpty.elim x
      | true =>
        cases x
        exact ⟨true, PUnit.unit, arrowCat.id true, rfl, rfl⟩
  · intro hcont
    let R : Sieve arrowCat true := {
      mem := fun {d} _ => d = false
      closed := fun {d e} _ g hd => by
        subst hd
        cases e with
        | false => rfl
        | true => rcases g.down with h | h <;> cases h
    }
    rcases hcont true R rfl PUnit.unit with ⟨d, f, hd, x, _⟩
    cases d with
    | false => exact PEmpty.elim x
    | true => cases hd

end OMA.S_mo_344061.Proof

theorem OMA.solution : type_of% @OMA.S_mo_344061.main :=
  ⟨fun C F hF =>
    ⟨OMA.S_mo_344061.Proof.yonedaEval_bijective C F,
     OMA.S_mo_344061.Proof.terminal_singleton C F hF,
     OMA.S_mo_344061.Proof.prodComparison_bijective C F hF,
     OMA.S_mo_344061.Proof.eqIncl_equalizer C F hF⟩,
   OMA.S_mo_344061.Proof.part2,
   OMA.S_mo_344061.Proof.part3,
   OMA.S_mo_344061.Proof.part4⟩
