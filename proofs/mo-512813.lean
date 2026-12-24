import OMAStatements.S_mo_512813

open OMA.S_mo_512813

namespace OMA.P_mo_512813

private theorem posetNat_ext {P : Poset} {F G : PosetFun P} {α β : PosetNat F G}
    (h : ∀ x a, α.app x a = β.app x a) : α = β := by
  cases α
  cases β
  have heq : _ = _ := funext fun x => funext fun a => h x a
  cases heq
  rfl

private theorem catNat_ext {J : SmallCat} {X Y : CatFun J} {α β : CatNat X Y}
    (h : ∀ j x, α.app j x = β.app j x) : α = β := by
  cases α
  cases β
  have heq : _ = _ := funext fun j => funext fun x => h j x
  cases heq
  rfl

private theorem funOmega_ext {P : Poset} {A B : FunOmega P} (h : A.toFun = B.toFun) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem map_cast {P : Poset} (X : PosetFun P) {x x' y y' : P.Carrier}
    (hx : x = x') (hy : y = y') (h : P.le x y) (h' : P.le x' y') (a : X.obj x) :
    cast (congrArg X.obj hy) (X.map h a) = X.map h' (cast (congrArg X.obj hx) a) := by
  subst hx
  subst hy
  rfl

private theorem cast_map {P : Poset} (X : PosetFun P) {x y : P.Carrier}
    (hx : x = y) (h : P.le x y) (a : X.obj x) :
    X.map h a = cast (congrArg X.obj hx) a := by
  subst hx
  exact X.map_id x a

/-! ## Part 1: Colocalization and left exactness transfer -/

private theorem leftAdj_preservesDirSup {C D : Poset} (F₀ : MonoMap C D) (G₀ : MonoMap D C)
    (hadj : GaloisAdj F₀ G₀) : PreservesDirSup F₀ := by
  intro S s _ hs
  refine ⟨?_, ?_⟩
  · intro y ⟨x, hx, hfx⟩
    subst hfx
    exact F₀.mono (hs.1 x hx)
  · intro u hu
    apply (hadj s u).mpr
    apply hs.2
    intro x hx
    exact (hadj x u).mp (hu (F₀.toFun x) ⟨x, hx, rfl⟩)

private theorem precomp_id {P : Poset} (f : MonoMap P P) (hf : ∀ x, f.toFun x = x)
    (F : PosetFun P) : precompPosetFun f F = F := by
  cases f with
  | mk tf mf =>
    dsimp only at hf
    have htf : tf = id := funext hf
    subst htf
    cases F
    rfl

private def secUnit {C D : Poset} (F₀ : MonoMap C D) (G₀ : MonoMap D C)
    (hsec : GaloisSection F₀ G₀) (hG₀ : PreservesDirSup G₀) (hF₀ : PreservesDirSup F₀)
    (X : FunOmega C) :
    FunOmegaHom X (precompOmega F₀ hF₀ (precompOmega G₀ hG₀ X)) where
  app := fun c a => cast (congrArg X.toFun.obj (hsec.2 c).symm) a
  naturality := fun {x y} h a =>
    map_cast X.toFun (hsec.2 x).symm (hsec.2 y).symm h (G₀.mono (F₀.mono h)) a

private def secCounit {C D : Poset} (F₀ : MonoMap C D) (G₀ : MonoMap D C)
    (hsec : GaloisSection F₀ G₀) (hG₀ : PreservesDirSup G₀) (hF₀ : PreservesDirSup F₀)
    (Y : FunOmega D) :
    FunOmegaHom (precompOmega G₀ hG₀ (precompOmega F₀ hF₀ Y)) Y where
  app := fun d a => Y.toFun.map ((hsec.1 (G₀.toFun d) d).mpr (C.le_refl (G₀.toFun d))) a
  naturality := fun {x y} h a => by
    dsimp only [precompOmega, precompPosetFun]
    have h1 := Y.toFun.map_comp (F₀.mono (G₀.mono h))
      ((hsec.1 (G₀.toFun y) y).mpr (C.le_refl (G₀.toFun y))) a
    have h2 := Y.toFun.map_comp
      ((hsec.1 (G₀.toFun x) x).mpr (C.le_refl (G₀.toFun x))) h a
    exact h1.symm.trans h2

private theorem part1 (C D : Poset) (F₀ : MonoMap C D) (G₀ : MonoMap D C)
    (hsec : GaloisSection F₀ G₀) (hG₀ : PreservesDirSup G₀) :
    let Gstar : FunOmega C → FunOmega D := precompOmega G₀ hG₀
    PreservesDirSup F₀ ∧
    ∀ (hF₀ : PreservesDirSup F₀),
    let Fstar : FunOmega D → FunOmega C := precompOmega F₀ hF₀
    (∀ S, Fstar (Gstar S) = S) ∧
    FunOmegaAdjunction Gstar (fun f => precompOmegaNat G₀ hG₀ f)
      Fstar (fun g => precompOmegaNat F₀ hF₀ g) ∧
    (∀ (J : SmallCat) (V : FunOmegaToTopos C J) (Vbar : FunOmegaToTopos D J),
      (∃ (e : ∀ S, CatNatIso (V.obj S) (Vbar.obj (Gstar S))),
        ∀ {A B : FunOmega C} (f : FunOmegaHom A B),
          catNatComp (V.map f) (e B).hom =
          catNatComp (e A).hom (Vbar.map (precompOmegaNat G₀ hG₀ f))) →
      IsLeftExactOmega Vbar → IsLeftExactOmega V) := by
  refine ⟨leftAdj_preservesDirSup F₀ G₀ hsec.1, ?_⟩
  intro hF₀
  refine ⟨?_, ?_, ?_⟩
  · intro S
    apply funOmega_ext
    let GF : MonoMap C C := ⟨fun c => G₀.toFun (F₀.toFun c), fun h => G₀.mono (F₀.mono h)⟩
    exact precomp_id GF hsec.2 S.toFun
  · refine ⟨secUnit F₀ G₀ hsec hG₀ hF₀, secCounit F₀ G₀ hsec hG₀ hF₀, ?_, ?_, ?_, ?_⟩
    · intro X₁ X₂ f
      apply posetNat_ext
      intro c a
      dsimp only [posetNatComp, secUnit, precompOmegaNat, precompPosetNat]
      have hcast : ∀ {c₁ c₂ : C.Carrier} (hc : c₁ = c₂) (b : X₁.toFun.obj c₁),
          f.app c₂ (cast (congrArg X₁.toFun.obj hc) b) =
          cast (congrArg X₂.toFun.obj hc) (f.app c₁ b) := by
        intro c₁ c₂ hc b
        subst hc
        rfl
      exact (hcast (hsec.2 c).symm a).symm
    · intro Y₁ Y₂ g
      apply posetNat_ext
      intro d a
      dsimp only [posetNatComp, secCounit, precompOmegaNat, precompPosetNat]
      exact (g.naturality _ a).symm
    · intro X
      apply posetNat_ext
      intro d a
      dsimp only [posetNatComp, posetNatId, secUnit, secCounit, precompOmegaNat, precompPosetNat, precompOmega, precompPosetFun]
      have hle : C.le (G₀.toFun (F₀.toFun (G₀.toFun d))) (G₀.toFun d) :=
        G₀.mono ((hsec.1 (G₀.toFun d) d).mpr (C.le_refl (G₀.toFun d)))
      rw [cast_map X.toFun (hsec.2 (G₀.toFun d)) hle]
      have hcc : ∀ {c₁ c₂ : C.Carrier} (hc : c₁ = c₂) (b : X.toFun.obj c₂),
          cast (congrArg X.toFun.obj hc) (cast (congrArg X.toFun.obj hc.symm) b) = b := by
        intro c₁ c₂ hc b
        subst hc
        rfl
      exact hcc (hsec.2 (G₀.toFun d)) a
    · intro Y
      apply posetNat_ext
      intro c a
      dsimp only [posetNatComp, posetNatId, secUnit, secCounit, precompOmegaNat, precompPosetNat, precompOmega, precompPosetFun]
      have hle : D.le (F₀.toFun (G₀.toFun (F₀.toFun c))) (F₀.toFun c) :=
        (hsec.1 (G₀.toFun (F₀.toFun c)) (F₀.toFun c)).mpr (C.le_refl _)
      have hcast : ∀ {c₁ c₂ : C.Carrier} (hc : c₁ = c₂) (b : Y.toFun.obj (F₀.toFun c₁))
          (h1 : D.le (F₀.toFun c₂) (F₀.toFun c₁)),
          Y.toFun.map h1 (cast (congrArg (fun x => Y.toFun.obj (F₀.toFun x)) hc) b) = b := by
        intro c₁ c₂ hc b h1
        subst hc
        exact Y.toFun.map_id (F₀.toFun c₁) b
      exact hcast (hsec.2 c).symm a hle
  · intro J V Vbar ⟨e, he⟩ ⟨hterm, hpb⟩
    refine ⟨?_, ?_⟩
    · intro T hT j
      have hGT : (precompOmega G₀ hG₀ T).toFun = termPosetFun D := by
        cases T with
        | mk fT hpT =>
          dsimp only at hT
          subst hT
          rfl
      obtain ⟨t, ht⟩ := hterm (precompOmega G₀ hG₀ T) hGT j
      refine ⟨(e T).inv.app j t, ?_⟩
      intro x
      have hx : (e T).hom.app j x = t := ht _
      have := congrArg ((e T).inv.app j) hx
      rw [(e T).hom_inv j x] at this
      exact this
    · intro A B E α β Pb hPb p₁ p₂ hp₁ hp₂ j
      have hGPb : (precompOmega G₀ hG₀ Pb).toFun =
          pbPosetFun (precompOmegaNat G₀ hG₀ α) (precompOmegaNat G₀ hG₀ β) := by
        cases Pb with
        | mk fPb hpPb =>
          dsimp only at hPb
          subst hPb
          rfl
      have hGp₁ : ∀ d (u : (precompOmega G₀ hG₀ Pb).toFun.obj d),
          (precompOmegaNat G₀ hG₀ p₁).app d u =
          (cast (congrArg (fun (F : PosetFun D) => F.obj d) hGPb) u).1.1 := by
        intro d u
        cases Pb with
        | mk fPb hpPb =>
          dsimp only at hPb hp₁
          subst hPb
          exact hp₁ (G₀.toFun d) u
      have hGp₂ : ∀ d (u : (precompOmega G₀ hG₀ Pb).toFun.obj d),
          (precompOmegaNat G₀ hG₀ p₂).app d u =
          (cast (congrArg (fun (F : PosetFun D) => F.obj d) hGPb) u).1.2 := by
        intro d u
        cases Pb with
        | mk fPb hpPb =>
          dsimp only at hPb hp₂
          subst hPb
          exact hp₂ (G₀.toFun d) u
      obtain ⟨hinj, hsurj⟩ := hpb (precompOmega G₀ hG₀ A) (precompOmega G₀ hG₀ B)
        (precompOmega G₀ hG₀ E) (precompOmegaNat G₀ hG₀ α) (precompOmegaNat G₀ hG₀ β)
        (precompOmega G₀ hG₀ Pb) hGPb (precompOmegaNat G₀ hG₀ p₁) (precompOmegaNat G₀ hG₀ p₂)
        hGp₁ hGp₂ j
      have hnat : ∀ {X Y : FunOmega C} (f : FunOmegaHom X Y) (x : (V.obj X).obj j),
          (e Y).hom.app j ((V.map f).app j x) =
          (Vbar.map (precompOmegaNat G₀ hG₀ f)).app j ((e X).hom.app j x) := by
        intro X Y f x
        exact congrArg (fun γ => γ.app j x) (he f)
      refine ⟨?_, ?_⟩
      · intro u₁ u₂ hu
        have h1 : (V.map p₁).app j u₁ = (V.map p₁).app j u₂ :=
          congrArg (fun z => z.1.1) hu
        have h2 : (V.map p₂).app j u₁ = (V.map p₂).app j u₂ :=
          congrArg (fun z => z.1.2) hu
        have h1' : (Vbar.map (precompOmegaNat G₀ hG₀ p₁)).app j ((e Pb).hom.app j u₁) =
            (Vbar.map (precompOmegaNat G₀ hG₀ p₁)).app j ((e Pb).hom.app j u₂) := by
          rw [← hnat p₁ u₁, ← hnat p₁ u₂, h1]
        have h2' : (Vbar.map (precompOmegaNat G₀ hG₀ p₂)).app j ((e Pb).hom.app j u₁) =
            (Vbar.map (precompOmegaNat G₀ hG₀ p₂)).app j ((e Pb).hom.app j u₂) := by
          rw [← hnat p₂ u₁, ← hnat p₂ u₂, h2]
        have heq : (e Pb).hom.app j u₁ = (e Pb).hom.app j u₂ :=
          hinj _ _ (Subtype.ext (Prod.ext h1' h2'))
        have := congrArg ((e Pb).inv.app j) heq
        rw [(e Pb).hom_inv, (e Pb).hom_inv] at this
        exact this
      · intro ⟨⟨a, b⟩, hab⟩
        have hcomm : (Vbar.map (precompOmegaNat G₀ hG₀ α)).app j ((e A).hom.app j a) =
            (Vbar.map (precompOmegaNat G₀ hG₀ β)).app j ((e B).hom.app j b) := by
          rw [← hnat α a, ← hnat β b, hab]
        obtain ⟨w, hw⟩ := hsurj ⟨((e A).hom.app j a, (e B).hom.app j b), hcomm⟩
        have hw1 : (Vbar.map (precompOmegaNat G₀ hG₀ p₁)).app j w = (e A).hom.app j a :=
          congrArg (fun z => z.1.1) hw
        have hw2 : (Vbar.map (precompOmegaNat G₀ hG₀ p₂)).app j w = (e B).hom.app j b :=
          congrArg (fun z => z.1.2) hw
        refine ⟨(e Pb).inv.app j w, Subtype.ext (Prod.ext ?_ ?_)⟩
        · dsimp only
          have hstep : (e A).hom.app j ((V.map p₁).app j ((e Pb).inv.app j w)) =
              (e A).hom.app j a := by
            rw [hnat p₁, (e Pb).inv_hom, hw1]
          have h := congrArg ((e A).inv.app j) hstep
          rw [(e A).hom_inv, (e A).hom_inv] at h
          exact h
        · dsimp only
          have hstep : (e B).hom.app j ((V.map p₂).app j ((e Pb).inv.app j w)) =
              (e B).hom.app j b := by
            rw [hnat p₂, (e Pb).inv_hom, hw2]
          have h := congrArg ((e B).inv.app j) hstep
          rw [(e B).hom_inv, (e B).hom_inv] at h
          exact h

/-! ## Part 2: Adjoint triple duality -/

private def IsCatIso {B : SmallCat} {X Y : B.Obj} (f : B.Hom X Y) : Prop :=
  ∃ g : B.Hom Y X, B.comp f g = B.id X ∧ B.comp g f = B.id Y

private theorem ff_left_iff_unit_iso {B A : SmallCat} (L : SmallFunctor B A) (Q : SmallFunctor A B)
    (adj : SmallAdjunction L Q) :
    IsFullyFaithful L ↔ ∀ X : B.Obj, IsCatIso (adj.unit.app X) := by
  let η : ∀ X : B.Obj, B.Hom X (Q.obj (L.obj X)) := fun X => adj.unit.app X
  let ε : ∀ Z : A.Obj, A.Hom (L.obj (Q.obj Z)) Z := fun Z => adj.counit.app Z
  have hη_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y),
      B.comp f (η Y) = B.comp (η X) (Q.map (L.map f)) := fun f => adj.unit.naturality f
  have hε_nat : ∀ {Z W : A.Obj} (f : A.Hom Z W),
      A.comp (L.map (Q.map f)) (ε W) = A.comp (ε Z) f := fun f => adj.counit.naturality f
  have hl : ∀ X : B.Obj, A.comp (L.map (η X)) (ε (L.obj X)) = A.id (L.obj X) :=
    adj.left_triangle
  have hr : ∀ Z : A.Obj, B.comp (η (Q.obj Z)) (Q.map (ε Z)) = B.id (Q.obj Z) :=
    adj.right_triangle
  have hiso_eq : (∀ X : B.Obj, IsCatIso (adj.unit.app X)) ↔ ∀ X : B.Obj, IsCatIso (η X) :=
    Iff.rfl
  rw [hiso_eq]
  constructor
  · intro hff X
    obtain ⟨_, hsurj⟩ := hff (Q.obj (L.obj X)) X
    obtain ⟨g, hg⟩ := hsurj (ε (L.obj X))
    refine ⟨g, ?_, ?_⟩
    · apply (hff X X).1
      rw [L.map_comp, hg, hl X, L.map_id]
    · have hadj : A.comp (L.map (B.comp g (η X))) (ε (L.obj X)) =
          A.comp (L.map (B.id (Q.obj (L.obj X)))) (ε (L.obj X)) := by
        rw [L.map_comp, A.comp_assoc, hl X, A.comp_id, hg, L.map_id, A.id_comp]
      have hretract : ∀ (k : B.Hom (Q.obj (L.obj X)) (Q.obj (L.obj X))),
          B.comp (η (Q.obj (L.obj X))) (Q.map (A.comp (L.map k) (ε (L.obj X)))) = k := by
        intro k
        rw [Q.map_comp, ← B.comp_assoc, ← hη_nat k, B.comp_assoc, hr (L.obj X), B.comp_id]
      have h := congrArg (fun m => B.comp (η (Q.obj (L.obj X))) (Q.map m)) hadj
      exact (hretract (B.comp g (η X))).symm.trans (h.trans (hretract (B.id (Q.obj (L.obj X)))))
  · intro hiso X Y
    refine ⟨?_, ?_⟩
    · intro f g hfg
      obtain ⟨uinv, hu1, _⟩ := hiso Y
      have heq : B.comp f (η Y) = B.comp g (η Y) := by
        rw [hη_nat f, hη_nat g, hfg]
      have h := congrArg (fun k => B.comp k uinv) heq
      rw [B.comp_assoc, B.comp_assoc, hu1, B.comp_id, B.comp_id] at h
      exact h
    · intro h
      obtain ⟨uinv, _, hu2⟩ := hiso Y
      refine ⟨B.comp (η X) (B.comp (Q.map h) uinv), ?_⟩
      have huinv_L : L.map uinv = ε (L.obj Y) := by
        calc
          L.map uinv = A.comp (L.map uinv) (A.id (L.obj Y)) := (A.comp_id _).symm
          _ = A.comp (L.map uinv) (A.comp (L.map (η Y)) (ε (L.obj Y))) := by rw [hl Y]
          _ = A.comp (A.comp (L.map uinv) (L.map (η Y))) (ε (L.obj Y)) := (A.comp_assoc _ _ _).symm
          _ = A.comp (L.map (B.comp uinv (η Y))) (ε (L.obj Y)) := by rw [← L.map_comp]
          _ = A.comp (L.map (B.id (Q.obj (L.obj Y)))) (ε (L.obj Y)) := by rw [hu2]
          _ = A.comp (A.id (L.obj (Q.obj (L.obj Y)))) (ε (L.obj Y)) := by rw [L.map_id]
          _ = ε (L.obj Y) := A.id_comp _
      rw [L.map_comp, L.map_comp, huinv_L, hε_nat h, ← A.comp_assoc, hl X, A.id_comp]

private theorem ff_right_iff_counit_iso {B A : SmallCat} (Q : SmallFunctor A B) (R : SmallFunctor B A)
    (adj : SmallAdjunction Q R) :
    IsFullyFaithful R ↔ ∀ Y : B.Obj, IsCatIso (adj.counit.app Y) := by
  let ε : ∀ Z : B.Obj, B.Hom (Q.obj (R.obj Z)) Z := fun Z => adj.counit.app Z
  let η : ∀ W : A.Obj, A.Hom W (R.obj (Q.obj W)) := fun W => adj.unit.app W
  have hε_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y),
      B.comp (Q.map (R.map f)) (ε Y) = B.comp (ε X) f := fun f => adj.counit.naturality f
  have hη_nat : ∀ {Z W : A.Obj} (f : A.Hom Z W),
      A.comp f (η W) = A.comp (η Z) (R.map (Q.map f)) := fun f => adj.unit.naturality f
  have hl : ∀ Z : A.Obj, B.comp (Q.map (η Z)) (ε (Q.obj Z)) = B.id (Q.obj Z) :=
    adj.left_triangle
  have hr : ∀ Y : B.Obj, A.comp (η (R.obj Y)) (R.map (ε Y)) = A.id (R.obj Y) :=
    adj.right_triangle
  have hiso_eq : (∀ Y : B.Obj, IsCatIso (adj.counit.app Y)) ↔ ∀ Y : B.Obj, IsCatIso (ε Y) :=
    Iff.rfl
  rw [hiso_eq]
  constructor
  · intro hff Y
    obtain ⟨_, hsurj⟩ := hff Y (Q.obj (R.obj Y))
    obtain ⟨g, hg⟩ := hsurj (η (R.obj Y))
    refine ⟨g, ?_, ?_⟩
    · have hadj : A.comp (η (R.obj Y)) (R.map (B.comp (ε Y) g)) =
          A.comp (η (R.obj Y)) (R.map (B.id (Q.obj (R.obj Y)))) := by
        rw [R.map_comp, ← A.comp_assoc, hr Y, A.id_comp, hg, R.map_id, A.comp_id]
      have hretract : ∀ (k : B.Hom (Q.obj (R.obj Y)) (Q.obj (R.obj Y))),
          B.comp (Q.map (A.comp (η (R.obj Y)) (R.map k))) (ε (Q.obj (R.obj Y))) = k := by
        intro k
        rw [Q.map_comp, B.comp_assoc, hε_nat k, ← B.comp_assoc, hl (R.obj Y), B.id_comp]
      have h := congrArg (fun m => B.comp (Q.map m) (ε (Q.obj (R.obj Y)))) hadj
      exact (hretract (B.comp (ε Y) g)).symm.trans (h.trans (hretract (B.id (Q.obj (R.obj Y)))))
    · apply (hff Y Y).1
      rw [R.map_comp, hg, hr Y, R.map_id]
  · intro hiso X Y
    refine ⟨?_, ?_⟩
    · intro f g hfg
      obtain ⟨einv, _, he2⟩ := hiso X
      have heq : B.comp (ε X) f = B.comp (ε X) g := by
        rw [← hε_nat f, ← hε_nat g, hfg]
      have h := congrArg (fun k => B.comp einv k) heq
      rw [← B.comp_assoc, ← B.comp_assoc, he2, B.id_comp, B.id_comp] at h
      exact h
    · intro h
      obtain ⟨einv, he1, _⟩ := hiso X
      refine ⟨B.comp einv (B.comp (Q.map h) (ε Y)), ?_⟩
      have heinv_R : R.map einv = η (R.obj X) := by
        calc
          R.map einv = A.comp (A.id (R.obj X)) (R.map einv) := (A.id_comp _).symm
          _ = A.comp (A.comp (η (R.obj X)) (R.map (ε X))) (R.map einv) := by rw [hr X]
          _ = A.comp (η (R.obj X)) (A.comp (R.map (ε X)) (R.map einv)) := A.comp_assoc _ _ _
          _ = A.comp (η (R.obj X)) (R.map (B.comp (ε X) einv)) := by rw [← R.map_comp]
          _ = A.comp (η (R.obj X)) (R.map (B.id (Q.obj (R.obj X)))) := by rw [he1]
          _ = A.comp (η (R.obj X)) (A.id (R.obj (Q.obj (R.obj X)))) := by rw [R.map_id]
          _ = η (R.obj X) := A.comp_id _
      rw [R.map_comp, R.map_comp, heinv_R, ← A.comp_assoc, ← hη_nat h, A.comp_assoc, hr Y, A.comp_id]

private theorem cancel_left_of_left_inv {B : SmallCat} {X Y Z : B.Obj}
    {m₁ m₂ : B.Hom Y Z} {e : B.Hom X Y} {einv : B.Hom Y X}
    (he : B.comp einv e = B.id Y) (h : B.comp e m₁ = B.comp e m₂) : m₁ = m₂ := by
  calc
    m₁ = B.comp (B.id Y) m₁ := (B.id_comp m₁).symm
    _ = B.comp (B.comp einv e) m₁ := by rw [he]
    _ = B.comp einv (B.comp e m₁) := B.comp_assoc einv e m₁
    _ = B.comp einv (B.comp e m₂) := by rw [h]
    _ = B.comp (B.comp einv e) m₂ := (B.comp_assoc einv e m₂).symm
    _ = B.comp (B.id Y) m₂ := by rw [he]
    _ = m₂ := B.id_comp m₂

private theorem cancel_right_of_right_inv {B : SmallCat} {X Y Z : B.Obj}
    {m₁ m₂ : B.Hom X Y} {e : B.Hom Y Z} {einv : B.Hom Z Y}
    (he : B.comp e einv = B.id Y) (h : B.comp m₁ e = B.comp m₂ e) : m₁ = m₂ := by
  calc
    m₁ = B.comp m₁ (B.id Y) := (B.comp_id m₁).symm
    _ = B.comp m₁ (B.comp e einv) := by rw [he]
    _ = B.comp (B.comp m₁ e) einv := (B.comp_assoc m₁ e einv).symm
    _ = B.comp (B.comp m₂ e) einv := by rw [h]
    _ = B.comp m₂ (B.comp e einv) := B.comp_assoc m₂ e einv
    _ = B.comp m₂ (B.id Y) := by rw [he]
    _ = m₂ := B.comp_id m₂

private theorem part2 (B A : SmallCat) (L R : SmallFunctor B A) (Q : SmallFunctor A B)
    (adj₁ : SmallAdjunction L Q) (adj₂ : SmallAdjunction Q R) :
    IsFullyFaithful L ↔ IsFullyFaithful R := by
  let η₁ : ∀ X : B.Obj, B.Hom X (Q.obj (L.obj X)) := fun X => adj₁.unit.app X
  let ε₁ : ∀ Z : A.Obj, A.Hom (L.obj (Q.obj Z)) Z := fun Z => adj₁.counit.app Z
  let η₂ : ∀ Z : A.Obj, A.Hom Z (R.obj (Q.obj Z)) := fun Z => adj₂.unit.app Z
  let ε₂ : ∀ Y : B.Obj, B.Hom (Q.obj (R.obj Y)) Y := fun Y => adj₂.counit.app Y
  have hη₁_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y),
      B.comp f (η₁ Y) = B.comp (η₁ X) (Q.map (L.map f)) := fun f => adj₁.unit.naturality f
  have hε₁_nat : ∀ {Z W : A.Obj} (f : A.Hom Z W),
      A.comp (L.map (Q.map f)) (ε₁ W) = A.comp (ε₁ Z) f := fun f => adj₁.counit.naturality f
  have hη₂_nat : ∀ {Z W : A.Obj} (f : A.Hom Z W),
      A.comp f (η₂ W) = A.comp (η₂ Z) (R.map (Q.map f)) := fun f => adj₂.unit.naturality f
  have hε₂_nat : ∀ {X Y : B.Obj} (f : B.Hom X Y),
      B.comp (Q.map (R.map f)) (ε₂ Y) = B.comp (ε₂ X) f := fun f => adj₂.counit.naturality f
  have hl₁ : ∀ X : B.Obj, A.comp (L.map (η₁ X)) (ε₁ (L.obj X)) = A.id (L.obj X) :=
    adj₁.left_triangle
  have hr₁ : ∀ Z : A.Obj, B.comp (η₁ (Q.obj Z)) (Q.map (ε₁ Z)) = B.id (Q.obj Z) :=
    adj₁.right_triangle
  have hl₂ : ∀ Z : A.Obj, B.comp (Q.map (η₂ Z)) (ε₂ (Q.obj Z)) = B.id (Q.obj Z) :=
    adj₂.left_triangle
  have hr₂ : ∀ Y : B.Obj, A.comp (η₂ (R.obj Y)) (R.map (ε₂ Y)) = A.id (R.obj Y) :=
    adj₂.right_triangle
  let toAdj : ∀ {X Y : B.Obj}, B.Hom (Q.obj (L.obj X)) Y → B.Hom X (Q.obj (R.obj Y)) :=
    fun {X Y} f => B.comp (η₁ X) (Q.map (A.comp (η₂ (L.obj X)) (R.map f)))
  let fromAdj : ∀ {X Y : B.Obj}, B.Hom X (Q.obj (R.obj Y)) → B.Hom (Q.obj (L.obj X)) Y :=
    fun {X Y} g => B.comp (Q.map (A.comp (L.map g) (ε₁ (R.obj Y)))) (ε₂ Y)
  have hto_from : ∀ {X Y : B.Obj} (g : B.Hom X (Q.obj (R.obj Y))), toAdj (fromAdj g) = g := by
    intro X Y g
    dsimp only [toAdj, fromAdj]
    rw [R.map_comp, ← A.comp_assoc, ← hη₂_nat (A.comp (L.map g) (ε₁ (R.obj Y))),
      A.comp_assoc, hr₂ Y, A.comp_id,
      Q.map_comp, ← B.comp_assoc, ← hη₁_nat g, B.comp_assoc, hr₁ (R.obj Y), B.comp_id]
  have hfrom_to : ∀ {X Y : B.Obj} (f : B.Hom (Q.obj (L.obj X)) Y), fromAdj (toAdj f) = f := by
    intro X Y f
    dsimp only [toAdj, fromAdj]
    rw [L.map_comp, A.comp_assoc, hε₁_nat (A.comp (η₂ (L.obj X)) (R.map f)),
      ← A.comp_assoc, hl₁ X, A.id_comp,
      Q.map_comp, B.comp_assoc, hε₂_nat f, ← B.comp_assoc, hl₂ (L.obj X), B.id_comp]
  have hmate : ∀ {X Y : B.Obj} (g : B.Hom X (Q.obj (R.obj Y))),
      B.comp (η₁ X) (fromAdj g) = B.comp g (ε₂ Y) := by
    intro X Y g
    dsimp only [fromAdj]
    rw [← B.comp_assoc, Q.map_comp, ← B.comp_assoc, ← hη₁_nat g,
      B.comp_assoc g, hr₁ (R.obj Y), B.comp_id]
  have hunit_iff : (∀ X : B.Obj, IsCatIso (η₁ X)) ↔ (∀ Y : B.Obj, IsCatIso (ε₂ Y)) := by
    constructor
    · intro hu Y
      obtain ⟨uinv, hu1, _⟩ := hu Y
      obtain ⟨uinv', _, hu2'⟩ := hu (Q.obj (R.obj Y))
      let g : B.Hom Y (Q.obj (R.obj Y)) := toAdj uinv
      have hgy : B.comp g (ε₂ Y) = B.id Y := by
        have hm := hmate g
        rw [hfrom_to uinv] at hm
        exact hm.symm.trans hu1
      refine ⟨g, ?_, hgy⟩
      have h1 : B.comp (η₁ (Q.obj (R.obj Y))) (fromAdj (B.comp (ε₂ Y) g)) = ε₂ Y := by
        rw [hmate, B.comp_assoc, hgy, B.comp_id]
      have h2 : B.comp (η₁ (Q.obj (R.obj Y))) (fromAdj (B.id (Q.obj (R.obj Y)))) = ε₂ Y := by
        rw [hmate, B.id_comp]
      have hcancel := cancel_left_of_left_inv hu2' (h1.trans h2.symm)
      rw [← hto_from (B.comp (ε₂ Y) g), hcancel, hto_from]
    · intro hc X
      obtain ⟨cinv, _, hc2⟩ := hc X
      obtain ⟨cinv', hc1', _⟩ := hc (Q.obj (L.obj X))
      let f : B.Hom (Q.obj (L.obj X)) X := fromAdj cinv
      have hfx : B.comp (η₁ X) f = B.id X := by
        rw [hmate cinv, hc2]
      refine ⟨f, hfx, ?_⟩
      have h1 : B.comp (toAdj (B.comp f (η₁ X))) (ε₂ (Q.obj (L.obj X))) = η₁ X := by
        rw [← hmate, hfrom_to, ← B.comp_assoc, hfx, B.id_comp]
      have h2 : B.comp (toAdj (B.id (Q.obj (L.obj X)))) (ε₂ (Q.obj (L.obj X))) = η₁ X := by
        rw [← hmate, hfrom_to, B.comp_id]
      have hcancel := cancel_right_of_right_inv hc1' (h1.trans h2.symm)
      rw [← hfrom_to (B.comp f (η₁ X)), hcancel, hfrom_to]
  rw [ff_left_iff_unit_iso L Q adj₁, ff_right_iff_counit_iso Q R adj₂]
  exact hunit_iff

/-! ## Helpers for `NatInf` and `IdlNatInf` -/

private theorem natInf_directed_fin_ge {S : NatInf → Prop}
    (hS : IsDirected natInfPoset S) (hs : IsSup natInfPoset S .infty) (n : Nat) :
    ∃ k, n ≤ k ∧ (S (.fin k) ∨ S .infty) := by
  by_cases hinf : S .infty
  · exact ⟨n, Nat.le_refl n, Or.inr hinf⟩
  · apply Classical.byContradiction
    intro h
    have hle : ∀ x, S x → natInfPoset.le x (.fin n) := by
      intro x hx
      cases x with
      | fin k =>
        apply Classical.byContradiction
        intro hnk
        have : n ≤ k := Nat.le_of_not_le hnk
        exact h ⟨k, this, Or.inl hx⟩
      | infty => exact False.elim (hinf hx)
    exact hs.2 (.fin n) hle

private theorem natInf_directed_fin_eq {S : NatInf → Prop}
    (hS : IsDirected natInfPoset S) (hs : IsSup natInfPoset S (.fin k)) : S (.fin k) := by
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := hS.1
    cases x with
    | fin m =>
      have hm : m ≤ 0 := hs.1 (.fin m) hx
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this
      exact hx
    | infty => exact False.elim (hs.1 .infty hx)
  | succ m =>
    apply Classical.byContradiction
    intro h
    have hle : ∀ x, S x → natInfPoset.le x (.fin m) := by
      intro x hx
      cases x with
      | fin r =>
        have hr : r ≤ m + 1 := hs.1 (.fin r) hx
        by_cases heq : r = m + 1
        · subst heq; exact False.elim (h hx)
        · exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hr heq)
      | infty => exact False.elim (hs.1 .infty hx)
    have : m + 1 ≤ m := hs.2 (.fin m) hle
    exact Nat.not_succ_le_self m this

private theorem idl_directed_prinFin_eq {S : IdlNatInf → Prop}
    (hs : IsSup idlNatInfPoset S (.prinFin k)) (hS : IsDirected idlNatInfPoset S) :
    S (.prinFin k) := by
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := hS.1
    cases x with
    | prinFin m =>
      have hm : m ≤ 0 := hs.1 (.prinFin m) hx
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this
      exact hx
    | natIdeal => exact False.elim (hs.1 .natIdeal hx)
    | prinInfty => exact False.elim (hs.1 .prinInfty hx)
  | succ m =>
    apply Classical.byContradiction
    intro h
    have hle : ∀ x, S x → idlNatInfPoset.le x (.prinFin m) := by
      intro x hx
      cases x with
      | prinFin r =>
        have hr : r ≤ m + 1 := hs.1 (.prinFin r) hx
        by_cases heq : r = m + 1
        · subst heq; exact False.elim (h hx)
        · exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hr heq)
      | natIdeal => exact False.elim (hs.1 .natIdeal hx)
      | prinInfty => exact False.elim (hs.1 .prinInfty hx)
    have : m + 1 ≤ m := hs.2 (.prinFin m) hle
    exact Nat.not_succ_le_self m this

private theorem idl_directed_prinInfty_mem {S : IdlNatInf → Prop}
    (hs : IsSup idlNatInfPoset S .prinInfty) : S .prinInfty := by
  apply Classical.byContradiction
  intro h
  have hle : ∀ x, S x → idlNatInfPoset.le x .natIdeal := by
    intro x hx
    cases x with
    | prinFin _ => trivial
    | natIdeal => trivial
    | prinInfty => exact False.elim (h hx)
  exact hs.2 .natIdeal hle

private theorem hsec_F0G0 : GaloisSection F0Map G0Map := by
  refine ⟨?_, ?_⟩
  · intro c d
    cases c <;> cases d <;> simp [F0Map, G0Map, idlNatInfPoset, natInfPoset, idlNatInfLe, natInfLe]
  · intro c
    cases c <;> rfl

private theorem hG0_pres : PreservesDirSup G0Map := by
  intro S s hS hs
  refine ⟨?_, ?_⟩
  · intro y ⟨x, hx, hfx⟩
    subst hfx
    exact G0Map.mono (hs.1 x hx)
  · intro u hu
    cases s with
    | prinFin k =>
      have hk := idl_directed_prinFin_eq hs hS
      exact hu (.fin k) ⟨.prinFin k, hk, rfl⟩
    | natIdeal =>
      cases u with
      | infty => trivial
      | fin n =>
        have hle : ∀ x, S x → idlNatInfPoset.le x (.prinFin n) := by
          intro x hx
          have hxle := hu (G0Map.toFun x) ⟨x, hx, rfl⟩
          cases x with
          | prinFin m => exact hxle
          | natIdeal => exact False.elim hxle
          | prinInfty => exact False.elim hxle
        exact hs.2 (.prinFin n) hle
    | prinInfty =>
      have hmem := idl_directed_prinInfty_mem hs
      exact hu .infty ⟨.prinInfty, hmem, rfl⟩

private theorem hadj_G0H0 : GaloisAdj G0Map H0Map := by
  intro d c
  cases d <;> cases c <;> simp [G0Map, H0Map, idlNatInfPoset, natInfPoset, idlNatInfLe, natInfLe]

/-! ## Concrete functors for Parts 3, 4, and 5 -/

private def repFinObj (n : Nat) : NatInf → Type
  | .fin k => PLift (n ≤ k)
  | .infty => PUnit

private def repFinPosetFun (n : Nat) : PosetFun natInfPoset where
  obj := repFinObj n
  map := fun {x y} h a => by
    cases x <;> cases y
    · exact ⟨Nat.le_trans a.down h⟩
    · exact PUnit.unit
    · exact False.elim h
    · exact PUnit.unit
  map_id := fun x a => by
    cases x with
    | fin k => rfl
    | infty => rfl
  map_comp := fun {x y z} h₁ h₂ a => by
    cases x <;> cases y <;> cases z <;> rfl

private theorem repFin_subsingleton (n : Nat) (x : NatInf) (a b : repFinObj n x) : a = b := by
  cases x with
  | fin k =>
    cases a; cases b; rfl
  | infty =>
    cases a; cases b; rfl

private def repFinOmega (n : Nat) : FunOmega natInfPoset where
  toFun := repFinPosetFun n
  preserves := by
    intro S s hS hs
    refine ⟨?_, ?_⟩
    · intro a
      cases s with
      | fin k =>
        exact ⟨.fin k, natInf_directed_fin_eq hS hs, a, rfl⟩
      | infty =>
        by_cases hinf : S .infty
        · exact ⟨.infty, hinf, PUnit.unit, rfl⟩
        · obtain ⟨k, hnk, hk⟩ := natInf_directed_fin_ge hS hs n
          cases hk with
          | inl hsk => exact ⟨.fin k, hsk, ⟨hnk⟩, rfl⟩
          | inr hsinf => exact False.elim (hinf hsinf)
    · intro x y hx hy a b _
      obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy
      exact ⟨z, hz, hxz, hyz, repFin_subsingleton n z _ _⟩

private def emptyOmega : FunOmega natInfPoset where
  toFun := {
    obj := fun _ => PEmpty
    map := fun _ a => PEmpty.elim a
    map_id := fun _ a => PEmpty.elim a
    map_comp := fun _ _ a => PEmpty.elim a
  }
  preserves := fun _ _ _ _ => ⟨fun a => PEmpty.elim a, fun _ _ _ _ a _ _ => PEmpty.elim a⟩

private def topObj : IdlNatInf → Type
  | .prinFin _ => PEmpty
  | .natIdeal => PEmpty
  | .prinInfty => PUnit

private def topOmega : FunOmega idlNatInfPoset where
  toFun := {
    obj := topObj
    map := fun {x y} h a => by
      cases x <;> cases y
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact False.elim h
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact False.elim h
      · exact False.elim h
      · exact PUnit.unit
    map_id := fun x a => by
      cases x
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · rfl
    map_comp := fun {x y z} h₁ h₂ a => by
      cases x <;> cases y <;> cases z
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact False.elim h₂
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact False.elim h₂
      · exact False.elim h₂
      · exact PEmpty.elim a
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₂
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact False.elim h₂
      · exact False.elim h₂
      · exact PEmpty.elim a
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₂
      · exact False.elim h₂
      · rfl
  }
  preserves := by
    intro S s hS hs
    refine ⟨?_, ?_⟩
    · intro a
      cases s with
      | prinFin _ => exact PEmpty.elim a
      | natIdeal => exact PEmpty.elim a
      | prinInfty => exact ⟨.prinInfty, idl_directed_prinInfty_mem hs, PUnit.unit, rfl⟩
    · intro x y _ _ a b _
      cases x with
      | prinFin _ => exact PEmpty.elim a
      | natIdeal => exact PEmpty.elim a
      | prinInfty =>
        cases y with
        | prinFin _ => exact PEmpty.elim b
        | natIdeal => exact PEmpty.elim b
        | prinInfty =>
          obtain ⟨z, hz, hxz, hyz⟩ := hS.2 .prinInfty .prinInfty ‹_› ‹_›
          cases z with
          | prinFin _ => exact False.elim hxz
          | natIdeal => exact False.elim hxz
          | prinInfty => exact ⟨.prinInfty, hz, hxz, hyz, rfl⟩

private def emptyToRep (n : Nat) : FunOmegaHom emptyOmega (repFinOmega n) where
  app := fun _ a => PEmpty.elim a
  naturality := fun _ a => PEmpty.elim a

private def topToG0Rep (n : Nat) :
    FunOmegaHom topOmega (precompOmega G0Map hG0_pres (repFinOmega n)) where
  app := fun d a => by
    cases d with
    | prinFin _ => exact PEmpty.elim a
    | natIdeal => exact PEmpty.elim a
    | prinInfty => exact PUnit.unit
  naturality := fun {x y} h a => by
    cases x <;> cases y
    · exact PEmpty.elim a
    · exact PEmpty.elim a
    · exact PEmpty.elim a
    · exact False.elim h
    · exact PEmpty.elim a
    · exact PEmpty.elim a
    · exact False.elim h
    · exact False.elim h
    · rfl

private theorem part3 :
    ∃ (hsec : GaloisSection F0Map G0Map) (hG₀ : PreservesDirSup G0Map),
      GaloisAdj G0Map H0Map ∧
      (∃ (S : Nat → FunOmega natInfPoset) (Pr : FunOmega natInfPoset)
         (π : ∀ n, FunOmegaHom Pr (S n)),
        IsCountableProd S Pr π ∧
        ¬ IsCountableProd (fun n => precompOmega G0Map hG₀ (S n))
            (precompOmega G0Map hG₀ Pr)
            (fun n => precompOmegaNat G0Map hG₀ (π n))) ∧
      (¬ ∃ (L : FunOmega idlNatInfPoset → FunOmega natInfPoset)
           (Lmap : ∀ {X Y}, FunOmegaHom X Y → FunOmegaHom (L X) (L Y)),
        FunOmegaAdjunction L Lmap (precompOmega G0Map hG₀)
          (fun f => precompOmegaNat G0Map hG₀ f)) := by
  have hprod : IsCountableProd repFinOmega emptyOmega emptyToRep := by
    intro T f
    have hempty_fin : ∀ k, T.toFun.obj (.fin k) → False := fun k a => by
      have h : PLift (k + 1 ≤ k) := (f (k + 1)).app (.fin k) a
      exact Nat.not_succ_le_self k h.down
    have hempty : ∀ x, T.toFun.obj x → False := fun x a => by
      cases x with
      | fin k => exact hempty_fin k a
      | infty =>
        let seq : NatInf → Prop := fun z => match z with | .fin _ => True | .infty => False
        have hdir : IsDirected natInfPoset seq := by
          refine ⟨⟨.fin 0, trivial⟩, ?_⟩
          intro x y hx hy
          cases x with
          | fin m =>
            cases y with
            | fin n => exact ⟨.fin (max m n), trivial, Nat.le_max_left m n, Nat.le_max_right m n⟩
            | infty => exact False.elim hy
          | infty => exact False.elim hx
        have hsup : IsSup natInfPoset seq .infty := by
          refine ⟨fun x _ => by cases x <;> trivial, ?_⟩
          intro u hu
          cases u with
          | infty => trivial
          | fin n => exact False.elim (Nat.not_succ_le_self n (hu (.fin (n + 1)) trivial))
        obtain ⟨z, hz, b, _⟩ := (T.preserves seq .infty hdir hsup).1 a
        cases z with
        | fin k => exact hempty_fin k b
        | infty => exact False.elim hz
    let u : FunOmegaHom T emptyOmega := {
      app := fun x a => False.elim (hempty x a)
      naturality := fun _ a => False.elim (hempty _ a)
    }
    refine ⟨u, ?_, ?_⟩
    · intro n
      apply posetNat_ext
      intro x a
      exact False.elim (hempty x a)
    · intro u' _
      apply posetNat_ext
      intro x a
      exact False.elim (hempty x a)
  have hnotprod : ¬ IsCountableProd (fun n => precompOmega G0Map hG0_pres (repFinOmega n))
      (precompOmega G0Map hG0_pres emptyOmega)
      (fun n => precompOmegaNat G0Map hG0_pres (emptyToRep n)) := by
    intro hp
    obtain ⟨u, _, _⟩ := hp topOmega topToG0Rep
    exact PEmpty.elim (u.app .prinInfty PUnit.unit)
  refine ⟨hsec_F0G0, hG0_pres, hadj_G0H0, ⟨repFinOmega, emptyOmega, emptyToRep, hprod, hnotprod⟩, ?_⟩
  intro ⟨L, Lmap, unit, counit, _, _, _, _⟩
  let toL : ∀ n, FunOmegaHom (L topOmega) (repFinOmega n) :=
    fun n => posetNatComp (Lmap (topToG0Rep n)) (counit (repFinOmega n))
  obtain ⟨v, _, _⟩ := hprod (L topOmega) toL
  let u : FunOmegaHom topOmega (precompOmega G0Map hG0_pres emptyOmega) :=
    posetNatComp (unit topOmega) (precompOmegaNat G0Map hG0_pres v)
  exact PEmpty.elim (u.app .prinInfty PUnit.unit)

/-! ## Part 4: Failure of `H₀` and `H₀^*` and `V̄ ≅ V ∘ F₀^*` -/

private theorem part4 :
    (¬ PreservesDirSup H0Map) ∧
    (∃ T : FunOmega idlNatInfPoset, ¬ PreservesDirColim natInfPoset (precompPosetFun H0Map T.toFun)) ∧
    (∀ (hF₀ : PreservesDirSup F0Map),
      ∃ T : FunOmega idlNatInfPoset,
        ¬ Nonempty (CatNatIso ((extVBar constUnitContra).obj T)
          ((extV constUnitContra).obj (precompOmega F0Map hF₀ T)))) := by
  let seq : NatInf → Prop := fun z => match z with | .fin _ => True | .infty => False
  have hdir : IsDirected natInfPoset seq := by
    refine ⟨⟨.fin 0, trivial⟩, ?_⟩
    intro x y hx hy
    cases x with
    | fin m =>
      cases y with
      | fin n => exact ⟨.fin (max m n), trivial, Nat.le_max_left m n, Nat.le_max_right m n⟩
      | infty => exact False.elim hy
    | infty => exact False.elim hx
  have hsup : IsSup natInfPoset seq .infty := by
    refine ⟨fun x _ => by cases x <;> trivial, ?_⟩
    intro u hu
    cases u with
    | infty => trivial
    | fin n => exact False.elim (Nat.not_succ_le_self n (hu (.fin (n + 1)) trivial))
  refine ⟨?_, ?_, ?_⟩
  · intro hH0
    have hsup' := hH0 seq .infty hdir hsup
    have hub : ∀ y, (∃ x, seq x ∧ H0Map.toFun x = y) → idlNatInfPoset.le y .natIdeal := by
      intro y ⟨x, hx, hfx⟩
      subst hfx
      cases x with
      | fin _ => trivial
      | infty => exact False.elim hx
    exact hsup'.2 .natIdeal hub
  · refine ⟨topOmega, ?_⟩
    intro hpres
    obtain ⟨x, hx, b, _⟩ := (hpres seq .infty hdir hsup).1 PUnit.unit
    cases x with
    | fin _ => exact PEmpty.elim b
    | infty => exact False.elim hx
  · intro hF₀
    refine ⟨topOmega, ?_⟩
    intro ⟨iso⟩
    let q : ((extVBar constUnitContra).obj topOmega).obj PUnit.unit :=
      Quot.mk (CoendFullRel constUnitContra topOmega.toFun PUnit.unit) ⟨.infty, PUnit.unit, PUnit.unit⟩
    let r : ((extV constUnitContra).obj (precompOmega F0Map hF₀ topOmega)).obj PUnit.unit :=
      iso.hom.app PUnit.unit q
    have hr_false : False := by
      induction r using Quot.ind with
      | _ p => exact PEmpty.elim p.2.1
    exact hr_false

/-! ## Part 5: Corrected SAG Proposition 21.1.4.1 on `NatInf` -/

private theorem full_eq_of_flat {J : SmallCat} {U : ContraNatInfFun J}
    (hflat : IsPointwiseFlat U) (T : PosetFun idlNatInfPoset) (j : J.Obj)
    (a b : Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j)
    (heq : Quot.mk (CoendFullRel U T j) a = Quot.mk (CoendFullRel U T j) b) :
    ∃ (c₃ : NatInf) (h₁ : natInfLe a.1 c₃) (h₂ : natInfLe b.1 c₃),
      Nonempty ((U.obj c₃).obj j) ∧
      T.map (H0Map.mono h₁) a.2.1 = T.map (H0Map.mono h₂) b.2.1 := by
  have hsub : ∀ c (u₁ u₂ : (U.obj c).obj j), u₁ = u₂ := by
    intro c u₁ u₂
    obtain ⟨c₃, h₁, h₂, u₃, hu₁, hu₂⟩ := (hflat j).2 c c u₁ u₂
    rw [← hu₁, ← hu₂]
  let R : (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) →
      (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) → Prop :=
    fun x y => ∃ (c₃ : NatInf) (h₁ : natInfLe x.1 c₃) (h₂ : natInfLe y.1 c₃),
      Nonempty ((U.obj c₃).obj j) ∧
      T.map (H0Map.mono h₁) x.2.1 = T.map (H0Map.mono h₂) y.2.1
  have hR_refl : ∀ x, R x x := fun x =>
    ⟨x.1, natInfPoset.le_refl x.1, natInfPoset.le_refl x.1, ⟨x.2.2⟩, rfl⟩
  have hR_symm : ∀ {x y}, R x y → R y x := fun ⟨c₃, h₁, h₂, hu, ht⟩ =>
    ⟨c₃, h₂, h₁, hu, ht.symm⟩
  have hR_trans : ∀ {x y z}, R x y → R y z → R x z := by
    intro x y z ⟨c₁, hx1, hy1, ⟨u₁⟩, h1⟩ ⟨c₂, hy2, hz2, ⟨u₂⟩, h2⟩
    obtain ⟨c₃, h₁3, h₂3, u₃, _, _⟩ := (hflat j).2 c₁ c₂ u₁ u₂
    refine ⟨c₃, natInfPoset.le_trans hx1 h₁3, natInfPoset.le_trans hz2 h₂3, ⟨u₃⟩, ?_⟩
    have h1' : T.map (H0Map.mono hx1) x.2.1 = T.map (H0Map.mono hy1) y.2.1 := h1
    have h2' : T.map (H0Map.mono hy2) y.2.1 = T.map (H0Map.mono hz2) z.2.1 := h2
    calc
      T.map (H0Map.mono (natInfPoset.le_trans hx1 h₁3)) x.2.1
          = T.map (H0Map.mono h₁3) (T.map (H0Map.mono hx1) x.2.1) := T.map_comp (H0Map.mono hx1) (H0Map.mono h₁3) x.2.1
      _ = T.map (H0Map.mono h₁3) (T.map (H0Map.mono hy1) y.2.1) := by rw [h1']
      _ = T.map (H0Map.mono (natInfPoset.le_trans hy1 h₁3)) y.2.1 := (T.map_comp (H0Map.mono hy1) (H0Map.mono h₁3) y.2.1).symm
      _ = T.map (H0Map.mono (natInfPoset.le_trans hy2 h₂3)) y.2.1 := rfl
      _ = T.map (H0Map.mono h₂3) (T.map (H0Map.mono hy2) y.2.1) := T.map_comp (H0Map.mono hy2) (H0Map.mono h₂3) y.2.1
      _ = T.map (H0Map.mono h₂3) (T.map (H0Map.mono hz2) z.2.1) := by rw [h2']
      _ = T.map (H0Map.mono (natInfPoset.le_trans hz2 h₂3)) z.2.1 := (T.map_comp (H0Map.mono hz2) (H0Map.mono h₂3) z.2.1).symm
  let S : Quot (CoendFullRel U T j) → Prop :=
    Quot.lift (fun x => R a x) (by
      intro x y hxy
      apply propext
      cases hxy with
      | step h t u =>
        have hstep : R ⟨_, t, (U.map h).app j u⟩ ⟨_, T.map (H0Map.mono h) t, u⟩ := by
          refine ⟨_, h, natInfPoset.le_refl _, ⟨u⟩, ?_⟩
          rw [T.map_id]
        exact ⟨fun hx => hR_trans hx hstep, fun hy => hR_trans hy (hR_symm hstep)⟩)
  have ha : S (Quot.mk (CoendFullRel U T j) a) := hR_refl a
  rw [heq] at ha
  exact ha

private theorem extV_iso_extVBar {J : SmallCat} (U : ContraNatInfFun J)
    (hG₀ : PreservesDirSup G0Map) (S : FunOmega natInfPoset) :
    ∃ (e : CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
      ∀ j p, e.hom.app j (Quot.mk (CoendNatRel U S.toFun j) p) =
        Quot.mk (CoendFullRel U (precompOmega G0Map hG₀ S).toFun j) ⟨.fin p.1, p.2.1, p.2.2⟩ := by
  let seq : NatInf → Prop := fun z => match z with | .fin _ => True | .infty => False
  have hdir : IsDirected natInfPoset seq := by
    refine ⟨⟨.fin 0, trivial⟩, ?_⟩
    intro x y hx hy
    cases x with
    | fin m =>
      cases y with
      | fin n => exact ⟨.fin (max m n), trivial, Nat.le_max_left m n, Nat.le_max_right m n⟩
      | infty => exact False.elim hy
    | infty => exact False.elim hx
  have hsup : IsSup natInfPoset seq .infty := by
    refine ⟨fun x _ => by cases x <;> trivial, ?_⟩
    intro u hu
    cases u with
    | infty => trivial
    | fin n => exact False.elim (Nat.not_succ_le_self n (hu (.fin (n + 1)) trivial))
  have huniq_pair : ∀ (j : J.Obj) (m n : Nat) (b₁ : S.toFun.obj (.fin m)) (b₂ : S.toFun.obj (.fin n))
      (u : (U.obj .infty).obj j),
      S.toFun.map (show natInfPoset.le (.fin m) .infty from trivial) b₁ =
      S.toFun.map (show natInfPoset.le (.fin n) .infty from trivial) b₂ →
      Quot.mk (CoendNatRel U S.toFun j)
        ⟨m, b₁, (U.map (show natInfLe (.fin m) .infty from trivial)).app j u⟩ =
      Quot.mk (CoendNatRel U S.toFun j)
        ⟨n, b₂, (U.map (show natInfLe (.fin n) .infty from trivial)).app j u⟩ := by
    intro j m n b₁ b₂ u heq
    obtain ⟨z, hz, hmz, hnz, hmeq⟩ :=
      (S.preserves seq .infty hdir hsup).2 (.fin m) (.fin n) trivial trivial b₁ b₂ heq
    cases z with
    | infty => exact False.elim hz
    | fin k =>
      have h1 : Quot.mk (CoendNatRel U S.toFun j)
          ⟨m, b₁, (U.map (show natInfLe (.fin m) .infty from trivial)).app j u⟩ =
        Quot.mk (CoendNatRel U S.toFun j)
          ⟨k, S.toFun.map hmz b₁, (U.map (show natInfLe (.fin k) .infty from trivial)).app j u⟩ := by
        have huc := U.map_comp (show natInfLe (.fin m) (.fin k) from hmz)
          (show natInfLe (.fin k) .infty from trivial) j u
        rw [huc]
        exact Quot.sound (CoendNatRel.step hmz b₁ ((U.map (show natInfLe (.fin k) .infty from trivial)).app j u))
      have h2 : Quot.mk (CoendNatRel U S.toFun j)
          ⟨n, b₂, (U.map (show natInfLe (.fin n) .infty from trivial)).app j u⟩ =
        Quot.mk (CoendNatRel U S.toFun j)
          ⟨k, S.toFun.map hnz b₂, (U.map (show natInfLe (.fin k) .infty from trivial)).app j u⟩ := by
        have huc := U.map_comp (show natInfLe (.fin n) (.fin k) from hnz)
          (show natInfLe (.fin k) .infty from trivial) j u
        rw [huc]
        exact Quot.sound (CoendNatRel.step hnz b₂ ((U.map (show natInfLe (.fin k) .infty from trivial)).app j u))
      rw [h1, h2, hmeq]
  let homApp : ∀ j, ((extV U).obj S).obj j →
      ((extVBar U).obj (precompOmega G0Map hG₀ S)).obj j := fun j =>
    Quot.lift (fun p =>
      Quot.mk (CoendFullRel U (precompOmega G0Map hG₀ S).toFun j) ⟨.fin p.1, p.2.1, p.2.2⟩) (by
      intro a b hab
      cases hab with
      | step h s u =>
        exact Quot.sound (CoendFullRel.step (T := (precompOmega G0Map hG₀ S).toFun)
          (show natInfLe (.fin _) (.fin _) from h) s u))
  let pickFin : ∀ (s : S.toFun.obj .infty),
      Σ n : Nat, { b : S.toFun.obj (.fin n) //
        S.toFun.map (show natInfPoset.le (.fin n) .infty from trivial) b = s } := fun s =>
    let hex : ∃ n : Nat, ∃ b : S.toFun.obj (.fin n),
        S.toFun.map (show natInfPoset.le (.fin n) .infty from trivial) b = s := by
      obtain ⟨x, hx, b, hb⟩ := (S.preserves seq .infty hdir hsup).1 s
      cases x with
      | fin n => exact ⟨n, b, hb⟩
      | infty => exact False.elim hx
    ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
      Classical.choose_spec (Classical.choose_spec hex)⟩
  let invRaw : ∀ j,
      (Σ c : NatInf, (precompOmega G0Map hG₀ S).toFun.obj (H0Map.toFun c) × (U.obj c).obj j) →
      ((extV U).obj S).obj j := fun j p =>
    match p.1, p.2.1, p.2.2 with
    | .fin n, s, u => Quot.mk (CoendNatRel U S.toFun j) ⟨n, s, u⟩
    | .infty, s, u =>
      let q := pickFin s
      Quot.mk (CoendNatRel U S.toFun j)
        ⟨q.1, q.2.1, (U.map (show natInfLe (.fin q.1) .infty from trivial)).app j u⟩
  have hinvRaw_infty : ∀ j (s : S.toFun.obj .infty) (u : (U.obj .infty).obj j)
      (n : Nat) (b : S.toFun.obj (.fin n)),
      S.toFun.map (show natInfPoset.le (.fin n) .infty from trivial) b = s →
      invRaw j ⟨.infty, s, u⟩ =
      Quot.mk (CoendNatRel U S.toFun j)
        ⟨n, b, (U.map (show natInfLe (.fin n) .infty from trivial)).app j u⟩ := by
    intro j s u n b hb
    dsimp only [invRaw]
    exact huniq_pair j (pickFin s).1 n (pickFin s).2.1 b u ((pickFin s).2.2.trans hb.symm)
  let invApp : ∀ j, ((extVBar U).obj (precompOmega G0Map hG₀ S)).obj j →
      ((extV U).obj S).obj j := fun j =>
    Quot.lift (invRaw j) (by
      intro a b hab
      cases hab with
      | step h t u =>
        rename_i c₁ c₂
        cases c₁ with
        | fin m =>
          cases c₂ with
          | fin n =>
            exact Quot.sound (CoendNatRel.step h t u)
          | infty =>
            dsimp only [invRaw]
            exact (hinvRaw_infty j _ u m t rfl).symm
        | infty =>
          cases c₂ with
          | fin _ => exact False.elim h
          | infty =>
            dsimp only [invRaw]
            have ht_eq : (precompOmega G0Map hG₀ S).toFun.map
                (H0Map.mono (show natInfPoset.le .infty .infty from h)) t = t :=
              S.toFun.map_id .infty t
            have hu_eq : (U.map h).app j u = u := U.map_id .infty j u
            rw [ht_eq, hu_eq])
  have hhom_inv : ∀ j x, invApp j (homApp j x) = x := by
    intro j x
    induction x using Quot.ind with
    | _ p => rfl
  have hinv_hom : ∀ j y, homApp j (invApp j y) = y := by
    intro j y
    induction y using Quot.ind with
    | _ p =>
      cases p with
      | mk c q =>
        cases c with
        | fin n => rfl
        | infty =>
          cases q with
          | mk s u =>
            obtain ⟨z, hz, b, hb⟩ := (S.preserves seq .infty hdir hsup).1 s
            cases z with
            | infty => exact False.elim hz
            | fin n =>
              change homApp j (invRaw j ⟨.infty, s, u⟩) = _
              rw [hinvRaw_infty j s u n b hb]
              dsimp only [homApp]
              have hstep := Quot.sound (CoendFullRel.step
                (T := (precompOmega G0Map hG₀ S).toFun)
                (show natInfLe (.fin n) .infty from trivial) b u)
              rw [← hb]
              exact hstep
  refine ⟨{
    hom := {
      app := homApp
      naturality := fun f x => by
        induction x using Quot.ind with
        | _ p => rfl
    }
    inv := {
      app := invApp
      naturality := fun {j₁ j₂} f y => by
        have h1 : homApp j₂ (invApp j₂ (((extVBar U).obj (precompOmega G0Map hG₀ S)).map f y)) =
            homApp j₂ (((extV U).obj S).map f (invApp j₁ y)) := by
          rw [hinv_hom]
          induction y using Quot.ind with
          | _ p =>
            cases p with
            | mk c q =>
              cases c with
              | fin n => rfl
              | infty =>
                cases q with
                | mk s u =>
                  obtain ⟨z, hz, b, hb⟩ := (S.preserves seq .infty hdir hsup).1 s
                  cases z with
                  | infty => exact False.elim hz
                  | fin n =>
                    change _ = homApp j₂ (((extV U).obj S).map f (invRaw j₁ ⟨.infty, s, u⟩))
                    rw [hinvRaw_infty j₁ s u n b hb]
                    dsimp only [homApp, extV]
                    rw [← hb]
                    have hnat := (U.map (show natInfLe (.fin n) .infty from trivial)).naturality f u
                    rw [← hnat]
                    exact (Quot.sound (CoendFullRel.step
                      (T := (precompOmega G0Map hG₀ S).toFun)
                      (show natInfLe (.fin n) .infty from trivial) b ((U.obj .infty).map f u))).symm
        have := congrArg (invApp j₂) h1
        rw [hhom_inv, hhom_inv] at this
        exact this
    }
    hom_inv := hhom_inv
    inv_hom := hinv_hom
  }, fun _ _ => rfl⟩

private theorem flat_to_lex_VBar {J : SmallCat} (U : ContraNatInfFun J)
    (hflat : IsPointwiseFlat U) : IsLeftExactOmega (extVBar U) := by
  have hsub : ∀ j c (u₁ u₂ : (U.obj c).obj j), u₁ = u₂ := by
    intro j c u₁ u₂
    obtain ⟨c₃, h₁, h₂, u₃, hu₁, hu₂⟩ := (hflat j).2 c c u₁ u₂
    rw [← hu₁, ← hu₂]
  refine ⟨?_, ?_⟩
  · intro T hT j
    cases T with
    | mk fT hpT =>
      dsimp only at hT
      subst hT
      obtain ⟨c₀, ⟨u₀⟩⟩ := (hflat j).1
      refine ⟨Quot.mk _ ⟨c₀, PUnit.unit, u₀⟩, ?_⟩
      intro x
      induction x using Quot.ind with
      | _ p =>
        obtain ⟨c₃, h₁, h₂, u₃, hu₁, hu₂⟩ := (hflat j).2 p.1 c₀ p.2.2 u₀
        have hs1 := Quot.sound (CoendFullRel.step (T := termPosetFun idlNatInfPoset) h₁ PUnit.unit u₃)
        have hs2 := Quot.sound (CoendFullRel.step (T := termPosetFun idlNatInfPoset) h₂ PUnit.unit u₃)
        rw [hu₁] at hs1
        rw [hu₂] at hs2
        exact hs1.trans hs2.symm
  · intro A B E α β Pb hPb p₁ p₂ hp₁ hp₂ j
    cases Pb with
    | mk fPb hpPb =>
      dsimp only at hPb hp₁ hp₂
      subst hPb
      have hp₁' : ∀ x u, p₁.app x u = u.1.1 := hp₁
      have hp₂' : ∀ x u, p₂.app x u = u.1.2 := hp₂
      refine ⟨?_, ?_⟩
      · intro x₁ x₂ hx
        induction x₁ using Quot.ind with
        | _ q₁ =>
          induction x₂ using Quot.ind with
          | _ q₂ =>
            have h1 : Quot.mk (CoendFullRel U A.toFun j) ⟨q₁.1, p₁.app (H0Map.toFun q₁.1) q₁.2.1, q₁.2.2⟩ =
                Quot.mk (CoendFullRel U A.toFun j) ⟨q₂.1, p₁.app (H0Map.toFun q₂.1) q₂.2.1, q₂.2.2⟩ :=
              congrArg (fun z => z.1.1) hx
            have h2 : Quot.mk (CoendFullRel U B.toFun j) ⟨q₁.1, p₂.app (H0Map.toFun q₁.1) q₁.2.1, q₁.2.2⟩ =
                Quot.mk (CoendFullRel U B.toFun j) ⟨q₂.1, p₂.app (H0Map.toFun q₂.1) q₂.2.1, q₂.2.2⟩ :=
              congrArg (fun z => z.1.2) hx
            obtain ⟨c₁, ha1, ha2, ⟨ua⟩, hAeq⟩ := full_eq_of_flat hflat A.toFun j _ _ h1
            obtain ⟨c₂, hb1, hb2, ⟨ub⟩, hBeq⟩ := full_eq_of_flat hflat B.toFun j _ _ h2
            obtain ⟨c₃, h13, h23, u₃, _, _⟩ := (hflat j).2 c₁ c₂ ua ub
            have hq1 : natInfLe q₁.1 c₃ := natInfPoset.le_trans ha1 h13
            have hq2 : natInfLe q₂.1 c₃ := natInfPoset.le_trans ha2 h13
            have hs1 := Quot.sound (CoendFullRel.step (T := pbPosetFun α β) hq1 q₁.2.1 u₃)
            have hs2 := Quot.sound (CoendFullRel.step (T := pbPosetFun α β) hq2 q₂.2.1 u₃)
            have hu1_eq : (U.map hq1).app j u₃ = q₁.2.2 := hsub j q₁.1 _ _
            have hu2_eq : (U.map hq2).app j u₃ = q₂.2.2 := hsub j q₂.1 _ _
            rw [hu1_eq] at hs1
            rw [hu2_eq] at hs2
            have heq_pb : (pbPosetFun α β).map (H0Map.mono hq1) q₁.2.1 =
                (pbPosetFun α β).map (H0Map.mono hq2) q₂.2.1 := by
              apply Subtype.ext
              apply Prod.ext
              · dsimp only [pbPosetFun]
                rw [hp₁', hp₁'] at hAeq
                rw [show A.toFun.map (H0Map.mono hq1) q₁.2.1.1.1 =
                    A.toFun.map (H0Map.mono h13) (A.toFun.map (H0Map.mono ha1) q₁.2.1.1.1) by
                  rw [← A.toFun.map_comp]]
                rw [hAeq, ← A.toFun.map_comp]
              · dsimp only [pbPosetFun]
                rw [hp₂', hp₂'] at hBeq
                rw [show B.toFun.map (H0Map.mono hq1) q₁.2.1.1.2 =
                    B.toFun.map (H0Map.mono h23) (B.toFun.map (H0Map.mono hb1) q₁.2.1.1.2) by
                  rw [← B.toFun.map_comp]]
                rw [hBeq, ← B.toFun.map_comp]
            rw [hs1, hs2, heq_pb]
      · intro ⟨⟨xa, xb⟩, hx⟩
        induction xa using Quot.ind with
        | _ qa =>
          induction xb using Quot.ind with
          | _ qb =>
            have heqE : Quot.mk (CoendFullRel U E.toFun j) ⟨qa.1, α.app (H0Map.toFun qa.1) qa.2.1, qa.2.2⟩ =
                Quot.mk (CoendFullRel U E.toFun j) ⟨qb.1, β.app (H0Map.toFun qb.1) qb.2.1, qb.2.2⟩ := hx
            obtain ⟨c₃, h₁, h₂, ⟨u₃⟩, hE⟩ := full_eq_of_flat hflat E.toFun j _ _ heqE
            have hab : α.app (H0Map.toFun c₃) (A.toFun.map (H0Map.mono h₁) qa.2.1) =
                β.app (H0Map.toFun c₃) (B.toFun.map (H0Map.mono h₂) qb.2.1) := by
              rw [α.naturality (H0Map.mono h₁) qa.2.1, β.naturality (H0Map.mono h₂) qb.2.1]
              exact hE
            let p : (pbPosetFun α β).obj (H0Map.toFun c₃) :=
              ⟨(A.toFun.map (H0Map.mono h₁) qa.2.1, B.toFun.map (H0Map.mono h₂) qb.2.1), hab⟩
            refine ⟨Quot.mk _ ⟨c₃, p, u₃⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
            · dsimp only
              change Quot.mk (CoendFullRel U A.toFun j) ⟨c₃, p₁.app (H0Map.toFun c₃) p, u₃⟩ =
                Quot.mk (CoendFullRel U A.toFun j) qa
              rw [hp₁']
              have hs := Quot.sound (CoendFullRel.step (T := A.toFun) h₁ qa.2.1 u₃)
              have hu_eq : (U.map h₁).app j u₃ = qa.2.2 := hsub j qa.1 _ _
              rw [hu_eq] at hs
              exact hs.symm
            · dsimp only
              change Quot.mk (CoendFullRel U B.toFun j) ⟨c₃, p₂.app (H0Map.toFun c₃) p, u₃⟩ =
                Quot.mk (CoendFullRel U B.toFun j) qb
              rw [hp₂']
              have hs := Quot.sound (CoendFullRel.step (T := B.toFun) h₂ qb.2.1 u₃)
              have hu_eq : (U.map h₂).app j u₃ = qb.2.2 := hsub j qb.1 _ _
              rw [hu_eq] at hs
              exact hs.symm

private def repFinTerm (n : Nat) :
    FunOmegaHom (repFinOmega n) ⟨termPosetFun natInfPoset, fun _ _ hS _ =>
      ⟨fun _ => by obtain ⟨x, hx⟩ := hS.1; exact ⟨x, hx, PUnit.unit, rfl⟩,
       fun x y hx hy _ _ _ => by obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy; exact ⟨z, hz, hxz, hyz, rfl⟩⟩⟩ where
  app := fun _ _ => PUnit.unit
  naturality := fun _ _ => rfl

private theorem repFin_coend_eval {J : SmallCat} (U : ContraNatInfFun J) (n : Nat) (j : J.Obj) :
    ∀ (a b : Σ k : Nat, repFinObj n (.fin k) × (U.obj (.fin k)).obj j),
      Quot.mk (CoendNatRel U (repFinOmega n).toFun j) a =
      Quot.mk (CoendNatRel U (repFinOmega n).toFun j) b →
      (U.map (show natInfLe (.fin n) (.fin a.1) from a.2.1.down)).app j a.2.2 =
      (U.map (show natInfLe (.fin n) (.fin b.1) from b.2.1.down)).app j b.2.2 := by
  intro a b hab
  let ev : ((extV U).obj (repFinOmega n)).obj j → (U.obj (.fin n)).obj j :=
    Quot.lift (fun p => (U.map (show natInfLe (.fin n) (.fin p.1) from p.2.1.down)).app j p.2.2) (by
      intro x y hxy
      cases hxy with
      | step h s u =>
        exact (U.map_comp (show natInfLe (.fin n) (.fin _) from s.down)
          (show natInfLe (.fin _) (.fin _) from h) j u).symm)
  exact congrArg ev hab

private theorem lex_V_to_flat {J : SmallCat} (U : ContraNatInfFun J)
    (hlim : PreservesCofilteredLim U) (hlex : IsLeftExactOmega (extV U)) :
    IsPointwiseFlat U := by
  intro j
  let termOm : FunOmega natInfPoset :=
    ⟨termPosetFun natInfPoset, fun _ _ hS _ =>
      ⟨fun _ => by obtain ⟨x, hx⟩ := hS.1; exact ⟨x, hx, PUnit.unit, rfl⟩,
       fun x y hx hy _ _ _ => by obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy; exact ⟨z, hz, hxz, hyz, rfl⟩⟩⟩
  have hfin_pair : ∀ (n₁ n₂ : Nat) (u₁ : (U.obj (.fin n₁)).obj j) (u₂ : (U.obj (.fin n₂)).obj j),
      ∃ (m : Nat) (h₁ : n₁ ≤ m) (h₂ : n₂ ≤ m) (u₃ : (U.obj (.fin m)).obj j),
        (U.map (show natInfLe (.fin n₁) (.fin m) from h₁)).app j u₃ = u₁ ∧
        (U.map (show natInfLe (.fin n₂) (.fin m) from h₂)).app j u₃ = u₂ := by
    intro n₁ n₂ u₁ u₂
    let α := repFinTerm n₁
    let β := repFinTerm n₂
    let Pb : FunOmega natInfPoset := {
      toFun := pbPosetFun α β
      preserves := by
        intro S s hS hs
        refine ⟨?_, ?_⟩
        · intro p
          cases s with
          | fin k =>
            exact ⟨.fin k, natInf_directed_fin_eq hS hs, p, rfl⟩
          | infty =>
            by_cases hinf : S .infty
            · exact ⟨.infty, hinf, ⟨(PUnit.unit, PUnit.unit), rfl⟩, rfl⟩
            · obtain ⟨k, hnk, hk⟩ := natInf_directed_fin_ge hS hs (max n₁ n₂)
              cases hk with
              | inl hsk =>
                exact ⟨.fin k, hsk, ⟨(⟨Nat.le_trans (Nat.le_max_left n₁ n₂) hnk⟩,
                  ⟨Nat.le_trans (Nat.le_max_right n₁ n₂) hnk⟩), rfl⟩, rfl⟩
              | inr hsinf => exact False.elim (hinf hsinf)
        · intro x y hx hy a b _
          obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy
          refine ⟨z, hz, hxz, hyz, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · exact repFin_subsingleton n₁ z _ _
          · exact repFin_subsingleton n₂ z _ _
    }
    let p₁ : FunOmegaHom Pb (repFinOmega n₁) := {
      app := fun _ u => u.1.1
      naturality := fun _ _ => rfl
    }
    let p₂ : FunOmegaHom Pb (repFinOmega n₂) := {
      app := fun _ u => u.1.2
      naturality := fun _ _ => rfl
    }
    obtain ⟨_, hsurj⟩ := hlex.2 (repFinOmega n₁) (repFinOmega n₂) termOm α β Pb rfl p₁ p₂
      (fun _ _ => rfl) (fun _ _ => rfl) j
    let qa := Quot.mk (CoendNatRel U (repFinOmega n₁).toFun j) ⟨n₁, ⟨Nat.le_refl n₁⟩, u₁⟩
    let qb := Quot.mk (CoendNatRel U (repFinOmega n₂).toFun j) ⟨n₂, ⟨Nat.le_refl n₂⟩, u₂⟩
    obtain ⟨t, ht⟩ := hlex.1 termOm rfl j
    obtain ⟨w, hw⟩ := hsurj ⟨(qa, qb), (ht _).trans (ht _).symm⟩
    induction w using Quot.ind with
    | _ p =>
      have hw1 : Quot.mk (CoendNatRel U (repFinOmega n₁).toFun j) ⟨p.1, p.2.1.1.1, p.2.2⟩ = qa :=
        congrArg (fun z => z.1.1) hw
      have hw2 : Quot.mk (CoendNatRel U (repFinOmega n₂).toFun j) ⟨p.1, p.2.1.1.2, p.2.2⟩ = qb :=
        congrArg (fun z => z.1.2) hw
      have he1 := repFin_coend_eval U n₁ j ⟨p.1, p.2.1.1.1, p.2.2⟩ ⟨n₁, ⟨Nat.le_refl n₁⟩, u₁⟩ hw1
      have he2 := repFin_coend_eval U n₂ j ⟨p.1, p.2.1.1.2, p.2.2⟩ ⟨n₂, ⟨Nat.le_refl n₂⟩, u₂⟩ hw2
      rw [U.map_id] at he1 he2
      exact ⟨p.1, p.2.1.1.1.down, p.2.1.1.2.down, p.2.2, he1, he2⟩
  have hsub_fin : ∀ (n : Nat) (u₁ u₂ : (U.obj (.fin n)).obj j), u₁ = u₂ := by
    intro n u₁ u₂
    obtain ⟨m, h₁, _, u₃, hu₁, hu₂⟩ := hfin_pair n n u₁ u₂
    rw [← hu₁, ← hu₂]
  have hsub_inf : ∀ (u₁ u₂ : (U.obj .infty).obj j), u₁ = u₂ := by
    intro u₁ u₂
    apply (hlim j).1
    apply Subtype.ext
    funext n
    exact hsub_fin n _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨t, _⟩ := hlex.1 termOm rfl j
    induction t using Quot.ind with
    | _ p => exact ⟨.fin p.1, ⟨p.2.2⟩⟩
  · intro c₁ c₂ u₁ u₂
    cases c₁ with
    | fin n₁ =>
      cases c₂ with
      | fin n₂ =>
        obtain ⟨m, h₁, h₂, u₃, hu₁, hu₂⟩ := hfin_pair n₁ n₂ u₁ u₂
        exact ⟨.fin m, h₁, h₂, u₃, hu₁, hu₂⟩
      | infty =>
        exact ⟨.infty, trivial, trivial, u₂, hsub_fin n₁ _ _, U.map_id .infty j u₂⟩
    | infty =>
      cases c₂ with
      | fin n₂ =>
        exact ⟨.infty, trivial, trivial, u₁, U.map_id .infty j u₁, hsub_fin n₂ _ _⟩
      | infty =>
        exact ⟨.infty, trivial, trivial, u₁, U.map_id .infty j u₁, by rw [U.map_id]; exact hsub_inf u₁ u₂⟩

private theorem part5 (J : SmallCat) (U : ContraNatInfFun J) (hlim : PreservesCofilteredLim U) :
    (∀ (hG₀ : PreservesDirSup G0Map),
      ∃ (e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
        ∀ {A B : FunOmega natInfPoset} (f : FunOmegaHom A B),
          catNatComp ((extV U).map f) (e B).hom =
          catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hG₀ f))) ∧
    (IsLeftExactOmega (extV U) ↔ IsLeftExactOmega (extVBar U)) ∧
    (IsLeftExactOmega (extVBar U) ↔ IsPointwiseFlat U) := by
  have he_ex : ∀ (hG₀ : PreservesDirSup G0Map),
      ∃ (e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
        ∀ {A B : FunOmega natInfPoset} (f : FunOmegaHom A B),
          catNatComp ((extV U).map f) (e B).hom =
          catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hG₀ f)) := by
    intro hG₀
    let e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S)) :=
      fun S => Classical.choose (extV_iso_extVBar U hG₀ S)
    have he : ∀ S j p, (e S).hom.app j (Quot.mk (CoendNatRel U S.toFun j) p) =
        Quot.mk (CoendFullRel U (precompOmega G0Map hG₀ S).toFun j) ⟨.fin p.1, p.2.1, p.2.2⟩ :=
      fun S => Classical.choose_spec (extV_iso_extVBar U hG₀ S)
    refine ⟨e, ?_⟩
    intro A B f
    apply catNat_ext
    intro j x
    induction x using Quot.ind with
    | _ p =>
      dsimp only [catNatComp, extV, extVBar]
      rw [he B j _, he A j p]
      rfl
  have hB_to_A : IsLeftExactOmega (extVBar U) → IsLeftExactOmega (extV U) := by
    obtain ⟨hF0, htr⟩ := part1 natInfPoset idlNatInfPoset F0Map G0Map hsec_F0G0 hG0_pres
    intro hB
    exact (htr hF0).2.2 J (extV U) (extVBar U) (he_ex hG0_pres) hB
  have hA_to_C : IsLeftExactOmega (extV U) → IsPointwiseFlat U := lex_V_to_flat U hlim
  have hC_to_B : IsPointwiseFlat U → IsLeftExactOmega (extVBar U) := flat_to_lex_VBar U
  exact ⟨he_ex, ⟨fun hA => hC_to_B (hA_to_C hA), hB_to_A⟩, ⟨fun hB => hA_to_C (hB_to_A hB), hC_to_B⟩⟩

end OMA.P_mo_512813

theorem OMA.solution : type_of% @OMA.S_mo_512813.main :=
  ⟨OMA.P_mo_512813.part1, OMA.P_mo_512813.part2, OMA.P_mo_512813.part3,
   OMA.P_mo_512813.part4, OMA.P_mo_512813.part5⟩
