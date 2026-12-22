import OMAStatements.S_mo_470124

namespace OMA.P_mo_470124

open OMA.S_mo_470124

/-! ### Section 1: Basic Helpers for `homCast` and `IsCocartesian` -/

private lemma homCast_rfl {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) :
    homCast rfl rfl f = f := rfl

private lemma homCast_trans {C : Cat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    homCast hX₂ hY₂ (homCast hX₁ hY₁ f) = homCast (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl

private lemma homCast_comp {C : Cat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (homCast hY hZ g) (homCast hX hY f) = homCast hX hZ (C.comp g f) := by
  subst hX; subst hY; subst hZ; rfl

private lemma homCast_id {C : Cat} {X Y : C.Obj} (h : X = Y) :
    homCast h h (C.id X) = C.id Y := by
  subst h; rfl

private lemma homCast_eq_iff {C : Cat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    homCast hX hY f = g ↔ f = homCast hX.symm hY.symm g := by
  subst hX; subst hY; exact Iff.rfl

private lemma natTrans_ext {C D : Cat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr 1; funext X; exact h X

private lemma simpMap_ext {X Y : SimpSet} {f g : SimpMap X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g; congr 1; funext n x; exact h n x

private lemma simpHom_ext {m n : Nat} {f g : SimpHom m n}
    (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f; cases g; congr 1; funext a; exact h a

private lemma cofaceMap_val {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((cofaceMap i).fn k).1 = if k.1 < i.1 then k.1 else k.1 + 1 := by
  dsimp only [cofaceMap]; split <;> rfl

private lemma codegMap_val {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    ((codegMap i).fn k).1 = if k.1 ≤ i.1 then k.1 else k.1 - 1 := by
  dsimp only [codegMap]; split <;> rfl

private lemma nerveSimplex_ext {C : Cat} {n : Nat} {σ τ : NerveSimplex C n}
    (hobj : σ.obj = τ.obj)
    (hmor : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      homCast (congrFun hobj i) (congrFun hobj j) (σ.mor i j hij) = τ.mor i j hij) :
    σ = τ := by
  cases σ with | mk o₁ m₁ _ _ =>
  cases τ with | mk o₂ m₂ _ _ =>
  dsimp only at hobj hmor
  subst hobj
  congr 1
  funext i j hij
  exact hmor i j hij

/-- Uniqueness of factorizations through a `p`-cocartesian morphism. -/
private lemma cocart_unique {E C : Cat} {p : Functor E C} {x y z : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u) {w₁ w₂ : E.Hom y z}
    (hp : p.map w₁ = p.map w₂) (hc : E.comp w₁ u = E.comp w₂ u) : w₁ = w₂ := by
  have hcomp : C.comp (p.map w₂) (p.map u) = p.map (E.comp w₂ u) := (p.map_comp w₂ u).symm
  rcases hu z (E.comp w₂ u) (p.map w₂) hcomp with ⟨w, _, _, huniq⟩
  exact (huniq w₁ hp hc).trans (huniq w₂ rfl rfl).symm

/-- Postcomposing a `p`-cocartesian morphism with a vertical isomorphism yields a `p`-cocartesian morphism. -/
private lemma cocart_comp_iso {E C : Cat} {p : Functor E C} {x y y' : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u)
    (e : E.Hom y y') (eInv : E.Hom y' y)
    (he1 : E.comp eInv e = E.id y) (he2 : E.comp e eInv = E.id y') :
    IsCocartesian p (E.comp e u) := by
  intro z v h hcomp
  have hcomp' : C.comp (C.comp h (p.map e)) (p.map u) = p.map v := by
    rw [C.assoc, ← p.map_comp, hcomp]
  rcases hu z v (C.comp h (p.map e)) hcomp' with ⟨w₀, hw0p, hw0c, hw0u⟩
  refine ⟨E.comp w₀ eInv, ?_, ?_, ?_⟩
  · rw [p.map_comp, hw0p, C.assoc, ← p.map_comp, he2, p.map_id, C.comp_id]
  · rw [E.assoc, ← E.assoc eInv e u, he1, E.id_comp, hw0c]
  · intro w' hw'p hw'c
    have h1 : E.comp w' e = w₀ := by
      apply hw0u (E.comp w' e)
      · rw [p.map_comp, hw'p]
      · rw [E.assoc, hw'c]
    rw [← h1, E.assoc, he2, E.comp_id]

/-! ### Section 2: Part (1) — Grothendieck Unstraightening is a Cocartesian Fibration -/

private lemma part1 (C : Cat) (Φ : CatDiagram C) : CocartFib (grothProj Φ) := by
  intro x d f
  let y : GrothObj Φ := ⟨d, (Φ.push f).obj x.fiber⟩
  let u : GrothHom x y := ⟨f, (Φ.fib d).id ((Φ.push f).obj x.fiber)⟩
  refine ⟨y, rfl, u, rfl, ?_⟩
  intro z v h hcomp
  cases v with | mk g β =>
  dsimp only [grothProj, grothCat, u, y] at hcomp ⊢
  let w_fib : (Φ.fib z.base).Hom ((Φ.push h).obj ((Φ.push f).obj x.fiber)) z.fiber :=
    homCast (congrArg (fun K => K.obj x.fiber) ((Φ.push_comp h f).symm.trans (congrArg Φ.push hcomp)).symm) rfl β
  let w : GrothHom y z := ⟨h, w_fib⟩
  have hw_comp_fib : ∀ (w' : GrothHom y z) (hp : w'.baseMor = h),
      ((grothCat Φ).comp w' u).fibMor =
        homCast (congrArg (fun k => (Φ.push k).obj x.fiber) (congrArg (fun k => C.comp k f) hp).symm) rfl
          (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_comp h f).symm) rfl
            (homCast (congrArg (fun k => (Φ.push k).obj ((Φ.push f).obj x.fiber)) hp) rfl w'.fibMor)) := by
    intro w' hp
    cases w' with | mk h' γ =>
    dsimp only at hp ⊢
    subst hp
    dsimp only [grothCat, u, y]
    erw [(Φ.push h').map_id]
    have hstep : ∀ (K : Functor (Φ.fib x.base) (Φ.fib z.base)) (hK : K = Functor.comp (Φ.push h') (Φ.push f)),
        (Φ.fib z.base).comp γ
          (homCast (congrArg (fun K => K.obj x.fiber) hK).symm rfl ((Φ.fib z.base).id ((Φ.push h').obj ((Φ.push f).obj x.fiber)))) =
        homCast (congrArg (fun K => K.obj x.fiber) hK).symm rfl γ := by
      intro K hK; subst hK; exact (Φ.fib z.base).comp_id γ
    exact hstep (Φ.push (C.comp h' f)) (Φ.push_comp h' f)
  have hmk : ∀ (k₁ k₂ : C.Hom x.base z.base) (hk : k₁ = k₂)
      (δ₁ : (Φ.fib z.base).Hom ((Φ.push k₁).obj x.fiber) z.fiber)
      (δ₂ : (Φ.fib z.base).Hom ((Φ.push k₂).obj x.fiber) z.fiber),
      δ₁ = homCast (congrArg (fun k => (Φ.push k).obj x.fiber) hk.symm) rfl δ₂ →
      (⟨k₁, δ₁⟩ : GrothHom x z) = ⟨k₂, δ₂⟩ := by
    intro k₁ k₂ hk δ₁ δ₂ hδ; subst hk; subst hδ; rfl
  refine ⟨w, rfl, ?_, ?_⟩
  · apply hmk (C.comp h f) g hcomp
    have h0 := hw_comp_fib w rfl
    refine h0.trans ?_
    dsimp only [w, w_fib]
    erw [homCast_trans, homCast_trans, homCast_trans]
    rfl
  · intro w' hw'p hw'c
    cases w' with | mk h' γ =>
    dsimp only [grothProj] at hw'p
    subst hw'p
    congr 1
    have h1 := hw_comp_fib ⟨h', γ⟩ rfl
    have h2 : ((grothCat Φ).comp ⟨h', γ⟩ u).fibMor =
        homCast (congrArg (fun k => (Φ.push k).obj x.fiber) hcomp.symm) rfl β := by
      have hsub : ∀ (a b : GrothHom x z) (hab : a = b),
          a.fibMor = homCast (congrArg (fun k => (Φ.push k).obj x.fiber) (congrArg GrothHom.baseMor hab).symm) rfl b.fibMor := by
        intro a b hab; subst hab; rfl
      exact hsub _ _ hw'c
    have h12 := h1.symm.trans h2
    rw [homCast_rfl, homCast_rfl] at h12
    exact ((homCast_eq_iff _ rfl γ _).mp h12).trans (by erw [homCast_trans]; rfl)

/-! ### Section 3: Part (2) — Functor Categories & Componentwise Characterization -/

/-- Explicit cloven cocartesian fibration on `Fun(I, E) → Fun(I, C)`. -/
private noncomputable def clovenPostcomp (I : Cat) {E C : Cat} (p : Functor E C) (cf : ClovenCocartFib p) :
    ClovenCocartFib (postcompFun I p) := by
  have hcomp_aux : ∀ (F : Functor I E) {G_base : Functor I C}
      (α : NatTrans (Functor.comp p F) G_base) {i j : I.Obj} (f : I.Hom i j),
      C.comp (homCast (cf.liftObj_proj (F.obj i) (α.app i)).symm
          (cf.liftObj_proj (F.obj j) (α.app j)).symm (G_base.map f))
        (p.map (cf.liftMor (F.obj i) (α.app i))) =
        p.map (E.comp (cf.liftMor (F.obj j) (α.app j)) (F.map f)) := fun F {G_base} α {i j} f => by
    rw [p.map_comp]
    have h1 : p.map (cf.liftMor (F.obj i) (α.app i)) =
        homCast rfl (cf.liftObj_proj (F.obj i) (α.app i)).symm (α.app i) :=
      (homCast_eq_iff rfl (cf.liftObj_proj (F.obj i) (α.app i)) _ _).mp
        (cf.liftMor_proj (F.obj i) (α.app i))
    have h2 : p.map (cf.liftMor (F.obj j) (α.app j)) =
        homCast rfl (cf.liftObj_proj (F.obj j) (α.app j)).symm (α.app j) :=
      (homCast_eq_iff rfl (cf.liftObj_proj (F.obj j) (α.app j)) _ _).mp
        (cf.liftMor_proj (F.obj j) (α.app j))
    rw [h1, h2]
    erw [homCast_comp]
    have hnat : C.comp (G_base.map f) (α.app i) = C.comp (α.app j) (p.map (F.map f)) := α.naturality f
    erw [hnat, ← homCast_comp rfl rfl (cf.liftObj_proj (F.obj j) (α.app j)).symm (α.app j)
      (p.map (F.map f)), homCast_rfl]; rfl
  -- Helper: given F : I → E, G_base : I → C, α : p ∘ F ⇒ G_base, lift G_base to G : I → E
  let liftObjAux : (F : Functor I E) → {G_base : Functor I C} → NatTrans (Functor.comp p F) G_base → Functor I E :=
    fun F {G_base} α =>
      let objFn (i : I.Obj) : E.Obj := cf.liftObj (F.obj i) (α.app i)
      let hproj (i : I.Obj) : p.obj (objFn i) = G_base.obj i := cf.liftObj_proj (F.obj i) (α.app i)
      let morFn : {i j : I.Obj} → I.Hom i j → E.Hom (objFn i) (objFn j) := fun {i j} f =>
        Classical.choose (cf.liftMor_cocart (F.obj i) (α.app i) (objFn j)
          (E.comp (cf.liftMor (F.obj j) (α.app j)) (F.map f))
          (homCast (hproj i).symm (hproj j).symm (G_base.map f)) (hcomp_aux F α f))
      have hmor_proj : ∀ {i j : I.Obj} (f : I.Hom i j),
          p.map (morFn f) = homCast (hproj i).symm (hproj j).symm (G_base.map f) :=
        fun {i j} f => (Classical.choose_spec (cf.liftMor_cocart (F.obj i) (α.app i) (objFn j)
          (E.comp (cf.liftMor (F.obj j) (α.app j)) (F.map f))
          (homCast (hproj i).symm (hproj j).symm (G_base.map f)) (hcomp_aux F α f))).1
      have hmor_nat : ∀ {i j : I.Obj} (f : I.Hom i j),
          E.comp (morFn f) (cf.liftMor (F.obj i) (α.app i)) =
            E.comp (cf.liftMor (F.obj j) (α.app j)) (F.map f) :=
        fun {i j} f => (Classical.choose_spec (cf.liftMor_cocart (F.obj i) (α.app i) (objFn j)
          (E.comp (cf.liftMor (F.obj j) (α.app j)) (F.map f))
          (homCast (hproj i).symm (hproj j).symm (G_base.map f)) (hcomp_aux F α f))).2.1
      { obj := objFn
        map := morFn
        map_id := fun i => by
          apply cocart_unique (cf.liftMor_cocart (F.obj i) (α.app i))
          · rw [hmor_proj, G_base.map_id, homCast_id, p.map_id]
          · rw [hmor_nat, F.map_id, E.comp_id, E.id_comp]
        map_comp := fun {i j k} g f => by
          apply cocart_unique (cf.liftMor_cocart (F.obj i) (α.app i))
          · rw [hmor_proj, p.map_comp, hmor_proj, hmor_proj, homCast_comp, G_base.map_comp]
          · rw [hmor_nat, E.assoc, hmor_nat, ← E.assoc, hmor_nat, E.assoc, F.map_comp] }
  have hliftObj_proj : ∀ (F : Functor I E) {G_base : Functor I C}
      (α : NatTrans (Functor.comp p F) G_base),
      Functor.comp p (liftObjAux F α) = G_base := by
    intro F G_base α
    cases G_base with | mk gobj gmap gmid gmcomp =>
    have hobj : (fun i => p.obj (cf.liftObj (F.obj i) (α.app i))) = gobj := by
      funext i; exact cf.liftObj_proj (F.obj i) (α.app i)
    have hfun : ∀ (o₁ o₂ : I.Obj → C.Obj) (ho : o₁ = o₂)
        (m₁ : {X Y : I.Obj} → I.Hom X Y → C.Hom (o₁ X) (o₁ Y))
        (m₂ : {X Y : I.Obj} → I.Hom X Y → C.Hom (o₂ X) (o₂ Y))
        (mi₁ mi₂ mc₁ mc₂),
        (∀ {X Y} (f : I.Hom X Y), m₁ f = homCast (congrFun ho X).symm (congrFun ho Y).symm (m₂ f)) →
        (⟨o₁, m₁, mi₁, mc₁⟩ : Functor I C) = ⟨o₂, m₂, mi₂, mc₂⟩ := by
      intro o₁ o₂ ho m₁ m₂ mi₁ mi₂ mc₁ mc₂ hm
      subst ho; congr 1; funext X Y f; exact hm f
    apply hfun _ _ hobj
    intro X Y f
    exact (Classical.choose_spec (cf.liftMor_cocart (F.obj X) (α.app X)
      (cf.liftObj (F.obj Y) (α.app Y))
      (E.comp (cf.liftMor (F.obj Y) (α.app Y)) (F.map f))
      (homCast (cf.liftObj_proj (F.obj X) (α.app X)).symm (cf.liftObj_proj (F.obj Y) (α.app Y)).symm
        (gmap f))
      (hcomp_aux F α f))).1
  let liftMorAux : (F : Functor I E) → {G_base : Functor I C} →
      (α : NatTrans (Functor.comp p F) G_base) → NatTrans F (liftObjAux F α) :=
    fun F {G_base} α =>
      { app := fun i => cf.liftMor (F.obj i) (α.app i)
        naturality := fun {X Y} f =>
          (Classical.choose_spec (cf.liftMor_cocart (F.obj X) (α.app X)
            (cf.liftObj (F.obj Y) (α.app Y))
            (E.comp (cf.liftMor (F.obj Y) (α.app Y)) (F.map f))
            (homCast (cf.liftObj_proj (F.obj X) (α.app X)).symm
              (cf.liftObj_proj (F.obj Y) (α.app Y)).symm (G_base.map f))
            (hcomp_aux F α f))).2.1 }
  have hcomp_cocart : ∀ {F G : Functor I E} (β : NatTrans F G),
      (∀ i, IsCocartesian p (β.app i)) → IsCocartesian (postcompFun I p) β := by
    intro F G β hβ H v h hcomp
    have hcomp_i : ∀ i, C.comp (h.app i) (p.map (β.app i)) = p.map (v.app i) := fun i =>
      congrArg (fun τ : NatTrans _ _ => τ.app i) hcomp
    let w_app : (i : I.Obj) → E.Hom (G.obj i) (H.obj i) :=
      fun i => Classical.choose (hβ i (H.obj i) (v.app i) (h.app i) (hcomp_i i))
    have hw_p : ∀ i, p.map (w_app i) = h.app i :=
      fun i => (Classical.choose_spec (hβ i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).1
    have hw_c : ∀ i, E.comp (w_app i) (β.app i) = v.app i :=
      fun i => (Classical.choose_spec (hβ i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).2.1
    let w : NatTrans G H :=
      { app := w_app
        naturality := fun {i j} f => by
          apply cocart_unique (hβ i)
          · rw [p.map_comp, p.map_comp, hw_p i, hw_p j]
            exact h.naturality f
          · rw [E.assoc, hw_c i, E.assoc, β.naturality f, ← E.assoc, hw_c j]
            exact v.naturality f }
    refine ⟨w, natTrans_ext hw_p, natTrans_ext hw_c, fun w' hw'p hw'c => natTrans_ext fun i => ?_⟩
    exact (Classical.choose_spec (hβ i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).2.2
      (w'.app i) (congrArg (fun τ : NatTrans _ _ => τ.app i) hw'p)
      (congrArg (fun τ : NatTrans _ _ => τ.app i) hw'c)
  refine
    { liftObj := liftObjAux
      liftObj_proj := hliftObj_proj
      liftMor := liftMorAux
      liftMor_proj := fun F {G_base} α => ?_
      liftMor_cocart := fun F {G_base} α => hcomp_cocart (liftMorAux F α) (fun i => cf.liftMor_cocart (F.obj i) (α.app i)) }
  have hcast_app : ∀ (A B : Functor I C) (hAB : A = B) (τ : NatTrans (Functor.comp p F) A) (i : I.Obj),
      (homCast (C := funCat I C) rfl hAB τ).app i =
        homCast rfl (congrArg (fun K : Functor I C => K.obj i) hAB) (τ.app i) := by
    intro A B hAB τ i; subst hAB; rfl
  apply natTrans_ext
  intro i
  erw [hcast_app _ _ (hliftObj_proj F α) _ i]
  exact cf.liftMor_proj (F.obj i) (α.app i)

private lemma part2 (I E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p) :
    CocartFib (postcompFun I p) ∧
    ∀ (F G : (funCat I E).Obj) (α : (funCat I E).Hom F G),
      IsCocartesian (postcompFun I p) α ↔ ∀ i : I.Obj, IsCocartesian p (α.app i) := by
  let cfP := clovenPostcomp I p cf
  refine ⟨fun F G_base α => ⟨cfP.liftObj F α, cfP.liftObj_proj F α, cfP.liftMor F α,
    cfP.liftMor_proj F α, cfP.liftMor_cocart F α⟩, fun F G α => ⟨?_, ?_⟩⟩
  · -- (→): compare α with the cloven cocartesian lift u of p_* α
    intro hα i
    let u := cfP.liftMor F ((postcompFun I p).map α)
    have hu_cocart := cfP.liftMor_cocart F ((postcompFun I p).map α)
    have hproj : (postcompFun I p).obj (cfP.liftObj F ((postcompFun I p).map α)) = (postcompFun I p).obj G :=
      cfP.liftObj_proj F ((postcompFun I p).map α)
    have hu_p : homCast (C := funCat I C) rfl hproj ((postcompFun I p).map u) = (postcompFun I p).map α :=
      cfP.liftMor_proj F ((postcompFun I p).map α)
    let id1 : (funCat I C).Hom ((postcompFun I p).obj (cfP.liftObj F ((postcompFun I p).map α)))
        ((postcompFun I p).obj G) :=
      homCast (C := funCat I C) hproj.symm rfl ((funCat I C).id ((postcompFun I p).obj G))
    let id2 : (funCat I C).Hom ((postcompFun I p).obj G)
        ((postcompFun I p).obj (cfP.liftObj F ((postcompFun I p).map α))) :=
      homCast (C := funCat I C) rfl hproj.symm ((funCat I C).id ((postcompFun I p).obj G))
    have hcomp1 : (funCat I C).comp id1 ((postcompFun I p).map u) = (postcompFun I p).map α := by
      have h1 : (postcompFun I p).map u = homCast (C := funCat I C) rfl hproj.symm ((postcompFun I p).map α) :=
        (homCast_eq_iff (C := funCat I C) rfl hproj _ _).mp hu_p
      rw [h1]
      dsimp only [id1]
      rw [homCast_comp, homCast_rfl, (funCat I C).id_comp]
    have hcomp2 : (funCat I C).comp id2 ((postcompFun I p).map α) = (postcompFun I p).map u := by
      have h1 : (postcompFun I p).map u = homCast (C := funCat I C) rfl hproj.symm ((postcompFun I p).map α) :=
        (homCast_eq_iff (C := funCat I C) rfl hproj _ _).mp hu_p
      rw [h1]
      dsimp only [id2]
      exact (by intro X Y (h : Y = X) m; subst h; exact (funCat I C).id_comp m
        : ∀ (X Y : (funCat I C).Obj) (h : Y = X) (m : (funCat I C).Hom ((postcompFun I p).obj F) Y),
          (funCat I C).comp (homCast (C := funCat I C) rfl h ((funCat I C).id Y)) m = homCast (C := funCat I C) rfl h m)
        _ _ hproj.symm ((postcompFun I p).map α)
    rcases hu_cocart G α id1 hcomp1 with ⟨e, hep, hec, _⟩
    rcases hα (cfP.liftObj F ((postcompFun I p).map α)) u id2 hcomp2 with ⟨eInv, heIp, heIc, _⟩
    have hee1 : (funCat I E).comp eInv e = (funCat I E).id _ := by
      apply cocart_unique hu_cocart
      · rw [(postcompFun I p).map_comp, heIp, hep, (postcompFun I p).map_id]
        dsimp only [id1, id2]
        rw [homCast_comp, (funCat I C).id_comp, homCast_id]
      · rw [(funCat I E).assoc, hec, heIc, (funCat I E).id_comp]
    have hee2 : (funCat I E).comp e eInv = (funCat I E).id G := by
      apply cocart_unique hα
      · rw [(postcompFun I p).map_comp, hep, heIp, (postcompFun I p).map_id]
        dsimp only [id1, id2]
        rw [homCast_comp, (funCat I C).id_comp, homCast_rfl]
      · rw [(funCat I E).assoc, heIc, hec, (funCat I E).id_comp]
    have hα_i : α.app i = E.comp (e.app i) (u.app i) := (congrArg (fun τ : NatTrans _ _ => τ.app i) hec).symm
    rw [hα_i]
    exact cocart_comp_iso (cf.liftMor_cocart (F.obj i) (p.map (α.app i)))
      (e.app i) (eInv.app i)
      (congrArg (fun τ : NatTrans _ _ => τ.app i) hee1)
      (congrArg (fun τ : NatTrans _ _ => τ.app i) hee2)
  · -- (←): componentwise cocartesian implies cocartesian in Fun(I, E)
    intro hα H v h hcomp
    have hcomp_i : ∀ i, C.comp (h.app i) (p.map (α.app i)) = p.map (v.app i) := fun i =>
      congrArg (fun τ : NatTrans _ _ => τ.app i) hcomp
    let w_app : (i : I.Obj) → E.Hom (G.obj i) (H.obj i) :=
      fun i => Classical.choose (hα i (H.obj i) (v.app i) (h.app i) (hcomp_i i))
    have hw_p : ∀ i, p.map (w_app i) = h.app i :=
      fun i => (Classical.choose_spec (hα i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).1
    have hw_c : ∀ i, E.comp (w_app i) (α.app i) = v.app i :=
      fun i => (Classical.choose_spec (hα i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).2.1
    let w : NatTrans G H :=
      { app := w_app
        naturality := fun {i j} f => by
          apply cocart_unique (hα i)
          · rw [p.map_comp, p.map_comp, hw_p i, hw_p j]; exact h.naturality f
          · rw [E.assoc, hw_c i, E.assoc, α.naturality f, ← E.assoc, hw_c j]; exact v.naturality f }
    refine ⟨w, natTrans_ext hw_p, natTrans_ext hw_c, fun w' hw'p hw'c => natTrans_ext fun i => ?_⟩
    exact (Classical.choose_spec (hα i (H.obj i) (v.app i) (h.app i) (hcomp_i i))).2.2
      (w'.app i) (congrArg (fun τ : NatTrans _ _ => τ.app i) hw'p)
      (congrArg (fun τ : NatTrans _ _ => τ.app i) hw'c)

/-! ### Section 4: Part (3a) — Nerve of a Cocartesian Fibration is `IsInfCocartFib` -/

/-- A simplicial map `Δⁿ → X` is uniquely determined by the image of `id_[n]`. -/
private def yonedaSimp {X : SimpSet} {n : Nat} (σ : X.obj n) : SimpMap (stdSimplex n) X where
  app := fun _ φ => X.map φ σ
  nat := fun _ _ => X.map_comp _ _ σ

/-- Constant map `[0] → [n]` picking vertex `i`. -/
private def vertOf {n : Nat} (i : Fin (n + 1)) : SimpHom 0 n where
  fn := fun _ => i
  mono := fun _ _ _ => Nat.le_refl _

/-- Edge map `[1] → [n]` picking `i ≤ j`. -/
private def edgeOf {n : Nat} (i j : Fin (n + 1)) (hij : i ≤ j) : SimpHom 1 n where
  fn := fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j
  mono := fun a b hab => by
    match a, b, hab with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact Nat.le_refl _
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hij
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)

/-- Triangle map `[2] → [n]` picking `i ≤ j ≤ l`. -/
private def triOf {n : Nat} (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l) : SimpHom 2 n where
  fn := fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => l
  mono := fun a b hab => by
    match a, b, hab with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact Nat.le_refl _
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hij
    | ⟨0, _⟩, ⟨2, _⟩, _ => exact Nat.le_trans hij hjl
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨2, _⟩, _ => exact hjl
    | ⟨2, _⟩, ⟨2, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨2, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨2, _⟩, ⟨1, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)

/-- For `n ≥ 2` and any `k : Fin (n + 1)`, every vertex `i` lies in `Λⁿ_k`. -/
private def vertInHorn {n : Nat} (hn : 2 ≤ n) (k i : Fin (n + 1)) : (horn n k).obj 0 :=
  ⟨vertOf i, by
    -- Pick a vertex j ≠ k and j ≠ i (possible since n + 1 ≥ 3)
    by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ k ∧ (⟨0, by omega⟩ : Fin (n + 1)) ≠ i
    · exact ⟨⟨0, by omega⟩, h0.1, fun _ h => h0.2 h.symm⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ k ∧ (⟨1, by omega⟩ : Fin (n + 1)) ≠ i
      · exact ⟨⟨1, by omega⟩, h1.1, fun _ h => h1.2 h.symm⟩
      · refine ⟨⟨2, by omega⟩, ?_, fun _ h => ?_⟩
        · intro hk
          have h0' : k.1 = 0 ∨ i.1 = 0 := by
            by_cases h : k.1 = 0; · exact Or.inl h
            · right; apply Classical.byContradiction; intro hi
              exact h0 ⟨fun h' => h (congrArg Fin.val h').symm, fun h' => hi (congrArg Fin.val h').symm⟩
          have h1' : k.1 = 1 ∨ i.1 = 1 := by
            by_cases h : k.1 = 1; · exact Or.inl h
            · right; apply Classical.byContradiction; intro hi
              exact h1 ⟨fun h' => h (congrArg Fin.val h').symm, fun h' => hi (congrArg Fin.val h').symm⟩
          have hk2 : k.1 = 2 := (congrArg Fin.val hk).symm
          omega
        · have h0' : k.1 = 0 ∨ i.1 = 0 := by
            by_cases h' : k.1 = 0; · exact Or.inl h'
            · right; apply Classical.byContradiction; intro hi
              exact h0 ⟨fun h'' => h' (congrArg Fin.val h'').symm, fun h'' => hi (congrArg Fin.val h'').symm⟩
          have h1' : k.1 = 1 ∨ i.1 = 1 := by
            by_cases h' : k.1 = 1; · exact Or.inl h'
            · right; apply Classical.byContradiction; intro hi
              exact h1 ⟨fun h'' => h' (congrArg Fin.val h'').symm, fun h'' => hi (congrArg Fin.val h'').symm⟩
          have hi2 : i.1 = 2 := congrArg Fin.val h
          omega⟩

/-- For `n ≥ 3` and any `k : Fin (n + 1)`, every edge `i ≤ j` lies in `Λⁿ_k`. -/
private def edgeInHorn3 {n : Nat} (hn : 3 ≤ n) (k i j : Fin (n + 1)) (hij : i ≤ j) : (horn n k).obj 1 :=
  ⟨edgeOf i j hij, by
    -- Among {0, 1, 2, 3}, at least one is distinct from k, i, j!
    have hex : ∃ m : Fin (n + 1), m ≠ k ∧ m ≠ i ∧ m ≠ j := by
      by_cases h0 : k.1 ≠ 0 ∧ i.1 ≠ 0 ∧ j.1 ≠ 0
      · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h).symm,
          fun h => h0.2.1 (congrArg Fin.val h).symm, fun h => h0.2.2 (congrArg Fin.val h).symm⟩
      · by_cases h1 : k.1 ≠ 1 ∧ i.1 ≠ 1 ∧ j.1 ≠ 1
        · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h).symm,
            fun h => h1.2.1 (congrArg Fin.val h).symm, fun h => h1.2.2 (congrArg Fin.val h).symm⟩
        · by_cases h2 : k.1 ≠ 2 ∧ i.1 ≠ 2 ∧ j.1 ≠ 2
          · exact ⟨⟨2, by omega⟩, fun h => h2.1 (congrArg Fin.val h).symm,
              fun h => h2.2.1 (congrArg Fin.val h).symm, fun h => h2.2.2 (congrArg Fin.val h).symm⟩
          · refine ⟨⟨3, by omega⟩, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
    rcases hex with ⟨m, hmk, hmi, hmj⟩
    refine ⟨m, hmk, fun a ha => ?_⟩
    match a with
    | ⟨0, _⟩ => exact hmi ha.symm
    | ⟨1, _⟩ => exact hmj ha.symm⟩

/-- Every functor `p : E → C` induces an inner fibration on nerves `N(p) : N(E) → N(C)`. -/
private lemma nerveMap_isInnerFib {E C : Cat} (p : Functor E C) : IsInnerFib (nerveMap p) := by
  intro n k hk0 hkn f g hfg
  have hn2 : 2 ≤ n := by omega
  -- Object at vertex i from f
  let objAt (i : Fin (n + 1)) : E.Obj := (f.app 0 (vertInHorn hn2 k i)).obj ⟨0, by decide⟩
  -- For any σ ∈ (horn n k).obj m and a : Fin (m+1), (f.app m σ).obj a = objAt (σ.1.fn a)
  have hf_obj : ∀ {m : Nat} (σ : (horn n k).obj m) (a : Fin (m + 1)),
      (f.app m σ).obj a = objAt (σ.1.fn a) := by
    intro m σ a
    have hnat := f.nat (vertOf a) σ
    have h1 : ((horn n k).map (vertOf a) σ) = vertInHorn hn2 k (σ.1.fn a) := by
      apply Subtype.ext; cases σ; rfl
    rw [h1] at hnat
    exact (congrArg (fun τ : NerveSimplex E 0 => τ.obj ⟨0, by decide⟩) hnat).symm
  -- Helper: if an edge (i ≤ j) is in Λⁿ_k (witnessed by σ), extract its morphism objAt i → objAt j
  let morFromHorn {i j : Fin (n + 1)} (hij : i ≤ j) (σ : (horn n k).obj 1) (hσ : σ.1 = edgeOf i j hij) :
      E.Hom (objAt i) (objAt j) :=
    homCast
      ((hf_obj σ ⟨0, by decide⟩).trans (by rw [hσ]; rfl))
      ((hf_obj σ ⟨1, by decide⟩).trans (by rw [hσ]; rfl))
      ((f.app 1 σ).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  -- Spine edge (i → i+1) ALWAYS lies in Λⁿ_k for 0 < k < n!
  have hspine_in : ∀ (i : Nat) (hi : i + 1 ≤ n),
      ∃ σ : (horn n k).obj 1, σ.1 = edgeOf ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ i) := by
    intro i hi
    by_cases h0 : k.1 ≠ 0 ∧ i ≠ 0
    · refine ⟨⟨edgeOf ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ i), ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h).symm, fun a ha => ?_⟩⟩, rfl⟩
      match a with | ⟨0, _⟩ => exact h0.2 (congrArg Fin.val ha) | ⟨1, _⟩ => have := congrArg Fin.val ha; dsimp [edgeOf] at this; omega
    · refine ⟨⟨edgeOf ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ i), ⟨⟨n, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, fun a ha => ?_⟩⟩, rfl⟩
      match a with
      | ⟨0, _⟩ => have := congrArg Fin.val ha; dsimp [edgeOf] at this; omega
      | ⟨1, _⟩ => have := congrArg Fin.val ha; dsimp [edgeOf] at this; omega
  -- Define morphism i → j by composing spine edges!
  let spineMor : ∀ (i j : Nat) (hij : i ≤ j) (hj : j ≤ n),
      E.Hom (objAt ⟨i, by omega⟩) (objAt ⟨j, by omega⟩) := fun i j => by
    induction j with
    | zero =>
      intro hij _
      have hi0 : i = 0 := by omega
      subst hi0
      exact E.id (objAt ⟨0, by omega⟩)
    | succ m ih =>
      intro hij hm
      by_cases h : i = m + 1
      · subst h; exact E.id (objAt ⟨m + 1, by omega⟩)
      · exact E.comp
          (morFromHorn (Nat.le_succ m) (Classical.choose (hspine_in m hm)) (Classical.choose_spec (hspine_in m hm)))
          (ih (by omega) (by omega))
  have hspine_id : ∀ (i : Nat) (hi : i ≤ n), spineMor i i (Nat.le_refl i) hi = E.id (objAt ⟨i, by omega⟩) := by
    intro i hi
    cases i with
    | zero => rfl
    | succ m => exact dif_pos rfl
  have hspine_succ : ∀ (i m : Nat) (him : i ≤ m) (hm : m + 1 ≤ n),
      spineMor i (m + 1) (Nat.le_succ_of_le him) hm =
        E.comp (morFromHorn (Nat.le_succ m) (Classical.choose (hspine_in m hm)) (Classical.choose_spec (hspine_in m hm)))
          (spineMor i m him (by omega)) := by
    intro i m him hm
    exact dif_neg (by omega : ¬ i = m + 1)
  have hspine_comp : ∀ (i j l : Nat) (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ n),
      E.comp (spineMor j l hjl hl) (spineMor i j hij (by omega)) = spineMor i l (Nat.le_trans hij hjl) hl := by
    intro i j l hij hjl hl
    induction l with
    | zero =>
      have hj0 : j = 0 := by omega
      have hi0 : i = 0 := by omega
      subst hj0; subst hi0
      exact E.id_comp _
    | succ m ih =>
      by_cases hjm : j = m + 1
      · subst hjm
        rw [hspine_id, E.id_comp]
      · have hjm' : j ≤ m := by omega
        rw [hspine_succ j m hjm' hl, hspine_succ i m (Nat.le_trans hij hjm') hl, E.assoc, ih hjm' (by omega)]
  -- Build the n-simplex σ₀ ∈ N(E)_n!
  let σ₀ : NerveSimplex E n :=
    { obj := objAt
      mor := fun i j hij => spineMor i.1 j.1 hij (by omega)
      mor_id := fun i => hspine_id i.1 (by omega)
      mor_comp := fun i j l hij hjl => hspine_comp i.1 j.1 l.1 hij hjl (by omega) }
  -- Key lemma: for ANY edge in Λⁿ_k, its f-morphism equals spineMor!
  have hedge_eq : ∀ {m : Nat} (σ : (horn n k).obj m) (a b : Fin (m + 1)) (hab : a ≤ b),
      homCast (hf_obj σ a) (hf_obj σ b) ((f.app m σ).mor a b hab) =
        σ₀.mor (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) := by
    intro m σ a b hab
    -- Reduce to proving for each spine step (i → i+1) that f on ANY horn-edge equals morFromHorn!
    -- Wait: for any 1-simplex τ in Λⁿ_k with τ.1 = edgeOf i j hij, we prove by induction on j - i!
    -- Even better: first show that any two horn-simplices with the same edgeOf i j give the same morphism:
    have h1_agree : ∀ {i j : Fin (n + 1)} (hij : i ≤ j) (τ₁ τ₂ : (horn n k).obj 1)
        (h1 : τ₁.1 = edgeOf i j hij) (h2 : τ₂.1 = edgeOf i j hij),
        morFromHorn hij τ₁ h1 = morFromHorn hij τ₂ h2 := by
      intro i j hij τ₁ τ₂ h1 h2
      have hτ : τ₁ = τ₂ := Subtype.ext (h1.trans h2.symm)
      subst hτ; rfl
    -- Pull back σ along edgeOf a b hab to get τ : (horn n k).obj 1
    let τ : (horn n k).obj 1 := (horn n k).map (edgeOf a b hab) σ
    have hτ_eq : τ.1 = edgeOf (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) := by
      cases σ; dsimp only [τ, horn, simplexCat, edgeOf]; congr 1; funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hnat := f.nat (edgeOf a b hab) σ
    -- Now prove by induction on d = (σ.1.fn b).1 - (σ.1.fn a).1 that morFromHorn _ τ hτ_eq = σ₀.mor ...
    suffices hgen : ∀ (d : Nat) (i j : Fin (n + 1)) (hij : i ≤ j) (hd : j.1 - i.1 = d)
        (τ : (horn n k).obj 1) (hτ : τ.1 = edgeOf i j hij),
        morFromHorn hij τ hτ = σ₀.mor i j hij by
      have hpull : homCast (hf_obj σ a) (hf_obj σ b) ((f.app m σ).mor a b hab) =
          morFromHorn (σ.1.mono a b hab) τ hτ_eq := by
        dsimp only [morFromHorn]
        have hstep : ∀ (x y : NerveSimplex E 1) (hxy : x = y)
            (h0 : x.obj ⟨0, by decide⟩ = objAt (σ.1.fn a))
            (h1 : x.obj ⟨1, by decide⟩ = objAt (σ.1.fn b))
            (h0' : y.obj ⟨0, by decide⟩ = objAt (σ.1.fn a))
            (h1' : y.obj ⟨1, by decide⟩ = objAt (σ.1.fn b)),
            homCast h0 h1 (x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
            homCast h0' h1' (y.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
          intro x y hxy _ _ _ _; subst hxy; rfl
        exact hstep ((nerve E).map (edgeOf a b hab) (f.app m σ)) (f.app 1 τ) hnat.symm _ _ _ _
      exact hpull.trans (hgen _ _ _ _ rfl τ hτ_eq)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hij hd τ hτ
      by_cases hd0 : d = 0
      · subst hd0
        have hij_eq : i = j := Fin.ext (by have := Fin.le_def.mp hij; omega)
        subst hij_eq
        dsimp only [σ₀]
        erw [hspine_id i.1 (by omega)]
        let v0 : SimpHom 1 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl _⟩
        have hτv : τ = (horn n k).map v0 (vertInHorn hn2 k i) := by
          apply Subtype.ext; rw [hτ]; dsimp only [horn, simplexCat, vertInHorn, vertOf, edgeOf, v0]
          congr 1; funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hnatv := f.nat v0 (vertInHorn hn2 k i)
        dsimp only [morFromHorn]
        have hstep : ∀ (x y : NerveSimplex E 1) (hxy : x = y)
            (h0 : x.obj ⟨0, by decide⟩ = objAt i) (h1 : x.obj ⟨1, by decide⟩ = objAt i),
            x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = homCast h0.symm h1.symm (E.id (objAt i)) →
            homCast h0 h1 (x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (objAt i) := by
          intro x _ _ h0 h1 hx; rw [hx, homCast_trans, homCast_rfl]
        refine hstep (f.app 1 τ) ((nerve E).map v0 (f.app 0 (vertInHorn hn2 k i))) (by rw [hτv, hnatv]) _ _ ?_
        have heq : f.app 1 τ = (nerve E).map v0 (f.app 0 (vertInHorn hn2 k i)) := by rw [hτv, hnatv]
        have hmor_id := (f.app 0 (vertInHorn hn2 k i)).mor_id ⟨0, by decide⟩
        have hstep2 : ∀ (x y : NerveSimplex E 1) (hxy : x = y)
            (h0 : x.obj ⟨0, by decide⟩ = objAt i) (h1 : x.obj ⟨1, by decide⟩ = objAt i)
            (h0' : y.obj ⟨0, by decide⟩ = objAt i) (h1' : y.obj ⟨1, by decide⟩ = objAt i),
            y.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = homCast h0'.symm h1'.symm (E.id (objAt i)) →
            x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = homCast h0.symm h1.symm (E.id (objAt i)) := by
          intro x y hxy _ _ _ _ hy; subst hxy; exact hy
        exact hstep2 _ _ heq
          ((hf_obj τ ⟨0, by decide⟩).trans (by rw [hτ]; rfl))
          ((hf_obj τ ⟨1, by decide⟩).trans (by rw [hτ]; rfl)) rfl rfl hmor_id
      · by_cases hd1 : d = 1
        · subst hd1
          have hi1 : i.1 + 1 ≤ n := by have := j.isLt; omega
          have hj_eq : j = ⟨i.1 + 1, Nat.lt_succ_of_le hi1⟩ := Fin.ext (by have := Fin.le_def.mp hij; dsimp; omega)
          subst hj_eq
          dsimp only [σ₀]
          erw [hspine_succ i.1 i.1 (Nat.le_refl _) hi1, hspine_id i.1 (by omega), E.comp_id]
          exact h1_agree _ τ (Classical.choose (hspine_in i.1 hi1)) hτ (Classical.choose_spec (hspine_in i.1 hi1))
        · have hn3 : 3 ≤ n := by
            rcases τ.2 with ⟨v, hvk, hv⟩
            have hv0 : v ≠ i := fun h => hv ⟨0, by decide⟩ (by rw [hτ]; exact h.symm)
            have hv1 : v ≠ j := fun h => hv ⟨1, by decide⟩ (by rw [hτ]; exact h.symm)
            have := Fin.le_def.mp hij
            omega
          have hmid : ∃ (mid : Fin (n + 1)) (him : i ≤ mid) (hmj : mid ≤ j),
              i.1 < mid.1 ∧ mid.1 < j.1 ∧
              ∃ (tri : (horn n k).obj 2), tri.1 = triOf i mid j him hmj := by
            let m₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
            have him1 : i ≤ m₁ := Nat.le_succ i.1
            have hm1j : m₁ ≤ j := Fin.le_def.mpr (by have := Fin.le_def.mp hij; dsimp only [m₁]; omega)
            by_cases h1 : ∃ v : Fin (n + 1), v ≠ k ∧ v ≠ i ∧ v ≠ m₁ ∧ v ≠ j
            · rcases h1 with ⟨v, hvk, hvi, hvm, hvj⟩
              refine ⟨m₁, him1, hm1j, by dsimp only [m₁]; omega, by have := Fin.le_def.mp hij; dsimp only [m₁]; omega,
                ⟨triOf i m₁ j him1 hm1j, v, hvk, fun a ha => ?_⟩, rfl⟩
              match a with | ⟨0, _⟩ => exact hvi ha.symm | ⟨1, _⟩ => exact hvm ha.symm | ⟨2, _⟩ => exact hvj ha.symm
            · have hki : i.1 < k.1 ∧ k.1 < j.1 := by
                have hle := Fin.le_def.mp hij
                apply Classical.byContradiction; intro hnot
                have h4 : ∀ v : Fin (n + 1), v = k ∨ v = i ∨ v = m₁ ∨ v = j := fun v => by
                  apply Classical.byContradiction; intro hv
                  exact h1 ⟨v, fun h => hv (Or.inl h), fun h => hv (Or.inr (Or.inl h)),
                    fun h => hv (Or.inr (Or.inr (Or.inl h))), fun h => hv (Or.inr (Or.inr (Or.inr h)))⟩
                have h0' := h4 ⟨0, by omega⟩; have h2' := h4 ⟨2, by omega⟩; have hn' := h4 ⟨n, by omega⟩
                rcases h0' with h | h | h | h <;> rcases h2' with h'' | h'' | h'' | h'' <;> rcases hn' with h' | h' | h' | h' <;>
                  (have := congrArg Fin.val h; have := congrArg Fin.val h''; have := congrArg Fin.val h'; dsimp only [m₁] at *; omega)
              have himk : i ≤ k := Nat.le_of_lt hki.1
              have hmkj : k ≤ j := Nat.le_of_lt hki.2
              have hm1_ne_k : m₁ ≠ k := by
                intro h
                have hv := congrArg Fin.val h; dsimp only [m₁] at hv
                have h4 : ∀ v : Fin (n + 1), v = k ∨ v = i ∨ v = m₁ ∨ v = j := fun v => by
                  apply Classical.byContradiction; intro hv'
                  exact h1 ⟨v, fun h' => hv' (Or.inl h'), fun h' => hv' (Or.inr (Or.inl h')),
                    fun h' => hv' (Or.inr (Or.inr (Or.inl h'))), fun h' => hv' (Or.inr (Or.inr (Or.inr h')))⟩
                have h0' := h4 ⟨0, by omega⟩; have h2' := h4 ⟨2, by omega⟩; have hn' := h4 ⟨n, by omega⟩
                rcases h0' with h | h | h | h <;> rcases h2' with h'' | h'' | h'' | h'' <;> rcases hn' with h' | h' | h' | h' <;>
                  (have := congrArg Fin.val h; have := congrArg Fin.val h''; have := congrArg Fin.val h'; dsimp only [m₁] at *; omega)
              refine ⟨k, himk, hmkj, hki.1, hki.2, ⟨triOf i k j himk hmkj, m₁, hm1_ne_k, fun a ha => ?_⟩, rfl⟩
              match a with
              | ⟨0, _⟩ => have := congrArg Fin.val ha; dsimp only [triOf, m₁] at this; omega
              | ⟨1, _⟩ => exact hm1_ne_k ha.symm
              | ⟨2, _⟩ => have := congrArg Fin.val ha; dsimp only [triOf, m₁] at this; omega
          rcases hmid with ⟨mid, him, hmj, hlt1, hlt2, tri, htri⟩
          let τ01 : (horn n k).obj 1 := (horn n k).map (edgeOf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tri
          let τ12 : (horn n k).obj 1 := (horn n k).map (edgeOf ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tri
          let τ02 : (horn n k).obj 1 := (horn n k).map (edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tri
          have hτ01 : τ01.1 = edgeOf i mid him := by
            apply simpHom_ext; intro a; match a with
            | ⟨0, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨0, by decide⟩) htri
            | ⟨1, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨1, by decide⟩) htri
          have hτ12 : τ12.1 = edgeOf mid j hmj := by
            apply simpHom_ext; intro a; match a with
            | ⟨0, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨1, by decide⟩) htri
            | ⟨1, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨2, by decide⟩) htri
          have hτ02 : τ02.1 = edgeOf i j hij := by
            apply simpHom_ext; intro a; match a with
            | ⟨0, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨0, by decide⟩) htri
            | ⟨1, _⟩ => exact congrArg (fun φ : SimpHom 2 n => φ.fn ⟨2, by decide⟩) htri
          have hcomp_tri : morFromHorn hij τ02 hτ02 =
              E.comp (morFromHorn hmj τ12 hτ12) (morFromHorn him τ01 hτ01) := by
            have h01 := f.nat (edgeOf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tri
            have h12 := f.nat (edgeOf ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tri
            have h02 := f.nat (edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tri
            have hmc := (f.app 2 tri).mor_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
            have hcast_eq : ∀ (x y : NerveSimplex E 1) (hxy : x = y)
                (a b : E.Obj) (h0 : x.obj ⟨0, by decide⟩ = a) (h1 : x.obj ⟨1, by decide⟩ = b)
                (h0' : y.obj ⟨0, by decide⟩ = a) (h1' : y.obj ⟨1, by decide⟩ = b),
                homCast h0 h1 (x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
                homCast h0' h1' (y.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
              intro x y hxy _ _ _ _ _ _; subst hxy; rfl
            have e01 := hcast_eq (f.app 1 τ01) ((nerve E).map _ (f.app 2 tri)) h01 (objAt i) (objAt mid)
              ((hf_obj τ01 ⟨0, by decide⟩).trans (by rw [hτ01]; rfl))
              ((hf_obj τ01 ⟨1, by decide⟩).trans (by rw [hτ01]; rfl))
              ((hf_obj tri ⟨0, by decide⟩).trans (by rw [htri]; rfl))
              ((hf_obj tri ⟨1, by decide⟩).trans (by rw [htri]; rfl))
            have e12 := hcast_eq (f.app 1 τ12) ((nerve E).map _ (f.app 2 tri)) h12 (objAt mid) (objAt j)
              ((hf_obj τ12 ⟨0, by decide⟩).trans (by rw [hτ12]; rfl))
              ((hf_obj τ12 ⟨1, by decide⟩).trans (by rw [hτ12]; rfl))
              ((hf_obj tri ⟨1, by decide⟩).trans (by rw [htri]; rfl))
              ((hf_obj tri ⟨2, by decide⟩).trans (by rw [htri]; rfl))
            have e02 := hcast_eq (f.app 1 τ02) ((nerve E).map _ (f.app 2 tri)) h02 (objAt i) (objAt j)
              ((hf_obj τ02 ⟨0, by decide⟩).trans (by rw [hτ02]; rfl))
              ((hf_obj τ02 ⟨1, by decide⟩).trans (by rw [hτ02]; rfl))
              ((hf_obj tri ⟨0, by decide⟩).trans (by rw [htri]; rfl))
              ((hf_obj tri ⟨2, by decide⟩).trans (by rw [htri]; rfl))
            dsimp only [morFromHorn]
            rw [e02, e12, e01]; erw [homCast_comp, hmc]; rfl
          rw [h1_agree hij τ τ02 hτ hτ02, hcomp_tri,
              ih (mid.1 - i.1) (by omega) i mid him rfl τ01 hτ01,
              ih (j.1 - mid.1) (by omega) mid j hmj rfl τ12 hτ12,
              σ₀.mor_comp i mid j him hmj]
          rfl
  -- Now yonedaSimp σ₀ lifts both f and g!
  refine ⟨yonedaSimp σ₀, ?_, ?_⟩
  · apply simpMap_ext; intro m σ
    refine nerveSimplex_ext ?_ ?_
    · funext a; dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve, σ₀]; exact (hf_obj σ a).symm
    · intro a b hab
      dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve]
      exact (homCast_eq_iff _ _ _ _).mpr (hedge_eq σ a b hab).symm
  · apply simpMap_ext; intro m φ
    have hg_eq : ∀ (x : Fin (n + 1)), p.obj (objAt x) = (g.app n (simplexCat.id n)).obj x := by
      intro x
      have h1 := congrArg (fun τ : SimpMap (horn n k) (nerve C) => (τ.app 0 (vertInHorn hn2 k x)).obj ⟨0, by decide⟩) hfg
      dsimp only [SimpMap.comp, nerveMap, hornIncl] at h1
      have hnat := g.nat (vertOf x) (simplexCat.id n)
      have h2 : (stdSimplex n).map (vertOf x) (simplexCat.id n) = vertOf x := rfl
      rw [h2] at hnat
      exact h1.trans (congrArg (fun τ : NerveSimplex C 0 => τ.obj ⟨0, by decide⟩) hnat)
    -- Show (nerveMap p).app n σ₀ = g.app n (simplexCat.id n)
    have htop : (nerveMap p).app n σ₀ = g.app n (simplexCat.id n) := by
      refine nerveSimplex_ext ?_ ?_
      · funext x; exact hg_eq x
      · intro i j hij
        -- Both sides are functors [n] → C, so it suffices to check on spine edges (by induction on j - i)!
        suffices hgen : ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a ≤ b) (hd : b.1 - a.1 = d),
            homCast (hg_eq a) (hg_eq b) (p.map (σ₀.mor a b hab)) = (g.app n (simplexCat.id n)).mor a b hab by
          exact hgen (j.1 - i.1) i j hij rfl
        intro d
        induction d with
        | zero =>
          intro a b hab hd
          have heq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
          subst heq
          rw [σ₀.mor_id, p.map_id, homCast_id, (g.app n (simplexCat.id n)).mor_id]
        | succ d' ih =>
          intro a b hab hd
          let m : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
          have ham : a ≤ m := Fin.le_def.mpr (by have := Fin.le_def.mp hab; dsimp only [m]; omega)
          have hmb : m ≤ b := Fin.le_def.mpr (by have := Fin.le_def.mp hab; dsimp only [m]; omega)
          erw [← σ₀.mor_comp a m b ham hmb, p.map_comp, ← homCast_comp (hg_eq a) (hg_eq m) (hg_eq b),
              ih a m ham (by dsimp only [m]; omega)]
          -- For the spine edge m → b (= m + 1), use hfg on Classical.choose (hspine_in m.1 _)!
          have hm_lt : m.1 + 1 ≤ n := by have := b.isLt; dsimp only [m]; omega
          have hb_eq : b = ⟨m.1 + 1, Nat.lt_succ_of_le hm_lt⟩ := Fin.ext (by have := Fin.le_def.mp hab; dsimp only [m]; omega)
          have hstep_mb : homCast (hg_eq m) (hg_eq b) (p.map (σ₀.mor m b hmb)) =
              (g.app n (simplexCat.id n)).mor m b hmb := by
            have hgen : ∀ (b' : Fin (n + 1)) (hmb' : m ≤ b'), b' = ⟨m.1 + 1, Nat.lt_succ_of_le hm_lt⟩ →
                homCast (hg_eq m) (hg_eq b') (p.map (σ₀.mor m b' hmb')) =
                (g.app n (simplexCat.id n)).mor m b' hmb' := by
              rintro _ hmb' rfl
              let σ_sp := Classical.choose (hspine_in m.1 hm_lt)
              have hσ_sp : σ_sp.1 = edgeOf m ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1) :=
                Classical.choose_spec (hspine_in m.1 hm_lt)
              have h1 := congrArg (fun τ : SimpMap _ _ => τ.app 1 σ_sp) hfg
              dsimp only [SimpMap.comp, nerveMap, hornIncl] at h1
              have hnat := g.nat σ_sp.1 (simplexCat.id n)
              have h2 : (stdSimplex n).map σ_sp.1 (simplexCat.id n) = σ_sp.1 := rfl
              rw [h2] at hnat
              rw [hnat] at h1
              have hedge := hedge_eq σ_sp ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
              have h3 : σ₀.mor m ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1) =
                  homCast ((hf_obj σ_sp ⟨0, by decide⟩).trans (by rw [hσ_sp]; rfl))
                          ((hf_obj σ_sp ⟨1, by decide⟩).trans (by rw [hσ_sp]; rfl))
                          ((f.app 1 σ_sp).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
                have hstep' : ∀ (a' b' : Fin (n + 1)) (ha : a' = m) (hb : b' = ⟨m.1 + 1, by omega⟩) (hab' : a' ≤ b'),
                    homCast (congrArg objAt ha) (congrArg objAt hb) (σ₀.mor a' b' hab') =
                      σ₀.mor m ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1) := by
                  intro a' b' ha hb _; subst ha; subst hb; rfl
                have ha0 : σ_sp.1.fn ⟨0, by decide⟩ = m := by rw [hσ_sp]; rfl
                have hb1 : σ_sp.1.fn ⟨1, by decide⟩ = ⟨m.1 + 1, by omega⟩ := by rw [hσ_sp]; rfl
                rw [← hstep' _ _ ha0 hb1 (σ_sp.1.mono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)), ← hedge, homCast_trans]
              erw [h3]
              have hp_cast : ∀ {X₁ X₂ Y₁ Y₂ : E.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (u : E.Hom X₁ Y₁),
                  p.map (homCast hX hY u) = homCast (congrArg p.obj hX) (congrArg p.obj hY) (p.map u) := by
                intro _ _ _ _ hX hY _; subst hX; subst hY; rfl
              erw [hp_cast, homCast_trans]
              have h1_mor : ∀ (x y : NerveSimplex C 1) (hxy : x = y)
                  (h0 : x.obj ⟨0, by decide⟩ = (g.app n (simplexCat.id n)).obj m)
                  (h1' : x.obj ⟨1, by decide⟩ = (g.app n (simplexCat.id n)).obj ⟨m.1 + 1, by omega⟩)
                  (h0' : y.obj ⟨0, by decide⟩ = (g.app n (simplexCat.id n)).obj m)
                  (h1'' : y.obj ⟨1, by decide⟩ = (g.app n (simplexCat.id n)).obj ⟨m.1 + 1, by omega⟩),
                  homCast h0 h1' (x.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
                  homCast h0' h1'' (y.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
                intro x y hxy _ _ _ _; subst hxy; rfl
              have ha0 : σ_sp.1.fn ⟨0, by decide⟩ = m := by rw [hσ_sp]; rfl
              have hb1 : σ_sp.1.fn ⟨1, by decide⟩ = ⟨m.1 + 1, by omega⟩ := by rw [hσ_sp]; rfl
              erw [h1_mor _ _ h1 _ _ (congrArg (g.app n (simplexCat.id n)).obj ha0) (congrArg (g.app n (simplexCat.id n)).obj hb1)]
              dsimp only [nerve]
              have hstep'' : ∀ (a' b' : Fin (n + 1)) (ha : a' = m) (hb : b' = ⟨m.1 + 1, by omega⟩) (hab' : a' ≤ b'),
                  homCast (congrArg (g.app n (simplexCat.id n)).obj ha) (congrArg (g.app n (simplexCat.id n)).obj hb)
                    ((g.app n (simplexCat.id n)).mor a' b' hab') =
                    (g.app n (simplexCat.id n)).mor m ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1) := by
                intro a' b' ha hb _; subst ha; subst hb; rfl
              exact hstep'' _ _ ha0 hb1 (σ_sp.1.mono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
            exact hgen b hmb hb_eq
          erw [hstep_mb, (g.app n (simplexCat.id n)).mor_comp]
    dsimp only [SimpMap.comp, yonedaSimp]
    exact ((nerveMap p).nat φ σ₀).trans ((congrArg ((nerve C).map φ) htop).trans (g.nat φ (simplexCat.id n)).symm)

set_option maxHeartbeats 800000 in
/-- Characterization of `∞`-categorical cocartesian edges in the nerve `N(E)`. -/
private lemma cocart_iff_infCocartEdge {E C : Cat} (p : Functor E C) {x y : E.Obj} (u : E.Hom x y) :
    IsInfCocartEdge (nerveMap p) (morToEdge u) ↔ IsCocartesian p u := by
  constructor
  · -- (→): Lift against Λ²_0 ↪ Δ² for existence, and Λ³_0 ↪ Δ³ for uniqueness!
    intro hInf z v h hcomp
    -- Step 1: Existence via Λ²_0 ↪ Δ²
    let gSimp : NerveSimplex C 2 :=
      { obj := fun | ⟨0, _⟩ => p.obj x | ⟨1, _⟩ => p.obj y | ⟨2, _⟩ => p.obj z
        mor := fun i j hij =>
          match i, j, hij with
          | ⟨0, _⟩, ⟨0, _⟩, _ => C.id (p.obj x)
          | ⟨0, _⟩, ⟨1, _⟩, _ => p.map u
          | ⟨0, _⟩, ⟨2, _⟩, _ => p.map v
          | ⟨1, _⟩, ⟨1, _⟩, _ => C.id (p.obj y)
          | ⟨1, _⟩, ⟨2, _⟩, _ => h
          | ⟨2, _⟩, ⟨2, _⟩, _ => C.id (p.obj z)
          | ⟨1, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
        mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        mor_comp := fun i j l hij hjl => by
          match i, j, l, hij, hjl with
          | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact C.id_comp _
          | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact C.comp_id _
          | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, _ => exact C.comp_id _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact hcomp
          | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
          | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
          | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact C.comp_id _
          | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
          | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨1, _⟩, ⟨0, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨0, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨1, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega) }
    let f2Obj : Fin 3 → E.Obj
      | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
    let f2Mor : ∀ (i j : Fin 3), i ≤ j → (i = ⟨1, by decide⟩ → j = ⟨2, by decide⟩ → False) → E.Hom (f2Obj i) (f2Obj j)
      | ⟨0, _⟩, ⟨0, _⟩, _, _ => E.id x
      | ⟨0, _⟩, ⟨1, _⟩, _, _ => u
      | ⟨0, _⟩, ⟨2, _⟩, _, _ => v
      | ⟨1, _⟩, ⟨1, _⟩, _, _ => E.id y
      | ⟨2, _⟩, ⟨2, _⟩, _, _ => E.id z
      | ⟨1, _⟩, ⟨2, _⟩, _, hnot => False.elim (hnot rfl rfl)
      | ⟨1, _⟩, ⟨0, _⟩, h', _ => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨2, _⟩, ⟨0, _⟩, h', _ => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨2, _⟩, ⟨1, _⟩, h', _ => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
    let fMap : SimpMap (horn 2 ⟨0, by decide⟩) (nerve E) :=
      { app := fun m σ =>
          { obj := fun a => f2Obj (σ.1.fn a)
            mor := fun a b hab => f2Mor (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) (fun ha hb => by
              rcases σ.2 with ⟨j, hj0, hj⟩
              have h1 : j.1 ≠ 0 := fun h0 => hj0 (Fin.ext h0)
              have h2 : j.1 ≠ 1 := fun h1' => hj a (ha.trans (Fin.ext h1').symm)
              have h3 : j.1 ≠ 2 := fun h2' => hj b (hb.trans (Fin.ext h2').symm)
              omega)
            mor_id := fun a => by
              have hmid : ∀ (i : Fin 3) (hi : i ≤ i) (hnot : i = ⟨1, by decide⟩ → i = ⟨2, by decide⟩ → False),
                  f2Mor i i hi hnot = E.id (f2Obj i) :=
                fun i _ _ => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
              exact hmid (σ.1.fn a) _ _
            mor_comp := fun a b c' hab hbc => by
              have hcomp2 : ∀ (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k)
                  (hnot1 : i = ⟨1, by decide⟩ → j = ⟨2, by decide⟩ → False)
                  (hnot2 : j = ⟨1, by decide⟩ → k = ⟨2, by decide⟩ → False)
                  (hnot3 : i = ⟨1, by decide⟩ → k = ⟨2, by decide⟩ → False),
                  E.comp (f2Mor j k hjk hnot2) (f2Mor i j hij hnot1) = f2Mor i k (Nat.le_trans hij hjk) hnot3 := by
                intro i j k hij hjk hnot1 hnot2 hnot3
                rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩; rcases k with ⟨vk, hvk⟩
                have h1' : vi ≤ vj := Fin.le_def.mp hij
                have h2' : vj ≤ vk := Fin.le_def.mp hjk
                have hvi' : vi = 0 ∨ vi = 1 ∨ vi = 2 := by omega
                have hvj' : vj = 0 ∨ vj = 1 ∨ vj = 2 := by omega
                have hvk' : vk = 0 ∨ vk = 1 ∨ vk = 2 := by omega
                rcases hvi' with rfl | rfl | rfl <;>
                  rcases hvj' with rfl | rfl | rfl <;>
                  rcases hvk' with rfl | rfl | rfl <;>
                  first | exact E.id_comp _ | exact E.comp_id _ | exact False.elim (hnot1 rfl rfl) | exact False.elim (hnot2 rfl rfl) | exact False.elim (hnot3 rfl rfl) | (exfalso; omega)
              exact hcomp2 (σ.1.fn a) (σ.1.fn b) (σ.1.fn c') (σ.1.mono a b hab) (σ.1.mono b c' hbc) _ _ _ }
        nat := fun φ σ => by
          refine nerveSimplex_ext ?_ ?_
          · funext a; rfl
          · intro a b hab; rfl }
    have hfg : SimpMap.comp (nerveMap p) fMap = SimpMap.comp (yonedaSimp gSimp) (hornIncl 2 ⟨0, by decide⟩) := by
      apply simpMap_ext; intro m σ
      refine nerveSimplex_ext ?_ ?_
      · funext a; dsimp only [SimpMap.comp, nerveMap, fMap, yonedaSimp, hornIncl, nerve, gSimp, f2Obj]
        match σ.1.fn a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      · intro a b hab
        have hpmap : ∀ (i j : Fin 3) (hij : i ≤ j)
            (hnot : i = ⟨1, by decide⟩ → j = ⟨2, by decide⟩ → False)
            (hi : p.obj (f2Obj i) = gSimp.obj i) (hj : p.obj (f2Obj j) = gSimp.obj j),
            homCast hi hj (p.map (f2Mor i j hij hnot)) = gSimp.mor i j hij := by
          intro i j hij hnot hi hj
          rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
          have h1' : vi ≤ vj := Fin.le_def.mp hij
          have hvi' : vi = 0 ∨ vi = 1 ∨ vi = 2 := by omega
          have hvj' : vj = 0 ∨ vj = 1 ∨ vj = 2 := by omega
          rcases hvi' with rfl | rfl | rfl <;>
            rcases hvj' with rfl | rfl | rfl <;>
            first | rfl | exact p.map_id _ | exact False.elim (hnot rfl rfl) | (exfalso; omega)
        exact hpmap (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) _ _ _
    have hf01 : fMap.app 1 (edge01InHorn0 2 (by decide)) = morToEdge u := by
      refine nerveSimplex_ext ?_ ?_
      · funext a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro a b hab; match a, b, hab with
        | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨0, _⟩, ⟨1, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
        | ⟨1, _⟩, ⟨0, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
    rcases hInf 2 (by decide) fMap (yonedaSimp gSimp) hfg hf01 with ⟨lift, hlift_f, hlift_g⟩
    let τ := lift.app 2 (simplexCat.id (2 : Nat))
    have hτ_obj0 : τ.obj ⟨0, by decide⟩ = x := by
      have h1 := congrArg (fun M : SimpMap (horn 2 ⟨0, by decide⟩) (nerve E) => (M.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩)).obj ⟨0, by decide⟩) hlift_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift.nat (vertOf ⟨0, by decide⟩) (simplexCat.id (2 : Nat))
      exact (congrArg (fun S : NerveSimplex E 0 => S.obj ⟨0, by decide⟩) hnat).symm.trans h1
    have hτ_obj1 : τ.obj ⟨1, by decide⟩ = y := by
      have h1 := congrArg (fun M : SimpMap (horn 2 ⟨0, by decide⟩) (nerve E) => (M.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩)).obj ⟨0, by decide⟩) hlift_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift.nat (vertOf ⟨1, by decide⟩) (simplexCat.id (2 : Nat))
      exact (congrArg (fun S : NerveSimplex E 0 => S.obj ⟨0, by decide⟩) hnat).symm.trans h1
    have hτ_obj2 : τ.obj ⟨2, by decide⟩ = z := by
      have h1 := congrArg (fun M : SimpMap (horn 2 ⟨0, by decide⟩) (nerve E) => (M.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩)).obj ⟨0, by decide⟩) hlift_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift.nat (vertOf ⟨2, by decide⟩) (simplexCat.id (2 : Nat))
      exact (congrArg (fun S : NerveSimplex E 0 => S.obj ⟨0, by decide⟩) hnat).symm.trans h1
    let w : E.Hom y z := homCast hτ_obj1 hτ_obj2 (τ.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
    have hτ_01 : homCast hτ_obj0 hτ_obj1 (τ.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = u := by
      have h1 := congrArg (fun M : SimpMap _ _ => M.app 1 (edge01InHorn0 2 (by decide))) hlift_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      rw [hf01] at h1
      have hnat := lift.nat (edge01 2 (by decide)) (simplexCat.id (2 : Nat))
      have heq : (nerve E).map (edge01 2 (by decide)) τ = morToEdge u := hnat.symm.trans h1
      have hstep : ∀ (a b : NerveSimplex E 1) (hab : a = b)
          (h0 : a.obj ⟨0, by decide⟩ = x) (h1' : a.obj ⟨1, by decide⟩ = y),
          b = morToEdge u → homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = u := by
        intro a b hab _ _ hb; subst hab; subst hb; rfl
      exact hstep _ _ heq hτ_obj0 hτ_obj1 rfl
    have hτ_02 : homCast hτ_obj0 hτ_obj2 (τ.mor ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) = v := by
      let e02 : (horn 2 ⟨0, by decide⟩).obj 1 :=
        ⟨edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide), ⟨⟨1, by decide⟩, by decide, fun a ha => by match a with | ⟨0, _⟩ => cases ha | ⟨1, _⟩ => cases ha⟩⟩
      have h1 := congrArg (fun M : SimpMap _ _ => M.app 1 e02) hlift_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift.nat e02.1 (simplexCat.id (2 : Nat))
      have heq : (nerve E).map e02.1 τ = fMap.app 1 e02 := hnat.symm.trans h1
      have hstep : ∀ (a b : NerveSimplex E 1) (hab : a = b)
          (h0 : a.obj ⟨0, by decide⟩ = x) (h1' : a.obj ⟨1, by decide⟩ = z),
          b = fMap.app 1 e02 → homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = v := by
        intro a b hab _ _ hb; subst hab; subst hb; rfl
      exact hstep _ _ heq hτ_obj0 hτ_obj2 rfl
    have hw_p : p.map w = h := by
      have h1 := congrArg (fun M : SimpMap _ _ => M.app 2 (simplexCat.id (2 : Nat))) hlift_g
      dsimp only [SimpMap.comp, nerveMap, yonedaSimp] at h1
      have hstep : ∀ (a b : NerveSimplex C 2) (hab : a = b)
          (h1' : a.obj ⟨1, by decide⟩ = p.obj y) (h2' : a.obj ⟨2, by decide⟩ = p.obj z),
          b = gSimp → homCast h1' h2' (a.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) = h := by
        intro a b hab _ _ hb; subst hab; subst hb; rfl
      have hp_cast : p.map w = homCast (congrArg p.obj hτ_obj1) (congrArg p.obj hτ_obj2) (p.map (τ.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))) := by
        dsimp only [w]; generalize hτ_obj1 = hx1; generalize hτ_obj2 = hx2; subst hx1; subst hx2; rfl
      rw [hp_cast]
      exact hstep ((nerveMap p).app 2 τ) gSimp h1 _ _ rfl
    have hw_c : E.comp w u = v := by
      rw [← hτ_01, ← hτ_02]
      dsimp only [w]
      rw [homCast_comp, τ.mor_comp]
    refine ⟨w, hw_p, hw_c, ?_⟩
    -- Step 2: Uniqueness via Λ³_0 ↪ Δ³!
    intro w' hw'p hw'c
    let g3 : NerveSimplex C 3 :=
      { obj := fun | ⟨0, _⟩ => p.obj x | ⟨1, _⟩ => p.obj y | ⟨2, _⟩ => p.obj y | ⟨3, _⟩ => p.obj z
        mor := fun i j hij =>
          match i, j, hij with
          | ⟨0, _⟩, ⟨0, _⟩, _ => C.id (p.obj x)
          | ⟨0, _⟩, ⟨1, _⟩, _ => p.map u
          | ⟨0, _⟩, ⟨2, _⟩, _ => p.map u
          | ⟨0, _⟩, ⟨3, _⟩, _ => p.map v
          | ⟨1, _⟩, ⟨1, _⟩, _ => C.id (p.obj y)
          | ⟨1, _⟩, ⟨2, _⟩, _ => C.id (p.obj y)
          | ⟨1, _⟩, ⟨3, _⟩, _ => h
          | ⟨2, _⟩, ⟨2, _⟩, _ => C.id (p.obj y)
          | ⟨2, _⟩, ⟨3, _⟩, _ => h
          | ⟨3, _⟩, ⟨3, _⟩, _ => C.id (p.obj z)
          | ⟨1, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨2, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨3, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨3, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          | ⟨3, _⟩, ⟨2, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
        mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
        mor_comp := fun i j l hij hjl => by
          rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩; rcases l with ⟨vl, hvl⟩
          have h1' : vi ≤ vj := Fin.le_def.mp hij
          have h2' : vj ≤ vl := Fin.le_def.mp hjl
          have hvi' : vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 := by omega
          have hvj' : vj = 0 ∨ vj = 1 ∨ vj = 2 ∨ vj = 3 := by omega
          have hvl' : vl = 0 ∨ vl = 1 ∨ vl = 2 ∨ vl = 3 := by omega
          rcases hvi' with rfl | rfl | rfl | rfl <;>
            rcases hvj' with rfl | rfl | rfl | rfl <;>
            rcases hvl' with rfl | rfl | rfl | rfl <;>
            first | exact C.id_comp _ | exact C.comp_id _ | exact hcomp | (exfalso; omega) }
    let f3Obj : Fin 4 → E.Obj
      | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => y | ⟨3, _⟩ => z
    let f3Mor : ∀ (i j : Fin 4), i ≤ j → E.Hom (f3Obj i) (f3Obj j)
      | ⟨0, _⟩, ⟨0, _⟩, _ => E.id x
      | ⟨0, _⟩, ⟨1, _⟩, _ => u
      | ⟨0, _⟩, ⟨2, _⟩, _ => u
      | ⟨0, _⟩, ⟨3, _⟩, _ => v
      | ⟨1, _⟩, ⟨1, _⟩, _ => E.id y
      | ⟨1, _⟩, ⟨2, _⟩, _ => E.id y
      | ⟨1, _⟩, ⟨3, _⟩, _ => w'
      | ⟨2, _⟩, ⟨2, _⟩, _ => E.id y
      | ⟨2, _⟩, ⟨3, _⟩, _ => w
      | ⟨3, _⟩, ⟨3, _⟩, _ => E.id z
      | ⟨1, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨2, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨2, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨3, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨3, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
      | ⟨3, _⟩, ⟨2, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
    let f3 : SimpMap (horn 3 ⟨0, by decide⟩) (nerve E) :=
      { app := fun m σ =>
          { obj := fun a => f3Obj (σ.1.fn a)
            mor := fun a b hab => f3Mor (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab)
            mor_id := fun a => by
              have hmid : ∀ (i : Fin 4) (hi : i ≤ i), f3Mor i i hi = E.id (f3Obj i) :=
                fun i _ => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
              exact hmid (σ.1.fn a) _
            mor_comp := fun a b c' hab hbc => by
              have hcomp3 : ∀ (i j k : Fin 4) (hij : i ≤ j) (hjk : j ≤ k),
                  (i = ⟨1, by decide⟩ → j = ⟨2, by decide⟩ → k = ⟨3, by decide⟩ → False) →
                  E.comp (f3Mor j k hjk) (f3Mor i j hij) = f3Mor i k (Nat.le_trans hij hjk) := by
                intro i j k hij hjk hnot123
                rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩; rcases k with ⟨vk, hvk⟩
                have h1' : vi ≤ vj := Fin.le_def.mp hij
                have h2' : vj ≤ vk := Fin.le_def.mp hjk
                have hvi' : vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 := by omega
                have hvj' : vj = 0 ∨ vj = 1 ∨ vj = 2 ∨ vj = 3 := by omega
                have hvk' : vk = 0 ∨ vk = 1 ∨ vk = 2 ∨ vk = 3 := by omega
                rcases hvi' with rfl | rfl | rfl | rfl <;>
                  rcases hvj' with rfl | rfl | rfl | rfl <;>
                  rcases hvk' with rfl | rfl | rfl | rfl <;>
                  first | exact E.id_comp _ | exact E.comp_id _ | exact hw'c | exact hw_c | exact False.elim (hnot123 rfl rfl rfl) | (exfalso; omega)
              exact hcomp3 (σ.1.fn a) (σ.1.fn b) (σ.1.fn c') (σ.1.mono a b hab) (σ.1.mono b c' hbc) (fun hfa hfb hfc => by
                rcases σ.2 with ⟨j, hj0, hj⟩
                have h0 : j.1 ≠ 0 := fun h' => hj0 (Fin.ext h')
                have h1'' : j.1 ≠ 1 := fun h' => hj a (hfa.trans (Fin.ext h').symm)
                have h2'' : j.1 ≠ 2 := fun h' => hj b (hfb.trans (Fin.ext h').symm)
                have h3'' : j.1 ≠ 3 := fun h' => hj c' (hfc.trans (Fin.ext h').symm)
                omega) }
        nat := fun φ σ => by
          refine nerveSimplex_ext ?_ ?_
          · funext a; rfl
          · intro a b hab; rfl }
    have hfg3 : SimpMap.comp (nerveMap p) f3 = SimpMap.comp (yonedaSimp g3) (hornIncl 3 ⟨0, by decide⟩) := by
      apply simpMap_ext; intro m σ
      refine nerveSimplex_ext ?_ ?_
      · funext a; dsimp only [SimpMap.comp, nerveMap, f3, yonedaSimp, hornIncl, nerve, g3, f3Obj]
        match σ.1.fn a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      · intro a b hab
        have hpmap : ∀ (i j : Fin 4) (hij : i ≤ j)
            (hi : p.obj (f3Obj i) = g3.obj i) (hj : p.obj (f3Obj j) = g3.obj j),
            homCast hi hj (p.map (f3Mor i j hij)) = g3.mor i j hij := by
          intro i j hij hi hj
          rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
          have h1' : vi ≤ vj := Fin.le_def.mp hij
          have hvi' : vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 := by omega
          have hvj' : vj = 0 ∨ vj = 1 ∨ vj = 2 ∨ vj = 3 := by omega
          rcases hvi' with rfl | rfl | rfl | rfl <;>
            rcases hvj' with rfl | rfl | rfl | rfl <;>
            first | rfl | exact p.map_id _ | exact hw'p | exact hw_p | (exfalso; omega)
        exact hpmap (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) _ _
    have hf3_01 : f3.app 1 (edge01InHorn0 3 (by decide)) = morToEdge u := by
      refine nerveSimplex_ext ?_ ?_
      · funext a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro a b hab; match a, b, hab with
        | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨0, _⟩, ⟨1, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
        | ⟨1, _⟩, ⟨0, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
    rcases hInf 3 (by decide) f3 (yonedaSimp g3) hfg3 hf3_01 with ⟨lift3, hlift3_f, _⟩
    let τ3 := lift3.app 3 (simplexCat.id (3 : Nat))
    have hτ3_obj : ∀ i : Fin 4, τ3.obj i = match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => y | ⟨3, _⟩ => z := by
      intro i
      have h1 := congrArg (fun M : SimpMap (horn 3 ⟨0, by decide⟩) (nerve E) => (M.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ i)).obj ⟨0, by decide⟩) hlift3_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift3.nat (vertOf i) (simplexCat.id (3 : Nat))
      exact (congrArg (fun S : NerveSimplex E 0 => S.obj ⟨0, by decide⟩) hnat).symm.trans h1
    have hτ3_edge : ∀ (i j : Fin 4) (hij : i ≤ j),
        homCast (hτ3_obj i) (hτ3_obj j) (τ3.mor i j hij) =
          (f3.app 1 (edgeInHorn3 (by decide) ⟨0, by decide⟩ i j hij)).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
      intro i j hij
      let e := edgeInHorn3 (by decide) ⟨0, by decide⟩ i j hij
      have h1 := congrArg (fun M : SimpMap _ _ => M.app 1 e) hlift3_f
      dsimp only [SimpMap.comp, hornIncl] at h1
      have hnat := lift3.nat e.1 (simplexCat.id (3 : Nat))
      have heq : (nerve E).map e.1 τ3 = f3.app 1 e := hnat.symm.trans h1
      have hstep : ∀ (a b : NerveSimplex E 1) (hab : a = b)
          (h0 : a.obj ⟨0, by decide⟩ = (f3.app 1 e).obj ⟨0, by decide⟩)
          (h1' : a.obj ⟨1, by decide⟩ = (f3.app 1 e).obj ⟨1, by decide⟩),
          b = f3.app 1 e →
          homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
            (f3.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
        intro a b hab _ _ hb; subst hab; subst hb; rfl
      exact hstep _ _ heq (hτ3_obj i) (hτ3_obj j) rfl
    have h12 : homCast (hτ3_obj ⟨1, by decide⟩) (hτ3_obj ⟨2, by decide⟩) (τ3.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) = E.id y :=
      hτ3_edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h23 : homCast (hτ3_obj ⟨2, by decide⟩) (hτ3_obj ⟨3, by decide⟩) (τ3.mor ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)) = w :=
      hτ3_edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h13 : homCast (hτ3_obj ⟨1, by decide⟩) (hτ3_obj ⟨3, by decide⟩) (τ3.mor ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)) = w' :=
      hτ3_edge ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
    have hmc := τ3.mor_comp ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
    have hcomp123 : E.comp w (E.id y) = w' := by
      rw [← h12, ← h23, ← h13, homCast_comp, hmc]
    exact hcomp123.symm.trans (E.comp_id w)
  · -- (←): IsCocartesian p u → IsInfCocartEdge (nerveMap p) (morToEdge u)
    intro hu n hn f g hfg hf01
    let objAt (i : Fin (n + 1)) : E.Obj := (f.app 0 (vertInHorn hn ⟨0, by omega⟩ i)).obj ⟨0, by decide⟩
    have hf_obj : ∀ {m : Nat} (σ : (horn n ⟨0, by omega⟩).obj m) (a : Fin (m + 1)),
        (f.app m σ).obj a = objAt (σ.1.fn a) := by
      intro m σ a
      have hnat := f.nat (vertOf a) σ
      have h1 : ((horn n ⟨0, by omega⟩).map (vertOf a) σ) = vertInHorn hn ⟨0, by omega⟩ (σ.1.fn a) := by
        apply Subtype.ext; cases σ; rfl
      rw [h1] at hnat
      exact (congrArg (fun τ : NerveSimplex E 0 => τ.obj ⟨0, by decide⟩) hnat).symm
    have hg_obj : ∀ i : Fin (n + 1), p.obj (objAt i) = (g.app n (simplexCat.id n)).obj i := by
      intro i
      have h1 := congrArg (fun τ : SimpMap (horn n ⟨0, by omega⟩) (nerve C) => (τ.app 0 (vertInHorn hn ⟨0, by omega⟩ i)).obj ⟨0, by decide⟩) hfg
      dsimp only [SimpMap.comp, nerveMap, hornIncl] at h1
      have hnat := g.nat (vertOf i) (simplexCat.id n)
      exact h1.trans (congrArg (fun τ : NerveSimplex C 0 => τ.obj ⟨0, by decide⟩) hnat)
    let morFromHorn {i j : Fin (n + 1)} (hij : i ≤ j) (σ : (horn n ⟨0, by omega⟩).obj 1) (hσ : σ.1 = edgeOf i j hij) :
        E.Hom (objAt i) (objAt j) :=
      homCast
        ((hf_obj σ ⟨0, by decide⟩).trans (by rw [hσ]; rfl))
        ((hf_obj σ ⟨1, by decide⟩).trans (by rw [hσ]; rfl))
        ((f.app 1 σ).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    -- Note: objAt 0 = x, objAt 1 = y, and morFromHorn (0 → 1) = u!
    have hobj0 : objAt ⟨0, by omega⟩ = x := by
      have h1 := hf_obj (edge01InHorn0 n hn) ⟨0, by decide⟩
      rw [hf01] at h1; exact h1.symm
    have hobj1 : objAt ⟨1, by omega⟩ = y := by
      have h1 := hf_obj (edge01InHorn0 n hn) ⟨1, by decide⟩
      rw [hf01] at h1; exact h1.symm
    have hedge01_eq : (edge01InHorn0 n hn).1 = edgeOf ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := by
      apply simpHom_ext; intro a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hu_cocart01 : IsCocartesian p (morFromHorn (Nat.zero_le 1) (edge01InHorn0 n hn) hedge01_eq) := by
      have heq : morFromHorn (Nat.zero_le 1) (edge01InHorn0 n hn) hedge01_eq = homCast hobj0.symm hobj1.symm u := by
        dsimp only [morFromHorn]
        have hstep : ∀ (a b : NerveSimplex E 1) (hab : a = b)
            (h0 : a.obj ⟨0, by decide⟩ = objAt ⟨0, by omega⟩)
            (h1' : a.obj ⟨1, by decide⟩ = objAt ⟨1, by omega⟩),
            b = morToEdge u →
            homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = homCast hobj0.symm hobj1.symm u := by
          intro a b hab _ _ hb; subst hab; subst hb; generalize hobj0 = hx0; generalize hobj1 = hy1; subst hx0; subst hy1; rfl
        exact hstep _ _ hf01 _ _ rfl
      rw [heq]
      generalize hobj0 = hx0; generalize hobj1 = hy1; subst hx0; subst hy1; exact hu
    -- Split into n = 2 and n ≥ 3!
    by_cases hn2 : n = 2
    · subst hn2
      let e01 : (horn 2 ⟨0, by decide⟩).obj 1 := edge01InHorn0 2 (by decide)
      let e02 : (horn 2 ⟨0, by decide⟩).obj 1 :=
        ⟨edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide), ⟨⟨1, by decide⟩, by decide, fun a ha => by match a with | ⟨0, _⟩ => cases ha | ⟨1, _⟩ => cases ha⟩⟩
      let u01 := morFromHorn (Nat.zero_le 1) e01 hedge01_eq
      let v02 := morFromHorn (by decide) e02 rfl
      let h12 : C.Hom (p.obj (objAt ⟨1, by decide⟩)) (p.obj (objAt ⟨2, by decide⟩)) :=
        homCast (hg_obj ⟨1, by decide⟩).symm (hg_obj ⟨2, by decide⟩).symm
          ((g.app 2 (simplexCat.id (2 : Nat))).mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
      have hp_horn : ∀ {i j : Fin 3} (hij : i ≤ j) (σ : (horn 2 ⟨0, by decide⟩).obj 1) (hσ : σ.1 = edgeOf i j hij),
          p.map (morFromHorn hij σ hσ) =
            homCast (hg_obj i).symm (hg_obj j).symm ((g.app 2 (simplexCat.id (2 : Nat))).mor i j hij) := by
        intro i j hij σ hσ
        have h1 := congrArg (fun M : SimpMap _ _ => M.app 1 σ) hfg
        dsimp only [SimpMap.comp, nerveMap, hornIncl] at h1
        have hnat := g.nat σ.1 (simplexCat.id (2 : Nat))
        have h2 : (nerveMap p).app 1 (f.app 1 σ) = (nerve C).map σ.1 (g.app 2 (simplexCat.id (2 : Nat))) := h1.trans hnat
        have hp_cast : p.map (morFromHorn hij σ hσ) =
            homCast (congrArg p.obj ((hf_obj σ ⟨0, by decide⟩).trans (by rw [hσ]; rfl)))
              (congrArg p.obj ((hf_obj σ ⟨1, by decide⟩).trans (by rw [hσ]; rfl)))
              (p.map ((f.app 1 σ).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) := by
          have hp_hc : ∀ {a₁ a₂ b₁ b₂ : E.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (m : E.Hom a₁ b₁),
              p.map (homCast ha hb m) = homCast (congrArg p.obj ha) (congrArg p.obj hb) (p.map m) := by
            intro _ _ _ _ ha hb _; subst ha; subst hb; rfl
          exact hp_hc _ _ _
        rw [hp_cast]
        have hstep : ∀ (a b : NerveSimplex C 1) (hab : a = b)
            (h0 : a.obj ⟨0, by decide⟩ = p.obj (objAt i)) (h1' : a.obj ⟨1, by decide⟩ = p.obj (objAt j))
            (h0' : b.obj ⟨0, by decide⟩ = p.obj (objAt i)) (h1'' : b.obj ⟨1, by decide⟩ = p.obj (objAt j)),
            homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
            homCast h0' h1'' (b.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
          intro a b hab _ _ _ _; subst hab; rfl
        have ha0 : σ.1.fn ⟨0, by decide⟩ = i := by rw [hσ]; rfl
        have hb1 : σ.1.fn ⟨1, by decide⟩ = j := by rw [hσ]; rfl
        erw [hstep _ _ h2 _ _ (by dsimp only [nerve]; rw [ha0]; exact (hg_obj i).symm) (by dsimp only [nerve]; rw [hb1]; exact (hg_obj j).symm)]
        dsimp only [nerve]
        have hstep2 : ∀ (a' b' : Fin 3) (ha : a' = i) (hb : b' = j) (hab' : a' ≤ b'),
            homCast (by rw [ha]; exact (hg_obj i).symm) (by rw [hb]; exact (hg_obj j).symm)
              ((g.app 2 (simplexCat.id (2 : Nat))).mor a' b' hab') =
            homCast (hg_obj i).symm (hg_obj j).symm ((g.app 2 (simplexCat.id (2 : Nat))).mor i j hij) := by
          intro a' b' ha hb _; subst ha; subst hb; rfl
        exact hstep2 _ _ ha0 hb1 _
      have hcomp012 : C.comp h12 (p.map u01) = p.map v02 := by
        rw [hp_horn _ e01 hedge01_eq, hp_horn _ e02 rfl]
        dsimp only [h12]
        rw [homCast_comp, (g.app 2 (simplexCat.id (2 : Nat))).mor_comp]
      rcases hu_cocart01 (objAt ⟨2, by decide⟩) v02 h12 hcomp012 with ⟨w12, hw12p, hw12c, _⟩
      let σ₀ : NerveSimplex E 2 :=
        { obj := objAt
          mor := fun i j hij =>
            match i, j, hij with
            | ⟨0, _⟩, ⟨0, _⟩, _ => E.id (objAt ⟨0, by decide⟩)
            | ⟨0, _⟩, ⟨1, _⟩, _ => u01
            | ⟨0, _⟩, ⟨2, _⟩, _ => v02
            | ⟨1, _⟩, ⟨1, _⟩, _ => E.id (objAt ⟨1, by decide⟩)
            | ⟨1, _⟩, ⟨2, _⟩, _ => w12
            | ⟨2, _⟩, ⟨2, _⟩, _ => E.id (objAt ⟨2, by decide⟩)
            | ⟨1, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨0, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨1, _⟩, h' => False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
          mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
          mor_comp := fun i j l hij hjl => by
            match i, j, l, hij, hjl with
            | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact E.id_comp _
            | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact E.comp_id _
            | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, _ => exact E.comp_id _
            | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact E.id_comp _
            | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact hw12c
            | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
            | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact E.id_comp _
            | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact E.comp_id _
            | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
            | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
            | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨1, _⟩, ⟨0, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨0, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨1, _⟩, _, h', _ => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega) }
      refine ⟨yonedaSimp σ₀, ?_, ?_⟩
      · apply simpMap_ext; intro m σ
        refine nerveSimplex_ext ?_ ?_
        · funext a; dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve, σ₀]; exact (hf_obj σ a).symm
        · intro a b hab
          dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve]
          apply (homCast_eq_iff _ _ _ _).mpr
          -- Pull back σ along edgeOf a b hab
          let τ : (horn 2 ⟨0, by decide⟩).obj 1 := (horn 2 ⟨0, by decide⟩).map (edgeOf a b hab) σ
          have hnat := f.nat (edgeOf a b hab) σ
          have hpull : homCast (hf_obj σ a) (hf_obj σ b) ((f.app m σ).mor a b hab) =
              morFromHorn (σ.1.mono a b hab) τ (by cases σ; dsimp only [τ, horn, simplexCat, edgeOf]; congr 1; funext x'; match x' with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) := by
            dsimp only [morFromHorn]
            have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
                (h0 : x'.obj ⟨0, by decide⟩ = objAt (σ.1.fn a)) (h1' : x'.obj ⟨1, by decide⟩ = objAt (σ.1.fn b))
                (h0' : y'.obj ⟨0, by decide⟩ = objAt (σ.1.fn a)) (h1'' : y'.obj ⟨1, by decide⟩ = objAt (σ.1.fn b)),
                homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
                homCast h0' h1'' (y'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
              intro x' y' hxy _ _ _ _; subst hxy; rfl
            exact hstep ((nerve E).map (edgeOf a b hab) (f.app m σ)) (f.app 1 τ) hnat.symm _ _ _ _
          rw [hpull]
          have hstep_m : ∀ (ia ib : Fin 3) (ha : σ.1.fn a = ia) (hb : σ.1.fn b = ib) (hle : ia ≤ ib),
              σ₀.mor ia ib hle = morFromHorn hle τ (by cases σ; dsimp only [τ, horn, simplexCat, edgeOf]; congr 1; funext x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb) := by
            intro ia ib ha hb hle
            match ia, ib, hle with
            | ⟨0, _⟩, ⟨0, _⟩, _ =>
              let v0 : SimpHom 1 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl _⟩
              have hτv : τ = (horn 2 ⟨0, by decide⟩).map v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩) := by
                apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
              have hnatv := f.nat v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩)
              have heq : f.app 1 τ = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩)) := by rw [hτv, hnatv]
              dsimp only [morFromHorn, σ₀]
              have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
                  (h0 : x'.obj ⟨0, by decide⟩ = objAt ⟨0, by decide⟩) (h1' : x'.obj ⟨1, by decide⟩ = objAt ⟨0, by decide⟩),
                  y' = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩)) →
                  homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (objAt ⟨0, by decide⟩) := by
                intro x' y' hxy _ _ hy; subst hxy; subst hy; exact (f.app 0 _).mor_id ⟨0, by decide⟩
              exact (hstep _ _ heq _ _ rfl).symm
            | ⟨1, _⟩, ⟨1, _⟩, _ =>
              let v0 : SimpHom 1 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl _⟩
              have hτv : τ = (horn 2 ⟨0, by decide⟩).map v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩) := by
                apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
              have hnatv := f.nat v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩)
              have heq : f.app 1 τ = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩)) := by rw [hτv, hnatv]
              dsimp only [morFromHorn, σ₀]
              have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
                  (h0 : x'.obj ⟨0, by decide⟩ = objAt ⟨1, by decide⟩) (h1' : x'.obj ⟨1, by decide⟩ = objAt ⟨1, by decide⟩),
                  y' = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩)) →
                  homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (objAt ⟨1, by decide⟩) := by
                intro x' y' hxy _ _ hy; subst hxy; subst hy; exact (f.app 0 _).mor_id ⟨0, by decide⟩
              exact (hstep _ _ heq _ _ rfl).symm
            | ⟨2, _⟩, ⟨2, _⟩, _ =>
              let v0 : SimpHom 1 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl _⟩
              have hτv : τ = (horn 2 ⟨0, by decide⟩).map v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩) := by
                apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
              have hnatv := f.nat v0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩)
              have heq : f.app 1 τ = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩)) := by rw [hτv, hnatv]
              dsimp only [morFromHorn, σ₀]
              have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
                  (h0 : x'.obj ⟨0, by decide⟩ = objAt ⟨2, by decide⟩) (h1' : x'.obj ⟨1, by decide⟩ = objAt ⟨2, by decide⟩),
                  y' = (nerve E).map v0 (f.app 0 (vertInHorn (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩)) →
                  homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (objAt ⟨2, by decide⟩) := by
                intro x' y' hxy _ _ hy; subst hxy; subst hy; exact (f.app 0 _).mor_id ⟨0, by decide⟩
              exact (hstep _ _ heq _ _ rfl).symm
            | ⟨0, _⟩, ⟨1, _⟩, _ =>
              have hτe : τ = e01 := by
                apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
              exact (by intro t (ht : t = e01) h'; subst ht; rfl : ∀ t, t = e01 → ∀ h', σ₀.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = morFromHorn (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩) t h') τ hτe (by rw [hτe]; exact hedge01_eq)
            | ⟨0, _⟩, ⟨2, _⟩, _ =>
              have hτe : τ = e02 := by
                apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
              exact (by intro t (ht : t = e02) h'; subst ht; rfl : ∀ t, t = e02 → ∀ h', σ₀.mor ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) = morFromHorn (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩) t h') τ hτe (by rw [hτe])
            | ⟨1, _⟩, ⟨2, _⟩, _ =>
              exfalso; rcases σ.2 with ⟨j, hj0, hj⟩
              have h1' : j.1 ≠ 0 := fun h' => hj0 (Fin.ext h')
              have h2' : j.1 ≠ 1 := fun h' => hj a (ha.trans (Fin.ext h').symm)
              have h3' : j.1 ≠ 2 := fun h' => hj b (hb.trans (Fin.ext h').symm)
              omega
            | ⟨1, _⟩, ⟨0, _⟩, h' => exfalso; have := Fin.le_def.mp h'; dsimp at this; omega
            | ⟨2, _⟩, ⟨0, _⟩, h' => exfalso; have := Fin.le_def.mp h'; dsimp at this; omega
            | ⟨2, _⟩, ⟨1, _⟩, h' => exfalso; have := Fin.le_def.mp h'; dsimp at this; omega
          exact hstep_m _ _ rfl rfl (σ.1.mono a b hab)
      · apply simpMap_ext; intro m φ
        have htop : (nerveMap p).app 2 σ₀ = g.app 2 (simplexCat.id (2 : Nat)) := by
          refine nerveSimplex_ext ?_ ?_
          · funext i; exact hg_obj i
          · intro i j hij
            match i, j, hij with
            | ⟨0, _⟩, ⟨0, _⟩, _ => dsimp only [nerveMap]; erw [σ₀.mor_id, p.map_id, homCast_id, (g.app 2 (simplexCat.id (2 : Nat))).mor_id]
            | ⟨1, _⟩, ⟨1, _⟩, _ => dsimp only [nerveMap]; erw [σ₀.mor_id, p.map_id, homCast_id, (g.app 2 (simplexCat.id (2 : Nat))).mor_id]
            | ⟨2, _⟩, ⟨2, _⟩, _ => dsimp only [nerveMap]; erw [σ₀.mor_id, p.map_id, homCast_id, (g.app 2 (simplexCat.id (2 : Nat))).mor_id]
            | ⟨0, _⟩, ⟨1, _⟩, _ => dsimp only [nerveMap, σ₀]; erw [hp_horn _ e01 hedge01_eq, homCast_trans, homCast_rfl]
            | ⟨0, _⟩, ⟨2, _⟩, _ => dsimp only [nerveMap, σ₀]; erw [hp_horn _ e02 rfl, homCast_trans, homCast_rfl]
            | ⟨1, _⟩, ⟨2, _⟩, _ => dsimp only [nerveMap, σ₀]; erw [hw12p]; dsimp only [h12]; erw [homCast_trans, homCast_rfl]
            | ⟨1, _⟩, ⟨0, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨0, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
            | ⟨2, _⟩, ⟨1, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)
        dsimp only [SimpMap.comp, yonedaSimp]
        exact ((nerveMap p).nat φ σ₀).trans ((congrArg ((nerve C).map φ) htop).trans (g.nat φ (simplexCat.id (2 : Nat))).symm)
    · -- Case n ≥ 3: EVERY edge (i ≤ j) already lies in Λⁿ_0!
      have hn3 : 3 ≤ n := by omega
      let morAt (i j : Fin (n + 1)) (hij : i ≤ j) : E.Hom (objAt i) (objAt j) :=
        morFromHorn hij (edgeInHorn3 hn3 ⟨0, by omega⟩ i j hij) rfl
      have hp_morAt : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
          p.map (morAt i j hij) =
            homCast (hg_obj i).symm (hg_obj j).symm ((g.app n (simplexCat.id n)).mor i j hij) := by
        intro i j hij
        let σ := edgeInHorn3 hn3 ⟨0, by omega⟩ i j hij
        have h1 := congrArg (fun M : SimpMap _ _ => M.app 1 σ) hfg
        dsimp only [SimpMap.comp, nerveMap, hornIncl] at h1
        have hnat := g.nat σ.1 (simplexCat.id n)
        have h2 : (nerveMap p).app 1 (f.app 1 σ) = (nerve C).map σ.1 (g.app n (simplexCat.id n)) := h1.trans hnat
        have hp_cast : p.map (morAt i j hij) =
            homCast (congrArg p.obj (hf_obj σ ⟨0, by decide⟩))
              (congrArg p.obj (hf_obj σ ⟨1, by decide⟩))
              (p.map ((f.app 1 σ).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) := by
          have hp_hc : ∀ {a₁ a₂ b₁ b₂ : E.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (m : E.Hom a₁ b₁),
              p.map (homCast ha hb m) = homCast (congrArg p.obj ha) (congrArg p.obj hb) (p.map m) := by
            intro _ _ _ _ ha hb _; subst ha; subst hb; rfl
          exact hp_hc _ _ _
        rw [hp_cast]
        have hstep : ∀ (a b : NerveSimplex C 1) (hab : a = b)
            (h0 : a.obj ⟨0, by decide⟩ = p.obj (objAt i)) (h1' : a.obj ⟨1, by decide⟩ = p.obj (objAt j))
            (h0' : b.obj ⟨0, by decide⟩ = p.obj (objAt i)) (h1'' : b.obj ⟨1, by decide⟩ = p.obj (objAt j)),
            homCast h0 h1' (a.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
            homCast h0' h1'' (b.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
          intro a b hab _ _ _ _; subst hab; rfl
        exact hstep _ _ h2 _ _ (hg_obj i).symm (hg_obj j).symm
      have hmor_id : ∀ i : Fin (n + 1), morAt i i (Nat.le_refl i.1) = E.id (objAt i) := by
        intro i
        let v0 : SimpHom 1 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl _⟩
        have hτv : edgeInHorn3 hn3 ⟨0, by omega⟩ i i (Nat.le_refl i.1) =
            (horn n ⟨0, by omega⟩).map v0 (vertInHorn hn ⟨0, by omega⟩ i) := by
          apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hnatv := f.nat v0 (vertInHorn hn ⟨0, by omega⟩ i)
        have heq : f.app 1 (edgeInHorn3 hn3 ⟨0, by omega⟩ i i (Nat.le_refl i.1)) =
            (nerve E).map v0 (f.app 0 (vertInHorn hn ⟨0, by omega⟩ i)) := by rw [hτv, hnatv]
        dsimp only [morAt, morFromHorn]
        have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
            (h0 : x'.obj ⟨0, by decide⟩ = objAt i) (h1' : x'.obj ⟨1, by decide⟩ = objAt i),
            y' = (nerve E).map v0 (f.app 0 (vertInHorn hn ⟨0, by omega⟩ i)) →
            homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (objAt i) := by
          intro x' y' hxy _ _ hy; subst hxy; subst hy; exact (f.app 0 _).mor_id ⟨0, by decide⟩
        exact hstep _ _ heq _ _ rfl
      -- Helper: if triOf i j l omits some v ≠ 0, then morAt i l = comp (morAt j l) (morAt i j)!
      have htri_comp : ∀ (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l)
          (v : Fin (n + 1)), v ≠ ⟨0, by omega⟩ → v ≠ i → v ≠ j → v ≠ l →
          E.comp (morAt j l hjl) (morAt i j hij) = morAt i l (Nat.le_trans hij hjl) := by
        intro i j l hij hjl v hv0 hvi hvj hvl
        let tri : (horn n ⟨0, by omega⟩).obj 2 :=
          ⟨triOf i j l hij hjl, ⟨v, hv0, fun a ha => by match a with | ⟨0, _⟩ => exact hvi ha.symm | ⟨1, _⟩ => exact hvj ha.symm | ⟨2, _⟩ => exact hvl ha.symm⟩⟩
        have h01 : (horn n ⟨0, by omega⟩).map (edgeOf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tri = edgeInHorn3 hn3 ⟨0, by omega⟩ i j hij := by
          apply Subtype.ext; apply simpHom_ext; intro a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have h12 : (horn n ⟨0, by omega⟩).map (edgeOf ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tri = edgeInHorn3 hn3 ⟨0, by omega⟩ j l hjl := by
          apply Subtype.ext; apply simpHom_ext; intro a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have h02 : (horn n ⟨0, by omega⟩).map (edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tri = edgeInHorn3 hn3 ⟨0, by omega⟩ i l (Nat.le_trans hij hjl) := by
          apply Subtype.ext; apply simpHom_ext; intro a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hn01 := f.nat (edgeOf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tri; rw [h01] at hn01
        have hn12 := f.nat (edgeOf ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tri; rw [h12] at hn12
        have hn02 := f.nat (edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) tri; rw [h02] at hn02
        have hcast_eq : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
            (a b : E.Obj) (h0 : x'.obj ⟨0, by decide⟩ = a) (h1' : x'.obj ⟨1, by decide⟩ = b)
            (h0' : y'.obj ⟨0, by decide⟩ = a) (h1'' : y'.obj ⟨1, by decide⟩ = b),
            homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
            homCast h0' h1'' (y'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
          intro x' y' hxy _ _ _ _ _ _; subst hxy; rfl
        dsimp only [morAt, morFromHorn]
        erw [hcast_eq _ _ hn01 _ _ _ _ (hf_obj tri ⟨0, by decide⟩) (hf_obj tri ⟨1, by decide⟩),
             hcast_eq _ _ hn12 _ _ _ _ (hf_obj tri ⟨1, by decide⟩) (hf_obj tri ⟨2, by decide⟩),
             hcast_eq _ _ hn02 _ _ _ _ (hf_obj tri ⟨0, by decide⟩) (hf_obj tri ⟨2, by decide⟩),
             homCast_comp, (f.app 2 tri).mor_comp]
        rfl
      -- Now prove mor_comp for ALL i ≤ j ≤ l!
      have hmor_comp : ∀ (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l),
          E.comp (morAt j l hjl) (morAt i j hij) = morAt i l (Nat.le_trans hij hjl) := by
        intro i j l hij hjl
        by_cases hex : ∃ v : Fin (n + 1), v ≠ ⟨0, by omega⟩ ∧ v ≠ i ∧ v ≠ j ∧ v ≠ l
        · rcases hex with ⟨v, hv0, hvi, hvj, hvl⟩
          exact htri_comp i j l hij hjl v hv0 hvi hvj hvl
        · -- Only possible when n = 3 and {i, j, l} = {1, 2, 3}, i.e., i = 1, j = 2, l = 3!
          have hn_eq : n = 3 ∧ i.1 = 1 ∧ j.1 = 2 ∧ l.1 = 3 := by
            have hle1 := Fin.le_def.mp hij; have hle2 := Fin.le_def.mp hjl
            have hmem : ∀ (v : Nat) (hv : v < n + 1), v ≠ 0 → v = i.1 ∨ v = j.1 ∨ v = l.1 := fun v hv hv0 => by
              apply Classical.byContradiction; intro hnot
              exact hex ⟨⟨v, hv⟩,
                fun h => hv0 (congrArg Fin.val h),
                fun h => hnot (Or.inl (congrArg Fin.val h)),
                fun h => hnot (Or.inr (Or.inl (congrArg Fin.val h))),
                fun h => hnot (Or.inr (Or.inr (congrArg Fin.val h)))⟩
            have h1' := hmem 1 (by omega) (by omega)
            have h2' := hmem 2 (by omega) (by omega)
            have h3' := hmem 3 (by omega) (by omega)
            by_cases hn4 : 4 ≤ n
            · have h4' := hmem 4 (by omega) (by omega); omega
            · omega
          have h1lt : 1 < n + 1 := by omega
          have h2lt : 2 < n + 1 := by omega
          have h3lt : 3 < n + 1 := by omega
          have hi1 : i = ⟨1, h1lt⟩ := Fin.ext hn_eq.2.1
          have hj2 : j = ⟨2, h2lt⟩ := Fin.ext hn_eq.2.2.1
          have hl3 : l = ⟨3, h3lt⟩ := Fin.ext hn_eq.2.2.2
          clear hn_eq hex
          subst hi1; subst hj2; subst hl3
          -- Use uniqueness of cocartesian lift for u01 = morAt 0 1!
          have hu_eq : morAt ⟨0, by omega⟩ ⟨1, h1lt⟩ (Nat.zero_le 1) =
              morFromHorn (Nat.zero_le 1) (edge01InHorn0 n hn) hedge01_eq := by
            dsimp only [morAt]
            have hsub : edgeInHorn3 hn3 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, h1lt⟩ (Nat.zero_le 1) = edge01InHorn0 n hn := by
              apply Subtype.ext; apply simpHom_ext; intro a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            have hstep : ∀ (a b : (horn n ⟨0, by omega⟩).obj 1) (hab : a = b)
                (ha : a.1 = edgeOf ⟨0, by omega⟩ ⟨1, h1lt⟩ (Nat.zero_le 1))
                (hb : b.1 = edgeOf ⟨0, by omega⟩ ⟨1, h1lt⟩ (Nat.zero_le 1)),
                morFromHorn (Nat.zero_le 1) a ha = morFromHorn (Nat.zero_le 1) b hb := by
              intro a b hab _ _; subst hab; rfl
            exact hstep _ _ hsub rfl hedge01_eq
          have hcoc : IsCocartesian p (morAt ⟨0, by omega⟩ ⟨1, h1lt⟩ (Nat.zero_le 1)) := hu_eq ▸ hu_cocart01
          apply cocart_unique hcoc
          · rw [p.map_comp, hp_morAt, hp_morAt, hp_morAt, homCast_comp, (g.app n (simplexCat.id n)).mor_comp]
          · rw [E.assoc,
                htri_comp ⟨0, by omega⟩ ⟨1, h1lt⟩ ⟨2, h2lt⟩ (Nat.zero_le 1) (Nat.le_succ 1) ⟨3, h3lt⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                htri_comp ⟨0, by omega⟩ ⟨2, h2lt⟩ ⟨3, h3lt⟩ (Nat.zero_le 2) (Nat.le_succ 2) ⟨1, h1lt⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                htri_comp ⟨0, by omega⟩ ⟨1, h1lt⟩ ⟨3, h3lt⟩ (Nat.zero_le 1) (by show (1 : Nat) ≤ 3; omega) ⟨2, h2lt⟩
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      let σ₀ : NerveSimplex E n :=
        { obj := objAt
          mor := morAt
          mor_id := hmor_id
          mor_comp := hmor_comp }
      refine ⟨yonedaSimp σ₀, ?_, ?_⟩
      · apply simpMap_ext; intro m σ
        refine nerveSimplex_ext ?_ ?_
        · funext a; dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve, σ₀]; exact (hf_obj σ a).symm
        · intro a b hab
          dsimp only [SimpMap.comp, yonedaSimp, hornIncl, nerve, σ₀, morAt]
          apply (homCast_eq_iff _ _ _ _).mpr
          have hpull_eq : (horn n ⟨0, by omega⟩).map (edgeOf a b hab) σ =
              edgeInHorn3 hn3 ⟨0, by omega⟩ (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab) := by
            apply Subtype.ext; apply simpHom_ext; intro x'; match x' with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hnat := f.nat (edgeOf a b hab) σ
          rw [hpull_eq] at hnat
          dsimp only [morFromHorn]
          have hstep : ∀ (x' y' : NerveSimplex E 1) (hxy : x' = y')
              (h0 : x'.obj ⟨0, by decide⟩ = objAt (σ.1.fn a)) (h1' : x'.obj ⟨1, by decide⟩ = objAt (σ.1.fn b))
              (h0' : y'.obj ⟨0, by decide⟩ = objAt (σ.1.fn a)) (h1'' : y'.obj ⟨1, by decide⟩ = objAt (σ.1.fn b)),
              homCast h0 h1' (x'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
              homCast h0' h1'' (y'.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
            intro x' y' hxy _ _ _ _; subst hxy; rfl
          exact (hstep ((nerve E).map (edgeOf a b hab) (f.app m σ))
            (f.app 1 (edgeInHorn3 hn3 ⟨0, by omega⟩ (σ.1.fn a) (σ.1.fn b) (σ.1.mono a b hab)))
            hnat.symm _ _ _ _).symm
      · apply simpMap_ext; intro m φ
        have htop : (nerveMap p).app n σ₀ = g.app n (simplexCat.id n) := by
          refine nerveSimplex_ext ?_ ?_
          · funext i; exact hg_obj i
          · intro i j hij
            dsimp only [nerveMap, σ₀]
            erw [hp_morAt i j hij, homCast_trans, homCast_rfl]
        dsimp only [SimpMap.comp, yonedaSimp]
        exact ((nerveMap p).nat φ σ₀).trans ((congrArg ((nerve C).map φ) htop).trans (g.nat φ (simplexCat.id n)).symm)

private lemma nerveMap_isInfCocartFib {E C : Cat} (p : Functor E C) (cf : ClovenCocartFib p) :
    IsInfCocartFib (nerveMap p) := by
  refine ⟨nerveMap_isInnerFib p, fun x s hxs => ?_⟩
  let x₀ : E.Obj := x.obj ⟨0, by decide⟩
  have hx0 : s.obj ⟨0, by decide⟩ = p.obj x₀ :=
    congrArg (fun τ : NerveSimplex C 0 => τ.obj ⟨0, by decide⟩) hxs
  let f : C.Hom (p.obj x₀) (s.obj ⟨1, by decide⟩) :=
    homCast hx0 rfl (s.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  let y := cf.liftObj x₀ f
  let u := cf.liftMor x₀ f
  refine ⟨morToEdge u, ?_, ?_, (cocart_iff_infCocartEdge p u).mpr (cf.liftMor_cocart x₀ f)⟩
  · refine nerveSimplex_ext ?_ ?_
    · funext a; match a with | ⟨0, _⟩ => rfl
    · intro a b hab; match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (x.mor_id ⟨0, by decide⟩).symm
  · refine nerveSimplex_ext ?_ ?_
    · funext a; match a with
      | ⟨0, _⟩ => exact hx0.symm
      | ⟨1, _⟩ => exact cf.liftObj_proj x₀ f
    · intro a b hab
      match a, b, hab with
      | ⟨0, _⟩, ⟨0, _⟩, _ =>
        dsimp only [nerveMap, morToEdge]
        erw [p.map_id, homCast_id, s.mor_id]
      | ⟨1, _⟩, ⟨1, _⟩, _ =>
        dsimp only [nerveMap, morToEdge]
        erw [p.map_id, homCast_id, s.mor_id]
      | ⟨0, _⟩, ⟨1, _⟩, _ =>
        dsimp only [nerveMap, morToEdge]
        have hstep : ∀ {A B : C.Obj} (hA : A = s.obj ⟨0, by decide⟩) (hB : B = s.obj ⟨1, by decide⟩)
            (m : C.Hom A B), homCast rfl hB m = homCast hA.symm rfl (s.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) →
            homCast hA hB m = s.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
          intro A B hA hB m hm; subst hA; subst hB; exact hm
        exact hstep hx0.symm (cf.liftObj_proj x₀ f) (p.map u) (cf.liftMor_proj x₀ f)
      | ⟨1, _⟩, ⟨0, _⟩, h' => exact False.elim (by have := Fin.le_def.mp h'; dsimp at this; omega)

private lemma part3a (E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p) :
    IsInfCocartFib (nerveMap p) ∧
    (∀ (x y : E.Obj) (u : E.Hom x y),
      IsInfCocartEdge (nerveMap p) (morToEdge u) ↔ IsCocartesian p u) ∧
    IsInfCocartFib (nerveMap (postcompFun (opCat simplexCat) p)) :=
  ⟨nerveMap_isInfCocartFib p cf,
   fun _ _ u => cocart_iff_infCocartEdge p u,
   nerveMap_isInfCocartFib (postcompFun (opCat simplexCat) p) (clovenPostcomp (opCat simplexCat) p cf)⟩

/-! ### Section 5: Part (3b) — Cocartesian Pushforward Preserves Fiberwise Simplicial Homotopies -/

private lemma part3b (E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p)
    (X Y : Functor (opCat simplexCat) C) (α : NatTrans X Y)
    (E₁ E₂ : Functor (opCat simplexCat) E)
    (hE₁ : Functor.comp p E₁ = X) (hE₂ : Functor.comp p E₂ = X)
    (u v : NatTrans E₁ E₂)
    (hH : Nonempty (FiberSimpHomotopy p hE₁ hE₂ u v)) :
    ∃ (F₁ F₂ : (SimpObjCat E).Obj)
      (hF₁ : Functor.comp p F₁ = Y) (hF₂ : Functor.comp p F₂ = Y)
      (l₁ : (SimpObjCat E).Hom E₁ F₁) (l₂ : (SimpObjCat E).Hom E₂ F₂)
      (u' v' : (SimpObjCat E).Hom F₁ F₂),
      IsCocartesian (postcompFun (opCat simplexCat) p) l₁ ∧
      IsCocartesian (postcompFun (opCat simplexCat) p) l₂ ∧
      homCast hE₁ hF₁ ((postcompFun (opCat simplexCat) p).map l₁) = α ∧
      homCast hE₂ hF₂ ((postcompFun (opCat simplexCat) p).map l₂) = α ∧
      (SimpObjCat E).comp u' l₁ = (SimpObjCat E).comp l₂ u ∧
      (SimpObjCat E).comp v' l₁ = (SimpObjCat E).comp l₂ v ∧
      Nonempty (FiberSimpHomotopy p hF₁ hF₂ u' v') := by
  rcases hH with ⟨H⟩
  let sP := postcompFun (opCat simplexCat) p
  let cfS := clovenPostcomp (opCat simplexCat) p cf
  let α₁ : (SimpObjCat C).Hom (sP.obj E₁) Y := homCast hE₁.symm rfl α
  let α₂ : (SimpObjCat C).Hom (sP.obj E₂) Y := homCast hE₂.symm rfl α
  let F₁ : Functor (opCat simplexCat) E := cfS.liftObj E₁ α₁
  let F₂ : Functor (opCat simplexCat) E := cfS.liftObj E₂ α₂
  have hF₁ : Functor.comp p F₁ = Y := cfS.liftObj_proj E₁ α₁
  have hF₂ : Functor.comp p F₂ = Y := cfS.liftObj_proj E₂ α₂
  let l₁ : NatTrans E₁ F₁ := cfS.liftMor E₁ α₁
  let l₂ : NatTrans E₂ F₂ := cfS.liftMor E₂ α₂
  have hl₁_coc : IsCocartesian sP l₁ := cfS.liftMor_cocart E₁ α₁
  have hl₂_coc : IsCocartesian sP l₂ := cfS.liftMor_cocart E₂ α₂
  have hcast_lift : ∀ {A B : (SimpObjCat C).Obj} (hA : A = X) (hB : B = Y) (f : (SimpObjCat C).Hom A B),
      homCast rfl hB f = homCast hA.symm rfl α → homCast hA hB f = α := by
    intro A B hA hB f hf; subst hA; subst hB; exact hf
  have hl₁_p : homCast hE₁ hF₁ (sP.map l₁) = α := hcast_lift hE₁ hF₁ (sP.map l₁) (cfS.liftMor_proj E₁ α₁)
  have hl₂_p : homCast hE₂ hF₂ (sP.map l₂) = α := hcast_lift hE₂ hF₂ (sP.map l₂) (cfS.liftMor_proj E₂ α₂)
  -- Componentwise helpers for l₁, l₂
  have hl₁_coc_n : ∀ n, IsCocartesian p (l₁.app n) := (part2 (opCat simplexCat) E C p cf).2 E₁ F₁ l₁ |>.mp hl₁_coc
  have hcast_app : ∀ {A₁ A₂ B₁ B₂ : (SimpObjCat C).Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (τ : (SimpObjCat C).Hom A₁ B₁) (n : Nat),
      (homCast hA hB τ).app n = homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (τ.app n) := by
    intro _ _ _ _ hA hB _ _; subst hA; subst hB; rfl
  have hl₁_p_n : ∀ n, homCast (congrArg (fun K => K.obj n) hE₁) (congrArg (fun K => K.obj n) hF₁) (p.map (l₁.app n)) = α.app n :=
    fun n => (hcast_app hE₁ hF₁ (sP.map l₁) n).symm.trans (congrArg (fun τ : NatTrans _ _ => τ.app n) hl₁_p)
  have hl₂_p_n : ∀ n, homCast (congrArg (fun K => K.obj n) hE₂) (congrArg (fun K => K.obj n) hF₂) (p.map (l₂.app n)) = α.app n :=
    fun n => (hcast_app hE₂ hF₂ (sP.map l₂) n).symm.trans (congrArg (fun τ : NatTrans _ _ => τ.app n) hl₂_p)
  -- Helper: p.map (u.app n) and p.map (v.app n) are id_X (from d0_h0, dn1_hn, and simplicial identities!)
  let h_id_Y : (SimpObjCat C).Hom (sP.obj F₁) (sP.obj F₂) := homCast hF₁.symm hF₂.symm ((SimpObjCat C).id Y)
  have hpu_n : ∀ (n : Nat), homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂) (p.map (u.app n)) = C.id (X.obj n) := by
    intro n
    rw [← H.d0_h0 n, p.map_comp]
    have hE2_map : homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂)
        (p.map (E₂.map (cofaceMap ⟨0, by omega⟩))) = X.map (cofaceMap ⟨0, by omega⟩) := by
      have haux : ∀ {F : Functor (opCat simplexCat) E} (hF : Functor.comp p F = X),
          homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF)
            (p.map (F.map (cofaceMap ⟨0, by omega⟩))) = X.map (cofaceMap ⟨0, by omega⟩) := by
        intro F hF; subst hF; rfl
      exact haux hE₂
    erw [← homCast_comp (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂),
        hE2_map, H.proj n ⟨0, by omega⟩, ← X.map_comp]
    have hcs : (opCat simplexCat).comp (cofaceMap ⟨0, by omega⟩) (codegMap ⟨0, by omega⟩) = (opCat simplexCat).id n := by
      apply simpHom_ext; intro a; apply Fin.ext; dsimp only [opCat, simplexCat]
      rw [codegMap_val, cofaceMap_val]; dsimp only; split <;> split <;> omega
    erw [hcs, X.map_id]
  have hpv_n : ∀ (n : Nat), homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂) (p.map (v.app n)) = C.id (X.obj n) := by
    intro n
    rw [← H.dn1_hn n, p.map_comp]
    have hE2_map : homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂)
        (p.map (E₂.map (cofaceMap ⟨n + 1, by omega⟩))) = X.map (cofaceMap ⟨n + 1, by omega⟩) := by
      have haux : ∀ {F : Functor (opCat simplexCat) E} (hF : Functor.comp p F = X),
          homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF)
            (p.map (F.map (cofaceMap ⟨n + 1, by omega⟩))) = X.map (cofaceMap ⟨n + 1, by omega⟩) := by
        intro F hF; subst hF; rfl
      exact haux hE₂
    erw [← homCast_comp (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂) (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₂),
        hE2_map, H.proj n ⟨n, by omega⟩, ← X.map_comp]
    have hcs : (opCat simplexCat).comp (cofaceMap ⟨n + 1, by omega⟩) (codegMap ⟨n, by omega⟩) = (opCat simplexCat).id n := by
      apply simpHom_ext; intro a; apply Fin.ext; dsimp only [opCat, simplexCat]
      rw [codegMap_val, cofaceMap_val]; dsimp only; split <;> split <;> omega
    erw [hcs, X.map_id]
  have hcomp_u : (SimpObjCat C).comp h_id_Y (sP.map l₁) = sP.map ((SimpObjCat E).comp l₂ u) := by
    apply natTrans_ext; intro n
    dsimp only [SimpObjCat, funCat, sP, postcompFun]
    erw [p.map_comp, hcast_app hF₁.symm hF₂.symm _ n]
    have h1 : p.map (l₁.app n) = homCast (congrArg (fun K => K.obj n) hE₁).symm (congrArg (fun K => K.obj n) hF₁).symm (α.app n) :=
      (homCast_eq_iff _ _ _ _).mp (hl₁_p_n n)
    have h2 : p.map (l₂.app n) = homCast (congrArg (fun K => K.obj n) hE₂).symm (congrArg (fun K => K.obj n) hF₂).symm (α.app n) :=
      (homCast_eq_iff _ _ _ _).mp (hl₂_p_n n)
    have h3 : p.map (u.app n) = homCast (congrArg (fun K => K.obj n) hE₁).symm (congrArg (fun K => K.obj n) hE₂).symm (C.id (X.obj n)) :=
      (homCast_eq_iff _ _ _ _).mp (hpu_n n)
    erw [h1, h2, h3, homCast_comp, homCast_comp, C.id_comp, C.comp_id]; rfl
  have hcomp_v : (SimpObjCat C).comp h_id_Y (sP.map l₁) = sP.map ((SimpObjCat E).comp l₂ v) := by
    apply natTrans_ext; intro n
    dsimp only [SimpObjCat, funCat, sP, postcompFun]
    erw [p.map_comp, hcast_app hF₁.symm hF₂.symm _ n]
    have h1 : p.map (l₁.app n) = homCast (congrArg (fun K => K.obj n) hE₁).symm (congrArg (fun K => K.obj n) hF₁).symm (α.app n) :=
      (homCast_eq_iff _ _ _ _).mp (hl₁_p_n n)
    have h2 : p.map (l₂.app n) = homCast (congrArg (fun K => K.obj n) hE₂).symm (congrArg (fun K => K.obj n) hF₂).symm (α.app n) :=
      (homCast_eq_iff _ _ _ _).mp (hl₂_p_n n)
    have h3 : p.map (v.app n) = homCast (congrArg (fun K => K.obj n) hE₁).symm (congrArg (fun K => K.obj n) hE₂).symm (C.id (X.obj n)) :=
      (homCast_eq_iff _ _ _ _).mp (hpv_n n)
    erw [h1, h2, h3, homCast_comp, homCast_comp, C.id_comp, C.comp_id]; rfl
  rcases hl₁_coc F₂ ((SimpObjCat E).comp l₂ u) h_id_Y hcomp_u with ⟨u', hu'p, hu'c, _⟩
  rcases hl₁_coc F₂ ((SimpObjCat E).comp l₂ v) h_id_Y hcomp_v with ⟨v', hv'p, hv'c, _⟩
  -- Now construct h' n i : F₁.obj n → F₂.obj (n + 1) via cocartesianness of l₁.app n!
  have hh'_ex : ∀ (n : Nat) (i : Fin (n + 1)),
      ∃ hni : E.Hom (F₁.obj n) (F₂.obj (n + 1)),
        p.map hni = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF₁).symm
          (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF₂).symm (Y.map (codegMap i)) ∧
        E.comp hni (l₁.app n) = E.comp (l₂.app (n + 1)) (H.h n i) := by
    intro n i
    let target : C.Hom (p.obj (F₁.obj n)) (p.obj (F₂.obj (n + 1))) :=
      homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF₁).symm
        (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF₂).symm (Y.map (codegMap i))
    have hcomp : C.comp target (p.map (l₁.app n)) = p.map (E.comp (l₂.app (n + 1)) (H.h n i)) := by
      rw [p.map_comp]
      have h1 : p.map (l₁.app n) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁).symm
          (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF₁).symm (α.app n) :=
        (homCast_eq_iff _ _ _ _).mp (hl₁_p_n n)
      have h2 : p.map (l₂.app (n + 1)) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂).symm
          (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF₂).symm (α.app (n + 1)) :=
        (homCast_eq_iff _ _ _ _).mp (hl₂_p_n (n + 1))
      have h3 : p.map (H.h n i) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hE₁).symm
          (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hE₂).symm (X.map (codegMap i)) :=
        (homCast_eq_iff _ _ _ _).mp (H.proj n i)
      rw [h1, h2, h3]
      dsimp only [target]
      erw [homCast_comp, homCast_comp]
      exact congrArg (homCast _ _) (α.naturality (codegMap i))
    rcases hl₁_coc_n n (F₂.obj (n + 1)) (E.comp (l₂.app (n + 1)) (H.h n i)) target hcomp with ⟨hni, hp1, hc1, _⟩
    exact ⟨hni, hp1, hc1⟩
  let h' (n : Nat) (i : Fin (n + 1)) : E.Hom (F₁.obj n) (F₂.obj (n + 1)) := Classical.choose (hh'_ex n i)
  have hh'_p : ∀ n i, p.map (h' n i) =
      homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj n) hF₁).symm
        (congrArg (fun K : Functor (opCat simplexCat) C => K.obj (n + 1)) hF₂).symm (Y.map (codegMap i)) :=
    fun n i => (Classical.choose_spec (hh'_ex n i)).1
  have hh'_c : ∀ n i, E.comp (h' n i) (l₁.app n) = E.comp (l₂.app (n + 1)) (H.h n i) :=
    fun n i => (Classical.choose_spec (hh'_ex n i)).2
  have hF_map_aux : ∀ {F : Functor (opCat simplexCat) E} (hF : Functor.comp p F = Y) {a b : Nat} (φ : SimpHom b a),
      p.map (F.map φ) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj a) hF).symm
        (congrArg (fun K : Functor (opCat simplexCat) C => K.obj b) hF).symm (Y.map φ) := by
    intro F hF a b φ; subst hF; rfl
  have hF₁_map : ∀ {a b : Nat} (φ : SimpHom b a),
      p.map (F₁.map φ) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj a) hF₁).symm
        (congrArg (fun K : Functor (opCat simplexCat) C => K.obj b) hF₁).symm (Y.map φ) :=
    fun φ => hF_map_aux hF₁ φ
  have hF₂_map : ∀ {a b : Nat} (φ : SimpHom b a),
      p.map (F₂.map φ) = homCast (congrArg (fun K : Functor (opCat simplexCat) C => K.obj a) hF₂).symm
        (congrArg (fun K : Functor (opCat simplexCat) C => K.obj b) hF₂).symm (Y.map φ) :=
    fun φ => hF_map_aux hF₂ φ
  have hnat_l₁ : ∀ {a b : Nat} (φ : SimpHom b a),
      E.comp (F₁.map φ) (l₁.app a) = E.comp (l₁.app b) (E₁.map φ) := fun φ => l₁.naturality φ
  have hnat_l₂ : ∀ {a b : Nat} (φ : SimpHom b a),
      E.comp (F₂.map φ) (l₂.app a) = E.comp (l₂.app b) (E₂.map φ) := fun φ => l₂.naturality φ
  -- Helper: simplicial identities in Δᵒᵖ are checked pointwise on Fin!
  let H' : FiberSimpHomotopy p hF₁ hF₂ u' v' :=
    { h := h'
      proj := fun n i => by rw [hh'_p n i, homCast_trans, homCast_rfl]
      d0_h0 := fun n => by
        apply cocart_unique (hl₁_coc_n n)
        · erw [p.map_comp, hF₂_map, hh'_p, homCast_comp, ← Y.map_comp]
          have hcs : (opCat simplexCat).comp (cofaceMap ⟨0, by omega⟩) (codegMap ⟨0, by omega⟩) = (opCat simplexCat).id n := by
            apply simpHom_ext; intro a; apply Fin.ext; dsimp only [opCat, simplexCat]
            rw [codegMap_val, cofaceMap_val]; dsimp only; split <;> split <;> omega
          erw [hcs, Y.map_id]
          have h1 := congrArg (fun τ : NatTrans _ _ => τ.app n) hu'p
          dsimp only [sP, postcompFun, h_id_Y] at h1
          exact (hcast_app hF₁.symm hF₂.symm ((SimpObjCat C).id Y) n).symm.trans h1.symm
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.d0_h0]
          exact (congrArg (fun τ : NatTrans _ _ => τ.app n) hu'c).symm
      dn1_hn := fun n => by
        apply cocart_unique (hl₁_coc_n n)
        · erw [p.map_comp, hF₂_map, hh'_p, homCast_comp, ← Y.map_comp]
          have hcs : (opCat simplexCat).comp (cofaceMap ⟨n + 1, by omega⟩) (codegMap ⟨n, by omega⟩) = (opCat simplexCat).id n := by
            apply simpHom_ext; intro a; apply Fin.ext; dsimp only [opCat, simplexCat]
            rw [codegMap_val, cofaceMap_val]; dsimp only; split <;> split <;> omega
          erw [hcs, Y.map_id]
          have h1 := congrArg (fun τ : NatTrans _ _ => τ.app n) hv'p
          dsimp only [sP, postcompFun, h_id_Y] at h1
          exact (hcast_app hF₁.symm hF₂.symm ((SimpObjCat C).id Y) n).symm.trans h1.symm
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.dn1_hn]
          exact (congrArg (fun τ : NatTrans _ _ => τ.app n) hv'c).symm
      d_h_lt := fun n i j hij => by
        apply cocart_unique (hl₁_coc_n (n + 1))
        · erw [p.map_comp, p.map_comp, hF₂_map, hh'_p, hh'_p, hF₁_map, homCast_comp, homCast_comp, ← Y.map_comp, ← Y.map_comp]
          congr 2
          apply simpHom_ext; intro a; apply Fin.ext
          dsimp only [opCat, simplexCat]
          rw [codegMap_val, cofaceMap_val, cofaceMap_val, codegMap_val]
          dsimp only; split <;> split <;> (try split) <;> (try split) <;> omega
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.d_h_lt n i j hij,
              ← E.assoc, ← hh'_c, E.assoc, ← hnat_l₁, ← E.assoc]
      d_h_eq := fun n j => by
        apply cocart_unique (hl₁_coc_n n)
        · erw [p.map_comp, p.map_comp, hF₂_map, hh'_p, hh'_p, homCast_comp, homCast_comp, ← Y.map_comp, ← Y.map_comp]
          congr 2
          apply simpHom_ext; intro a; apply Fin.ext
          dsimp only [opCat, simplexCat]
          rw [codegMap_val, cofaceMap_val, codegMap_val, cofaceMap_val]
          dsimp only; split <;> split <;> (try split) <;> omega
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.d_h_eq n j,
              ← E.assoc, ← hnat_l₂, E.assoc, ← hh'_c, ← E.assoc]
      d_h_gt := fun n i j hij => by
        apply cocart_unique (hl₁_coc_n (n + 1))
        · erw [p.map_comp, p.map_comp, hF₂_map, hh'_p, hh'_p, hF₁_map, homCast_comp, homCast_comp, ← Y.map_comp, ← Y.map_comp]
          congr 2
          apply simpHom_ext; intro a; apply Fin.ext
          dsimp only [opCat, simplexCat]
          rw [codegMap_val, cofaceMap_val, cofaceMap_val, codegMap_val]
          dsimp only; split <;> split <;> (try split) <;> (try split) <;> omega
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.d_h_gt n i j hij,
              ← E.assoc, ← hh'_c, E.assoc, ← hnat_l₁, ← E.assoc]
      s_h_le := fun n i j hij => by
        apply cocart_unique (hl₁_coc_n n)
        · erw [p.map_comp, p.map_comp, hF₂_map, hh'_p, hh'_p, hF₁_map, homCast_comp, homCast_comp, ← Y.map_comp, ← Y.map_comp]
          congr 2
          apply simpHom_ext; intro a; apply Fin.ext
          dsimp only [opCat, simplexCat]
          rw [codegMap_val, codegMap_val, codegMap_val, codegMap_val]
          dsimp only; split <;> split <;> (try split) <;> (try split) <;> omega
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.s_h_le n i j hij,
              ← E.assoc, ← hh'_c, E.assoc, ← hnat_l₁, ← E.assoc]
      s_h_gt := fun n i j hij => by
        apply cocart_unique (hl₁_coc_n n)
        · erw [p.map_comp, p.map_comp, hF₂_map, hh'_p, hh'_p, hF₁_map, homCast_comp, homCast_comp, ← Y.map_comp, ← Y.map_comp]
          congr 2
          apply simpHom_ext; intro a; apply Fin.ext
          dsimp only [opCat, simplexCat]
          rw [codegMap_val, codegMap_val, codegMap_val, codegMap_val]
          dsimp only; split <;> split <;> (try split) <;> (try split) <;> omega
        · erw [E.assoc, hh'_c, ← E.assoc, hnat_l₂, E.assoc, H.s_h_gt n i j hij,
              ← E.assoc, ← hh'_c, E.assoc, ← hnat_l₁, ← E.assoc] }
  exact ⟨F₁, F₂, hF₁, hF₂, l₁, l₂, u', v', hl₁_coc, hl₂_coc, hl₁_p, hl₂_p, hu'c, hv'c, ⟨H'⟩⟩

/-! ### Section 6: Part (4) — Concrete Non-Trivial Witness `cod : Ar(FinSet) → FinSet` -/

private def clovenCodFun : ClovenCocartFib codFun where
  liftObj := fun x {d} f => ⟨x.dom, d, fun i => f (x.arr i)⟩
  liftObj_proj := fun _ {_} _ => rfl
  liftMor := fun x {d} f => ⟨fun i => i, f, fun _ => rfl⟩
  liftMor_proj := fun _ {_} _ => rfl
  liftMor_cocart := fun x {d} f z v h hcomp => by
    refine ⟨⟨v.domMap, h, fun i => (v.comm i).trans (congrFun hcomp.symm (x.arr i))⟩, rfl, ?_, ?_⟩
    · cases v; dsimp only [arFinSetCat]; congr 1
    · intro w' hw'p hw'c
      cases w' with | mk wd wc wcomm =>
      dsimp only [codFun] at hw'p
      subst hw'p
      congr 1
      exact congrArg ArFinHom.domMap hw'c

private lemma part4 :
    Nonempty (ClovenCocartFib codFun) ∧
    ∃ (x y : arFinSetCat.Obj) (hx : codFun.obj x = (2 : Nat)),
      codFun.obj y = (2 : Nat) ∧ x ≠ y ∧
      ∃ (f : finSetCat.Hom (2 : Nat) (1 : Nat)) (z : arFinSetCat.Obj) (hz : codFun.obj z = (1 : Nat))
        (u : arFinSetCat.Hom x z),
        homCast hx hz (codFun.map u) = f ∧ IsCocartesian codFun u := by
  let x : ArFinObj := ⟨0, 2, Fin.elim0⟩
  let y : ArFinObj := ⟨1, 2, fun _ => ⟨0, by decide⟩⟩
  let f : Fin 2 → Fin 1 := fun _ => ⟨0, by decide⟩
  refine ⟨⟨clovenCodFun⟩, x, y, rfl, rfl, (fun h => Nat.zero_ne_one (congrArg ArFinObj.dom h)),
    f, clovenCodFun.liftObj x f, rfl, clovenCodFun.liftMor x f, rfl, clovenCodFun.liftMor_cocart x f⟩

end OMA.P_mo_470124

theorem OMA.solution : type_of% @OMA.S_mo_470124.main :=
  ⟨OMA.P_mo_470124.part1, OMA.P_mo_470124.part2, OMA.P_mo_470124.part3a,
   OMA.P_mo_470124.part3b, OMA.P_mo_470124.part4⟩

