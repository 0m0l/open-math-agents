import OMAStatements.S_mo_474767
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 474767 — Universal Property of `Cat` as the Free Lax Cocompletion of `1`

Pure constructive proof (zero `Classical.choice`) of all six clauses of `OMA.S_mo_474767.main`:
1. `LaxCocone K A X Y ≃ CatFun A (K.homCat X Y)`;
2. `LaxCocone cat2Cat A unitCat B ≃ CatFun A B`;
3. `HasLaxTensors cat2Cat` via `prodCat`;
4. Universal property of `Cat`: for any `(K, T)` and `X : K.Obj`, `tensor2Fun K T X` is
   lax-cocontinuous, evaluates at `unitCat` to `Iso1 K (E.onObj unitCat) X`, and any
   lax-cocontinuous `F : Cat → K` with `F(1) ≅ X` is 2-naturally isomorphic to `E`;
5. Positive witness: `IsEmpty (CatIso unitCat arrowCat)`;
6. Negative witness: `pi0Fun` preserves `unitCat` up to isomorphism yet
   `IsEmpty (CatIso (pi0Fun.onObj arrowCat) arrowCat)`.
-/

namespace OMA.P_mo_474767

open OMA.S_mo_474767

/-! ### 1. Basic Extensionality, `cast2` Lemmas, and Cocone Combinators -/

private theorem catFun_ext {A B : SmallCat} {F G : CatFun A B}
    (hObj : ∀ a, F.onObj a = G.onObj a)
    (hHom : ∀ {a b : A.Obj} (f : A.Hom a b),
      (hObj a) ▸ (hObj b) ▸ F.onHom f = G.onHom f) : F = G := by
  cases F with | mk Fo Fh Fid Fcp =>
  cases G with | mk Go Gh Gid Gcp =>
  dsimp only at hObj hHom
  have hO : Fo = Go := funext hObj
  cases hO
  have hH : @Fh = @Gh := by
    funext a b f
    exact hHom f
  cases hH
  rfl

private theorem natTrans_ext {A B : SmallCat} {F G : CatFun A B}
    {α β : NatTrans F G} (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α; cases β; congr 1; funext a; exact h a

private theorem laxCocone_ext {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    {c₁ c₂ : LaxCocone K A X Y}
    (hLeg : ∀ a, c₁.leg a = c₂.leg a)
    (hCell : ∀ {a b : A.Obj} (u : A.Hom a b),
      cast2 K (hLeg a) (hLeg b) (c₁.cell u) = c₂.cell u) : c₁ = c₂ := by
  cases c₁ with | mk l1 m1 id1 cp1 =>
  cases c₂ with | mk l2 m2 id2 cp2 =>
  dsimp only at hLeg hCell
  have hL : l1 = l2 := funext hLeg
  cases hL
  have hM : @m1 = @m2 := by
    funext a b u
    exact hCell u
  cases hM
  rfl

private theorem laxCoconeMod_ext {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    {c₁ c₂ : LaxCocone K A X Y} {μ ν : LaxCoconeMod c₁ c₂}
    (h : ∀ a, μ.comp a = ν.comp a) : μ = ν := by
  cases μ; cases ν; congr 1; funext a; exact h a

private theorem cast2_trans (K : Strict2Cat) {X Y : K.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : K.Hom1 X Y}
    (hf1 : f₁ = f₂) (hf2 : f₂ = f₃) (hg1 : g₁ = g₂) (hg2 : g₂ = g₃)
    (α : K.Hom2 f₁ g₁) :
    cast2 K hf2 hg2 (cast2 K hf1 hg1 α) = cast2 K (hf1.trans hf2) (hg1.trans hg2) α := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

private theorem cast2_id2 (K : Strict2Cat) {X Y : K.Obj} {f g : K.Hom1 X Y}
    (h : f = g) : cast2 K h h (K.id2 f) = K.id2 g := by
  cases h; rfl

private theorem cast2_vcomp (K : Strict2Cat) {X Y : K.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : K.Hom1 X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (β : K.Hom2 g₁ h₁) (α : K.Hom2 f₁ g₁) :
    cast2 K hf hh (K.vcomp β α) = K.vcomp (cast2 K hg hh β) (cast2 K hf hg α) := by
  cases hf; cases hg; cases hh; rfl

private theorem cast2_hcomp (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ f₃ f₄ : K.Hom1 X Y} {g₁ g₂ g₃ g₄ : K.Hom1 Y Z}
    (hf1 : f₁ = f₂) (hf2 : f₃ = f₄) (hg1 : g₁ = g₂) (hg2 : g₃ = g₄)
    (β : K.Hom2 g₁ g₃) (α : K.Hom2 f₁ f₃) :
    cast2 K (by rw [hg1, hf1]) (by rw [hg2, hf2]) (K.hcomp β α) =
      K.hcomp (cast2 K hg1 hg2 β) (cast2 K hf1 hf2 α) := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

private theorem cast2_eq_rec (K : Strict2Cat) {X Y : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) :
    cast2 K hf hg α = hf ▸ hg ▸ α := by
  cases hf; cases hg; rfl

private theorem laxCocone_cell_of_eq {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    {c₁ c₂ : LaxCocone K A X Y} (h : c₁ = c₂) {a b : A.Obj} (u : A.Hom a b) :
    cast2 K (congrArg (fun c => c.leg a) h) (congrArg (fun c => c.leg b) h) (c₁.cell u) = c₂.cell u := by
  cases h; rfl

private def Iso1.symm {K : Strict2Cat} {X Y : K.Obj} (e : Iso1 K X Y) : Iso1 K Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

private theorem hcomp_iso_cancel_right (K : Strict2Cat) {X₁ X₂ Y : K.Obj}
    (e : Iso1 K X₁ X₂) {g₁ g₂ : K.Hom1 X₂ Y} (α : K.Hom2 g₁ g₂) :
    cast2 K (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
            (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
      (K.hcomp (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv)) = α := by
  have h1 := K.hcomp_assoc α (K.id2 e.hom) (K.id2 e.inv)
  rw [← cast2_eq_rec, K.hcomp_id2] at h1
  have h2 : cast2 K (by rw [e.hom_inv]) (by rw [e.hom_inv])
      (K.hcomp α (K.id2 (K.comp1 e.hom e.inv))) = K.hcomp α (K.id2 (K.id1 X₂)) := by
    have := cast2_hcomp K e.hom_inv e.hom_inv rfl rfl α (K.id2 (K.comp1 e.hom e.inv))
    rw [cast2_id2] at this; exact this
  have h3 := K.hcomp_id1_right α
  rw [← cast2_eq_rec] at h3
  calc cast2 K _ _ (K.hcomp (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv))
      = cast2 K (K.comp1_id1 g₁) (K.comp1_id1 g₂)
          (cast2 K (by rw [e.hom_inv]) (by rw [e.hom_inv])
            (cast2 K (K.comp1_assoc g₁ e.hom e.inv) (K.comp1_assoc g₂ e.hom e.inv)
              (K.hcomp (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv)))) := by
          rw [cast2_trans, cast2_trans]
    _ = cast2 K (K.comp1_id1 g₁) (K.comp1_id1 g₂) (K.hcomp α (K.id2 (K.id1 X₂))) := by
          rw [h1, h2]
    _ = α := h3

private theorem postcomp_id1 {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    (c : LaxCocone K A X Y) : c.postcomp (K.id1 Y) = c :=
  laxCocone_ext (fun a => K.id1_comp1 (c.leg a)) (fun u => (cast2_eq_rec K _ _ _).trans (K.hcomp_id1_left (c.cell u)))

private theorem postcomp_comp1 {K : Strict2Cat} {A : SmallCat} {X Y Z W : K.Obj}
    (k : K.Hom1 Z W) (h : K.Hom1 Y Z) (c : LaxCocone K A X Y) :
    (c.postcomp h).postcomp k = c.postcomp (K.comp1 k h) := by
  refine laxCocone_ext (fun a => (K.comp1_assoc k h (c.leg a)).symm) (fun {a b} u => ?_)
  have h1 : cast2 K (K.comp1_assoc k h (c.leg a)) (K.comp1_assoc k h (c.leg b))
      (K.hcomp (K.hcomp (K.id2 k) (K.id2 h)) (c.cell u)) =
      K.hcomp (K.id2 k) (K.hcomp (K.id2 h) (c.cell u)) := by
    rw [cast2_eq_rec]; exact K.hcomp_assoc _ _ _
  have h2 := congrArg (cast2 K (K.comp1_assoc k h (c.leg a)).symm
                               (K.comp1_assoc k h (c.leg b)).symm) h1.symm
  rw [cast2_trans] at h2
  refine h2.trans ?_
  change K.hcomp (K.hcomp (K.id2 k) (K.id2 h)) (c.cell u) = K.hcomp (K.id2 (K.comp1 k h)) (c.cell u)
  rw [K.hcomp_id2]

private def reindexCocone {K : Strict2Cat} {A B : SmallCat} {X Y : K.Obj}
    (G : CatFun A B) (c : LaxCocone K B X Y) : LaxCocone K A X Y where
  leg a := c.leg (G.onObj a)
  cell u := c.cell (G.onHom u)
  cell_id a := by rw [G.map_id, c.cell_id]
  cell_comp v u := by rw [G.map_comp, c.cell_comp]

private theorem reindexCocone_postcomp {K : Strict2Cat} {A B : SmallCat} {X Y Z : K.Obj}
    (G : CatFun A B) (h : K.Hom1 Y Z) (c : LaxCocone K B X Y) :
    (reindexCocone G c).postcomp h = reindexCocone G (c.postcomp h) := rfl

private def precompCocone {K : Strict2Cat} {A : SmallCat} {X₁ X₂ Y : K.Obj}
    (f : K.Hom1 X₁ X₂) (c : LaxCocone K A X₂ Y) : LaxCocone K A X₁ Y where
  leg a := K.comp1 (c.leg a) f
  cell u := K.hcomp (c.cell u) (K.id2 f)
  cell_id a := by rw [c.cell_id, K.hcomp_id2]
  cell_comp v u := by rw [c.cell_comp, K.interchange, K.id2_vcomp]

private theorem precompCocone_id1 {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    (c : LaxCocone K A X Y) : precompCocone (K.id1 X) c = c :=
  laxCocone_ext (fun a => K.comp1_id1 (c.leg a)) (fun u => (cast2_eq_rec K _ _ _).trans (K.hcomp_id1_right (c.cell u)))

private theorem precompCocone_comp1 {K : Strict2Cat} {A : SmallCat} {X₁ X₂ X₃ Y : K.Obj}
    (g : K.Hom1 X₂ X₃) (f : K.Hom1 X₁ X₂) (c : LaxCocone K A X₃ Y) :
    precompCocone f (precompCocone g c) = precompCocone (K.comp1 g f) c :=
  laxCocone_ext (fun a => K.comp1_assoc (c.leg a) g f) (fun u => (cast2_eq_rec K _ _ _).trans ((K.hcomp_assoc (c.cell u) (K.id2 g) (K.id2 f)).trans
      (congrArg (K.hcomp (c.cell u)) (K.hcomp_id2 g f))))

private theorem precompCocone_postcomp {K : Strict2Cat} {A : SmallCat} {X₁ X₂ Y Z : K.Obj}
    (f : K.Hom1 X₁ X₂) (h : K.Hom1 Y Z) (c : LaxCocone K A X₂ Y) :
    (precompCocone f c).postcomp h = precompCocone f (c.postcomp h) := by
  refine laxCocone_ext (fun a => (K.comp1_assoc h (c.leg a) f).symm) (fun {a b} u => ?_)
  have h1 : cast2 K (K.comp1_assoc h (c.leg a) f) (K.comp1_assoc h (c.leg b) f)
      (K.hcomp (K.hcomp (K.id2 h) (c.cell u)) (K.id2 f)) =
      K.hcomp (K.id2 h) (K.hcomp (c.cell u) (K.id2 f)) := by
    rw [cast2_eq_rec]; exact K.hcomp_assoc _ _ _
  have h2 := congrArg (cast2 K (K.comp1_assoc h (c.leg a) f).symm
                               (K.comp1_assoc h (c.leg b) f).symm) h1.symm
  rw [cast2_trans] at h2
  exact h2

/-! ### 2. Clauses 1 & 2: Lax Cocones as Functors and Canonical Presentation of `Cat` -/

private def laxCoconeEquivCatFun (K : Strict2Cat) (A : SmallCat) (X Y : K.Obj) :
    LaxCocone K A X Y ≃ CatFun A (K.homCat X Y) where
  toFun c := ⟨c.leg, c.cell, c.cell_id, c.cell_comp⟩
  invFun F := ⟨F.onObj, F.onHom, F.map_id, F.map_comp⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def catLaxCoconeEquiv (A B : SmallCat) :
    LaxCocone cat2Cat A unitCat B ≃ CatFun A B where
  toFun c :=
    { onObj := fun a => (c.leg a).onObj PUnit.unit
      onHom := fun u => (c.cell u).app PUnit.unit
      map_id := fun a => by
        rw [c.cell_id]; rfl
      map_comp := fun v u => by
        rw [c.cell_comp]; rfl }
  invFun F := (catCanonicalCocone A).postcomp F
  left_inv c := by
    refine laxCocone_ext (fun a => ?_) (fun {a b} u => ?_)
    · refine catFun_ext (fun p => by cases p; rfl) (fun {x y} m => ?_)
      cases x; cases y; cases m
      exact (congrArg (fun t => t.app PUnit.unit) (c.cell_id a)).trans ((c.leg a).map_id PUnit.unit).symm
    · have hcast : ∀ {F₁ F₂ G₁ G₂ : CatFun unitCat B} (hF : F₁ = F₂) (hG : G₁ = G₂)
          (α : NatTrans F₁ G₁) (β : NatTrans F₂ G₂),
          (∀ p, (congrArg (fun Z => Z.onObj p) hF) ▸ (congrArg (fun Z => Z.onObj p) hG) ▸ α.app p = β.app p) →
          cast2 cat2Cat hF hG α = β := by
        intro F₁ F₂ G₁ G₂ hF hG α β h
        cases hF; cases hG; exact natTrans_ext h
      apply hcast
      intro p; cases p
      change B.comp (B.id _) ((c.cell u).app PUnit.unit) = (c.cell u).app PUnit.unit
      exact B.id_comp _
  right_inv F := by
    refine catFun_ext (fun _ => rfl) (fun {a b} u => ?_)
    change B.comp (B.id (F.onObj b)) (F.onHom u) = F.onHom u
    exact B.id_comp _

/-! ### 3. Clause 3: `HasLaxTensors cat2Cat` via `prodCat` -/

private def catHasLaxTensors : HasLaxTensors cat2Cat where
  tensor A X := prodCat A X
  univCocone A X :=
    { leg := fun a =>
        { onObj := fun x => (a, x)
          onHom := fun f => (A.id a, f)
          map_id := fun _ => rfl
          map_comp := fun g f => by
            change (A.id a, X.comp g f) = (A.comp (A.id a) (A.id a), X.comp g f)
            rw [A.id_comp] }
      cell := fun {a b} u =>
        { app := fun x => (u, X.id x)
          naturality := fun {x y} f => by
            change (A.comp u (A.id a), X.comp (X.id y) f) = (A.comp (A.id b) u, X.comp f (X.id x))
            rw [A.comp_id, A.id_comp, X.id_comp, X.comp_id] }
      cell_id := fun _ => rfl
      cell_comp := fun v u => by
        apply natTrans_ext; intro x
        change (A.comp v u, X.id x) = (A.comp v u, X.comp (X.id x) (X.id x))
        rw [X.id_comp] }
  desc1 {A X Y} c :=
    { onObj := fun p => (c.leg p.1).onObj p.2
      onHom := fun {p q} uf => Y.comp ((c.cell uf.1).app q.2) ((c.leg p.1).onHom uf.2)
      map_id := fun p => by
        change Y.comp ((c.cell (A.id p.1)).app p.2) ((c.leg p.1).onHom (X.id p.2)) =
          Y.id ((c.leg p.1).onObj p.2)
        rw [c.cell_id, (c.leg p.1).map_id]; exact Y.id_comp _
      map_comp := fun {p q r} vg uf => by
        change Y.comp ((c.cell (A.comp vg.1 uf.1)).app r.2) ((c.leg p.1).onHom (X.comp vg.2 uf.2)) =
          Y.comp (Y.comp ((c.cell vg.1).app r.2) ((c.leg q.1).onHom vg.2))
                 (Y.comp ((c.cell uf.1).app q.2) ((c.leg p.1).onHom uf.2))
        rw [c.cell_comp, (c.leg p.1).map_comp]
        change Y.comp (Y.comp ((c.cell vg.1).app r.2) ((c.cell uf.1).app r.2))
                      (Y.comp ((c.leg p.1).onHom vg.2) ((c.leg p.1).onHom uf.2)) = _
        rw [Y.comp_assoc, ← Y.comp_assoc ((c.cell uf.1).app r.2),
            (c.cell uf.1).naturality vg.2, Y.comp_assoc, ← Y.comp_assoc] }
  desc1_spec {A X Y} c := by
    refine laxCocone_ext (fun a => ?_) (fun {a b} u => ?_)
    · refine catFun_ext (fun _ => rfl) (fun {x y} f => ?_)
      change Y.comp ((c.cell (A.id a)).app y) ((c.leg a).onHom f) = (c.leg a).onHom f
      rw [c.cell_id]; exact Y.id_comp _
    · have hcast : ∀ {F₁ F₂ G₁ G₂ : CatFun X Y} (hF : F₁ = F₂) (hG : G₁ = G₂)
          (α : NatTrans F₁ G₁) (β : NatTrans F₂ G₂),
          (∀ x, (congrArg (fun Z => Z.onObj x) hF) ▸ (congrArg (fun Z => Z.onObj x) hG) ▸ α.app x = β.app x) →
          cast2 cat2Cat hF hG α = β := by
        intro F₁ F₂ G₁ G₂ hF hG α β h; cases hF; cases hG; exact natTrans_ext h
      apply hcast; intro x
      change Y.comp (Y.id _) (Y.comp ((c.cell u).app x) ((c.leg a).onHom (X.id x))) = (c.cell u).app x
      rw [Y.id_comp, (c.leg a).map_id, Y.comp_id]
  desc1_uniq {A X Y} h := by
    refine catFun_ext (fun _ => rfl) (fun {p q} uf => ?_)
    cases p with | mk a x =>
    cases q with | mk b y =>
    cases uf with | mk u f =>
    have h1 : Y.comp (Y.id (h.onObj (b, y))) (h.onHom (a := (a, y)) (b := (b, y)) (u, X.id y)) =
        h.onHom (a := (a, y)) (b := (b, y)) (u, X.id y) := Y.id_comp _
    have h2 : Y.comp (h.onHom (a := (a, y)) (b := (b, y)) (u, X.id y))
                     (h.onHom (a := (a, x)) (b := (a, y)) (A.id a, f)) =
        h.onHom (a := (a, x)) (b := (b, y)) (A.comp u (A.id a), X.comp (X.id y) f) :=
      (h.map_comp (a := (a, x)) (b := (a, y)) (c := (b, y)) (u, X.id y) (A.id a, f)).symm
    have h3 : ((A.comp u (A.id a), X.comp (X.id y) f) : (prodCat A X).Hom (a, x) (b, y)) = (u, f) := by
      rw [A.comp_id, X.id_comp]
    exact (congrArg (fun z => Y.comp z (h.onHom (a := (a, x)) (b := (a, y)) (A.id a, f))) h1).trans
      (h2.trans (congrArg (h.onHom (a := (a, x)) (b := (b, y))) h3))
  desc2 {A X Y} {h₁ h₂} μ :=
    { app := fun p => (μ.comp p.1).app p.2
      naturality := fun {p q} uf => by
        cases p with | mk a x =>
        cases q with | mk b y =>
        cases uf with | mk u f =>
        have hnat := (μ.comp a).naturality f
        have hcoh := congrArg (fun t => t.app y) (μ.coh u)
        have hcoh' : Y.comp ((μ.comp b).app y) (h₁.onHom (a := (a, y)) (b := (b, y)) (u, X.id y)) =
                     Y.comp (h₂.onHom (a := (a, y)) (b := (b, y)) (u, X.id y)) ((μ.comp a).app y) :=
          (congrArg (Y.comp ((μ.comp b).app y)) (Y.id_comp _)).symm.trans
            (hcoh.trans (congrArg (fun z => Y.comp z ((μ.comp a).app y)) (Y.id_comp _)))
        have hsplit : (u, f) = (prodCat A X).comp (a := (a, x)) (b := (a, y)) (c := (b, y)) (u, X.id y) (A.id a, f) := by
          change (u, f) = (A.comp u (A.id a), X.comp (X.id y) f)
          rw [A.comp_id, X.id_comp]
        have hm1 := h₁.map_comp (a := (a, x)) (b := (a, y)) (c := (b, y)) (u, X.id y) (A.id a, f)
        have hm2 := h₂.map_comp (a := (a, x)) (b := (a, y)) (c := (b, y)) (u, X.id y) (A.id a, f)
        rw [hsplit, hm1, hm2]
        exact (Y.comp_assoc _ _ _).symm.trans
          ((congrArg (fun z => Y.comp z (h₁.onHom (a := (a, x)) (b := (a, y)) (A.id a, f))) hcoh').trans
            ((Y.comp_assoc _ _ _).trans
              ((congrArg (Y.comp (h₂.onHom (a := (a, y)) (b := (b, y)) (u, X.id y))) hnat).trans
                (Y.comp_assoc _ _ _).symm))) }
  desc2_spec {A X Y} {h₁ h₂} μ := by
    apply laxCoconeMod_ext; intro a
    apply natTrans_ext; intro x
    exact (congrArg (Y.comp ((μ.comp a).app x)) (h₁.map_id (a, x))).trans (Y.comp_id ((μ.comp a).app x))
  desc2_uniq {A X Y} {h₁ h₂} α := by
    apply natTrans_ext; intro p
    cases p with | mk a x =>
    exact (congrArg (Y.comp (α.app (a, x))) (h₁.map_id (a, x))).trans (Y.comp_id (α.app (a, x)))

/-! ### 4. Clause 4: Universal Property of `Cat` (`tensor2Fun` & 2-Natural Isomorphism) -/

private def tensor2FunOnHom1 (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} (G : CatFun A B) : K.Hom1 (T.tensor A X) (T.tensor B X) :=
  T.desc1 (reindexCocone G (T.univCocone B X))

private theorem tensor2Fun_leg_eq (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} (G : CatFun A B) (a : A.Obj) :
    K.comp1 (tensor2FunOnHom1 K T X G) ((T.univCocone A X).leg a) =
      (T.univCocone B X).leg (G.onObj a) :=
  congrArg (fun c => c.leg a) (T.desc1_spec (reindexCocone G (T.univCocone B X)))

private theorem tensor2Fun_cell_eq (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} (G : CatFun A B) {a b : A.Obj} (u : A.Hom a b) :
    cast2 K (tensor2Fun_leg_eq K T X G a) (tensor2Fun_leg_eq K T X G b)
      (K.hcomp (K.id2 (tensor2FunOnHom1 K T X G)) ((T.univCocone A X).cell u)) =
      (T.univCocone B X).cell (G.onHom u) := by
  exact laxCocone_cell_of_eq (T.desc1_spec (reindexCocone G (T.univCocone B X))) u

private def tensor2FunMod (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} {G₁ G₂ : CatFun A B} (α : NatTrans G₁ G₂) :
    LaxCoconeMod ((T.univCocone A X).postcomp (tensor2FunOnHom1 K T X G₁))
                 ((T.univCocone A X).postcomp (tensor2FunOnHom1 K T X G₂)) where
  comp := fun a =>
        cast2 K (tensor2Fun_leg_eq K T X G₁ a).symm (tensor2Fun_leg_eq K T X G₂ a).symm
          ((T.univCocone B X).cell (α.app a))
  coh := fun {a b} u => by
        have h1 := tensor2Fun_cell_eq K T X G₁ u
        have h2 := tensor2Fun_cell_eq K T X G₂ u
        have hnat : (T.univCocone B X).cell (B.comp (α.app b) (G₁.onHom u)) =
            (T.univCocone B X).cell (B.comp (G₂.onHom u) (α.app a)) :=
          congrArg (T.univCocone B X).cell (α.naturality u)
        rw [(T.univCocone B X).cell_comp, (T.univCocone B X).cell_comp] at hnat
        have hL : cast2 K (tensor2Fun_leg_eq K T X G₁ a) (tensor2Fun_leg_eq K T X G₂ b)
            (K.vcomp
              (cast2 K (tensor2Fun_leg_eq K T X G₁ b).symm (tensor2Fun_leg_eq K T X G₂ b).symm
                ((T.univCocone B X).cell (α.app b)))
              (K.hcomp (K.id2 (tensor2FunOnHom1 K T X G₁)) ((T.univCocone A X).cell u))) =
            K.vcomp ((T.univCocone B X).cell (α.app b)) ((T.univCocone B X).cell (G₁.onHom u)) := by
          rw [cast2_vcomp K (tensor2Fun_leg_eq K T X G₁ a) (tensor2Fun_leg_eq K T X G₁ b)
                (tensor2Fun_leg_eq K T X G₂ b), cast2_trans, h1]
          rfl
        have hR : cast2 K (tensor2Fun_leg_eq K T X G₁ a) (tensor2Fun_leg_eq K T X G₂ b)
            (K.vcomp
              (K.hcomp (K.id2 (tensor2FunOnHom1 K T X G₂)) ((T.univCocone A X).cell u))
              (cast2 K (tensor2Fun_leg_eq K T X G₁ a).symm (tensor2Fun_leg_eq K T X G₂ a).symm
                ((T.univCocone B X).cell (α.app a)))) =
            K.vcomp ((T.univCocone B X).cell (G₂.onHom u)) ((T.univCocone B X).cell (α.app a)) := by
          rw [cast2_vcomp K (tensor2Fun_leg_eq K T X G₁ a) (tensor2Fun_leg_eq K T X G₂ a)
                (tensor2Fun_leg_eq K T X G₂ b), cast2_trans, h2]
          rfl
        have hEq := hL.trans (hnat.trans hR.symm)
        have hInv := congrArg (cast2 K (tensor2Fun_leg_eq K T X G₁ a).symm
                                       (tensor2Fun_leg_eq K T X G₂ b).symm) hEq
        rw [cast2_trans, cast2_trans] at hInv
        exact hInv

private def tensor2FunOnHom2 (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} {G₁ G₂ : CatFun A B} (α : NatTrans G₁ G₂) :
    K.Hom2 (tensor2FunOnHom1 K T X G₁) (tensor2FunOnHom1 K T X G₂) :=
  T.desc2 (tensor2FunMod K T X α)

private theorem tensor2Fun_onHom2_spec (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj)
    {A B : SmallCat} {G₁ G₂ : CatFun A B} (α : NatTrans G₁ G₂) (a : A.Obj) :
    K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 ((T.univCocone A X).leg a)) =
      cast2 K (tensor2Fun_leg_eq K T X G₁ a).symm (tensor2Fun_leg_eq K T X G₂ a).symm
        ((T.univCocone B X).cell (α.app a)) :=
  congrArg (fun μ => μ.comp a) (T.desc2_spec (tensor2FunMod K T X α))

private def tensor2Fun (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj) :
    Strict2Fun cat2Cat K where
  onObj A := T.tensor A X
  onHom1 G := tensor2FunOnHom1 K T X G
  onHom2 α := tensor2FunOnHom2 K T X α
  map_id1 A := by
    dsimp only [cat2Cat]
    exact (congrArg T.desc1 (postcomp_id1 (T.univCocone A X)).symm).trans (T.desc1_uniq (K.id1 (T.tensor A X)))
  map_comp1 {A B C} H G := by
    dsimp only [cat2Cat]
    have h : reindexCocone (H.comp G) (T.univCocone C X) =
        (T.univCocone A X).postcomp (K.comp1 (tensor2FunOnHom1 K T X H) (tensor2FunOnHom1 K T X G)) := by
      refine (?_ : reindexCocone (H.comp G) (T.univCocone C X) =
          ((T.univCocone A X).postcomp (tensor2FunOnHom1 K T X G)).postcomp (tensor2FunOnHom1 K T X H)).trans
        (postcomp_comp1 _ _ _)
      exact (congrArg (reindexCocone G) (T.desc1_spec (reindexCocone H (T.univCocone C X))).symm).trans
        ((reindexCocone_postcomp G _ _).trans
          (congrArg (LaxCocone.postcomp _) (T.desc1_spec (reindexCocone G (T.univCocone B X))).symm))
    exact (congrArg T.desc1 h).trans (T.desc1_uniq _)
  map_id2 {A B} G := by
    have h : (T.univCocone A X).postcomp2 (tensor2FunOnHom2 K T X (NatTrans.id G)) =
        (T.univCocone A X).postcomp2 (K.id2 (tensor2FunOnHom1 K T X G)) := by
      apply laxCoconeMod_ext; intro a
      change K.hcomp (tensor2FunOnHom2 K T X (NatTrans.id G)) (K.id2 ((T.univCocone A X).leg a)) =
        K.hcomp (K.id2 (tensor2FunOnHom1 K T X G)) (K.id2 ((T.univCocone A X).leg a))
      rw [tensor2Fun_onHom2_spec K T X (NatTrans.id G) a, K.hcomp_id2]
      change cast2 K _ _ ((T.univCocone B X).cell (B.id (G.onObj a))) = _
      rw [(T.univCocone B X).cell_id, cast2_id2]
    exact (T.desc2_uniq _).symm.trans ((congrArg T.desc2 h).trans (T.desc2_uniq _))
  map_vcomp {A B} {G₁ G₂ G₃} β α := by
    dsimp only [cat2Cat]
    have h : (T.univCocone A X).postcomp2 (tensor2FunOnHom2 K T X (β.vcomp α)) =
        (T.univCocone A X).postcomp2 (K.vcomp (tensor2FunOnHom2 K T X β) (tensor2FunOnHom2 K T X α)) := by
      apply laxCoconeMod_ext; intro a
      dsimp only [LaxCocone.postcomp2]
      rw [tensor2Fun_onHom2_spec K T X (β.vcomp α) a,
          ← K.id2_vcomp (K.id2 ((T.univCocone A X).leg a)),
          ← K.interchange, tensor2Fun_onHom2_spec K T X β a, tensor2Fun_onHom2_spec K T X α a,
          ← cast2_vcomp K (tensor2Fun_leg_eq K T X G₁ a).symm
                          (tensor2Fun_leg_eq K T X G₂ a).symm
                          (tensor2Fun_leg_eq K T X G₃ a).symm]
      exact congrArg (cast2 K _ _) ((T.univCocone B X).cell_comp (β.app a) (α.app a))
    exact (T.desc2_uniq _).symm.trans ((congrArg T.desc2 h).trans (T.desc2_uniq _))
  map_hcomp {A B C} {G₁ G₂} {H₁ H₂} β α := by
    dsimp only [cat2Cat]
    have h1 : K.comp1 (tensor2FunOnHom1 K T X H₁) (tensor2FunOnHom1 K T X G₁) =
        tensor2FunOnHom1 K T X (H₁.comp G₁) := by
      have hr : reindexCocone (H₁.comp G₁) (T.univCocone C X) =
          (T.univCocone A X).postcomp (K.comp1 (tensor2FunOnHom1 K T X H₁) (tensor2FunOnHom1 K T X G₁)) := by
        refine (?_ : reindexCocone (H₁.comp G₁) (T.univCocone C X) =
            ((T.univCocone A X).postcomp (tensor2FunOnHom1 K T X G₁)).postcomp (tensor2FunOnHom1 K T X H₁)).trans
          (postcomp_comp1 _ _ _)
        exact (congrArg (reindexCocone G₁) (T.desc1_spec (reindexCocone H₁ (T.univCocone C X))).symm).trans
          ((reindexCocone_postcomp G₁ _ _).trans
            (congrArg (LaxCocone.postcomp _) (T.desc1_spec (reindexCocone G₁ (T.univCocone B X))).symm))
      exact ((congrArg T.desc1 hr).trans (T.desc1_uniq _)).symm
    have h2 : K.comp1 (tensor2FunOnHom1 K T X H₂) (tensor2FunOnHom1 K T X G₂) =
        tensor2FunOnHom1 K T X (H₂.comp G₂) := by
      have hr : reindexCocone (H₂.comp G₂) (T.univCocone C X) =
          (T.univCocone A X).postcomp (K.comp1 (tensor2FunOnHom1 K T X H₂) (tensor2FunOnHom1 K T X G₂)) := by
        refine (?_ : reindexCocone (H₂.comp G₂) (T.univCocone C X) =
            ((T.univCocone A X).postcomp (tensor2FunOnHom1 K T X G₂)).postcomp (tensor2FunOnHom1 K T X H₂)).trans
          (postcomp_comp1 _ _ _)
        exact (congrArg (reindexCocone G₂) (T.desc1_spec (reindexCocone H₂ (T.univCocone C X))).symm).trans
          ((reindexCocone_postcomp G₂ _ _).trans
            (congrArg (LaxCocone.postcomp _) (T.desc1_spec (reindexCocone G₂ (T.univCocone B X))).symm))
      exact ((congrArg T.desc1 hr).trans (T.desc1_uniq _)).symm
    have hMod : (T.univCocone A X).postcomp2
          (cast2 K h1.symm h2.symm (tensor2FunOnHom2 K T X (β.hcomp α))) =
        (T.univCocone A X).postcomp2
          (K.hcomp (tensor2FunOnHom2 K T X β) (tensor2FunOnHom2 K T X α)) := by
      apply laxCoconeMod_ext; intro a
      change K.hcomp (cast2 K h1.symm h2.symm (tensor2FunOnHom2 K T X (β.hcomp α)))
                     (K.id2 ((T.univCocone A X).leg a)) =
             K.hcomp (K.hcomp (tensor2FunOnHom2 K T X β) (tensor2FunOnHom2 K T X α))
                     (K.id2 ((T.univCocone A X).leg a))
      have hL : K.hcomp (cast2 K h1.symm h2.symm (tensor2FunOnHom2 K T X (β.hcomp α)))
                        (K.id2 ((T.univCocone A X).leg a)) =
          cast2 K (by rw [h1.symm]) (by rw [h2.symm])
            (K.hcomp (tensor2FunOnHom2 K T X (β.hcomp α)) (K.id2 ((T.univCocone A X).leg a))) :=
        (cast2_hcomp K rfl rfl h1.symm h2.symm (tensor2FunOnHom2 K T X (β.hcomp α))
          (K.id2 ((T.univCocone A X).leg a))).symm
      rw [hL, tensor2Fun_onHom2_spec K T X (β.hcomp α) a, cast2_trans]
      have hAssoc : cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _)
          (K.hcomp (K.hcomp (tensor2FunOnHom2 K T X β) (tensor2FunOnHom2 K T X α))
                   (K.id2 ((T.univCocone A X).leg a))) =
          K.hcomp (tensor2FunOnHom2 K T X β)
                  (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 ((T.univCocone A X).leg a))) := by
        rw [cast2_eq_rec]; exact K.hcomp_assoc _ _ _
      rw [tensor2Fun_onHom2_spec K T X α a] at hAssoc
      have hR1 : K.hcomp (tensor2FunOnHom2 K T X β)
          (cast2 K (tensor2Fun_leg_eq K T X G₁ a).symm (tensor2Fun_leg_eq K T X G₂ a).symm
            ((T.univCocone B X).cell (α.app a))) =
          cast2 K (by rw [(tensor2Fun_leg_eq K T X G₁ a).symm])
                  (by rw [(tensor2Fun_leg_eq K T X G₂ a).symm])
            (K.hcomp (tensor2FunOnHom2 K T X β) ((T.univCocone B X).cell (α.app a))) := by
        exact (cast2_hcomp K (tensor2Fun_leg_eq K T X G₁ a).symm (tensor2Fun_leg_eq K T X G₂ a).symm rfl rfl _ _).symm
      rw [hR1] at hAssoc
      have hSplit : K.hcomp (tensor2FunOnHom2 K T X β) ((T.univCocone B X).cell (α.app a)) =
          K.vcomp
            (K.hcomp (tensor2FunOnHom2 K T X β) (K.id2 ((T.univCocone B X).leg (G₂.onObj a))))
            (K.hcomp (K.id2 (tensor2FunOnHom1 K T X H₁)) ((T.univCocone B X).cell (α.app a))) := by
        rw [K.interchange, K.vcomp_id2, K.id2_vcomp]
      rw [hSplit, tensor2Fun_onHom2_spec K T X β (G₂.onObj a)] at hAssoc
      have hCell := tensor2Fun_cell_eq K T X H₁ (α.app a)
      have hCell' : K.hcomp (K.id2 (tensor2FunOnHom1 K T X H₁)) ((T.univCocone B X).cell (α.app a)) =
          cast2 K (tensor2Fun_leg_eq K T X H₁ (G₁.onObj a)).symm
                  (tensor2Fun_leg_eq K T X H₁ (G₂.onObj a)).symm
            ((T.univCocone C X).cell (H₁.onHom (α.app a))) := by
        have hInv := congrArg (cast2 K (tensor2Fun_leg_eq K T X H₁ (G₁.onObj a)).symm
                                       (tensor2Fun_leg_eq K T X H₁ (G₂.onObj a)).symm) hCell
        rw [cast2_trans] at hInv; exact hInv
      rw [hCell', ← cast2_vcomp K (tensor2Fun_leg_eq K T X H₁ (G₁.onObj a)).symm
                                  (tensor2Fun_leg_eq K T X H₁ (G₂.onObj a)).symm
                                  (tensor2Fun_leg_eq K T X H₂ (G₂.onObj a)).symm,
          cast2_trans] at hAssoc
      have hInv := congrArg (cast2 K (K.comp1_assoc _ _ _).symm (K.comp1_assoc _ _ _).symm) hAssoc
      rw [cast2_trans, cast2_trans] at hInv
      exact (congrArg (cast2 K _ _) ((T.univCocone C X).cell_comp (β.app (G₂.onObj a)) (H₁.onHom (α.app a)))).trans hInv.symm
    exact (T.desc2_uniq _).symm.trans ((congrArg T.desc2 hMod).trans (T.desc2_uniq _))

/-- Canonical unit isomorphism `T.tensor unitCat X ≅ X`. -/
private def tensorUnitIso (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj) :
    Iso1 K (T.tensor unitCat X) X :=
  let idC : LaxCocone K unitCat X X :=
    { leg := fun _ => K.id1 X
      cell := fun _ => K.id2 (K.id1 X)
      cell_id := fun _ => rfl
      cell_comp := fun _ _ => (K.id2_vcomp _).symm }
  let hom : K.Hom1 (T.tensor unitCat X) X := T.desc1 idC
  let inv : K.Hom1 X (T.tensor unitCat X) := (T.univCocone unitCat X).leg PUnit.unit
  have hhom_inv : K.comp1 hom inv = K.id1 X :=
    congrArg (fun c => c.leg PUnit.unit) (T.desc1_spec idC)
  have hinv_hom : K.comp1 inv hom = K.id1 (T.tensor unitCat X) := by
    have hc : (T.univCocone unitCat X).postcomp (K.comp1 inv hom) =
        (T.univCocone unitCat X).postcomp (K.id1 (T.tensor unitCat X)) := by
      rw [← postcomp_comp1, T.desc1_spec, postcomp_id1]
      refine laxCocone_ext (fun p => by cases p; exact K.comp1_id1 inv) (fun {p q} u => ?_)
      cases p; cases q
      exact ((congrArg (cast2 K (K.comp1_id1 inv) (K.comp1_id1 inv)) (K.hcomp_id2 inv (K.id1 X))).trans
        (cast2_id2 K (K.comp1_id1 inv))).trans ((T.univCocone unitCat X).cell_id PUnit.unit).symm
    exact (T.desc1_uniq _).symm.trans ((congrArg T.desc1 hc).trans (T.desc1_uniq _))
  ⟨hom, inv, hinv_hom, hhom_inv⟩

private def hasLaxTensors_univCocone (K : Strict2Cat) (T : HasLaxTensors K)
    (A : SmallCat) (X : K.Obj) : IsUnivLaxCocone K (T.univCocone A X) where
  desc1 := T.desc1
  desc1_spec := T.desc1_spec
  desc1_uniq := T.desc1_uniq
  desc2 := T.desc2
  desc2_spec := T.desc2_spec
  desc2_uniq := T.desc2_uniq

private theorem hcomp_postcomp_cancel (K : Strict2Cat) {X₁ X₂ Y Z : K.Obj}
    (e : Iso1 K X₁ X₂) (h : K.Hom1 Y Z) {g₁ g₂ : K.Hom1 X₂ Y} (α : K.Hom2 g₁ g₂) :
    cast2 K (by rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
            (by rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
      (K.hcomp (K.hcomp (K.id2 h) (K.hcomp α (K.id2 e.hom))) (K.id2 e.inv)) =
      K.hcomp (K.id2 h) α := by
  have ha := K.hcomp_assoc (K.id2 h) (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv)
  rw [← cast2_eq_rec] at ha
  have hb := hcomp_iso_cancel_right K e α
  calc cast2 K _ _ (K.hcomp (K.hcomp (K.id2 h) (K.hcomp α (K.id2 e.hom))) (K.id2 e.inv))
      = cast2 K (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
                (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
          (cast2 K (K.comp1_assoc h _ e.inv) (K.comp1_assoc h _ e.inv)
            (K.hcomp (K.hcomp (K.id2 h) (K.hcomp α (K.id2 e.hom))) (K.id2 e.inv))) := by
          rw [cast2_trans]
    _ = cast2 K (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
                (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
          (K.hcomp (K.id2 h) (K.hcomp (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv))) := by
          rw [ha]
    _ = K.hcomp (K.id2 h)
          (cast2 K (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
                   (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1])
            (K.hcomp (K.hcomp α (K.id2 e.hom)) (K.id2 e.inv))) := by
          exact cast2_hcomp K _ _ rfl rfl (K.id2 h) _
    _ = K.hcomp (K.id2 h) α := by rw [hb]

private def precompIsoMod (K : Strict2Cat) {A : SmallCat} {X₁ X₂ P Y : K.Obj}
    (e : Iso1 K X₁ X₂) (c : LaxCocone K A X₂ P) {h₁ h₂ : K.Hom1 P Y}
    (μ : LaxCoconeMod ((precompCocone e.hom c).postcomp h₁) ((precompCocone e.hom c).postcomp h₂)) :
    LaxCoconeMod (c.postcomp h₁) (c.postcomp h₂) where
  comp a :=
    cast2 K (by dsimp only [LaxCocone.postcomp, precompCocone]; rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
            (by dsimp only [LaxCocone.postcomp, precompCocone]; rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
      (K.hcomp (μ.comp a) (K.id2 e.inv))
  coh {a b} u := by
    have h1 := congrArg (fun α => K.hcomp α (K.id2 e.inv)) (μ.coh u)
    rw [← K.id2_vcomp (K.id2 e.inv), ← K.interchange, ← K.interchange] at h1
    have heq1 : ∀ (h : K.Hom1 P Y) (x : A.Obj),
        K.comp1 (K.comp1 h (K.comp1 (c.leg x) e.hom)) e.inv = K.comp1 h (c.leg x) :=
      fun h x => by rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1]
    have h2 := congrArg (cast2 K (heq1 h₁ a) (heq1 h₂ b)) h1
    dsimp only [LaxCocone.postcomp, precompCocone] at h2
    rw [cast2_vcomp K (heq1 h₁ a) (heq1 h₁ b) (heq1 h₂ b),
        cast2_vcomp K (heq1 h₁ a) (heq1 h₂ a) (heq1 h₂ b)] at h2
    rw [hcomp_postcomp_cancel K e h₁ (c.cell u),
        hcomp_postcomp_cancel K e h₂ (c.cell u)] at h2
    exact h2

/-- Transport `IsUnivLaxCocone` along precomposition by a 1-isomorphism `e : X₁ ≅ X₂`. -/
private def univLaxCocone_precomp_iso (K : Strict2Cat) {A : SmallCat} {X₁ X₂ P : K.Obj}
    (e : Iso1 K X₁ X₂) {c : LaxCocone K A X₂ P} (hc : IsUnivLaxCocone K c) :
    IsUnivLaxCocone K (precompCocone e.hom c) where
  desc1 d := hc.desc1 (precompCocone e.inv d)
  desc1_spec d := by
    rw [precompCocone_postcomp, hc.desc1_spec, precompCocone_comp1, e.inv_hom, precompCocone_id1]
  desc1_uniq h := by
    rw [precompCocone_postcomp, precompCocone_comp1, e.hom_inv, precompCocone_id1, hc.desc1_uniq]
  desc2 μ := hc.desc2 (precompIsoMod K e c μ)
  desc2_spec {Y} {h₁ h₂} μ := by
    apply laxCoconeMod_ext; intro a
    have hsp : K.hcomp (hc.desc2 (precompIsoMod K e c μ)) (K.id2 (c.leg a)) =
        cast2 K (by dsimp only [LaxCocone.postcomp, precompCocone]; rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
                (by dsimp only [LaxCocone.postcomp, precompCocone]; rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1])
                (K.hcomp (μ.comp a) (K.id2 e.inv)) :=
      congrArg (fun ν => ν.comp a) (hc.desc2_spec (precompIsoMod K e c μ))
    change K.hcomp (hc.desc2 (precompIsoMod K e c μ)) (K.id2 (K.comp1 (c.leg a) e.hom)) = μ.comp a
    have hL : cast2 K (K.comp1_assoc h₁ (c.leg a) e.hom) (K.comp1_assoc h₂ (c.leg a) e.hom)
        (K.hcomp (K.hcomp (hc.desc2 (precompIsoMod K e c μ)) (K.id2 (c.leg a))) (K.id2 e.hom)) =
        K.hcomp (hc.desc2 (precompIsoMod K e c μ)) (K.id2 (K.comp1 (c.leg a) e.hom)) := by
      rw [cast2_eq_rec, ← K.hcomp_id2 (c.leg a) e.hom]
      exact K.hcomp_assoc _ _ _
    rw [← hL, hsp]
    have hR := cast2_hcomp K rfl rfl
      (by rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1] :
        K.comp1 (K.comp1 h₁ (K.comp1 (c.leg a) e.hom)) e.inv = K.comp1 h₁ (c.leg a))
      (by rw [K.comp1_assoc, K.comp1_assoc, e.hom_inv, K.comp1_id1] :
        K.comp1 (K.comp1 h₂ (K.comp1 (c.leg a) e.hom)) e.inv = K.comp1 h₂ (c.leg a))
      (K.hcomp (μ.comp a) (K.id2 e.inv)) (K.id2 e.hom)
    rw [cast2_id2] at hR
    exact (congrArg (cast2 K _ _) hR.symm).trans
      ((cast2_trans K _ _ _ _ _).trans (hcomp_iso_cancel_right K { hom := e.inv, inv := e.hom, inv_hom := e.hom_inv, hom_inv := e.inv_hom } (μ.comp a)))
  desc2_uniq {Y} {h₁ h₂} α := by
    have hmod : precompIsoMod K e c ((precompCocone e.hom c).postcomp2 α) = c.postcomp2 α := by
      apply laxCoconeMod_ext; intro a
      dsimp only [precompIsoMod, LaxCocone.postcomp2, precompCocone]
      have h1 : cast2 K (K.comp1_assoc h₁ (c.leg a) e.hom) (K.comp1_assoc h₂ (c.leg a) e.hom)
          (K.hcomp (K.hcomp α (K.id2 (c.leg a))) (K.id2 e.hom)) =
          K.hcomp α (K.id2 (K.comp1 (c.leg a) e.hom)) := by
        rw [cast2_eq_rec, ← K.hcomp_id2]; exact K.hcomp_assoc _ _ _
      rw [← h1]
      have h2 := cast2_hcomp K rfl rfl (K.comp1_assoc h₁ (c.leg a) e.hom)
        (K.comp1_assoc h₂ (c.leg a) e.hom) (K.hcomp (K.hcomp α (K.id2 (c.leg a))) (K.id2 e.hom))
        (K.id2 e.inv)
      rw [cast2_id2] at h2
      exact (congrArg (cast2 K _ _) h2.symm).trans
        ((cast2_trans K _ _ _ _ _).trans (hcomp_iso_cancel_right K e (K.hcomp α (K.id2 (c.leg a)))))
    exact (congrArg hc.desc2 hmod).trans (hc.desc2_uniq α)

private def tensor2Fun_isLaxCocont (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj) :
    IsLaxCocont K (tensor2Fun K T X) := fun A =>
  let e : Iso1 K (T.tensor unitCat X) X := tensorUnitIso K T X
  have heq : (tensor2Fun K T X).mapCocone (catCanonicalCocone A) =
      precompCocone e.hom (T.univCocone A X) := by
    refine laxCocone_ext (fun a => ?_) (fun {a b} u => ?_)
    · have h1 : (T.univCocone unitCat X).postcomp
          ((tensor2Fun K T X).onHom1 ((catCanonicalCocone A).leg a)) =
          (T.univCocone unitCat X).postcomp (K.comp1 ((T.univCocone A X).leg a) e.hom) := by
        rw [← postcomp_comp1]
        change (T.univCocone unitCat X).postcomp (T.desc1 (reindexCocone ((catCanonicalCocone A).leg a) (T.univCocone A X))) = _
        rw [T.desc1_spec]
        have hehom : (T.univCocone unitCat X).postcomp e.hom =
            { leg := fun _ => K.id1 X
              cell := fun _ => K.id2 (K.id1 X)
              cell_id := fun _ => rfl
              cell_comp := fun _ _ => (K.id2_vcomp _).symm } := T.desc1_spec _
        rw [hehom]
        refine laxCocone_ext (fun p => by cases p; exact (K.comp1_id1 _).symm) (fun {p q} v => ?_)
        cases p; cases q
        change cast2 K (K.comp1_id1 _).symm (K.comp1_id1 _).symm
          ((T.univCocone A X).cell (A.id a)) =
          K.hcomp (K.id2 ((T.univCocone A X).leg a)) (K.id2 (K.id1 X))
        rw [(T.univCocone A X).cell_id, K.hcomp_id2, cast2_id2]
      exact (T.desc1_uniq _).symm.trans ((congrArg T.desc1 h1).trans (T.desc1_uniq _))
    · have hL : ∀ x, ((tensor2Fun K T X).mapCocone (catCanonicalCocone A)).leg x =
          K.comp1 ((T.univCocone A X).leg x) e.hom := by
        intro x
        have h1 : (T.univCocone unitCat X).postcomp
            ((tensor2Fun K T X).onHom1 ((catCanonicalCocone A).leg x)) =
            (T.univCocone unitCat X).postcomp (K.comp1 ((T.univCocone A X).leg x) e.hom) := by
          rw [← postcomp_comp1]
          change (T.univCocone unitCat X).postcomp (T.desc1 (reindexCocone ((catCanonicalCocone A).leg x) (T.univCocone A X))) = _
          rw [T.desc1_spec]
          have hehom : (T.univCocone unitCat X).postcomp e.hom =
              { leg := fun _ => K.id1 X
                cell := fun _ => K.id2 (K.id1 X)
                cell_id := fun _ => rfl
                cell_comp := fun _ _ => (K.id2_vcomp _).symm } := T.desc1_spec _
          rw [hehom]
          refine laxCocone_ext (fun p => by cases p; exact (K.comp1_id1 _).symm) (fun {p q} v => ?_)
          cases p; cases q
          change cast2 K (K.comp1_id1 _).symm (K.comp1_id1 _).symm
            ((T.univCocone A X).cell (A.id x)) =
            K.hcomp (K.id2 ((T.univCocone A X).leg x)) (K.id2 (K.id1 X))
          rw [(T.univCocone A X).cell_id, K.hcomp_id2, cast2_id2]
        exact (T.desc1_uniq _).symm.trans ((congrArg T.desc1 h1).trans (T.desc1_uniq _))
      have hMod : (T.univCocone unitCat X).postcomp2
            (cast2 K (hL a) (hL b) ((tensor2Fun K T X).onHom2 ((catCanonicalCocone A).cell u))) =
          (T.univCocone unitCat X).postcomp2 (K.hcomp ((T.univCocone A X).cell u) (K.id2 e.hom)) := by
        apply laxCoconeMod_ext; intro p; cases p
        change K.hcomp (cast2 K (hL a) (hL b) (tensor2FunOnHom2 K T X ((catCanonicalCocone A).cell u)))
                       (K.id2 e.inv) =
               K.hcomp (K.hcomp ((T.univCocone A X).cell u) (K.id2 e.hom)) (K.id2 e.inv)
        have hLh : K.hcomp (cast2 K (hL a) (hL b) (tensor2FunOnHom2 K T X ((catCanonicalCocone A).cell u))) (K.id2 e.inv) =
            cast2 K (congrArg (fun z => K.comp1 z e.inv) (hL a)) (congrArg (fun z => K.comp1 z e.inv) (hL b))
              (K.hcomp (tensor2FunOnHom2 K T X ((catCanonicalCocone A).cell u)) (K.id2 e.inv)) :=
          (cast2_hcomp K rfl rfl (hL a) (hL b) _ _).symm
        have hspec : K.hcomp (tensor2FunOnHom2 K T X ((catCanonicalCocone A).cell u)) (K.id2 e.inv) =
            cast2 K (tensor2Fun_leg_eq K T X ((catCanonicalCocone A).leg a) PUnit.unit).symm
                    (tensor2Fun_leg_eq K T X ((catCanonicalCocone A).leg b) PUnit.unit).symm
                    ((T.univCocone A X).cell u) :=
          tensor2Fun_onHom2_spec K T X ((catCanonicalCocone A).cell u) PUnit.unit
        refine hLh.trans ((congrArg (cast2 K (congrArg (fun z => K.comp1 z e.inv) (hL a)) (congrArg (fun z => K.comp1 z e.inv) (hL b))) hspec).trans ?_)
        refine (cast2_trans K _ _ _ _ _).trans ?_
        have hCancel := hcomp_iso_cancel_right K e ((T.univCocone A X).cell u)
        have hInv := congrArg (cast2 K (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1] : K.comp1 (K.comp1 ((T.univCocone A X).leg a) e.hom) e.inv = (T.univCocone A X).leg a).symm
                                       (by rw [K.comp1_assoc, e.hom_inv, K.comp1_id1] : K.comp1 (K.comp1 ((T.univCocone A X).leg b) e.hom) e.inv = (T.univCocone A X).leg b).symm) hCancel
        rw [cast2_trans] at hInv
        exact hInv.symm
      exact (T.desc2_uniq _).symm.trans ((congrArg T.desc2 hMod).trans (T.desc2_uniq _))
  heq.symm ▸ univLaxCocone_precomp_iso K e (hasLaxTensors_univCocone K T A X)

private theorem mapCocone_postcomp {K L : Strict2Cat} (F : Strict2Fun K L)
    {A : SmallCat} {X Y Z : K.Obj} (h : K.Hom1 Y Z) (c : LaxCocone K A X Y) :
    F.mapCocone (c.postcomp h) = (F.mapCocone c).postcomp (F.onHom1 h) := by
  refine laxCocone_ext (fun a => F.map_comp1 h (c.leg a)) (fun {a b} u => ?_)
  change cast2 L (F.map_comp1 h (c.leg a)) (F.map_comp1 h (c.leg b))
    (F.onHom2 (K.hcomp (K.id2 h) (c.cell u))) =
    L.hcomp (L.id2 (F.onHom1 h)) (F.onHom2 (c.cell u))
  rw [F.map_hcomp, F.map_id2]

private theorem catCanonicalCocone_postcomp {A B : SmallCat} (G : CatFun A B) :
    (catCanonicalCocone A).postcomp G = reindexCocone G (catCanonicalCocone B) := by
  refine laxCocone_ext (fun a => ?_) (fun {a b} u => ?_)
  · refine catFun_ext (fun _ => rfl) (fun _ => G.map_id a)
  · have hcast : ∀ {F₁ F₂ G₁ G₂ : CatFun unitCat B} (hF : F₁ = F₂) (hG : G₁ = G₂)
        (α : NatTrans F₁ G₁) (β : NatTrans F₂ G₂),
        (∀ p, (congrArg (fun Z => Z.onObj p) hF) ▸ (congrArg (fun Z => Z.onObj p) hG) ▸ α.app p = β.app p) →
        cast2 cat2Cat hF hG α = β := by
      intro F₁ F₂ G₁ G₂ hF hG α β h; cases hF; cases hG; exact natTrans_ext h
    apply hcast; intro p; cases p
    change B.comp (B.id (G.onObj b)) (G.onHom u) = G.onHom u
    exact B.id_comp _

private theorem universal_property_cat (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj) :
    ∃ E : Strict2Fun cat2Cat K,
      Nonempty (IsLaxCocont K E) ∧ Nonempty (Iso1 K (E.onObj unitCat) X) ∧
      ∀ (F : Strict2Fun cat2Cat K),
        IsLaxCocont K F → Iso1 K (F.onObj unitCat) X →
        Nonempty (NatIso2 F E) := by
  refine ⟨tensor2Fun K T X, ⟨tensor2Fun_isLaxCocont K T X⟩, ⟨tensorUnitIso K T X⟩, ?_⟩
  intro F uF e0
  let compIso : ∀ A : SmallCat, Iso1 K (F.onObj A) (T.tensor A X) := fun A =>
    let hom : K.Hom1 (F.onObj A) (T.tensor A X) :=
      (uF A).desc1 (precompCocone e0.hom (T.univCocone A X))
    let inv : K.Hom1 (T.tensor A X) (F.onObj A) :=
      T.desc1 (precompCocone e0.inv (F.mapCocone (catCanonicalCocone A)))
    have hinv_hom : K.comp1 inv hom = K.id1 (F.onObj A) := by
      have hc : (F.mapCocone (catCanonicalCocone A)).postcomp (K.comp1 inv hom) =
          (F.mapCocone (catCanonicalCocone A)).postcomp (K.id1 (F.onObj A)) := by
        rw [← postcomp_comp1, (uF A).desc1_spec, precompCocone_postcomp, T.desc1_spec,
            precompCocone_comp1, e0.inv_hom, precompCocone_id1, postcomp_id1]
      exact ((uF A).desc1_uniq _).symm.trans ((congrArg (uF A).desc1 hc).trans ((uF A).desc1_uniq _))
    have hhom_inv : K.comp1 hom inv = K.id1 (T.tensor A X) := by
      have hc : (T.univCocone A X).postcomp (K.comp1 hom inv) =
          (T.univCocone A X).postcomp (K.id1 (T.tensor A X)) := by
        rw [← postcomp_comp1, T.desc1_spec, precompCocone_postcomp, (uF A).desc1_spec,
            precompCocone_comp1, e0.hom_inv, precompCocone_id1, postcomp_id1]
      exact (T.desc1_uniq _).symm.trans ((congrArg T.desc1 hc).trans (T.desc1_uniq _))
    ⟨hom, inv, hinv_hom, hhom_inv⟩
  have hnat1 : ∀ {A B : SmallCat} (G : CatFun A B),
      K.comp1 (compIso B).hom (F.onHom1 G) =
        K.comp1 (tensor2FunOnHom1 K T X G) (compIso A).hom := by
    intro A B G
    have hc : (F.mapCocone (catCanonicalCocone A)).postcomp (K.comp1 (compIso B).hom (F.onHom1 G)) =
        (F.mapCocone (catCanonicalCocone A)).postcomp (K.comp1 (tensor2FunOnHom1 K T X G) (compIso A).hom) := by
      have hL : (F.mapCocone (catCanonicalCocone A)).postcomp (K.comp1 (compIso B).hom (F.onHom1 G)) =
          reindexCocone G (precompCocone e0.hom (T.univCocone B X)) := by
        refine (postcomp_comp1 _ _ _).symm.trans ?_
        have hm := mapCocone_postcomp F G (catCanonicalCocone A)
        refine (congrArg (LaxCocone.postcomp (compIso B).hom) hm.symm).trans ?_
        have hc2 := congrArg F.mapCocone (catCanonicalCocone_postcomp G)
        refine (congrArg (LaxCocone.postcomp (compIso B).hom) hc2).trans ?_
        change (reindexCocone G (F.mapCocone (catCanonicalCocone B))).postcomp (compIso B).hom = _
        rw [reindexCocone_postcomp, (uF B).desc1_spec]
      have hR : (F.mapCocone (catCanonicalCocone A)).postcomp (K.comp1 (tensor2FunOnHom1 K T X G) (compIso A).hom) =
          reindexCocone G (precompCocone e0.hom (T.univCocone B X)) := by
        rw [← postcomp_comp1, (uF A).desc1_spec, precompCocone_postcomp]
        dsimp only [tensor2FunOnHom1]
        rw [T.desc1_spec]
        rfl
      exact hL.trans hR.symm
    exact ((uF A).desc1_uniq _).symm.trans ((congrArg (uF A).desc1 hc).trans ((uF A).desc1_uniq _))
  refine ⟨⟨compIso, @hnat1, ?_⟩⟩
  intro A B G₁ G₂ α
  have hMod : (F.mapCocone (catCanonicalCocone A)).postcomp2
        (cast2 K (hnat1 G₁) (hnat1 G₂) (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))) =
      (F.mapCocone (catCanonicalCocone A)).postcomp2
        (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom)) := by
    apply laxCoconeMod_ext; intro a
    change K.hcomp (cast2 K (hnat1 G₁) (hnat1 G₂) (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α)))
                   (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))) =
           K.hcomp (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom))
                   (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))
    -- LHS: pull cast2 outside, apply hcomp_assoc, use F.map_hcomp on (α ⋆ id (leg a)) = cell (α.app a):
    have hL1 : K.hcomp (cast2 K (hnat1 G₁) (hnat1 G₂) (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α)))
                       (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))) =
        cast2 K (by rw [hnat1 G₁]) (by rw [hnat1 G₂])
          (K.hcomp (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))
                   (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))) :=
      (cast2_hcomp K rfl rfl (hnat1 G₁) (hnat1 G₂)
        (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))
        (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))).symm
    rw [hL1]
    have hAssocL := K.hcomp_assoc (K.id2 (compIso B).hom) (F.onHom2 α)
      (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))
    rw [← cast2_eq_rec] at hAssocL
    have hFcell : K.hcomp (F.onHom2 α) (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))) =
        cast2 K (F.map_comp1 G₁ ((catCanonicalCocone A).leg a))
                (F.map_comp1 G₂ ((catCanonicalCocone A).leg a))
          (F.onHom2 (cat2Cat.hcomp α (cat2Cat.id2 ((catCanonicalCocone A).leg a)))) :=
      ((congrArg (K.hcomp (F.onHom2 α)) (F.map_id2 ((catCanonicalCocone A).leg a)).symm).trans
        (F.map_hcomp α (cat2Cat.id2 ((catCanonicalCocone A).leg a))).symm)
    have hCatCell : ∀ (G : CatFun A B),
        cat2Cat.comp1 G ((catCanonicalCocone A).leg a) = (catCanonicalCocone B).leg (G.onObj a) := by
      intro G; exact congrArg (fun c => c.leg a) (catCanonicalCocone_postcomp G)
    have hCatCell2 : cast2 cat2Cat (hCatCell G₁) (hCatCell G₂)
        (cat2Cat.hcomp α (cat2Cat.id2 ((catCanonicalCocone A).leg a))) =
        (catCanonicalCocone B).cell (α.app a) := by
      have hcast : ∀ {F₁ F₂ H₁ H₂ : CatFun unitCat B} (hF : F₁ = F₂) (hH : H₁ = H₂)
          (β₁ : NatTrans F₁ H₁) (β₂ : NatTrans F₂ H₂),
          (∀ p, (congrArg (fun Z => Z.onObj p) hF) ▸ (congrArg (fun Z => Z.onObj p) hH) ▸ β₁.app p = β₂.app p) →
          cast2 cat2Cat hF hH β₁ = β₂ := by
        intro _ _ _ _ hF hH β₁ β₂ h; cases hF; cases hH; exact natTrans_ext h
      apply hcast; intro p; cases p
      change B.comp (α.app a) (G₁.onHom (A.id a)) = α.app a
      rw [G₁.map_id, B.comp_id]
    have hFhom : cast2 K (congrArg F.onHom1 (hCatCell G₁)) (congrArg F.onHom1 (hCatCell G₂))
        (F.onHom2 (cat2Cat.hcomp α (cat2Cat.id2 ((catCanonicalCocone A).leg a)))) =
        F.onHom2 ((catCanonicalCocone B).cell (α.app a)) := by
      have hfun : ∀ {X₁ X₂ : cat2Cat.Obj} {f₁ f₂ g₁ g₂ : cat2Cat.Hom1 X₁ X₂}
          (hf : f₁ = f₂) (hg : g₁ = g₂) (γ : cat2Cat.Hom2 f₁ g₁),
          cast2 K (congrArg F.onHom1 hf) (congrArg F.onHom1 hg) (F.onHom2 γ) =
            F.onHom2 (cast2 cat2Cat hf hg γ) := by
        intro _ _ _ _ _ _ hf hg γ; cases hf; cases hg; rfl
      exact (hfun _ _ _).trans (congrArg F.onHom2 hCatCell2)
    have hcompB_spec := (uF B).desc1_spec (precompCocone e0.hom (T.univCocone B X))
    have hcompB_leg : ∀ (b : B.Obj),
        K.comp1 (compIso B).hom (F.onHom1 ((catCanonicalCocone B).leg b)) =
          K.comp1 ((T.univCocone B X).leg b) e0.hom :=
      fun b => congrArg (fun c => c.leg b) hcompB_spec
    have hcompB_cell : cast2 K (hcompB_leg (G₁.onObj a)) (hcompB_leg (G₂.onObj a))
        (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 ((catCanonicalCocone B).cell (α.app a)))) =
        K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom) :=
      laxCocone_cell_of_eq hcompB_spec (α.app a)
    have hcompA_leg : K.comp1 (compIso A).hom (F.onHom1 ((catCanonicalCocone A).leg a)) =
        K.comp1 ((T.univCocone A X).leg a) e0.hom :=
      congrArg (fun c => c.leg a) ((uF A).desc1_spec (precompCocone e0.hom (T.univCocone A X)))
    -- RHS: apply hcomp_assoc, rewrite (compIso A).hom ∘ leg a = (univCocone A X).leg a ∘ e0.hom, then tensor2Fun_onHom2_spec:
    have hAssocR := K.hcomp_assoc (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom)
      (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))
    rw [← cast2_eq_rec, K.hcomp_id2] at hAssocR
    have hR1 : cast2 K (by rw [hcompA_leg]) (by rw [hcompA_leg])
        (K.hcomp (tensor2FunOnHom2 K T X α)
                 (K.id2 (K.comp1 (compIso A).hom (F.onHom1 ((catCanonicalCocone A).leg a))))) =
        K.hcomp (tensor2FunOnHom2 K T X α)
                (K.id2 (K.comp1 ((T.univCocone A X).leg a) e0.hom)) := by
      have := cast2_hcomp K hcompA_leg hcompA_leg rfl rfl (tensor2FunOnHom2 K T X α)
        (K.id2 (K.comp1 (compIso A).hom (F.onHom1 ((catCanonicalCocone A).leg a))))
      rw [cast2_id2] at this; exact this
    have hR2 : cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _)
        (K.hcomp (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 ((T.univCocone A X).leg a))) (K.id2 e0.hom)) =
        K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (K.comp1 ((T.univCocone A X).leg a) e0.hom)) := by
      rw [cast2_eq_rec, ← K.hcomp_id2]; exact K.hcomp_assoc _ _ _
    have hsp := tensor2Fun_onHom2_spec K T X α a
    rw [hsp] at hR2
    have hR3 := cast2_hcomp K rfl rfl (tensor2Fun_leg_eq K T X G₁ a).symm
      (tensor2Fun_leg_eq K T X G₂ a).symm ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom)
    rw [cast2_id2] at hR3
    rw [← hR3, cast2_trans] at hR2
    -- Combine both sides to `K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom)`:
    have hLHS_to_mid :
        cast2 K ((K.comp1_assoc _ _ _).trans ((congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₁)))).trans (hcompB_leg (G₁.onObj a))))
                ((K.comp1_assoc _ _ _).trans ((congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₂ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₂)))).trans (hcompB_leg (G₂.onObj a))))
          (K.hcomp (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))
                   (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))) =
        K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom) := by
      have hstep1 : cast2 K (congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₁))))
                            (congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₂ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₂))))
          (K.hcomp (K.id2 (compIso B).hom)
                   (K.hcomp (F.onHom2 α) (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))))) =
          K.hcomp (K.id2 (compIso B).hom) (F.onHom2 ((catCanonicalCocone B).cell (α.app a))) := by
        rw [hFcell]
        have hstep1a := cast2_hcomp K
          ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₁)))
          ((F.map_comp1 G₂ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₂)))
          rfl rfl (K.id2 (compIso B).hom)
          (cast2 K (F.map_comp1 G₁ ((catCanonicalCocone A).leg a))
                   (F.map_comp1 G₂ ((catCanonicalCocone A).leg a))
            (F.onHom2 (cat2Cat.hcomp α (cat2Cat.id2 ((catCanonicalCocone A).leg a)))))
        rw [cast2_trans] at hstep1a
        have htr : ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).trans
            ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₁)))) =
            congrArg F.onHom1 (hCatCell G₁) := rfl
        rw [hFhom] at hstep1a
        exact hstep1a
      calc cast2 K _ _ (K.hcomp (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))
                                (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))))
          = cast2 K (hcompB_leg (G₁.onObj a)) (hcompB_leg (G₂.onObj a))
              (cast2 K (congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₁ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₁))))
                       (congrArg (K.comp1 (compIso B).hom) ((F.map_comp1 G₂ ((catCanonicalCocone A).leg a)).symm.trans (congrArg F.onHom1 (hCatCell G₂))))
                (cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _)
                  (K.hcomp (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 α))
                           (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))))) := by
              rw [cast2_trans, cast2_trans]
        _ = cast2 K (hcompB_leg (G₁.onObj a)) (hcompB_leg (G₂.onObj a))
              (K.hcomp (K.id2 (compIso B).hom) (F.onHom2 ((catCanonicalCocone B).cell (α.app a)))) := by
              rw [hAssocL, hstep1]
        _ = K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom) := hcompB_cell
    have hRHS_to_mid :
        cast2 K (by rw [K.comp1_assoc, hcompA_leg, ← K.comp1_assoc]; exact congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₁ a))
                (by rw [K.comp1_assoc, hcompA_leg, ← K.comp1_assoc]; exact congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₂ a))
          (K.hcomp (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom))
                   (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))) =
        K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom) := by
      have hR2' := congrArg (cast2 K
        ((K.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₁ a)))
        ((K.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₂ a)))) hR2.symm
      rw [cast2_trans] at hR2'
      calc cast2 K _ _ (K.hcomp (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom))
                                (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a))))
          = cast2 K ((K.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₁ a)))
                    ((K.comp1_assoc _ _ _).symm.trans (congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₂ a)))
              (cast2 K (by rw [hcompA_leg]) (by rw [hcompA_leg])
                (cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _)
                  (K.hcomp (K.hcomp (tensor2FunOnHom2 K T X α) (K.id2 (compIso A).hom))
                           (K.id2 (F.onHom1 ((catCanonicalCocone A).leg a)))))) := by
              rw [cast2_trans, cast2_trans]
        _ = K.hcomp ((T.univCocone B X).cell (α.app a)) (K.id2 e0.hom) := by
              rw [hAssocR, hR1, hR2']; rfl
    have hEq := hLHS_to_mid.trans hRHS_to_mid.symm
    have hFinal := congrArg (cast2 K
      (by rw [K.comp1_assoc, hcompA_leg, ← K.comp1_assoc]; exact congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₁ a) :
        K.comp1 (K.comp1 (tensor2FunOnHom1 K T X G₁) (compIso A).hom) (F.onHom1 ((catCanonicalCocone A).leg a)) =
        K.comp1 ((T.univCocone B X).leg (G₁.onObj a)) e0.hom).symm
      (by rw [K.comp1_assoc, hcompA_leg, ← K.comp1_assoc]; exact congrArg (fun z => K.comp1 z e0.hom) (tensor2Fun_leg_eq K T X G₂ a) :
        K.comp1 (K.comp1 (tensor2FunOnHom1 K T X G₂) (compIso A).hom) (F.onHom1 ((catCanonicalCocone A).leg a)) =
        K.comp1 ((T.univCocone B X).leg (G₂.onObj a)) e0.hom).symm) hEq
    rw [cast2_trans, cast2_trans] at hFinal
    exact hFinal
  exact ((uF A).desc2_uniq _).symm.trans ((congrArg (uF A).desc2 hMod).trans ((uF A).desc2_uniq _))

/-! ### 5. Clause 5 & 6: Positive Witness (`unitCat ≇ arrowCat`) & Negative Witness (`π₀`) -/

private theorem unit_not_iso_arrow : IsEmpty (CatIso unitCat arrowCat) := by
  refine ⟨fun iso => ?_⟩
  have hf : iso.toFun.onObj (iso.invFun.onObj false) = false :=
    congrArg (fun F => F.onObj false) iso.right_inv
  have ht : iso.toFun.onObj (iso.invFun.onObj true) = true :=
    congrArg (fun F => F.onObj true) iso.right_inv
  have hp : iso.invFun.onObj false = iso.invFun.onObj true := rfl
  rw [hp] at hf
  exact Bool.noConfusion (hf.symm.trans ht)

private def pi0UnitIso : CatIso (pi0Fun.onObj unitCat) unitCat where
  toFun :=
    { onObj := fun _ => PUnit.unit
      onHom := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { onObj := fun _ => Quot.mk (Pi0Rel unitCat) PUnit.unit
      onHom := fun _ => ⟨rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  left_inv := by
    refine catFun_ext (fun x => ?_) (fun {a b} f => ?_)
    · induction x using Quot.ind with | _ u => cases u; rfl
    · have hpl : ∀ {p : Prop} (x y : PLift p), x = y := fun ⟨_⟩ ⟨_⟩ => rfl
      exact hpl _ _
  right_inv := by
    refine catFun_ext (fun u => by cases u; rfl) (fun {a b} f => by cases f; rfl)

private theorem pi0_arrow_not_iso : IsEmpty (CatIso (pi0Fun.onObj arrowCat) arrowCat) := by
  refine ⟨fun iso => ?_⟩
  have hq : Quot.mk (Pi0Rel arrowCat) false = Quot.mk (Pi0Rel arrowCat) true :=
    Quot.sound (Pi0Rel.fwd (⟨Or.inl rfl⟩ : arrowCat.Hom false true))
  have hall : ∀ x : Quot (Pi0Rel arrowCat), x = Quot.mk (Pi0Rel arrowCat) false := by
    intro x
    induction x using Quot.ind with
    | _ b => cases b; rfl; exact hq.symm
  have hf : iso.toFun.onObj (iso.invFun.onObj false) = false :=
    congrArg (fun F => F.onObj false) iso.right_inv
  have ht : iso.toFun.onObj (iso.invFun.onObj true) = true :=
    congrArg (fun F => F.onObj true) iso.right_inv
  have hp : iso.invFun.onObj false = iso.invFun.onObj true :=
    (hall _).trans (hall _).symm
  rw [hp] at hf
  exact Bool.noConfusion (hf.symm.trans ht)

/-! ### 6. Assembly of `OMA.S_mo_474767.main` -/

theorem proofMain :
    (∀ (K : Strict2Cat) (A : SmallCat) (X Y : K.Obj),
      Nonempty (LaxCocone K A X Y ≃ CatFun A (K.homCat X Y))) ∧
    (∀ (A B : SmallCat), Nonempty (LaxCocone cat2Cat A unitCat B ≃ CatFun A B)) ∧
    Nonempty (HasLaxTensors cat2Cat) ∧
    (∀ (K : Strict2Cat) (_ : HasLaxTensors K) (X : K.Obj),
      ∃ E : Strict2Fun cat2Cat K,
        Nonempty (IsLaxCocont K E) ∧ Nonempty (Iso1 K (E.onObj unitCat) X) ∧
        ∀ (F : Strict2Fun cat2Cat K),
          IsLaxCocont K F → Iso1 K (F.onObj unitCat) X →
          Nonempty (NatIso2 F E)) ∧
    IsEmpty (CatIso unitCat arrowCat) ∧
    (Nonempty (CatIso (pi0Fun.onObj unitCat) unitCat) ∧
      IsEmpty (CatIso (pi0Fun.onObj arrowCat) arrowCat)) :=
  ⟨fun K A X Y => ⟨laxCoconeEquivCatFun K A X Y⟩,
   fun A B => ⟨catLaxCoconeEquiv A B⟩,
   ⟨catHasLaxTensors⟩,
   universal_property_cat,
   unit_not_iso_arrow,
   ⟨⟨pi0UnitIso⟩, pi0_arrow_not_iso⟩⟩

end OMA.P_mo_474767

theorem OMA.solution : type_of% @OMA.S_mo_474767.main := OMA.P_mo_474767.proofMain
