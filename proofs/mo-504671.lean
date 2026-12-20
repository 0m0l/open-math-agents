import OMAStatements.S_mo_504671
import Mathlib

-- Problem: mo-504671
-- Upstream: https://mathoverflow.net/questions/504671
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P504671
open OMA.S_mo_504671
universe u u₁ u₂ u₃ u₄

theorem reidx_heq {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : HEq (C.reidx hX hY f) f := by
  cases hX; cases hY; rfl

theorem map_heq {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (G : CatFunctor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (h : HEq f₁ f₂) : HEq (G.map f₁) (G.map f₂) := by
  cases hX; cases hY; cases h; rfl

theorem comp_heq {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) : HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  cases hX; cases hY; cases hZ; cases hg; cases hf; rfl

theorem id_heq {C : SmallCat.{u}} {X Y : C.Obj} (h : X = Y) : HEq (C.id X) (C.id Y) := by
  cases h; rfl

theorem functor_ext {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj) (hmap : ∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; dsimp at hobj hmap; subst hobj
  congr; funext X Y f; exact eq_of_heq (hmap f)

theorem mapF_heq {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {F G : CatFunctor C D} (h : F = G)
    {X Y : C.Obj} (f : C.Hom X Y) : HEq (F.map f) (G.map f) := by
  cases h; rfl

theorem ghom_ext {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p q : (Grothendieck F).Obj}
    {α β : (Grothendieck F).Hom p q} (h1 : α.1 = β.1) (h2 : HEq α.2 β.2) : α = β := by
  obtain ⟨a, b⟩ := α
  obtain ⟨c, d⟩ := β
  cases h1; cases h2; rfl

theorem ghom_inv {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p q : (Grothendieck F).Obj}
    {α β : (Grothendieck F).Hom p q} (h : α = β) : α.1 = β.1 ∧ HEq α.2 β.2 := by
  cases h; exact ⟨rfl, HEq.rfl⟩

/-- vertical morphisms -/
def V {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj) {y w : (F.obj b).Obj}
    (ψ : (F.obj b).Hom y w) : (Grothendieck F).Hom ⟨b, y⟩ ⟨b, w⟩ :=
  ⟨B.id b, (F.obj b).reidx (congrArg (fun G => G.down.obj y) (F.map_id b)).symm rfl ψ⟩

theorem V_snd {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj) {y w : (F.obj b).Obj}
    (ψ : (F.obj b).Hom y w) : HEq (V F b ψ).2 ψ := by
  have h := congrArg (fun G => G.down.obj y) (F.map_id b)
  have r := reidx_heq (C := F.obj b) h.symm rfl ψ
  exact r

theorem Gid_snd {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (p : (Grothendieck F).Obj) :
    HEq ((Grothendieck F).id p).2 ((F.obj p.1).id p.2) :=
  reidx_heq (C := F.obj p.1) (congrArg (fun G => G.down.obj p.2) (F.map_id p.1)).symm rfl
    ((F.obj p.1).id p.2)

theorem Gmap_snd {B : SmallCat.{u₁}} {F G : CatFunctor B (CatCat.{u})} (η : CatNatTrans F G)
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    HEq ((Grothendieck.map η).map α).2 ((η.app q.1).down.map α.2) := by
  have h := congrArg (fun H => H.down.obj p.2) (η.naturality α.1)
  have r := reidx_heq (C := G.obj q.1) h rfl ((η.app q.1).down.map α.2)
  exact r

theorem V_comp {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) {p : (Grothendieck F).Obj}
    (b : B.Obj) {y w : (F.obj b).Obj} (ψ : (F.obj b).Hom y w) (α : (Grothendieck F).Hom p ⟨b, y⟩) :
    (Grothendieck F).comp (V F b ψ) α = ⟨α.1, (F.obj b).comp ψ α.2⟩ := by
  refine ghom_ext (B.id_comp _) ?_
  refine comp_heq ?_ ?_ rfl (V_snd F b ψ) ((reidx_heq _ _ _).trans
    (mapF_heq (congrArg ULift.down (F.map_id b)) α.2))
  · exact congrArg (fun G => (F.map G).down.obj p.2) (B.id_comp α.1)
  · exact congrArg (fun G => G.down.obj y) (F.map_id b)

theorem V_inj {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj)
    {y w : (F.obj b).Obj} {ψ ψ' : (F.obj b).Hom y w} (h : V F b ψ = V F b ψ') : ψ = ψ' :=
  eq_of_heq ((V_snd F b ψ).symm.trans ((ghom_inv h).2.trans (V_snd F b ψ')))

theorem V_surj {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj)
    {y w : (F.obj b).Obj} (h : (Grothendieck F).Hom ⟨b, y⟩ ⟨b, w⟩) (e : h.1 = B.id b) :
    ∃ ψ, V F b ψ = h := by
  refine ⟨(F.obj b).reidx ((congrArg (fun G => (F.map G).down.obj y) e).trans
    (congrArg (fun G => G.down.obj y) (F.map_id b))) rfl h.2, ?_⟩
  exact ghom_ext e.symm ((V_snd F b _).trans (reidx_heq _ _ _))

theorem lift_ex (C : SmallCat.{u}) {X X' Y W : C.Obj} (h : X' = X) (a : C.Hom X' Y)
    (ha : C.IsIso a) (γ : C.Hom X W) :
    ∃ χ : C.Hom Y W, C.comp χ (C.reidx h rfl a) = γ ∧
      ∀ χ', C.comp χ' (C.reidx h rfl a) = γ → χ' = χ := by
  cases h
  obtain ⟨b, hb1, hb2⟩ := ha
  refine ⟨C.comp γ b, ?_, ?_⟩
  · change C.comp (C.comp γ b) a = γ
    rw [C.assoc, hb1, C.comp_id]
  · intro χ' h
    have h' : C.comp χ' a = γ := h
    rw [← h', C.assoc, hb2, C.comp_id]

theorem map_iso {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (G : CatFunctor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (h : C.IsIso f) : D.IsIso (G.map f) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨G.map g, by rw [← G.map_comp, h1, G.map_id], by rw [← G.map_comp, h2, G.map_id]⟩

theorem id_iso (C : SmallCat.{u}) (X : C.Obj) : C.IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

theorem proj_iff {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    IsCoCartesian (Grothendieck.proj F) α ↔ (F.obj q.1).IsIso α.2 := by
  constructor
  · intro H
    obtain ⟨b, y⟩ := q
    obtain ⟨⟨h, h1, h2⟩, -⟩ := H ⟨b, (F.map α.1).down.obj p.2⟩ ⟨α.1, (F.obj b).id _⟩ (B.id b)
      (B.id_comp _)
    obtain ⟨ψ, rfl⟩ := V_surj F b h h2
    rw [V_comp] at h1
    have e1 : (F.obj b).comp ψ α.2 = (F.obj b).id _ := eq_of_heq (ghom_inv h1).2
    refine ⟨ψ, e1, ?_⟩
    have U := (H ⟨b, y⟩ α (B.id b) (B.id_comp _)).2
    refine V_inj F b (U (V F b ((F.obj b).comp α.2 ψ)) (V F b ((F.obj b).id y)) ?_ rfl ?_ rfl)
    · rw [V_comp, (F.obj b).assoc, e1, (F.obj b).comp_id]
    · rw [V_comp, (F.obj b).id_comp]
  · intro H z g v hv
    obtain ⟨g1, γ⟩ := g
    have hv' : B.comp v α.1 = g1 := hv
    subst hv'
    obtain ⟨χ, hχ, hu⟩ := lift_ex (F.obj z.1)
      (X := (F.map (B.comp v α.1)).down.obj p.2)
      (X' := (F.map v).down.obj ((F.map α.1).down.obj p.2))
      (congrArg (fun G => G.down.obj p.2) (F.map_comp v α.1)).symm
      ((F.map v).down.map α.2) (map_iso _ H) γ
    refine ⟨⟨⟨v, χ⟩, congrArg (Sigma.mk _) hχ, rfl⟩, ?_⟩
    have key : ∀ h : (Grothendieck F).Hom q z, (Grothendieck F).comp h α = ⟨B.comp v α.1, γ⟩ →
        h.1 = v → h = ⟨v, χ⟩ := by
      intro h e1 e2
      obtain ⟨w, θ⟩ := h
      have e2' : w = v := e2
      subst e2'
      exact congrArg (Sigma.mk _) (hu θ (eq_of_heq (ghom_inv e1).2))
    intro h₁ h₂ a b c d
    exact (key h₁ a b).trans (key h₂ c d).symm

theorem proj_fib {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) :
    IsCoCartesianFibration (Grothendieck.proj F) := by
  intro x b f
  exact ⟨⟨b, (F.map f).down.obj x.2⟩, rfl, ⟨f, (F.obj b).id _⟩, rfl,
    (proj_iff F _).2 (id_iso _ _)⟩

theorem comp_cc {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B) {x y : E.Obj} (f : E.Hom x y)
    (h1 : IsCoCartesian p f) (h2 : IsCoCartesian q (p.map f)) :
    IsCoCartesian (CatFunctor.comp q p) f := by
  intro z g v hv
  obtain ⟨⟨d, d1, d2⟩, du⟩ := h2 (p.obj z) (p.map g) v hv
  obtain ⟨⟨h, e1, e2⟩, hu⟩ := h1 z g d d1
  refine ⟨⟨h, e1, (congrArg q.map e2).trans d2⟩, ?_⟩
  intro a b a1 a2 b1 b2
  have ka : p.map a = d := du _ _ (by rw [← p.map_comp, a1]) a2 d1 d2
  have kb : p.map b = d := du _ _ (by rw [← p.map_comp, b1]) b2 d1 d2
  exact hu a b a1 ka b1 kb

theorem comp_fib {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B)
    (h1 : IsCoCartesianFibration p) (h2 : IsCoCartesianFibration q) :
    IsCoCartesianFibration (CatFunctor.comp q p) := by
  intro x b v
  obtain ⟨d, hd, g, g1, g2⟩ := h2 (p.obj x) b v
  cases hd
  obtain ⟨y, hy, f, f1, f2⟩ := h1 x d g
  cases hy
  have f1' : p.map f = g := f1
  subst f1'
  exact ⟨y, rfl, f, g1, comp_cc p q f f2 g2⟩

theorem fst_cc (A : SmallCat.{u₁}) (K : SmallCat.{u₂}) {p q : (ProdCat A K).Obj}
    (f : (ProdCat A K).Hom p q) (h : K.IsIso f.2) : IsCoCartesian (ProdCat.fst A K) f := by
  obtain ⟨w, w1, w2⟩ := h
  intro z g v hv
  refine ⟨⟨(v, K.comp g.2 w), Prod.ext hv ?_, rfl⟩, ?_⟩
  · change K.comp (K.comp g.2 w) f.2 = g.2
    rw [K.assoc, w1, K.comp_id]
  · have key : ∀ h : (ProdCat A K).Hom q z, (ProdCat A K).comp h f = g → h.1 = v →
        h = (v, K.comp g.2 w) := by
      intro h e1 e2
      refine Prod.ext e2 ?_
      subst e1
      change h.2 = K.comp (K.comp h.2 f.2) w
      rw [K.assoc, w2, K.comp_id]
    intro a b a1 a2 b1 b2
    exact (key a a1 a2).trans (key b b1 b2).symm

theorem fst_fib (A : SmallCat.{u₁}) (K : SmallCat.{u₂}) :
    IsCoCartesianFibration (ProdCat.fst A K) := by
  intro x b f
  exact ⟨(b, x.2), rfl, (f, K.id x.2), rfl, fst_cc A K _ (id_iso _ _)⟩

theorem iso_cc {E : SmallCat.{u₁}} {B : SmallCat.{u₂}} (p : CatFunctor E B) {x y : E.Obj}
    (f : E.Hom x y) (h : E.IsIso f) : IsCoCartesian p f := by
  obtain ⟨w, w1, w2⟩ := h
  intro z g v hv
  refine ⟨⟨E.comp g w, by rw [E.assoc, w1, E.comp_id], ?_⟩, ?_⟩
  · rw [p.map_comp, ← hv, B.assoc, ← p.map_comp, w2, p.map_id, B.comp_id]
  · have key : ∀ h : E.Hom y z, E.comp h f = g → h = E.comp g w := by
      intro h e
      rw [← e, E.assoc, w2, E.comp_id]
    intro a b a1 _ b1 _
    exact (key a a1).trans (key b b1).symm

theorem cc_comp {E : SmallCat.{u₁}} {B : SmallCat.{u₂}} (p : CatFunctor E B) {x y z : E.Obj}
    (f : E.Hom x y) (g : E.Hom y z) (hf : IsCoCartesian p f) (hg : IsCoCartesian p g) :
    IsCoCartesian p (E.comp g f) := by
  intro w k v hv
  rw [p.map_comp, ← B.assoc] at hv
  obtain ⟨⟨a, a1, a2⟩, au⟩ := hf w k _ hv
  obtain ⟨⟨b, b1, b2⟩, bu⟩ := hg w a v a2.symm
  refine ⟨⟨b, by rw [← E.assoc, b1, a1], b2⟩, ?_⟩
  have key : ∀ h : E.Hom z w, E.comp h (E.comp g f) = k → p.map h = v → E.comp h g = a := by
    intro h e1 e2
    exact au _ _ (by rw [E.assoc, e1]) (by rw [p.map_comp, e2]) a1 a2
  intro c d c1 c2 d1 d2
  exact bu c d (key c c1 c2) c2 (key d d1 d2) d2

theorem cc_unique {E : SmallCat.{u₁}} {B : SmallCat.{u₂}} (p : CatFunctor E B) {x y z : E.Obj}
    (f : E.Hom x y) (g : E.Hom x z) (hf : IsCoCartesian p f) (hg : IsCoCartesian p g)
    (v : B.Hom (p.obj y) (p.obj z)) (w : B.Hom (p.obj z) (p.obj y))
    (wv : B.comp w v = B.id _) (vw : B.comp v w = B.id _) (h : B.comp v (p.map f) = p.map g) :
    ∃ k : E.Hom y z, E.comp k f = g ∧ E.IsIso k := by
  have h' : B.comp w (p.map g) = p.map f := by rw [← h, ← B.assoc, wv, B.id_comp]
  obtain ⟨⟨a, a1, a2⟩, -⟩ := hf z g v h
  obtain ⟨⟨b, b1, b2⟩, -⟩ := hg y f w h'
  refine ⟨a, a1, b, ?_, ?_⟩
  · exact (hf y f (B.id _) (B.id_comp _)).2 _ _ (by rw [E.assoc, a1, b1])
      (by rw [p.map_comp, a2, b2, wv]) (E.id_comp _) (p.map_id _)
  · exact (hg z g (B.id _) (B.id_comp _)).2 _ _ (by rw [E.assoc, b1, a1])
      (by rw [p.map_comp, a2, b2, vw]) (E.id_comp _) (p.map_id _)

theorem q_iff {A : SmallCat.{u₁}} {K : SmallCat.{u₂}} (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q) :
    IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
      K.IsIso α.1.2 ∧ (E.obj q.1).IsIso α.2 := by
  constructor
  · intro H
    let y : (Grothendieck E).Obj := ⟨(q.1.1, p.1.2),
      (E.map (X := p.1) (Y := (q.1.1, p.1.2)) (α.1.1, K.id p.1.2)).down.obj p.2⟩
    let c : (Grothendieck E).Hom p y := ⟨(α.1.1, K.id p.1.2), (E.obj (q.1.1, p.1.2)).id _⟩
    have c1 : IsCoCartesian (Grothendieck.proj E) c := (proj_iff E c).2 (id_iso _ _)
    have c2 : IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) c :=
      comp_cc _ _ c c1 (fst_cc A K _ (id_iso _ _))
    obtain ⟨k, k1, k2⟩ := cc_unique _ c α c2 H (A.id q.1.1) (A.id q.1.1) (A.id_comp _)
      (A.id_comp _) (A.id_comp _)
    constructor
    · have e : K.comp k.1.2 (K.id p.1.2) = α.1.2 := congrArg (fun t => t.1.2) k1
      rw [K.comp_id] at e
      rw [← e]
      exact map_iso (CatFunctor.comp (ProdCat.snd A K) (Grothendieck.proj E)) k2
    · rw [← proj_iff, ← k1]
      exact cc_comp _ _ _ c1 (iso_cc _ _ k2)
  · rintro ⟨h1, h2⟩
    exact comp_cc _ _ α ((proj_iff E α).2 h2) (fst_cc A K _ h1)

/-- bijective on objects and fully faithful -/
def Good {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (Φ : CatFunctor C D) : Prop :=
  (∃ g : D.Obj → C.Obj, (∀ x, g (Φ.obj x) = x) ∧ ∀ y, Φ.obj (g y) = y) ∧
  (∀ (x y : C.Obj) (h : D.Hom (Φ.obj x) (Φ.obj y)), ∃ f : C.Hom x y, Φ.map f = h) ∧
  (∀ (x y : C.Obj) (f f' : C.Hom x y), Φ.map f = Φ.map f' → f = f')

theorem Good.comp {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {E : SmallCat.{u₃}}
    {Ψ : CatFunctor D E} {Φ : CatFunctor C D} (h2 : Good Ψ) (h1 : Good Φ) :
    Good (CatFunctor.comp Ψ Φ) := by
  obtain ⟨⟨g, g1, g2⟩, gf, gi⟩ := h1
  obtain ⟨⟨k, k1, k2⟩, kf, ki⟩ := h2
  refine ⟨⟨fun z => g (k z), fun x => ?_, fun y => ?_⟩, ?_, ?_⟩
  · change g (k (Ψ.obj (Φ.obj x))) = x
    rw [k1, g1]
  · change Ψ.obj (Φ.obj (g (k y))) = y
    rw [g2, k2]
  · intro x y h
    obtain ⟨a, ha⟩ := kf _ _ h
    obtain ⟨b, hb⟩ := gf _ _ a
    exact ⟨b, (congrArg Ψ.map hb).trans ha⟩
  · intro x y f f' h
    exact gi _ _ _ _ (ki _ _ _ _ h)

theorem Good.inv {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {Φ : CatFunctor C D} (h : Good Φ) :
    ∃ Ψ : CatFunctor D C, CatFunctor.comp Ψ Φ = CatFunctor.id C ∧
      CatFunctor.comp Φ Ψ = CatFunctor.id D := by
  obtain ⟨⟨g, h1, h2⟩, full, faith⟩ := h
  have key : ∀ (X Y : D.Obj) (f : D.Hom X Y), ∃ k : C.Hom (g X) (g Y), HEq (Φ.map k) f := by
    intro X Y f
    obtain ⟨k, hk⟩ := full _ _ (D.reidx (h2 X).symm (h2 Y).symm f)
    exact ⟨k, (heq_of_eq hk).trans (reidx_heq _ _ _)⟩
  have fh : ∀ {X X' Y Y' : C.Obj} (_ : X = X') (_ : Y = Y') (k : C.Hom X Y) (k' : C.Hom X' Y'),
      HEq (Φ.map k) (Φ.map k') → HEq k k' := by
    intro X X' Y Y' a b k k' e
    cases a; cases b
    exact heq_of_eq (faith _ _ _ _ (eq_of_heq e))
  let Ψ : CatFunctor D C :=
    { obj := g
      map := fun {X Y} f => Classical.choose (key X Y f)
      map_id := fun X => faith _ _ _ _ (eq_of_heq ((Classical.choose_spec (key X X (D.id X))).trans
        ((id_heq (h2 X).symm).trans (heq_of_eq (Φ.map_id _).symm))))
      map_comp := fun {X Y Z} b a => faith _ _ _ _ (eq_of_heq
        ((Classical.choose_spec (key X Z (D.comp b a))).trans
        ((comp_heq (h2 X).symm (h2 Y).symm (h2 Z).symm (Classical.choose_spec (key Y Z b)).symm
          (Classical.choose_spec (key X Y a)).symm).trans (heq_of_eq (Φ.map_comp _ _).symm)))) }
  refine ⟨Ψ, functor_ext (funext h1) ?_, functor_ext (funext h2) ?_⟩
  · intro X Y f
    exact fh (h1 X) (h1 Y) _ _ (Classical.choose_spec (key _ _ (Φ.map f)))
  · intro X Y f
    exact Classical.choose_spec (key _ _ f)

theorem Good.catIso {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {Φ : CatFunctor C D} (h : Good Φ) :
    Nonempty (CatIso C D) := by
  obtain ⟨Ψ, a, b⟩ := h.inv
  exact ⟨⟨Φ, Ψ, a, b⟩⟩

theorem symmIso {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (h : Nonempty (CatIso C D)) :
    Nonempty (CatIso D C) := by
  obtain ⟨⟨a, b, c, d⟩⟩ := h
  exact ⟨⟨b, a, d, c⟩⟩

theorem Good.cc {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}} {Φ : CatFunctor C D}
    (h : Good Φ) (p : CatFunctor D B) {x y : C.Obj} (f : C.Hom x y) :
    IsCoCartesian (CatFunctor.comp p Φ) f ↔ IsCoCartesian p (Φ.map f) := by
  obtain ⟨⟨g, h1, h2⟩, full, faith⟩ := h
  constructor
  · intro H z k v hv
    obtain ⟨z', rfl⟩ : ∃ z', Φ.obj z' = z := ⟨g z, h2 z⟩
    obtain ⟨k', rfl⟩ := full _ _ k
    obtain ⟨⟨a, a1, a2⟩, au⟩ := H z' k' v hv
    refine ⟨⟨Φ.map a, by rw [← Φ.map_comp, a1], a2⟩, ?_⟩
    intro b c b1 b2 c1 c2
    obtain ⟨b', rfl⟩ := full _ _ b
    obtain ⟨c', rfl⟩ := full _ _ c
    rw [← Φ.map_comp] at b1 c1
    exact congrArg Φ.map (au b' c' (faith _ _ _ _ b1) b2 (faith _ _ _ _ c1) c2)
  · intro H z k v hv
    obtain ⟨⟨a, a1, a2⟩, au⟩ := H (Φ.obj z) (Φ.map k) v hv
    obtain ⟨a', rfl⟩ := full _ _ a
    rw [← Φ.map_comp] at a1
    refine ⟨⟨a', faith _ _ _ _ a1, a2⟩, ?_⟩
    intro b c b1 b2 c1 c2
    exact faith _ _ _ _ (au _ _ (by rw [← Φ.map_comp, b1]) b2 (by rw [← Φ.map_comp, c1]) c2)

theorem Good.coCart {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {Φ : CatFunctor C D} (h : Good Φ) (p₁ : CatFunctor C B) (p : CatFunctor D B)
    (e : CatFunctor.comp p Φ = p₁) : ∃ T : CoCartIso p₁ p, T.toFun = Φ := by
  subst e
  obtain ⟨Ψ, a, b⟩ := h.inv
  refine ⟨⟨Φ, Ψ, a, b, rfl, ?_, fun f => (h.cc p f).1, fun f => (h.cc p f).2⟩, rfl⟩
  exact congrArg (CatFunctor.comp p) b

/-- induced functor on fibers -/
def fibMap {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (Φ : CatFunctor C D) (p : CatFunctor D B) (b : B.Obj) :
    CatFunctor (FiberCat (CatFunctor.comp p Φ) b) (FiberCat p b) where
  obj x := ⟨Φ.obj x.1, x.2⟩
  map f := ⟨Φ.map f.1, f.2⟩
  map_id x := Subtype.ext (Φ.map_id _)
  map_comp g f := Subtype.ext (Φ.map_comp _ _)

theorem fibMap_good {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {Φ : CatFunctor C D} (h : Good Φ) (p : CatFunctor D B) (b : B.Obj) : Good (fibMap Φ p b) := by
  obtain ⟨⟨g, h1, h2⟩, full, faith⟩ := h
  refine ⟨⟨fun y => ⟨g y.1, (congrArg p.obj (h2 y.1)).trans y.2⟩, fun x => Subtype.ext (h1 _),
    fun y => Subtype.ext (h2 _)⟩, ?_, ?_⟩
  · intro x y k
    obtain ⟨k, hk⟩ := k
    obtain ⟨a, rfl⟩ := full _ _ k
    exact ⟨⟨a, hk⟩, rfl⟩
  · intro x y f f' e
    exact Subtype.ext (faith _ _ _ _ (congrArg Subtype.val e))

/-- inclusion of the fiber -/
def incl {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj) :
    CatFunctor (F.obj b) (FiberCat (Grothendieck.proj F) b) where
  obj y := ⟨⟨b, y⟩, rfl⟩
  map ψ := ⟨V F b ψ, rfl⟩
  map_id y := rfl
  map_comp {x y z} g f := Subtype.ext (by
    refine Eq.trans ?_ (V_comp F b g (V F b f)).symm
    refine ghom_ext rfl ((V_snd F b _).trans ?_)
    exact comp_heq (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl rfl HEq.rfl
      (V_snd F b f).symm)

theorem incl_good {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u})) (b : B.Obj) :
    Good (incl F b) := by
  refine ⟨⟨fun y => cast (congrArg (fun t => (F.obj t).Obj) y.2) y.1.2, fun x => rfl, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨c, y⟩, h⟩
    cases h
    rfl
  · rintro x y ⟨h, e⟩
    obtain ⟨ψ, rfl⟩ := V_surj F b h e
    exact ⟨ψ, rfl⟩
  · intro x y f f' e
    exact V_inj F b (congrArg Subtype.val e)

theorem E_fac {A : SmallCat.{u₁}} {K : SmallCat.{u₂}} (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {a a' a'' : A.Obj} {k k' k'' : K.Obj} (f : A.Hom a a') (g : A.Hom a' a'')
    (v : K.Hom k k') (w : K.Hom k' k'') (f' : A.Hom a a'') (v' : K.Hom k k'')
    (h1 : A.comp g f = f') (h2 : K.comp w v = v') :
    E.map (X := (a, k)) (Y := (a'', k'')) (f', v') =
      CatCat.comp (E.map (X := (a', k')) (Y := (a'', k'')) (g, w))
        (E.map (X := (a, k)) (Y := (a', k')) (f, v)) := by
  subst h1; subst h2
  exact E.map_comp (X := (a, k)) (Y := (a', k')) (Z := (a'', k'')) (g, w) (f, v)

theorem gre1 {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p p' q : (Grothendieck F).Obj}
    (h : p = p') (f : (Grothendieck F).Hom p q) :
    HEq ((Grothendieck F).reidx h rfl f).1 f.1 := by cases h; rfl

theorem gre2 {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p p' q : (Grothendieck F).Obj}
    (h : p = p') (f : (Grothendieck F).Hom p q) :
    HEq ((Grothendieck F).reidx h rfl f).2 f.2 := by cases h; rfl

theorem gred {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p p' q : (Grothendieck F).Obj}
    (h : p = p') (f : (Grothendieck F).Hom p q) :
    (F.map ((Grothendieck F).reidx h rfl f).1).down.obj p'.2 = (F.map f.1).down.obj p.2 := by
  cases h; rfl

theorem comp2 {B : SmallCat.{u₁}} {F : CatFunctor B (CatCat.{u})} {p q r : (Grothendieck F).Obj}
    (β : (Grothendieck F).Hom q r) (α : (Grothendieck F).Hom p q) :
    HEq ((Grothendieck F).comp β α).2 ((F.obj r.1).comp β.2 ((F.map β.1).down.map α.2)) :=
  comp_heq (congrArg (fun G => G.down.obj p.2) (F.map_comp β.1 α.1)) rfl rfl HEq.rfl
    (reidx_heq _ _ _)

/-- the Fubini functor on morphisms -/
def PhiMap {A : SmallCat.{u₁}} {K : SmallCat.{u₂}} (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {p q : (Grothendieck (CurriedGrothendieck E)).Obj}
    (α : (Grothendieck (CurriedGrothendieck E)).Hom p q) :
    (Grothendieck E).Hom ⟨(p.1, p.2.1), p.2.2⟩ ⟨(q.1, q.2.1), q.2.2⟩ :=
  ⟨(α.1, α.2.1), (E.obj (q.1, q.2.1)).reidx
    (congrArg (fun G => G.down.obj p.2.2) (E_fac E α.1 (A.id q.1) (K.id p.2.1) α.2.1 α.1 α.2.1
      (A.id_comp _) (K.comp_id _))).symm rfl α.2.2⟩

theorem PhiMap_snd {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {p q : (Grothendieck (CurriedGrothendieck E)).Obj}
    (α : (Grothendieck (CurriedGrothendieck E)).Hom p q) : HEq (PhiMap E α).2 α.2.2 := by
  have h := congrArg (fun G => G.down.obj p.2.2) (E_fac E α.1 (A.id q.1) (K.id p.2.1) α.2.1 α.1
    α.2.1 (A.id_comp _) (K.comp_id _))
  have r := reidx_heq (C := E.obj (q.1, q.2.1)) h.symm rfl α.2.2
  exact r

/-- the Fubini functor -/
def Phi {A : SmallCat.{u₁}} {K : SmallCat.{u₂}} (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck (CurriedGrothendieck E)) (Grothendieck E) where
  obj p := ⟨(p.1, p.2.1), p.2.2⟩
  map α := PhiMap E α
  map_id p := by
    have h := (congrArg (fun G => G.down.obj p.2) ((CurriedGrothendieck E).map_id p.1)).symm
    have g1 := gre1 (F := sliceFunctor E p.1) h ((Grothendieck (sliceFunctor E p.1)).id p.2)
    have g2 := gre2 (F := sliceFunctor E p.1) h ((Grothendieck (sliceFunctor E p.1)).id p.2)
    refine ghom_ext (Prod.ext rfl (eq_of_heq g1)) ?_
    have a1 := PhiMap_snd E ((Grothendieck (CurriedGrothendieck E)).id p)
    have a2 := Gid_snd (sliceFunctor E p.1) p.2
    have a3 := Gid_snd E ⟨(p.1, p.2.1), p.2.2⟩
    exact a1.trans (g2.trans (a2.trans a3.symm))
  map_comp {p q r} β α := by
    have h := (congrArg (fun G => G.down.obj p.2) ((CurriedGrothendieck E).map_comp β.1 α.1)).symm
    let R := (Grothendieck (sliceFunctor E r.1)).reidx h rfl
      ((Grothendieck.map (sliceNatTrans E β.1)).map α.2)
    have g1 := gre1 (F := sliceFunctor E r.1) h ((Grothendieck.map (sliceNatTrans E β.1)).map α.2)
    have g2 := gre2 (F := sliceFunctor E r.1) h ((Grothendieck.map (sliceNatTrans E β.1)).map α.2)
    refine ghom_ext (Prod.ext rfl (congrArg (K.comp β.2.1) (eq_of_heq g1))) ?_
    have a1 := PhiMap_snd E ((Grothendieck (CurriedGrothendieck E)).comp β α)
    have a2 := comp2 (F := sliceFunctor E r.1) β.2 R
    have a3 := comp2 (F := E) (PhiMap E β) (PhiMap E α)
    refine a1.trans (a2.trans (HEq.trans ?_ a3.symm))
    have e0 := E_fac E β.1 (A.id r.1) (K.id q.2.1) β.2.1 β.1 β.2.1 (A.id_comp _) (K.comp_id _)
    have e1 := (E_fac E α.1 (A.id q.1) (K.id p.2.1) α.2.1 α.1 α.2.1 (A.id_comp _) (K.comp_id _))
    have d1 := congrArg (fun G => G.down.obj p.2.2) e1
    have n1 := congrArg (fun G => G.down.obj
      ((E.map (X := (p.1, p.2.1)) (Y := (q.1, p.2.1)) (α.1, K.id p.2.1)).down.obj p.2.2))
      ((sliceNatTrans E β.1).naturality α.2.1)
    have dom := (gred (F := sliceFunctor E r.1) h
      ((Grothendieck.map (sliceNatTrans E β.1)).map α.2)).trans n1.symm
    have hq := g2.trans (Gmap_snd (sliceNatTrans E β.1) α.2)
    have s1 := map_heq (E.map (X := (r.1, q.2.1)) (Y := (r.1, r.2.1)) (A.id r.1, β.2.1)).down
      dom rfl hq
    have s2 := mapF_heq (congrArg ULift.down e0) α.2.2
    have s3 := map_heq (E.map (X := (q.1, q.2.1)) (Y := (r.1, r.2.1)) (β.1, β.2.1)).down
      d1 rfl (PhiMap_snd E α)
    have o2 := congrArg (fun G => G.down.obj q.2.2) e0
    have o3 := congrArg (fun G => G.down.obj
      ((E.map (X := (q.1, p.2.1)) (Y := (q.1, q.2.1)) (A.id q.1, α.2.1)).down.obj
        ((E.map (X := (p.1, p.2.1)) (Y := (q.1, p.2.1)) (α.1, K.id p.2.1)).down.obj p.2.2))) e0
    have o1 := (congrArg (E.map (X := (r.1, q.2.1)) (Y := (r.1, r.2.1))
      (A.id r.1, β.2.1)).down.obj dom).trans
      ((congrArg (E.map (X := (q.1, q.2.1)) (Y := (r.1, r.2.1)) (β.1, β.2.1)).down.obj d1).trans
        o3).symm
    exact comp_heq o1 o2.symm rfl (PhiMap_snd E β).symm (s1.trans (s2.symm.trans s3.symm))

theorem Phi_good {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) : Good (Phi E) := by
  refine ⟨⟨fun q => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨a, k, x⟩ ⟨a', k', y⟩ ⟨⟨f, v⟩, φ⟩
    have h := congrArg (fun G => G.down.obj x)
      (E_fac E f (A.id a') (K.id k) v f v (A.id_comp _) (K.comp_id _))
    have r := reidx_heq (C := E.obj (a', k')) h rfl φ
    refine ⟨⟨f, ⟨v, (E.obj (a', k')).reidx h rfl φ⟩⟩, ?_⟩
    exact ghom_ext rfl ((PhiMap_snd E _).trans r)
  · rintro ⟨a, k, x⟩ ⟨a', k', y⟩ ⟨f, v, φ⟩ ⟨f', v', φ'⟩ h
    obtain ⟨h1, h2⟩ := ghom_inv h
    have h1' : (f, v) = (f', v') := h1
    cases h1'
    have h3 : φ = φ' := eq_of_heq ((PhiMap_snd E ⟨f, ⟨v, φ⟩⟩).symm.trans
      (h2.trans (PhiMap_snd E ⟨f, ⟨v, φ'⟩⟩)))
    rw [h3]

theorem nat_ext {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {F G : CatFunctor C D}
    {a b : CatNatTrans F G} (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a; cases b; congr; funext X; exact h X

theorem slice_ev (K : SmallCat.{u}) {F G : CatFunctor K (CatCat.{u})} (η : CatNatTrans F G) :
    (sliceNatTrans (EvalFunctor K) (a := F) (a' := G) η : CatNatTrans F G) = η := by
  refine nat_ext fun k => ?_
  exact (congrArg (fun t => CatCat.comp t (η.app k)) (G.map_id k)).trans
    (CatCat.id_comp (η.app k))

/-- comparison of `P_K` with the curried functor -/
def theta (K : SmallCat.{u}) :
    CatNatTrans (UnstraightenFunctor K) (CurriedGrothendieck (EvalFunctor K)) where
  app F := ULift.up (CatFunctor.id (Grothendieck F))
  naturality {F G} η :=
    congrArg (fun t : CatNatTrans F G => ULift.up (Grothendieck.map t)) (slice_ev K η).symm

theorem theta_good (K : SmallCat.{u}) : Good (Grothendieck.map (theta K)) := by
  refine ⟨⟨fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨F, x⟩ ⟨G, y⟩ ⟨η, φ⟩
    have h := congrArg (fun H => H.down.obj x) ((theta K).naturality η)
    have r := reidx_heq (C := Grothendieck G) h.symm rfl φ
    refine ⟨⟨η, (Grothendieck G).reidx h.symm rfl φ⟩, ?_⟩
    exact ghom_ext rfl ((Gmap_snd (theta K) _).trans r)
  · rintro ⟨F, x⟩ ⟨G, y⟩ ⟨η, φ⟩ ⟨η', φ'⟩ h
    obtain ⟨h1, h2⟩ := ghom_inv h
    have h1' : η = η' := h1
    cases h1'
    have h3 : φ = φ' := eq_of_heq ((Gmap_snd (theta K) ⟨η, φ⟩).symm.trans
      (h2.trans (Gmap_snd (theta K) ⟨η, φ'⟩)))
    rw [h3]

/-- constant functor at the walking arrow -/
def cst : CatFunctor WalkingArrow (CatCat.{0}) where
  obj _ := WalkingArrow
  map _ := ULift.up (CatFunctor.id _)
  map_id _ := rfl
  map_comp _ _ := rfl

end OMA.P504671

open OMA.S_mo_504671 OMA.P504671

theorem OMA.solution : type_of% @OMA.S_mo_504671.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro A K E
    refine ⟨proj_fib _, comp_fib _ _ (proj_fib _) (fst_fib _ _), ?_, fun α => q_iff E α⟩
    obtain ⟨T, hT⟩ := (Phi_good E).coCart (Grothendieck.proj (CurriedGrothendieck E))
      (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) rfl
    exact ⟨T, by rw [hT]; rfl⟩
  · intro K
    have G := (Phi_good (EvalFunctor K)).comp (theta_good K)
    refine ⟨proj_fib _, comp_fib _ _ (proj_fib _) (fst_fib _ _), ?_, fun F => ⟨?_, ?_⟩⟩
    · obtain ⟨T, hT⟩ := G.coCart (Grothendieck.proj (UnstraightenFunctor K))
        (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat)) K)
          (Grothendieck.proj (EvalFunctor K))) rfl
      refine ⟨T, ?_⟩
      rw [hT]
      refine functor_ext rfl ?_
      intro X Y f
      exact gre1 _ _
    · exact symmIso (incl_good (UnstraightenFunctor K) F).catIso
    · exact symmIso ((fibMap_good G (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat)) K)
          (Grothendieck.proj (EvalFunctor K))) F).comp
            (incl_good (UnstraightenFunctor K) F)).catIso
  · intro E D B p q h1 h2
    exact comp_fib p q h1 h2
  · intro B F p q α
    exact proj_iff F α
  · let p : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(cst, false), false⟩
    let q : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(cst, true), false⟩
    let φ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q :=
      ⟨(CatNatTrans.id cst, ⟨Or.inl rfl⟩), WalkingArrow.id false⟩
    refine ⟨p, p, q, (Grothendieck (EvalFunctor WalkingArrow)).id p, φ, iso_cc _ _ (id_iso _ _),
      iso_cc _ _ (id_iso _ _), (proj_iff _ _).2 (id_iso _ _), ?_⟩
    intro H
    obtain ⟨⟨w, -⟩, -⟩ := (q_iff _ _).1 H
    have w' : true = false ∨ false = true := w.down
    cases w' with
    | inl h => cases h
    | inr h => cases h
