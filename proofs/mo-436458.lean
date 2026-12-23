import OMAStatements.S_mo_436458

namespace OMA.S_mo_436458.Proof

open OMA.S_mo_436458

/-! ### Helper Lemmas for `homCast`, Groupoids, and CoCartesian Morphisms -/

lemma homCast_id {C : Cat} {a b : C.Obj} (h : a = b) :
    homCast h h (C.id a) = C.id b := by
  subst h; rfl

lemma homCast_rfl {C : Cat} {a b : C.Obj} (f : C.Hom a b) :
    homCast rfl rfl f = f := rfl

lemma homCast_comp {C : Cat} {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (f : C.Hom a b) (g : C.Hom b c) :
    homCast ha hc (C.comp f g) = C.comp (homCast ha hb f) (homCast hb hc g) := by
  subst ha; subst hb; subst hc; rfl

lemma homCast_trans {C : Cat} {a1 a2 a3 b1 b2 b3 : C.Obj}
    (ha1 : a1 = a2) (ha2 : a2 = a3) (hb1 : b1 = b2) (hb2 : b2 = b3)
    (f : C.Hom a1 b1) :
    homCast (ha1.trans ha2) (hb1.trans hb2) f = homCast ha2 hb2 (homCast ha1 hb1 f) := by
  subst ha1; subst ha2; subst hb1; subst hb2; rfl

lemma homCast_eq_iff {C : Cat} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a b) (g : C.Hom a' b') :
    homCast ha hb f = g ↔ f = homCast ha.symm hb.symm g := by
  subst ha; subst hb; exact Iff.rfl

lemma homCast_comp_id {C : Cat} {a b c : C.Obj} (h : b = c) (f : C.Hom a b) :
    C.comp f (homCast h.symm rfl (C.id c)) = homCast rfl h f := by
  subst h; exact C.comp_id f

lemma homCast_id_comp {C : Cat} {a b c : C.Obj} (h : a = b) (f : C.Hom b c) :
    C.comp (homCast h.symm rfl (C.id b)) f = homCast h.symm rfl f := by
  subst h; exact C.id_comp f

lemma homCast_inv {S : Groupoid} {a a' b b' : S.Obj}
    (ha : a = a') (hb : b = b') (f : S.Hom a b) :
    S.inv (homCast ha hb f) = homCast hb ha (S.inv f) := by
  subst ha; subst hb; rfl

lemma grpd_inv_unique {S : Groupoid} {a b : S.Obj} (f : S.Hom a b) (g : S.Hom b a)
    (h : S.comp f g = S.id a) : g = S.inv f := by
  calc g = S.comp (S.id b) g := (S.id_comp g).symm
    _ = S.comp (S.comp (S.inv f) f) g := by rw [S.inv_comp]
    _ = S.comp (S.inv f) (S.comp f g) := S.comp_assoc _ _ _
    _ = S.comp (S.inv f) (S.id a) := by rw [h]
    _ = S.inv f := S.comp_id _

lemma grpd_inv_inv {S : Groupoid} {a b : S.Obj} (f : S.Hom a b) :
    S.inv (S.inv f) = f :=
  (grpd_inv_unique (S.inv f) f (S.inv_comp f)).symm

lemma grpd_inv_comp {S : Groupoid} {a b c : S.Obj} (f : S.Hom a b) (g : S.Hom b c) :
    S.inv (S.comp f g) = S.comp (S.inv g) (S.inv f) :=
  (grpd_inv_unique (S.comp f g) (S.comp (S.inv g) (S.inv f)) (by
    rw [S.comp_assoc, ← S.comp_assoc g (S.inv g), S.comp_inv, S.id_comp, S.comp_inv])).symm

lemma grpd_inv_id {S : Groupoid} (a : S.Obj) : S.inv (S.id a) = S.id a :=
  (grpd_inv_unique (S.id a) (S.id a) (S.id_comp _)).symm

/-- Every isomorphism in `E` is `p`-coCartesian. -/
lemma isCoCart_of_iso {E S : Cat} (p : Functor E S) {X Y : E.Obj}
    (f : E.Hom X Y) (g : E.Hom Y X)
    (hfg : E.comp f g = E.id X) (hgf : E.comp g f = E.id Y) :
    IsCoCart p f := by
  intro Z h k hk
  refine ⟨E.comp g k, ?_, ?_, ?_⟩
  · rw [← E.comp_assoc, hfg, E.id_comp]
  · rw [p.map_comp, hk, ← S.comp_assoc, ← p.map_comp, hgf, p.map_id, S.id_comp]
  · intro u' hu' _
    calc u' = E.comp (E.id Y) u' := (E.id_comp u').symm
      _ = E.comp (E.comp g f) u' := by rw [hgf]
      _ = E.comp g (E.comp f u') := E.comp_assoc _ _ _
      _ = E.comp g k := by rw [hu']

/-- Every `p`-coCartesian morphism over a groupoid `S` is an isomorphism. -/
lemma coCart_iso_over_grpd {E : Cat} {S : Groupoid} (p : Functor E S.toCat)
    {X Y : E.Obj} (ℓ : E.Hom X Y) (hℓ : IsCoCart p ℓ) :
    ∃ ℓinv : E.Hom Y X,
      E.comp ℓ ℓinv = E.id X ∧ E.comp ℓinv ℓ = E.id Y ∧
      p.map ℓinv = S.inv (p.map ℓ) := by
  have h1 : p.map (E.id X) = S.comp (p.map ℓ) (S.inv (p.map ℓ)) := by
    rw [p.map_id, S.comp_inv]
  rcases hℓ (S.inv (p.map ℓ)) (E.id X) h1 with ⟨ℓinv, hcomp1, hmap, _⟩
  have h2 : p.map ℓ = S.comp (p.map ℓ) (S.id (p.obj Y)) := (S.comp_id _).symm
  rcases hℓ (S.id (p.obj Y)) ℓ h2 with ⟨_, _, _, huniq⟩
  have hcomp2 : E.comp ℓinv ℓ = E.id Y := by
    have ha : E.comp ℓ (E.comp ℓinv ℓ) = ℓ := by rw [← E.comp_assoc, hcomp1, E.id_comp]
    have hb : p.map (E.comp ℓinv ℓ) = S.id (p.obj Y) := by rw [p.map_comp, hmap, S.inv_comp]
    have hc : E.comp ℓ (E.id Y) = ℓ := E.comp_id ℓ
    have hd : p.map (E.id Y) = S.id (p.obj Y) := p.map_id Y
    exact (huniq _ ha hb).trans (huniq _ hc hd).symm
  exact ⟨ℓinv, hcomp1, hcomp2, hmap⟩

/-! ### Pillar 1: Refutation of Simplex Equivalence Claim + Concrete Witness -/

lemma pillar1_refutation (E S : Cat) (p : Functor E S) (n : Nat) (hn : 1 ≤ n)
    (σ : Functor (SimplexCat n) S)
    (hx : ∃ x : E.Obj, p.obj x = σ.obj ⟨1, Nat.succ_le_succ hn⟩) :
    ¬ ∃ e : CatEquiv (FiberCat p (σ.obj (finZero n))) (PullbackCat p σ),
        e.toFun = fiberInclSimplex p σ := by
  rintro ⟨e, he⟩
  rcases hx with ⟨x, hpx⟩
  let u : PullbackObj p σ := ⟨⟨1, Nat.succ_le_succ hn⟩, x, hpx⟩
  let f := e.counitIso.inv.app u
  have hle : (1 : Nat) ≤ (e.toFun.obj (e.invFun.obj u)).b.val := f.fb.down
  rw [he] at hle
  exact Nat.not_succ_le_zero 0 hle

lemma pillar1_witness :
    ∃ (S : Groupoid) (P : CoCartFib S.toCat) (σ : Functor (SimplexCat 1) S.toCat),
      (∃ x : P.E.Obj, P.proj.obj x = σ.obj ⟨1, by decide⟩) ∧
      ¬ ∃ e : CatEquiv (FiberCat P.proj (σ.obj (finZero 1))) (PullbackCat P.proj σ),
          e.toFun = fiberInclSimplex P.proj σ := by
  let S : Groupoid := IndiscreteGrpd 0
  let P : CoCartFib S.toCat :=
    { E := S.toCat
      proj := Functor.idCat S.toCat
      liftObj := fun _ {t} _ => t
      liftProj := fun _ {_} _ => rfl
      liftHom := fun _ {_} f => f
      liftMap := fun _ {_} _ => rfl
      liftCoCart := fun _ {_} _ => isCoCart_of_iso (Functor.idCat S.toCat) PUnit.unit PUnit.unit rfl rfl }
  let σ : Functor (SimplexCat 1) S.toCat :=
    { obj := fun _ => finZero 0
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  exact ⟨S, P, σ, ⟨finZero 0, rfl⟩, pillar1_refutation P.E S.toCat P.proj 1 (Nat.le_refl 1) σ ⟨finZero 0, rfl⟩⟩

/-! ### Pillar 2: Groupoid Replacement Fix (`Δⁿ ↪ Jⁿ` and `E ×_S {0} ≃ E ×_S Jⁿ`) -/

lemma pillar2_extension (S : Groupoid) (n : Nat) (σ : Functor (SimplexCat n) S.toCat) :
    ∃ τ : Functor (IndiscreteGrpd n).toCat S.toCat,
      Functor.compCat (simplexToJ n) τ = σ := by
  let mapFn : ∀ {i j : Fin (n + 1)}, PUnit → S.Hom (σ.obj i) (σ.obj j) :=
    fun {i j} _ =>
      if h : i.val ≤ j.val then σ.map ⟨h⟩
      else S.inv (σ.map ⟨Nat.le_of_not_le h⟩)
  let τ : Functor (IndiscreteGrpd n).toCat S.toCat :=
    { obj := σ.obj
      map := fun {i j} u => mapFn u
      map_id := fun i => by
        dsimp [mapFn]
        rw [dif_pos (Nat.le_refl i.val)]
        exact σ.map_id i
      map_comp := fun {i j k} _ _ => by
        dsimp [mapFn]
        by_cases hij : i.val ≤ j.val
        · rw [dif_pos hij]
          by_cases hjk : j.val ≤ k.val
          · rw [dif_pos hjk, dif_pos (Nat.le_trans hij hjk)]
            exact σ.map_comp ⟨hij⟩ ⟨hjk⟩
          · rw [dif_neg hjk]
            have hkj : k.val ≤ j.val := Nat.le_of_not_le hjk
            by_cases hik : i.val ≤ k.val
            · rw [dif_pos hik]
              have hcomp : S.comp (σ.map ⟨hik⟩) (σ.map ⟨hkj⟩) = σ.map ⟨hij⟩ :=
                (σ.map_comp ⟨hik⟩ ⟨hkj⟩).symm
              rw [← hcomp, S.comp_assoc, S.comp_inv, S.comp_id]
            · rw [dif_neg hik]
              have hki : k.val ≤ i.val := Nat.le_of_not_le hik
              have hcomp : S.comp (σ.map ⟨hki⟩) (σ.map ⟨hij⟩) = σ.map ⟨hkj⟩ :=
                (σ.map_comp ⟨hki⟩ ⟨hij⟩).symm
              rw [← hcomp, grpd_inv_comp, ← S.comp_assoc, S.comp_inv, S.id_comp]
        · rw [dif_neg hij]
          have hji : j.val ≤ i.val := Nat.le_of_not_le hij
          by_cases hjk : j.val ≤ k.val
          · rw [dif_pos hjk]
            by_cases hik : i.val ≤ k.val
            · rw [dif_pos hik]
              have hcomp : S.comp (σ.map ⟨hji⟩) (σ.map ⟨hik⟩) = σ.map ⟨hjk⟩ :=
                (σ.map_comp ⟨hji⟩ ⟨hik⟩).symm
              rw [← hcomp, ← S.comp_assoc, S.inv_comp, S.id_comp]
            · rw [dif_neg hik]
              have hki : k.val ≤ i.val := Nat.le_of_not_le hik
              have hcomp : S.comp (σ.map ⟨hjk⟩) (σ.map ⟨hki⟩) = σ.map ⟨hji⟩ :=
                (σ.map_comp ⟨hjk⟩ ⟨hki⟩).symm
              rw [← hcomp, grpd_inv_comp, S.comp_assoc, S.inv_comp, S.comp_id]
          · rw [dif_neg hjk]
            have hkj : k.val ≤ j.val := Nat.le_of_not_le hjk
            have hki : k.val ≤ i.val := Nat.le_trans hkj hji
            have hnik : ¬ i.val ≤ k.val := by omega
            rw [dif_neg hnik]
            have hcomp : S.comp (σ.map ⟨hkj⟩) (σ.map ⟨hji⟩) = σ.map ⟨hki⟩ :=
              (σ.map_comp ⟨hkj⟩ ⟨hji⟩).symm
            rw [← hcomp, grpd_inv_comp] }
  refine ⟨τ, ?_⟩
  cases σ with | mk obj map map_id map_comp =>
  dsimp [Functor.compCat, simplexToJ, τ, mapFn]
  congr
  funext i j f
  exact dif_pos f.down

lemma PullbackHom.ext {E S B : Cat} {p : Functor E S} {σ : Functor B S}
    {u v : PullbackObj p σ} {f g : PullbackHom u v}
    (hb : f.fb = g.fb) (hx : f.fx = g.fx) : f = g := by
  cases f; cases g; cases hb; cases hx; rfl

lemma FiberHom.ext {E S : Cat} {p : Functor E S} {s : S.Obj}
    {u v : FiberObj p s} {f g : FiberHom u v} (hx : f.fx = g.fx) : f = g := by
  cases f; cases g; cases hx; rfl

lemma pillar2_equiv (S : Groupoid) (P : CoCartFib S.toCat) (n : Nat)
    (τ : Functor (IndiscreteGrpd n).toCat S.toCat) :
    ∃ e : CatEquiv (FiberCat P.proj (τ.obj (finZero n))) (PullbackCat P.proj τ),
      e.toFun = fiberInclJ P.proj τ := by
  let α : ∀ u : PullbackObj P.proj τ, S.Hom (P.proj.obj u.x) (τ.obj (finZero n)) :=
    fun u => homCast u.eq.symm rfl (τ.map (PUnit.unit : (IndiscreteGrpd n).Hom u.b (finZero n)))
  let invObj : PullbackObj P.proj τ → FiberObj P.proj (τ.obj (finZero n)) :=
    fun u => ⟨P.liftObj u.x (α u), P.liftProj u.x (α u)⟩
  let ℓ : ∀ u : PullbackObj P.proj τ, P.E.Hom u.x (invObj u).x :=
    fun u => P.liftHom u.x (α u)
  have hℓ_map : ∀ u : PullbackObj P.proj τ,
      homCast rfl (invObj u).eq (P.proj.map (ℓ u)) = α u :=
    fun u => P.liftMap u.x (α u)
  have hℓ_cocart : ∀ u : PullbackObj P.proj τ, IsCoCart P.proj (ℓ u) :=
    fun u => P.liftCoCart u.x (α u)
  have hmap_exists : ∀ {u v : PullbackObj P.proj τ} (f : PullbackHom u v),
      ∃ g : P.E.Hom (invObj u).x (invObj v).x,
        P.E.comp (ℓ u) g = P.E.comp f.fx (ℓ v) ∧
        P.proj.map g = homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n))) ∧
        ∀ g' : P.E.Hom (invObj u).x (invObj v).x,
          P.E.comp (ℓ u) g' = P.E.comp f.fx (ℓ v) →
          P.proj.map g' = homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n))) →
          g' = g := by
    intro u v f
    apply hℓ_cocart u
    have hcomp : homCast u.eq (invObj v).eq (P.proj.map (P.E.comp f.fx (ℓ v))) =
        homCast u.eq (invObj v).eq (S.comp (P.proj.map (ℓ u))
          (homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n))))) := by
      rw [P.proj.map_comp, homCast_comp u.eq v.eq (invObj v).eq,
        homCast_comp u.eq (invObj u).eq (invObj v).eq, f.comm]
      have h1 : homCast v.eq (invObj v).eq (P.proj.map (ℓ v)) =
          τ.map (PUnit.unit : (IndiscreteGrpd n).Hom v.b (finZero n)) := by
        have := hℓ_map v
        dsimp [α] at this
        rw [homCast_eq_iff] at this
        exact (homCast_eq_iff _ _ _ _).mpr (this.trans (homCast_trans _ _ _ _ _).symm)
      have h2 : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
          τ.map (PUnit.unit : (IndiscreteGrpd n).Hom u.b (finZero n)) := by
        have := hℓ_map u
        dsimp [α] at this
        rw [homCast_eq_iff] at this
        exact (homCast_eq_iff _ _ _ _).mpr (this.trans (homCast_trans _ _ _ _ _).symm)
      have h3 : homCast (invObj u).eq (invObj v).eq
          (homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n)))) =
          S.id (τ.obj (finZero n)) := by
        rw [← homCast_trans]; exact homCast_rfl _
      erw [h1, h2, h3, S.comp_id, ← τ.map_comp]
      rfl
    exact ((homCast_eq_iff u.eq (invObj v).eq _ _).mp hcomp).trans (by
      rw [← homCast_trans]; exact homCast_rfl _)
  let invFun : Functor (PullbackCat P.proj τ) (FiberCat P.proj (τ.obj (finZero n))) :=
    { obj := invObj
      map := fun {u v} f =>
        { fx := Classical.choose (hmap_exists f)
          comm := by
            have h := (Classical.choose_spec (hmap_exists f)).2.1
            rw [h, ← homCast_trans]; exact homCast_rfl _ }
      map_id := fun u => by
        apply FiberHom.ext
        have hspec := Classical.choose_spec (hmap_exists ((PullbackCat P.proj τ).id u))
        have hid_comp : P.E.comp (ℓ u) (P.E.id (invObj u).x) =
            P.E.comp ((PullbackCat P.proj τ).id u).fx (ℓ u) := by
          dsimp [PullbackCat]; rw [P.E.comp_id, P.E.id_comp]
        have hid_map : P.proj.map (P.E.id (invObj u).x) =
            homCast (invObj u).eq.symm (invObj u).eq.symm (S.id (τ.obj (finZero n))) := by
          rw [P.proj.map_id, homCast_id]
        exact (hspec.2.2 (P.E.id (invObj u).x) hid_comp hid_map).symm
      map_comp := fun {u v w} f g => by
        apply FiberHom.ext
        have hfg := Classical.choose_spec (hmap_exists ((PullbackCat P.proj τ).comp f g))
        have hf := Classical.choose_spec (hmap_exists f)
        have hg := Classical.choose_spec (hmap_exists g)
        have hc : P.E.comp (ℓ u) (P.E.comp (Classical.choose (hmap_exists f))
            (Classical.choose (hmap_exists g))) =
            P.E.comp ((PullbackCat P.proj τ).comp f g).fx (ℓ w) := by
          dsimp [PullbackCat]
          rw [← P.E.comp_assoc, hf.1, P.E.comp_assoc, hg.1, ← P.E.comp_assoc]
        have hm : P.proj.map (P.E.comp (Classical.choose (hmap_exists f))
            (Classical.choose (hmap_exists g))) =
            homCast (invObj u).eq.symm (invObj w).eq.symm (S.id (τ.obj (finZero n))) := by
          rw [P.proj.map_comp, hf.2.1, hg.2.1, ← homCast_comp _ (invObj v).eq.symm _, S.id_comp]
        exact (hfg.2.2 _ hc hm).symm }
  -- `counitIso.inv` is `ℓ u : u → fiberInclJ (invObj u)`, and `counitIso.hom` is its inverse
  have hℓ_inv : ∀ u : PullbackObj P.proj τ,
      ∃ g : P.E.Hom (invObj u).x u.x,
        P.E.comp (ℓ u) g = P.E.id u.x ∧ P.E.comp g (ℓ u) = P.E.id (invObj u).x ∧
        P.proj.map g = S.inv (P.proj.map (ℓ u)) :=
    fun u => coCart_iso_over_grpd P.proj (ℓ u) (hℓ_cocart u)
  have hℓ_comm : ∀ u : PullbackObj P.proj τ,
      homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
        τ.map (PUnit.unit : (IndiscreteGrpd n).Hom u.b (finZero n)) := by
    intro u
    have := hℓ_map u
    dsimp [α] at this
    rw [homCast_eq_iff] at this
    exact (homCast_eq_iff _ _ _ _).mpr (this.trans (homCast_trans _ _ _ _ _).symm)
  have hℓinv_comm : ∀ u : PullbackObj P.proj τ,
      homCast (invObj u).eq u.eq (P.proj.map (Classical.choose (hℓ_inv u))) =
        τ.map (PUnit.unit : (IndiscreteGrpd n).Hom (finZero n) u.b) := by
    intro u
    rw [(Classical.choose_spec (hℓ_inv u)).2.2, ← homCast_inv u.eq (invObj u).eq, hℓ_comm u]
    exact (grpd_inv_unique _ _ (by erw [← τ.map_comp]; exact τ.map_id u.b)).symm
  let counitHom : NatTrans (Functor.compCat invFun (fiberInclJ P.proj τ))
      (Functor.idCat (PullbackCat P.proj τ)) :=
    { app := fun u => ⟨PUnit.unit, Classical.choose (hℓ_inv u), hℓinv_comm u⟩
      naturality := fun {u v} f => by
        refine PullbackHom.ext rfl ?_
        dsimp [Functor.compCat, fiberInclJ, Functor.idCat, PullbackCat, invFun]
        have hf := (Classical.choose_spec (hmap_exists f)).1
        have hu := Classical.choose_spec (hℓ_inv u)
        have hv := Classical.choose_spec (hℓ_inv v)
        calc P.E.comp (Classical.choose (hmap_exists f)) (Classical.choose (hℓ_inv v))
            = P.E.comp (P.E.id (invObj u).x)
                (P.E.comp (Classical.choose (hmap_exists f)) (Classical.choose (hℓ_inv v))) :=
                (P.E.id_comp _).symm
          _ = P.E.comp (P.E.comp (Classical.choose (hℓ_inv u)) (ℓ u))
                (P.E.comp (Classical.choose (hmap_exists f)) (Classical.choose (hℓ_inv v))) := by
                rw [hu.2.1]
          _ = P.E.comp (Classical.choose (hℓ_inv u))
                (P.E.comp (P.E.comp (ℓ u) (Classical.choose (hmap_exists f))) (Classical.choose (hℓ_inv v))) := by
                rw [P.E.comp_assoc, ← P.E.comp_assoc (ℓ u)]
          _ = P.E.comp (Classical.choose (hℓ_inv u))
                (P.E.comp (P.E.comp f.fx (ℓ v)) (Classical.choose (hℓ_inv v))) := by rw [hf]
          _ = P.E.comp (Classical.choose (hℓ_inv u)) f.fx := by
                rw [P.E.comp_assoc f.fx, hv.1, P.E.comp_id] }
  let counitInv : NatTrans (Functor.idCat (PullbackCat P.proj τ))
      (Functor.compCat invFun (fiberInclJ P.proj τ)) :=
    { app := fun u => ⟨PUnit.unit, ℓ u, hℓ_comm u⟩
      naturality := fun {u v} f =>
        PullbackHom.ext rfl (Classical.choose_spec (hmap_exists f)).1.symm }
  let counitIso : NatIso (Functor.compCat invFun (fiberInclJ P.proj τ))
      (Functor.idCat (PullbackCat P.proj τ)) :=
    { hom := counitHom
      inv := counitInv
      hom_inv := fun u => PullbackHom.ext rfl (Classical.choose_spec (hℓ_inv u)).2.1
      inv_hom := fun u => PullbackHom.ext rfl (Classical.choose_spec (hℓ_inv u)).1 }
  let unitHom : NatTrans (Functor.idCat (FiberCat P.proj (τ.obj (finZero n))))
      (Functor.compCat (fiberInclJ P.proj τ) invFun) :=
    { app := fun u =>
        ⟨ℓ ((fiberInclJ P.proj τ).obj u),
         (hℓ_comm ((fiberInclJ P.proj τ).obj u)).trans (τ.map_id (finZero n))⟩
      naturality := fun {u v} f => by
        apply FiberHom.ext
        exact (Classical.choose_spec (hmap_exists ((fiberInclJ P.proj τ).map f))).1.symm }
  let unitInv : NatTrans (Functor.compCat (fiberInclJ P.proj τ) invFun)
      (Functor.idCat (FiberCat P.proj (τ.obj (finZero n)))) :=
    { app := fun u =>
        ⟨Classical.choose (hℓ_inv ((fiberInclJ P.proj τ).obj u)),
         (hℓinv_comm ((fiberInclJ P.proj τ).obj u)).trans (τ.map_id (finZero n))⟩
      naturality := fun {u v} f => by
        apply FiberHom.ext
        have hnat := counitHom.naturality ((fiberInclJ P.proj τ).map f)
        exact congrArg PullbackHom.fx hnat }
  let unitIso : NatIso (Functor.idCat (FiberCat P.proj (τ.obj (finZero n))))
      (Functor.compCat (fiberInclJ P.proj τ) invFun) :=
    { hom := unitHom
      inv := unitInv
      hom_inv := fun u => FiberHom.ext (Classical.choose_spec (hℓ_inv ((fiberInclJ P.proj τ).obj u))).1
      inv_hom := fun u => FiberHom.ext (Classical.choose_spec (hℓ_inv ((fiberInclJ P.proj τ).obj u))).2.1 }
  exact ⟨⟨fiberInclJ P.proj τ, invFun, unitIso, counitIso⟩, rfl⟩

/-! ### Pillar 3: Global-from-Local Adjunction Theorem over a Groupoid -/

lemma pillar3_adjunction (S : Groupoid) (P Q : CoCartFib S.toCat) (U : CoCartFunctor P Q)
    (Fs : ∀ s : S.Obj, Functor (FiberCat Q.proj s) (FiberCat P.proj s))
    (hadj : ∀ s : S.Obj, Adjunction (Fs s) (fiberFunctor U s)) :
    (∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U)) ∧
    (∃ Fsec : Functor (SectionCat Q) (SectionCat P),
      Nonempty (Adjunction Fsec (sectionPostcomp U))) := by
  let Fobj : Q.E.Obj → P.E.Obj := fun d => ((Fs (Q.proj.obj d)).obj ⟨d, rfl⟩).x
  let Fover : ∀ d : Q.E.Obj, P.proj.obj (Fobj d) = Q.proj.obj d :=
    fun d => ((Fs (Q.proj.obj d)).obj ⟨d, rfl⟩).eq
  let η : ∀ d : Q.E.Obj, Q.E.Hom d (U.functor.obj (Fobj d)) :=
    fun d => ((hadj (Q.proj.obj d)).unit.app ⟨d, rfl⟩).fx
  have hη_vert : ∀ d : Q.E.Obj,
      homCast rfl ((U.overObj (Fobj d)).trans (Fover d)) (Q.proj.map (η d)) =
        S.id (Q.proj.obj d) :=
    fun d => ((hadj (Q.proj.obj d)).unit.app ⟨d, rfl⟩).comm
  let ε : ∀ e : P.E.Obj, P.E.Hom (Fobj (U.functor.obj e)) e :=
    fun e =>
      let s := P.proj.obj e
      let ue : FiberObj Q.proj s := ⟨U.functor.obj e, U.overObj e⟩
      let h1 : Fobj (U.functor.obj e) = ((Fs s).obj ue).x := by
        dsimp [Fobj, ue]
        have h := U.overObj e
        have aux : ∀ (s1 s2 : S.Obj) (hs : s1 = s2) (d : Q.E.Obj) (hd : Q.proj.obj d = s1),
            ((Fs s1).obj ⟨d, hd⟩).x = ((Fs s2).obj ⟨d, hd.trans hs⟩).x := by
          intro s1 s2 hs _ _; subst hs; rfl
        exact aux (Q.proj.obj (U.functor.obj e)) s h (U.functor.obj e) rfl
      homCast h1.symm rfl (((hadj s).counit.app ⟨e, rfl⟩).fx)
  -- Key mate bijection over any morphism `α : Q.proj.obj d → P.proj.obj e`
  have hmate : ∀ (d : Q.E.Obj) (e : P.E.Obj) (k : Q.E.Hom d (U.functor.obj e)),
      ∃ h : P.E.Hom (Fobj d) e,
        Q.E.comp (η d) (U.functor.map h) = k ∧
        homCast (Fover d) rfl (P.proj.map h) = homCast rfl (U.overObj e) (Q.proj.map k) ∧
        ∀ h' : P.E.Hom (Fobj d) e,
          Q.E.comp (η d) (U.functor.map h') = k →
          homCast (Fover d) rfl (P.proj.map h') = homCast rfl (U.overObj e) (Q.proj.map k) →
          h' = h := by
    intro d e k
    let s1 := Q.proj.obj d
    let s2 := P.proj.obj e
    let α : S.Hom s1 s2 := homCast rfl (U.overObj e) (Q.proj.map k)
    let e' : P.E.Obj := P.liftObj e (S.inv α)
    let he' : P.proj.obj e' = s1 := P.liftProj e (S.inv α)
    let ℓ : P.E.Hom e e' := P.liftHom e (S.inv α)
    have hℓ_iso := coCart_iso_over_grpd P.proj ℓ (P.liftCoCart e (S.inv α))
    rcases hℓ_iso with ⟨ℓinv, hℓ1, hℓ2, hℓinv_map⟩
    have hℓ_map : homCast rfl he' (P.proj.map ℓ) = S.inv α := P.liftMap e (S.inv α)
    -- `k ∘ U(ℓ) : d → U(e')` is vertical over `s1`
    have hkℓ_vert : homCast rfl ((U.overObj e').trans he')
        (Q.proj.map (Q.E.comp k (U.functor.map ℓ))) = S.id s1 := by
      rw [Q.proj.map_comp, homCast_comp rfl (U.overObj e) ((U.overObj e').trans he'),
        homCast_trans (U.overObj e) rfl (U.overObj e') he', U.overMap ℓ, hℓ_map]
      exact S.comp_inv α
    let k' : FiberHom (p := Q.proj) (s := s1) ⟨d, rfl⟩ ((fiberFunctor U s1).obj ⟨e', he'⟩) :=
      ⟨Q.E.comp k (U.functor.map ℓ), hkℓ_vert⟩
    let h'_fib : FiberHom (p := P.proj) (s := s1) ((Fs s1).obj ⟨d, rfl⟩) ⟨e', he'⟩ :=
      (FiberCat P.proj s1).comp ((Fs s1).map k') ((hadj s1).counit.app ⟨e', he'⟩)
    let h : P.E.Hom (Fobj d) e := P.E.comp h'_fib.fx ℓinv
    have hh_mate : Q.E.comp (η d) (U.functor.map h) = k := by
      have hfib_eq : (FiberCat Q.proj s1).comp ((hadj s1).unit.app ⟨d, rfl⟩)
          ((fiberFunctor U s1).map h'_fib) = k' := by
        dsimp [h'_fib]
        erw [(fiberFunctor U s1).map_comp, ← (FiberCat Q.proj s1).comp_assoc,
          ← (hadj s1).unit.naturality k', (FiberCat Q.proj s1).comp_assoc,
          (hadj s1).right_triangle ⟨e', he'⟩, (FiberCat Q.proj s1).comp_id]
        rfl
      have hfx : Q.E.comp (η d) (U.functor.map h'_fib.fx) = Q.E.comp k (U.functor.map ℓ) :=
        congrArg FiberHom.fx hfib_eq
      dsimp [h]
      rw [U.functor.map_comp, ← Q.E.comp_assoc, hfx, Q.E.comp_assoc,
        ← U.functor.map_comp, hℓ1, U.functor.map_id, Q.E.comp_id]
    have hh_proj : homCast (Fover d) rfl (P.proj.map h) = α := by
      dsimp [h]
      rw [P.proj.map_comp, homCast_comp (Fover d) he' rfl, h'_fib.comm, S.id_comp,
        hℓinv_map, ← homCast_inv rfl he', hℓ_map, grpd_inv_inv]
    refine ⟨h, hh_mate, hh_proj, fun h' hh'1 hh'2 => ?_⟩
    have hh'ℓ_vert : homCast (Fover d) he' (P.proj.map (P.E.comp h' ℓ)) = S.id s1 := by
      rw [P.proj.map_comp, homCast_comp (Fover d) rfl he', hh'2, hℓ_map, S.comp_inv]
    let d0 : (FiberCat Q.proj s1).Obj := ⟨d, rfl⟩
    let e0 : (FiberCat P.proj s1).Obj := ⟨e', he'⟩
    let h'_v : (FiberCat P.proj s1).Hom ((Fs s1).obj d0) e0 :=
      ⟨P.E.comp h' ℓ, hh'ℓ_vert⟩
    have hv_eq : h'_v = h'_fib := by
      have hadj_left : ∀ {C D : Cat} {F0 : Functor C D} {G0 : Functor D C}
          (a : Adjunction F0 G0) {c : C.Obj} {x : D.Obj} (m : D.Hom (F0.obj c) x),
          D.comp (F0.map (C.comp (a.unit.app c) (G0.map m))) (a.counit.app x) = m := by
        intro C D F0 G0 a c x m
        erw [F0.map_comp, D.comp_assoc, a.counit.naturality m, ← D.comp_assoc,
          a.left_triangle c, D.id_comp]
        rfl
      have h1 : (FiberCat Q.proj s1).comp ((hadj s1).unit.app d0)
          ((fiberFunctor U s1).map h'_v) = k' := by
        apply FiberHom.ext
        change Q.E.comp (η d) (U.functor.map (P.E.comp h' ℓ)) = Q.E.comp k (U.functor.map ℓ)
        rw [U.functor.map_comp, ← Q.E.comp_assoc, hh'1]
      have h4 := hadj_left (hadj s1) h'_v
      rw [h1] at h4
      exact h4.symm
    have hfx : P.E.comp h' ℓ = h'_fib.fx := congrArg FiberHom.fx hv_eq
    calc h' = P.E.comp h' (P.E.id e) := (P.E.comp_id h').symm
      _ = P.E.comp h' (P.E.comp ℓ ℓinv) := by rw [hℓ1]
      _ = P.E.comp (P.E.comp h' ℓ) ℓinv := (P.E.comp_assoc _ _ _).symm
      _ = h := by rw [hfx]
  -- Define `F : CoCartFunctor Q P`
  let Fmap : ∀ {d1 d2 : Q.E.Obj}, Q.E.Hom d1 d2 → P.E.Hom (Fobj d1) (Fobj d2) :=
    fun {d1 d2} g => Classical.choose (hmate d1 (Fobj d2) (Q.E.comp g (η d2)))
  have hFmap_spec : ∀ {d1 d2 : Q.E.Obj} (g : Q.E.Hom d1 d2),
      Q.E.comp (η d1) (U.functor.map (Fmap g)) = Q.E.comp g (η d2) ∧
      homCast (Fover d1) (Fover d2) (P.proj.map (Fmap g)) = Q.proj.map g := by
    intro d1 d2 g
    have hsp := Classical.choose_spec (hmate d1 (Fobj d2) (Q.E.comp g (η d2)))
    refine ⟨hsp.1, ?_⟩
    have h1 := hsp.2.1
    have h2 : homCast rfl (U.overObj (Fobj d2)) (Q.proj.map (Q.E.comp g (η d2))) =
        homCast rfl (Fover d2).symm (Q.proj.map g) := by
      have h3 : homCast rfl ((U.overObj (Fobj d2)).trans (Fover d2))
          (Q.proj.map (Q.E.comp g (η d2))) = Q.proj.map g := by
        rw [Q.proj.map_comp, homCast_comp rfl rfl ((U.overObj (Fobj d2)).trans (Fover d2)),
          homCast_rfl, hη_vert d2, S.comp_id]
      rw [homCast_trans rfl rfl (U.overObj (Fobj d2)) (Fover d2)] at h3
      exact (homCast_eq_iff rfl (Fover d2) _ _).mp h3
    have h4 := congrArg (homCast rfl (Fover d2)) (h1.trans h2)
    rw [← homCast_trans, ← homCast_trans] at h4
    exact h4.trans (homCast_rfl _)
  let Ffunc : Functor Q.E P.E :=
    { obj := Fobj
      map := Fmap
      map_id := fun d => by
        have hsp := Classical.choose_spec (hmate d (Fobj d) (Q.E.comp (Q.E.id d) (η d)))
        apply (hsp.2.2 (P.E.id (Fobj d)) ?_ ?_).symm
        · rw [U.functor.map_id, Q.E.comp_id, Q.E.id_comp]
        · rw [P.proj.map_id, Q.E.id_comp]
          have h1 := hη_vert d
          rw [homCast_trans rfl rfl (U.overObj (Fobj d)) (Fover d)] at h1
          have h2 := (homCast_eq_iff rfl (Fover d) _ _).mp h1
          rw [h2]
          have aux : ∀ {a b : S.Obj} (h : a = b), homCast h rfl (S.id a) = homCast rfl h.symm (S.id b) := by
            intro a b h; subst h; rfl
          exact aux (Fover d)
      map_comp := fun {d1 d2 d3} g1 g2 => by
        have hsp := Classical.choose_spec (hmate d1 (Fobj d3) (Q.E.comp (Q.E.comp g1 g2) (η d3)))
        apply (hsp.2.2 (P.E.comp (Fmap g1) (Fmap g2)) ?_ ?_).symm
        · rw [U.functor.map_comp, ← Q.E.comp_assoc, (hFmap_spec g1).1, Q.E.comp_assoc,
            (hFmap_spec g2).1, ← Q.E.comp_assoc]
        · rw [P.proj.map_comp, homCast_comp (Fover d1) (Fover d2) rfl, (hFmap_spec g1).2]
          have h1 : homCast (Fover d2) rfl (P.proj.map (Fmap g2)) =
              homCast rfl (Fover d3).symm (Q.proj.map g2) :=
            (homCast_eq_iff rfl (Fover d3) _ _).mp (by
              rw [← homCast_trans]; exact (hFmap_spec g2).2)
          have hcomp : S.comp (Q.proj.map g1) (homCast rfl (Fover d3).symm (Q.proj.map g2)) =
              homCast rfl (Fover d3).symm (S.comp (Q.proj.map g1) (Q.proj.map g2)) :=
            (homCast_comp rfl rfl (Fover d3).symm _ _).symm
          rw [h1, hcomp, ← Q.proj.map_comp]
          have h3 : homCast rfl ((U.overObj (Fobj d3)).trans (Fover d3))
              (Q.proj.map (Q.E.comp (Q.E.comp g1 g2) (η d3))) = Q.proj.map (Q.E.comp g1 g2) := by
            rw [Q.proj.map_comp, homCast_comp rfl rfl ((U.overObj (Fobj d3)).trans (Fover d3)),
              homCast_rfl, hη_vert d3, S.comp_id]
          rw [homCast_trans rfl rfl (U.overObj (Fobj d3)) (Fover d3)] at h3
          exact ((homCast_eq_iff rfl (Fover d3) _ _).mp h3).symm }
  let F : CoCartFunctor Q P :=
    { functor := Ffunc
      overObj := Fover
      overMap := fun g => (hFmap_spec g).2
      presCoCart := fun ℓ hℓ => by
        rcases coCart_iso_over_grpd Q.proj ℓ hℓ with ⟨ℓinv, h1, h2, _⟩
        exact isCoCart_of_iso P.proj (Ffunc.map ℓ) (Ffunc.map ℓinv)
          (by rw [← Ffunc.map_comp, h1, Ffunc.map_id])
          (by rw [← Ffunc.map_comp, h2, Ffunc.map_id]) }
  -- Counit via `hmate` applied to `Q.E.id (U.functor.obj e)`
  let ε' : ∀ e : P.E.Obj, P.E.Hom (Fobj (U.functor.obj e)) e :=
    fun e => Classical.choose (hmate (U.functor.obj e) e (Q.E.id (U.functor.obj e)))
  have hε'_spec : ∀ e : P.E.Obj,
      Q.E.comp (η (U.functor.obj e)) (U.functor.map (ε' e)) = Q.E.id (U.functor.obj e) ∧
      homCast ((Fover (U.functor.obj e)).trans (U.overObj e)) rfl (P.proj.map (ε' e)) =
        S.id (P.proj.obj e) := by
    intro e
    have hsp := Classical.choose_spec (hmate (U.functor.obj e) e (Q.E.id (U.functor.obj e)))
    refine ⟨hsp.1, ?_⟩
    rw [homCast_trans (Fover (U.functor.obj e)) (U.overObj e) rfl rfl, hsp.2.1,
      Q.proj.map_id, ← homCast_trans, homCast_id]
  let relAdj : RelAdjunction F U :=
    { adj :=
        { unit :=
            { app := η
              naturality := fun g => (hFmap_spec g).1.symm }
          counit :=
            { app := ε'
              naturality := fun {e1 e2} f => by
                have hsp := Classical.choose_spec
                  (hmate (U.functor.obj e1) e2 (U.functor.map f))
                have hL1 : Q.E.comp (η (U.functor.obj e1))
                    (U.functor.map (P.E.comp (Fmap (U.functor.map f)) (ε' e2))) =
                    U.functor.map f := by
                  rw [U.functor.map_comp, ← Q.E.comp_assoc, (hFmap_spec (U.functor.map f)).1,
                    Q.E.comp_assoc, (hε'_spec e2).1, Q.E.comp_id]
                have hR1 : Q.E.comp (η (U.functor.obj e1))
                    (U.functor.map (P.E.comp (ε' e1) f)) = U.functor.map f := by
                  rw [U.functor.map_comp, ← Q.E.comp_assoc, (hε'_spec e1).1, Q.E.id_comp]
                have hL2 : homCast (Fover (U.functor.obj e1)) rfl
                    (P.proj.map (P.E.comp (Fmap (U.functor.map f)) (ε' e2))) =
                    homCast rfl (U.overObj e2) (Q.proj.map (U.functor.map f)) := by
                  rw [P.proj.map_comp, homCast_comp (Fover (U.functor.obj e1)) (Fover (U.functor.obj e2)) rfl,
                    (hFmap_spec (U.functor.map f)).2]
                  have h1 : homCast (Fover (U.functor.obj e2)) rfl (P.proj.map (ε' e2)) =
                      homCast (U.overObj e2).symm rfl (S.id (P.proj.obj e2)) :=
                    (homCast_eq_iff (U.overObj e2) rfl _ _).mp (by
                      rw [← homCast_trans]; exact (hε'_spec e2).2)
                  rw [h1, homCast_comp_id]
                have hR2 : homCast (Fover (U.functor.obj e1)) rfl
                    (P.proj.map (P.E.comp (ε' e1) f)) =
                    homCast rfl (U.overObj e2) (Q.proj.map (U.functor.map f)) := by
                  rw [P.proj.map_comp, homCast_comp (Fover (U.functor.obj e1)) rfl rfl]
                  have h1 : homCast (Fover (U.functor.obj e1)) rfl (P.proj.map (ε' e1)) =
                      homCast (U.overObj e1).symm rfl (S.id (P.proj.obj e1)) :=
                    (homCast_eq_iff (U.overObj e1) rfl _ _).mp (by
                      rw [← homCast_trans]; exact (hε'_spec e1).2)
                  rw [h1, homCast_id_comp, ← U.overMap f]
                  · exact (homCast_trans (U.overObj e1) (U.overObj e1).symm (U.overObj e2) rfl
                      (Q.proj.map (U.functor.map f))).symm
                  · exact U.overObj e1
                exact (hsp.2.2 _ hL1 hL2).trans (hsp.2.2 _ hR1 hR2).symm }
          left_triangle := fun d => by
            have hsp := Classical.choose_spec (hmate d (Fobj d) (η d))
            have hL1 : Q.E.comp (η d) (U.functor.map (P.E.comp (Fmap (η d)) (ε' (Fobj d)))) = η d := by
              rw [U.functor.map_comp, ← Q.E.comp_assoc, (hFmap_spec (η d)).1, Q.E.comp_assoc,
                (hε'_spec (Fobj d)).1, Q.E.comp_id]
            have hR1 : Q.E.comp (η d) (U.functor.map (P.E.id (Fobj d))) = η d := by
              rw [U.functor.map_id, Q.E.comp_id]
            have hL2 : homCast (Fover d) rfl
                (P.proj.map (P.E.comp (Fmap (η d)) (ε' (Fobj d)))) =
                homCast rfl (U.overObj (Fobj d)) (Q.proj.map (η d)) := by
              rw [P.proj.map_comp, homCast_comp (Fover d) (Fover (U.functor.obj (Fobj d))) rfl,
                (hFmap_spec (η d)).2]
              have h1 : homCast (Fover (U.functor.obj (Fobj d))) rfl (P.proj.map (ε' (Fobj d))) =
                  homCast (U.overObj (Fobj d)).symm rfl (S.id (P.proj.obj (Fobj d))) :=
                (homCast_eq_iff (U.overObj (Fobj d)) rfl _ _).mp (by
                  rw [← homCast_trans]; exact (hε'_spec (Fobj d)).2)
              rw [h1, homCast_comp_id]
            have hR2 : homCast (Fover d) rfl (P.proj.map (P.E.id (Fobj d))) =
                homCast rfl (U.overObj (Fobj d)) (Q.proj.map (η d)) := by
              rw [P.proj.map_id]
              have h1 := hη_vert d
              rw [homCast_trans rfl rfl (U.overObj (Fobj d)) (Fover d)] at h1
              have h2 := (homCast_eq_iff rfl (Fover d) _ _).mp h1
              rw [h2]
              have aux : ∀ {a b : S.Obj} (h : a = b), homCast h rfl (S.id a) = homCast rfl h.symm (S.id b) := by
                intro a b h; subst h; rfl
              exact aux (Fover d)
            exact (hsp.2.2 _ hL1 hL2).trans (hsp.2.2 _ hR1 hR2).symm
          right_triangle := fun e => (hε'_spec e).1 }
      unit_vert := hη_vert
      counit_vert := fun e => (hε'_spec e).2 }
  -- (3B) Section Adjunction `sectionPostcomp F ⊣ sectionPostcomp U`
  let adjSec : Adjunction (sectionPostcomp F) (sectionPostcomp U) :=
    { unit :=
        { app := fun σ =>
            { nt :=
                { app := fun s => relAdj.adj.unit.app (σ.sec.obj s)
                  naturality := fun f => relAdj.adj.unit.naturality (σ.sec.map f) }
              vert := fun s =>
                (homCast_trans rfl (σ.overObj s)
                  ((U.overObj (F.functor.obj (σ.sec.obj s))).trans (F.overObj (σ.sec.obj s)))
                  (σ.overObj s) _).trans
                  ((congrArg (homCast (σ.overObj s) (σ.overObj s))
                    (relAdj.unit_vert (σ.sec.obj s))).trans (homCast_id (σ.overObj s))) }
          naturality := fun {σ1 σ2} α => by
            cases α with | mk nt _ =>
            dsimp [Functor.idCat, Functor.compCat, sectionPostcomp, SectionCat]
            congr
            funext s
            exact relAdj.adj.unit.naturality (nt.app s) }
      counit :=
        { app := fun σ =>
            { nt :=
                { app := fun s => relAdj.adj.counit.app (σ.sec.obj s)
                  naturality := fun f => relAdj.adj.counit.naturality (σ.sec.map f) }
              vert := fun s =>
                (homCast_trans
                  ((F.overObj (U.functor.obj (σ.sec.obj s))).trans (U.overObj (σ.sec.obj s)))
                  (σ.overObj s) rfl (σ.overObj s) _).trans
                  ((congrArg (homCast (σ.overObj s) (σ.overObj s))
                    (relAdj.counit_vert (σ.sec.obj s))).trans (homCast_id (σ.overObj s))) }
          naturality := fun {σ1 σ2} α => by
            cases α with | mk nt _ =>
            dsimp [Functor.idCat, Functor.compCat, sectionPostcomp, SectionCat]
            congr
            funext s
            exact relAdj.adj.counit.naturality (nt.app s) }
      left_triangle := fun σ => by
        dsimp [sectionPostcomp, SectionCat]
        congr
        funext s
        exact relAdj.adj.left_triangle (σ.sec.obj s)
      right_triangle := fun σ => by
        dsimp [sectionPostcomp, SectionCat]
        congr
        funext s
        exact relAdj.adj.right_triangle (σ.sec.obj s) }
  exact ⟨⟨F, ⟨relAdj⟩⟩, ⟨sectionPostcomp F, ⟨adjSec⟩⟩⟩

/-! ### Pillar 4: Counterexample over `Δ¹` (Necessity of the Groupoid Hypothesis) -/

/-- Category `E` with 3 objects `{0, 1, 2}` and morphisms `0→0, 1→1, 2→2, 1→2, 0→2` (NO `0→1`). -/
def ctrexRel : Fin 3 → Fin 3 → Prop
  | ⟨0, _⟩, ⟨0, _⟩ => True
  | ⟨0, _⟩, ⟨2, _⟩ => True
  | ⟨1, _⟩, ⟨1, _⟩ => True
  | ⟨1, _⟩, ⟨2, _⟩ => True
  | ⟨2, _⟩, ⟨2, _⟩ => True
  | _, _ => False

lemma ctrexRel_refl (x : Fin 3) : ctrexRel x x := by
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => trivial

lemma ctrexRel_trans {x y z : Fin 3} (h1 : ctrexRel x y) (h2 : ctrexRel y z) : ctrexRel x z := by
  match x, y, z with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => trivial
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => trivial
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => trivial
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => trivial
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => trivial
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => trivial
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => trivial
  | ⟨0, _⟩, ⟨1, _⟩, _ => exact False.elim h1
  | ⟨1, _⟩, ⟨0, _⟩, _ => exact False.elim h1
  | ⟨2, _⟩, ⟨0, _⟩, _ => exact False.elim h1
  | ⟨2, _⟩, ⟨1, _⟩, _ => exact False.elim h1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact False.elim h2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact False.elim h2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact False.elim h2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim h2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact False.elim h2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact False.elim h2
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact False.elim h2
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact False.elim h2

def ctrexCat : Cat where
  Obj := Fin 3
  Hom := fun x y => PLift (ctrexRel x y)
  id := fun x => ⟨ctrexRel_refl x⟩
  comp := fun f g => ⟨ctrexRel_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def ctrexProjObj : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

def ctrexProj : Functor ctrexCat (SimplexCat 1) where
  obj := ctrexProjObj
  map := fun {x y} f => ⟨by
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact Nat.le_refl 0
    | ⟨0, _⟩, ⟨2, _⟩ => exact Nat.zero_le 1
    | ⟨1, _⟩, ⟨1, _⟩ => exact Nat.le_refl 1
    | ⟨1, _⟩, ⟨2, _⟩ => exact Nat.le_refl 1
    | ⟨2, _⟩, ⟨2, _⟩ => exact Nat.le_refl 1
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim f.down
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim f.down
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim f.down
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim f.down⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def ctrexP : CoCartFib (SimplexCat 1) where
  E := ctrexCat
  proj := ctrexProj
  liftObj := fun x {t} _ =>
    match x, t with
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨0, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  liftProj := fun x {t} f => by
    match x, t with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega)
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega)
  liftHom := fun x {t} f =>
    match x, t with
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨trivial⟩
    | ⟨0, _⟩, ⟨1, _⟩ => ⟨trivial⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨trivial⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨trivial⟩
    | ⟨1, _⟩, ⟨0, _⟩ => False.elim (absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega))
    | ⟨2, _⟩, ⟨0, _⟩ => False.elim (absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega))
  liftMap := fun x {t} f => by
    cases f with | up hf =>
    match x, t with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hf (by dsimp [ctrexProj, ctrexProjObj]; omega)
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hf (by dsimp [ctrexProj, ctrexProjObj]; omega)
  liftCoCart := fun x {t} f {z} h g _ => by
    match x, t, z with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact ⟨g, rfl, rfl, fun u' _ _ => by cases u'; cases g; rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact ⟨⟨trivial⟩, rfl, rfl, fun u' _ _ => by cases u'; rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact absurd h.down (by dsimp [ctrexProj, ctrexProjObj]; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact False.elim g.down
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact ⟨g, rfl, rfl, fun u' _ _ => by cases u'; cases g; rfl⟩
    | ⟨2, _⟩, ⟨1, _⟩, _ => exact ⟨g, rfl, rfl, fun u' _ _ => by cases u'; cases g; rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega)
    | ⟨2, _⟩, ⟨0, _⟩, _ => exact absurd f.down (by dsimp [ctrexProj, ctrexProjObj]; omega)

def ctrexQ : CoCartFib (SimplexCat 1) where
  E := SimplexCat 1
  proj := Functor.idCat (SimplexCat 1)
  liftObj := fun _ {t} _ => t
  liftProj := fun _ {_} _ => rfl
  liftHom := fun _ {_} f => f
  liftMap := fun _ {_} _ => rfl
  liftCoCart := fun _ {_} _ {_} h _ _ => ⟨h, rfl, rfl, fun u' _ _ => by cases u'; cases h; rfl⟩

def ctrexU : CoCartFunctor ctrexP ctrexQ where
  functor := ctrexProj
  overObj := fun _ => rfl
  overMap := fun _ => rfl
  presCoCart := fun {_ _} _ _ {_} h _ _ => ⟨h, rfl, rfl, fun u' _ _ => by cases u'; cases h; rfl⟩

lemma pillar4_counterexample :
    ∃ (P Q : CoCartFib (SimplexCat 1)) (U : CoCartFunctor P Q),
      (∀ s : (SimplexCat 1).Obj,
        ∃ Fs : Functor (FiberCat Q.proj s) (FiberCat P.proj s),
          Nonempty (Adjunction Fs (fiberFunctor U s))) ∧
      ¬ ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U) := by
  refine ⟨ctrexP, ctrexQ, ctrexU, ?_, ?_⟩
  · intro s
    match s with
    | ⟨0, _⟩ =>
      let F0 : Functor (FiberCat ctrexQ.proj ⟨0, by decide⟩) (FiberCat ctrexP.proj ⟨0, by decide⟩) :=
        { obj := fun _ => ⟨⟨0, by decide⟩, rfl⟩
          map := fun _ => ⟨⟨trivial⟩, rfl⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      refine ⟨F0, ⟨{
        unit :=
          { app := fun u =>
              ⟨⟨by
                have hu : u.x.val = 0 := congrArg Fin.val u.eq
                dsimp [Functor.idCat, Functor.compCat, fiberFunctor, ctrexU, ctrexProj, ctrexProjObj, F0]
                omega⟩, rfl⟩
            naturality := fun _ => rfl }
        counit :=
          { app := fun e =>
              ⟨⟨match e with
                | ⟨⟨0, _⟩, _⟩ => trivial
                | ⟨⟨1, _⟩, h⟩ => absurd (congrArg Fin.val h) (by dsimp [ctrexP, ctrexProj, ctrexProjObj]; omega)
                | ⟨⟨2, _⟩, h⟩ => absurd (congrArg Fin.val h) (by dsimp [ctrexP, ctrexProj, ctrexProjObj]; omega)⟩, rfl⟩
            naturality := fun _ => rfl }
        left_triangle := fun _ => rfl
        right_triangle := fun _ => rfl }⟩⟩
    | ⟨1, _⟩ =>
      let F1 : Functor (FiberCat ctrexQ.proj ⟨1, by decide⟩) (FiberCat ctrexP.proj ⟨1, by decide⟩) :=
        { obj := fun _ => ⟨⟨1, by decide⟩, rfl⟩
          map := fun _ => ⟨⟨trivial⟩, rfl⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      refine ⟨F1, ⟨{
        unit :=
          { app := fun u =>
              ⟨⟨by
                have hu : u.x.val = 1 := congrArg Fin.val u.eq
                dsimp [Functor.idCat, Functor.compCat, fiberFunctor, ctrexU, ctrexProj, ctrexProjObj, F1]
                omega⟩, rfl⟩
            naturality := fun _ => rfl }
        counit :=
          { app := fun e =>
              ⟨⟨match e with
                | ⟨⟨0, _⟩, h⟩ => absurd (congrArg Fin.val h) (by dsimp [ctrexP, ctrexProj, ctrexProjObj]; omega)
                | ⟨⟨1, _⟩, _⟩ => trivial
                | ⟨⟨2, _⟩, _⟩ => trivial⟩, rfl⟩
            naturality := fun _ => rfl }
        left_triangle := fun _ => rfl
        right_triangle := fun _ => rfl }⟩⟩
  · rintro ⟨F, ⟨radj⟩⟩
    have h0 : F.functor.obj ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      have ho := F.overObj ⟨0, by decide⟩
      match h : F.functor.obj ⟨0, by decide⟩ with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rw [h] at ho; exact absurd (congrArg Fin.val ho) (by change 1 ≠ 0; decide)
      | ⟨2, _⟩ => rw [h] at ho; exact absurd (congrArg Fin.val ho) (by change 1 ≠ 0; decide)
    have h1 : F.functor.obj ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
      have hc : ctrexRel (F.functor.obj ⟨1, by decide⟩) ⟨1, by decide⟩ :=
        (radj.adj.counit.app (⟨1, by decide⟩ : ctrexP.E.Obj)).down
      match h : F.functor.obj ⟨1, by decide⟩ with
      | ⟨0, _⟩ =>
        have ho := F.overObj ⟨1, by decide⟩
        rw [h] at ho; exact absurd (congrArg Fin.val ho) (by change 0 ≠ 1; decide)
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        rw [h] at hc
        exact False.elim hc
    have hmap := (F.functor.map (⟨Nat.zero_le 1⟩ : (SimplexCat 1).Hom ⟨0, by decide⟩ ⟨1, by decide⟩)).down
    rw [h0, h1] at hmap
    exact False.elim hmap

end OMA.S_mo_436458.Proof

theorem OMA.solution : type_of% @OMA.S_mo_436458.main :=
  ⟨⟨OMA.S_mo_436458.Proof.pillar1_refutation,
    OMA.S_mo_436458.Proof.pillar1_witness⟩,
   ⟨OMA.S_mo_436458.Proof.pillar2_extension,
    OMA.S_mo_436458.Proof.pillar2_equiv⟩,
   OMA.S_mo_436458.Proof.pillar3_adjunction,
   OMA.S_mo_436458.Proof.pillar4_counterexample⟩
