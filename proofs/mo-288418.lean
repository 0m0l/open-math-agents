import OMAStatements.S_mo_288418

namespace OMA_mo_288418

open OMA.S_mo_288418

-- ============================================================================
-- Helper extensionality lemmas
-- ============================================================================

private lemma gSetHom_ext {G : GroupData} {X Y : GSet G} {f g : GSetHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

private lemma natTrans_ext {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr 1; exact funext h

private lemma bij_ext {α : Type u} {β : Type v} {b₁ b₂ : Bij α β}
    (h1 : ∀ a, b₁.toFun a = b₂.toFun a) (h2 : ∀ b, b₁.invFun b = b₂.invFun b) : b₁ = b₂ := by
  cases b₁; cases b₂; congr 1; exact funext h1; exact funext h2

-- ============================================================================
-- Part 1: CobordismHomEquiv ↔ Adjunction, framed & unoriented recovery
-- ============================================================================

private def equivToAdj {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L : Functor (gSetCat G) D} (e : CobordismHomEquiv B L) :
    Adjunction L (cobordismRightFunctor B) where
  unit :=
    { app := fun Y => (e.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))
      naturality := fun {Y₁ Y₂} u => by
        have h1 := e.nat_right Y₁ (L.map u) (D.id (L.obj Y₁))
        rw [D.comp_id] at h1
        have h2 := e.nat_left u (L.obj Y₂) (D.id (L.obj Y₂))
        rw [D.id_comp] at h2
        exact h1.symm.trans h2 }
  counit :=
    { app := fun C => (e.equiv ((cobordismRightFunctor B).obj C) C).invFun
        ((gSetCat G).id ((cobordismRightFunctor B).obj C))
      naturality := fun {C₁ C₂} v => by
        let R := cobordismRightFunctor B
        let lhs : D.Hom (L.obj (R.obj C₁)) C₂ :=
          D.comp v ((e.equiv (R.obj C₁) C₁).invFun ((gSetCat G).id (R.obj C₁)))
        let rhs : D.Hom (L.obj (R.obj C₁)) C₂ :=
          D.comp ((e.equiv (R.obj C₂) C₂).invFun ((gSetCat G).id (R.obj C₂))) (L.map (R.map v))
        have hEq : (e.equiv (R.obj C₁) C₂).toFun lhs = (e.equiv (R.obj C₁) C₂).toFun rhs := by
          dsimp only [lhs, rhs]
          rw [e.nat_right, (e.equiv (R.obj C₁) C₁).right_inv, (gSetCat G).comp_id]
          rw [e.nat_left, (e.equiv (R.obj C₂) C₂).right_inv, (gSetCat G).id_comp]
        have h := congrArg (e.equiv (R.obj C₁) C₂).invFun hEq
        exact ((e.equiv (R.obj C₁) C₂).left_inv lhs).symm.trans
          (h.trans ((e.equiv (R.obj C₁) C₂).left_inv rhs)) }
  left_triangle := fun Y => by
    let R := cobordismRightFunctor B
    have hEq : (e.equiv Y (L.obj Y)).toFun
        (D.comp ((e.equiv (R.obj (L.obj Y)) (L.obj Y)).invFun ((gSetCat G).id (R.obj (L.obj Y))))
          (L.map ((e.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))))) =
        (e.equiv Y (L.obj Y)).toFun (D.id (L.obj Y)) := by
      rw [e.nat_left, (e.equiv (R.obj (L.obj Y)) (L.obj Y)).right_inv, (gSetCat G).id_comp]
    have h := congrArg (e.equiv Y (L.obj Y)).invFun hEq
    rw [(e.equiv Y (L.obj Y)).left_inv, (e.equiv Y (L.obj Y)).left_inv] at h
    exact h
  right_triangle := fun C => by
    let R := cobordismRightFunctor B
    have h := e.nat_right (R.obj C)
      ((e.equiv (R.obj C) C).invFun ((gSetCat G).id (R.obj C))) (D.id (L.obj (R.obj C)))
    rw [D.comp_id, (e.equiv (R.obj C) C).right_inv] at h
    exact h.symm

private def adjToEquiv {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L : Functor (gSetCat G) D} (adj : Adjunction L (cobordismRightFunctor B)) :
    CobordismHomEquiv B L where
  equiv := fun Y C =>
    { toFun := fun f => (gSetCat G).comp ((cobordismRightFunctor B).map f) (adj.unit.app Y)
      invFun := fun φ => D.comp (adj.counit.app C) (L.map φ)
      left_inv := fun f => by
        let R := cobordismRightFunctor B
        let epsC : D.Hom (L.obj (R.obj C)) C := adj.counit.app C
        let epsLY : D.Hom (L.obj (R.obj (L.obj Y))) (L.obj Y) := adj.counit.app (L.obj Y)
        let etaY : GSetHom Y (R.obj (L.obj Y)) := adj.unit.app Y
        have hnat : D.comp f epsLY = D.comp epsC (L.map (R.map f)) := adj.counit.naturality f
        have hlt : D.comp epsLY (L.map etaY) = D.id (L.obj Y) := adj.left_triangle Y
        change D.comp epsC (L.map ((gSetCat G).comp (R.map f) etaY)) = f
        rw [L.map_comp, ← D.assoc, ← hnat, D.assoc, hlt, D.comp_id]
      right_inv := fun φ => by
        let R := cobordismRightFunctor B
        let epsC : D.Hom (L.obj (R.obj C)) C := adj.counit.app C
        let etaY : GSetHom Y (R.obj (L.obj Y)) := adj.unit.app Y
        let etaRC : GSetHom (R.obj C) (R.obj (L.obj (R.obj C))) := adj.unit.app (R.obj C)
        have hnat : (gSetCat G).comp (R.map (L.map φ)) etaY = (gSetCat G).comp etaRC φ :=
          adj.unit.naturality φ
        have hrt : (gSetCat G).comp (R.map epsC) etaRC = (gSetCat G).id (R.obj C) :=
          adj.right_triangle C
        change (gSetCat G).comp (R.map (D.comp epsC (L.map φ))) etaY = φ
        rw [R.map_comp, (gSetCat G).assoc, hnat, ← (gSetCat G).assoc, hrt, (gSetCat G).id_comp] }
  nat_left := fun {Y₁ Y₂} u C f => by
    let R := cobordismRightFunctor B
    let eta1 : GSetHom Y₁ (R.obj (L.obj Y₁)) := adj.unit.app Y₁
    let eta2 : GSetHom Y₂ (R.obj (L.obj Y₂)) := adj.unit.app Y₂
    have hnat : (gSetCat G).comp (R.map (L.map u)) eta1 = (gSetCat G).comp eta2 u :=
      adj.unit.naturality u
    change (gSetCat G).comp (R.map (D.comp f (L.map u))) eta1 =
      (gSetCat G).comp ((gSetCat G).comp (R.map f) eta2) u
    rw [R.map_comp, (gSetCat G).assoc, hnat, ← (gSetCat G).assoc]
  nat_right := fun Y {C₁ C₂} v f => by
    let R := cobordismRightFunctor B
    let etaY : GSetHom Y (R.obj (L.obj Y)) := adj.unit.app Y
    change (gSetCat G).comp (R.map (D.comp v f)) etaY =
      (gSetCat G).comp (R.map v) ((gSetCat G).comp (R.map f) etaY)
    rw [R.map_comp, (gSetCat G).assoc]

private def equivAdjBij (G : GroupData) (D : Cat.{1}) (B : RightGObj G D)
    (L : Functor (gSetCat G) D) :
    Bij (CobordismHomEquiv B L) (Adjunction L (cobordismRightFunctor B)) where
  toFun := equivToAdj
  invFun := adjToEquiv
  left_inv := fun e => by
    cases e with
    | mk equiv nat_left nat_right =>
      dsimp [adjToEquiv, equivToAdj]
      congr 1
      funext Y C
      apply bij_ext
      · intro f
        have h := nat_right Y f (D.id (L.obj Y))
        rw [D.comp_id] at h
        exact h.symm
      · intro φ
        have h1 : (equiv Y C).toFun
            (D.comp ((equiv ((cobordismRightFunctor B).obj C) C).invFun
              ((gSetCat G).id ((cobordismRightFunctor B).obj C))) (L.map φ)) = φ := by
          rw [nat_left, (equiv ((cobordismRightFunctor B).obj C) C).right_inv, (gSetCat G).id_comp]
        have h2 := congrArg (equiv Y C).invFun h1
        rw [(equiv Y C).left_inv] at h2
        exact h2
  right_inv := fun adj => by
    cases adj with
    | mk unit counit lt rt =>
      dsimp [equivToAdj, adjToEquiv]
      congr 1
      · apply natTrans_ext; intro Y
        dsimp
        rw [(cobordismRightFunctor B).map_id]
        apply gSetHom_ext; intro y; rfl
      · apply natTrans_ext; intro C
        dsimp
        rw [L.map_id]
        exact D.comp_id _

private def framedRecovery {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L : Functor (gSetCat G) D} (e : CobordismHomEquiv B L) :
    Iso D (L.obj (freeGSet G)) B.obj :=
  let φ : GSetHom (freeGSet G) ((cobordismRightFunctor B).obj B.obj) :=
    { toFun := fun g => B.act g
      equivariant := fun g h => B.act_mul g h }
  let hom : D.Hom (L.obj (freeGSet G)) B.obj := (e.equiv (freeGSet G) B.obj).invFun φ
  let inv : D.Hom B.obj (L.obj (freeGSet G)) :=
    ((e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun (D.id (L.obj (freeGSet G)))).toFun G.one
  { hom := hom
    inv := inv
    left_inv := by
      have h1 : (e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun (D.comp inv hom) =
          (e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun (D.id (L.obj (freeGSet G))) := by
        rw [e.nat_right, (e.equiv (freeGSet G) B.obj).right_inv]
        apply gSetHom_ext; intro g
        let g' : G.Carrier := g
        dsimp [gSetCat, cobordismRightFunctor, φ, inv]
        have heq := ((e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
          (D.id (L.obj (freeGSet G)))).equivariant g' G.one
        change ((e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
          (D.id (L.obj (freeGSet G)))).toFun (G.mul g' G.one) =
          D.comp (((e.equiv (freeGSet G) (L.obj (freeGSet G))).toFun
            (D.id (L.obj (freeGSet G)))).toFun G.one) (B.act g') at heq
        rw [G.mul_one g'] at heq
        exact heq.symm
      have h2 := congrArg (e.equiv (freeGSet G) (L.obj (freeGSet G))).invFun h1
      rw [(e.equiv _ _).left_inv, (e.equiv _ _).left_inv] at h2
      exact h2
    right_inv := by
      have h1 := e.nat_right (freeGSet G) hom (D.id (L.obj (freeGSet G)))
      rw [D.comp_id, (e.equiv (freeGSet G) B.obj).right_inv] at h1
      have h2 := congrArg (fun ψ => ψ.toFun G.one) h1
      dsimp [gSetCat, cobordismRightFunctor, φ, inv] at h2
      rw [B.act_one] at h2
      exact h2.symm }

private def unorientedRecovery {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L : Functor (gSetCat G) D} (e : CobordismHomEquiv B L) (C : D.Obj) :
    Bij (D.Hom (L.obj (trivialGSet G)) C)
      { f : D.Hom B.obj C // ∀ g : G.Carrier, D.comp f (B.act g) = f } where
  toFun := fun h =>
    ⟨((e.equiv (trivialGSet G) C).toFun h).toFun (),
     fun g => (((e.equiv (trivialGSet G) C).toFun h).equivariant g ()).symm⟩
  invFun := fun p =>
    (e.equiv (trivialGSet G) C).invFun
      { toFun := fun _ => p.1
        equivariant := fun g _ => (p.2 g).symm }
  left_inv := fun h => by
    have h1 : ({ toFun := fun _ => ((e.equiv (trivialGSet G) C).toFun h).toFun ()
                 equivariant := fun g _ =>
                   ((e.equiv (trivialGSet G) C).toFun h).equivariant g () } :
        GSetHom (trivialGSet G) ((cobordismRightFunctor B).obj C)) =
        (e.equiv (trivialGSet G) C).toFun h := by
      apply gSetHom_ext; intro u; cases u; rfl
    rw [h1, (e.equiv (trivialGSet G) C).left_inv]
  right_inv := fun p => by
    cases p with
    | mk f hf =>
      dsimp
      congr 1
      rw [(e.equiv (trivialGSet G) C).right_inv]

-- ============================================================================
-- Part 2: Colimit preservation and essential uniqueness
-- ============================================================================

private lemma preservesColimits_of_equiv {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L : Functor (gSetCat G) D} (e : CobordismHomEquiv B L) :
    PreservesColimits L := by
  intro J F c hc d
  let d' : Cocone F :=
    { pt := (cobordismRightFunctor B).obj d.pt
      leg := fun j => (e.equiv (F.obj j) d.pt).toFun (d.leg j)
      comm := fun {j₁ j₂} u => by
        let dj₂ : D.Hom (L.obj (F.obj j₂)) d.pt := d.leg j₂
        let dj₁ : D.Hom (L.obj (F.obj j₁)) d.pt := d.leg j₁
        have hcomm : D.comp dj₂ (L.map (F.map u)) = dj₁ := d.comm u
        exact (e.nat_left (F.map u) d.pt dj₂).symm.trans
          (congrArg (e.equiv (F.obj j₁) d.pt).toFun hcomm) }
  rcases hc d' with ⟨m, hm_leg, hm_uniq⟩
  refine ⟨(e.equiv c.pt d.pt).invFun m, ?_, ?_⟩
  · intro j
    let dj : D.Hom (L.obj (F.obj j)) d.pt := d.leg j
    have h1 : (e.equiv (F.obj j) d.pt).toFun
        (D.comp ((e.equiv c.pt d.pt).invFun m) (L.map (c.leg j))) =
        (e.equiv (F.obj j) d.pt).toFun dj := by
      rw [e.nat_left, (e.equiv c.pt d.pt).right_inv]
      exact hm_leg j
    have h2 := congrArg (e.equiv (F.obj j) d.pt).invFun h1
    exact ((e.equiv (F.obj j) d.pt).left_inv _).symm.trans
      (h2.trans ((e.equiv (F.obj j) d.pt).left_inv dj))
  · intro m' hm'
    let m₀ : D.Hom (L.obj c.pt) d.pt := m'
    have hm'_eq : (e.equiv c.pt d.pt).toFun m₀ = m := by
      apply hm_uniq
      intro j
      have hmj : D.comp m₀ (L.map (c.leg j)) = d.leg j := hm' j
      exact (e.nat_left (c.leg j) d.pt m₀).symm.trans
        (congrArg (e.equiv (F.obj j) d.pt).toFun hmj)
    have h2 := congrArg (e.equiv c.pt d.pt).invFun hm'_eq
    exact ((e.equiv c.pt d.pt).left_inv m₀).symm.trans h2

private def essentialUniqueness {G : GroupData} {D : Cat.{1}} {B : RightGObj G D}
    {L₁ L₂ : Functor (gSetCat G) D}
    (e₁ : CobordismHomEquiv B L₁) (e₂ : CobordismHomEquiv B L₂) :
    NatIso L₁ L₂ where
  hom :=
    { app := fun Y => (e₁.equiv Y (L₂.obj Y)).invFun ((e₂.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y)))
      naturality := fun {Y₁ Y₂} u => by
        have h1 : (e₁.equiv Y₁ (L₂.obj Y₂)).toFun
            (D.comp (L₂.map u) ((e₁.equiv Y₁ (L₂.obj Y₁)).invFun
              ((e₂.equiv Y₁ (L₂.obj Y₁)).toFun (D.id (L₂.obj Y₁))))) =
            (e₁.equiv Y₁ (L₂.obj Y₂)).toFun
            (D.comp ((e₁.equiv Y₂ (L₂.obj Y₂)).invFun
              ((e₂.equiv Y₂ (L₂.obj Y₂)).toFun (D.id (L₂.obj Y₂)))) (L₁.map u)) := by
          rw [e₁.nat_right, (e₁.equiv Y₁ (L₂.obj Y₁)).right_inv, ← e₂.nat_right, D.comp_id]
          rw [e₁.nat_left, (e₁.equiv Y₂ (L₂.obj Y₂)).right_inv, ← e₂.nat_left, D.id_comp]
        have h2 := congrArg (e₁.equiv Y₁ (L₂.obj Y₂)).invFun h1
        rw [(e₁.equiv _ _).left_inv, (e₁.equiv _ _).left_inv] at h2
        exact h2 }
  inv :=
    { app := fun Y => (e₂.equiv Y (L₁.obj Y)).invFun ((e₁.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y)))
      naturality := fun {Y₁ Y₂} u => by
        have h1 : (e₂.equiv Y₁ (L₁.obj Y₂)).toFun
            (D.comp (L₁.map u) ((e₂.equiv Y₁ (L₁.obj Y₁)).invFun
              ((e₁.equiv Y₁ (L₁.obj Y₁)).toFun (D.id (L₁.obj Y₁))))) =
            (e₂.equiv Y₁ (L₁.obj Y₂)).toFun
            (D.comp ((e₂.equiv Y₂ (L₁.obj Y₂)).invFun
              ((e₁.equiv Y₂ (L₁.obj Y₂)).toFun (D.id (L₁.obj Y₂)))) (L₂.map u)) := by
          rw [e₂.nat_right, (e₂.equiv Y₁ (L₁.obj Y₁)).right_inv, ← e₁.nat_right, D.comp_id]
          rw [e₂.nat_left, (e₂.equiv Y₂ (L₁.obj Y₂)).right_inv, ← e₁.nat_left, D.id_comp]
        have h2 := congrArg (e₂.equiv Y₁ (L₁.obj Y₂)).invFun h1
        rw [(e₂.equiv _ _).left_inv, (e₂.equiv _ _).left_inv] at h2
        exact h2 }
  left_inv := fun Y => by
    have h1 : (e₁.equiv Y (L₁.obj Y)).toFun
        (D.comp ((e₂.equiv Y (L₁.obj Y)).invFun ((e₁.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))))
          ((e₁.equiv Y (L₂.obj Y)).invFun ((e₂.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))))) =
        (e₁.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y)) := by
      rw [e₁.nat_right, (e₁.equiv Y (L₂.obj Y)).right_inv, ← e₂.nat_right, D.comp_id,
        (e₂.equiv Y (L₁.obj Y)).right_inv]
    have h2 := congrArg (e₁.equiv Y (L₁.obj Y)).invFun h1
    rw [(e₁.equiv _ _).left_inv, (e₁.equiv _ _).left_inv] at h2
    exact h2
  right_inv := fun Y => by
    have h1 : (e₂.equiv Y (L₂.obj Y)).toFun
        (D.comp ((e₁.equiv Y (L₂.obj Y)).invFun ((e₂.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y))))
          ((e₂.equiv Y (L₁.obj Y)).invFun ((e₁.equiv Y (L₁.obj Y)).toFun (D.id (L₁.obj Y))))) =
        (e₂.equiv Y (L₂.obj Y)).toFun (D.id (L₂.obj Y)) := by
      rw [e₂.nat_right, (e₂.equiv Y (L₁.obj Y)).right_inv, ← e₁.nat_right, D.comp_id,
        (e₁.equiv Y (L₂.obj Y)).right_inv]
    have h2 := congrArg (e₂.equiv Y (L₂.obj Y)).invFun h1
    rw [(e₂.equiv _ _).left_inv, (e₂.equiv _ _).left_inv] at h2
    exact h2

-- ============================================================================
-- Part 3: Direct tensor / coend construction
-- ============================================================================

private def tensorFunctor {G : GroupData} {D : Cat.{1}} (B : RightGObj G D)
    (T : ∀ Y : GSet G, GTensor B Y) : Functor (gSetCat G) D where
  obj Y := (T Y).obj
  map {Y₁ Y₂} u :=
    (T Y₁).desc
      { toFun := fun y => (T Y₂).incl (u.toFun y)
        equivariant := fun g y => by
          dsimp [cobordismRightFunctor]
          rw [(T Y₂).equivariant, ← u.equivariant] }
  map_id Y := by
    symm
    apply (T Y).desc_uniq
    intro y
    exact D.id_comp _
  map_comp {Y₁ Y₂ Y₃} v u := by
    symm
    apply (T Y₁).desc_uniq
    intro y
    rw [D.assoc, (T Y₁).desc_comp, (T Y₂).desc_comp]

private def tensorEquiv {G : GroupData} {D : Cat.{1}} (B : RightGObj G D)
    (T : ∀ Y : GSet G, GTensor B Y) :
    CobordismHomEquiv B (tensorFunctor B T) where
  equiv := fun Y C =>
    { toFun := fun f =>
        { toFun := fun y => D.comp f ((T Y).incl y)
          equivariant := fun g y => by
            let f' : D.Hom (T Y).obj C := f
            change D.comp f' ((T Y).incl (Y.act g y)) = D.comp (D.comp f' ((T Y).incl y)) (B.act g)
            rw [D.assoc, (T Y).equivariant] }
      invFun := fun φ => (T Y).desc φ
      left_inv := fun f => ((T Y).desc_uniq _ f (fun _ => rfl)).symm
      right_inv := fun φ => by
        apply gSetHom_ext; intro y
        exact (T Y).desc_comp φ y }
  nat_left := fun {Y₁ Y₂} u C f => by
    apply gSetHom_ext; intro y
    let f' : D.Hom (T Y₂).obj C := f
    change D.comp (D.comp f' ((T Y₁).desc _)) ((T Y₁).incl y) = D.comp f' ((T Y₂).incl (u.toFun y))
    rw [D.assoc, (T Y₁).desc_comp]
  nat_right := fun Y {C₁ C₂} v f => by
    apply gSetHom_ext; intro y
    dsimp [gSetCat, cobordismRightFunctor]
    exact D.assoc v f ((T Y).incl y)

-- ============================================================================
-- Part 4: Concrete O(1) = Z/2Z model and separation benchmark
-- ============================================================================

private def z2Adj : Adjunction (Functor.id (gSetCat z2Group)) (cobordismRightFunctor z2FramedObj) where
  unit :=
    { app := fun Y =>
        { toFun := fun y =>
            { toFun := fun g => Y.act g y
              equivariant := fun h g => Y.act_mul h g y }
          equivariant := fun g y => by
            apply gSetHom_ext; intro h
            exact (Y.act_mul h g y).symm }
      naturality := fun {Y₁ Y₂} f => by
        apply gSetHom_ext; intro y
        apply gSetHom_ext; intro g
        dsimp [Functor.comp, Functor.id, cobordismRightFunctor, gSetCat]
        exact f.equivariant g y }
  counit :=
    { app := fun C =>
        { toFun := fun φ => φ.toFun false
          equivariant := fun g φ => by
            change φ.toFun (xor false g) = C.act g (φ.toFun false)
            have hxor : xor false g = xor g false := by cases g <;> rfl
            rw [hxor]
            exact φ.equivariant g false }
      naturality := fun {C₁ C₂} f => by
        apply gSetHom_ext; intro φ
        rfl }
  left_triangle := fun Y => by
    apply gSetHom_ext; intro y
    exact Y.act_one y
  right_triangle := fun C => by
    apply gSetHom_ext; intro φ
    apply gSetHom_ext; intro g
    change φ.toFun (xor false g) = φ.toFun g
    have h2 : xor false g = g := by cases g <;> rfl
    rw [h2]

private lemma z2_not_iso :
    ¬ Nonempty (Iso (gSetCat z2Group) (trivialGSet z2Group) (freeGSet z2Group)) := by
  rintro ⟨iso⟩
  have hfalse : iso.hom.toFun (iso.inv.toFun false) = false :=
    congrArg (fun f => f.toFun false) iso.right_inv
  have htrue : iso.hom.toFun (iso.inv.toFun true) = true :=
    congrArg (fun f => f.toFun true) iso.right_inv
  have heq : iso.inv.toFun false = iso.inv.toFun true := by
    cases iso.inv.toFun false; cases iso.inv.toFun true; rfl
  rw [heq] at hfalse
  have hft : false = true := hfalse.symm.trans htrue
  exact Bool.false_ne_true hft

private lemma constFramed_not_equiv :
    ¬ Nonempty (CobordismHomEquiv z2FramedObj constFramedFunctor) := by
  rintro ⟨e⟩
  let emptyGSet : GSet z2Group :=
    { Carrier := Empty
      act := fun _ x => Empty.elim x
      act_one := fun x => Empty.elim x
      act_mul := fun _ _ x => Empty.elim x }
  let f₁ : GSetHom (freeGSet z2Group) (freeGSet z2Group) :=
    { toFun := fun b => b
      equivariant := fun _ _ => rfl }
  let f₂ : GSetHom (freeGSet z2Group) (freeGSet z2Group) :=
    { toFun := fun b => xor b true
      equivariant := fun g b => by cases g <;> cases b <;> rfl }
  have hEq : (e.equiv emptyGSet (freeGSet z2Group)).toFun f₁ =
      (e.equiv emptyGSet (freeGSet z2Group)).toFun f₂ := by
    apply gSetHom_ext; intro x; exact Empty.elim x
  have h12 : f₁ = f₂ := by
    have h := congrArg (e.equiv emptyGSet (freeGSet z2Group)).invFun hEq
    exact ((e.equiv emptyGSet (freeGSet z2Group)).left_inv f₁).symm.trans
      (h.trans ((e.equiv emptyGSet (freeGSet z2Group)).left_inv f₂))
  have hfalse : f₁.toFun false = f₂.toFun false := congrArg (fun f => f.toFun false) h12
  exact Bool.false_ne_true hfalse

lemma main_proof : type_of% @OMA.S_mo_288418.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G D B L
    exact ⟨⟨equivAdjBij G D B L⟩, fun ⟨e⟩ => ⟨⟨framedRecovery e⟩, fun C => ⟨unorientedRecovery e C⟩⟩⟩
  · intro G D B L₁ L₂
    exact ⟨fun ⟨e₁⟩ => preservesColimits_of_equiv e₁,
      fun ⟨e₁⟩ ⟨e₂⟩ => ⟨essentialUniqueness e₁ e₂⟩⟩
  · intro G D B T
    let e := tensorEquiv B T
    exact ⟨tensorFunctor B T, ⟨equivToAdj e⟩, preservesColimits_of_equiv e⟩
  · refine ⟨⟨Functor.id (gSetCat z2Group), ⟨z2Adj⟩,
      preservesColimits_of_equiv (adjToEquiv z2Adj), z2_not_iso⟩,
      constFramed_not_equiv⟩

end OMA_mo_288418

theorem OMA.solution : type_of% @OMA.S_mo_288418.main :=
  OMA_mo_288418.main_proof
