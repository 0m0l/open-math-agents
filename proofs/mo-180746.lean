import OMAStatements.S_mo_180746

open OMA.S_mo_180746

namespace PicProof
universe u


lemma one (C : PointedCat1.{u}) (L : C.Obj → C.Obj)
    (h : ∀ X, IsLoopObj1 C X (L X)) :
    (∀ X, Nonempty (Iso1 C.toCat1 (L X) C.zero)) ∧
    (IsEssSurj1 C.toCat1 L → ∀ X, Nonempty (Iso1 C.toCat1 X C.zero)) := by
  have z : ∀ X, Nonempty (Iso1 C.toCat1 (L X) C.zero) := by
    intro X
    obtain ⟨_, _, t⟩ := (h X).universal (C.toZero (L X)) (C.toZero (L X)) rfl
    exact ⟨⟨C.toZero _, C.fromZero _,
      (C.toZero_uniq _).trans (C.toZero_uniq _).symm,
      (t _ (C.toZero_uniq _) (C.toZero_uniq _)).trans
        (t _ (C.comp_id _) (C.comp_id _)).symm⟩⟩
  refine ⟨z, fun s X => ?_⟩
  obtain ⟨Y, ⟨e⟩⟩ := s X
  obtain ⟨i⟩ := z Y
  exact ⟨⟨C.comp i.hom e.inv, C.comp e.hom i.inv,
    by rw [C.comp_assoc, ← C.comp_assoc e.inv, e.inv_hom, C.id_comp, i.hom_inv],
    by rw [C.comp_assoc, ← C.comp_assoc i.inv, i.inv_hom, C.id_comp, e.hom_inv]⟩⟩

lemma disc {C : Cat21.{u}} {A X Y : C.Obj} (e : Equiv21 C X Y)
    (h : IsDiscreteGpd (C.Hom A X)) : IsDiscreteGpd (C.Hom A Y) := by
  intro f g a b
  let i := (C.Hom X Y).id e.toFun
  let j := (C.Hom Y X).id e.invFun
  have t := congrArg (fun x => C.comp2 i x) (h (C.comp2 j a) (C.comp2 j b))
  have p := eq_of_heq ((C.comp2_assoc i j a).trans
    ((heq_of_eq t).trans (C.comp2_assoc i j b).symm))
  unfold i j at p
  rw [C.comp2_id] at p
  have q := congrArg (fun x => (C.Hom A Y).comp
    (C.comp2 e.rightInv ((C.Hom A Y).id g)) x) p
  simp only [← C.comp2_interchange, Groupoid.comp_id, Groupoid.id_comp] at q
  have r := congrArg (fun x => (C.Hom A Y).comp x
    (C.comp2 ((C.Hom Y Y).inv e.rightInv) ((C.Hom A Y).id f))) q
  simp only [← C.comp2_interchange, Groupoid.comp_inv, Groupoid.comp_id] at r
  exact eq_of_heq ((C.id1_comp2 a).symm.trans ((heq_of_eq r).trans (C.id1_comp2 b)))

lemma two (C : PointedCat21.{u}) (L : C.Obj → C.Obj)
    (h : ∀ X, IsHomotopyLoop21 C X (L X)) :
    (∀ A X, IsDiscreteGpd (C.Hom A (L X))) ∧
    (∀ X, Nonempty (Equiv21 C.toCat21 (L (L X)) C.zero)) ∧
    (IsEssSurj21 C.toCat21 L → ∀ X, Nonempty (Equiv21 C.toCat21 X C.zero)) := by
  have d : ∀ A X, IsDiscreteGpd (C.Hom A (L X)) := by
    intro A X f g a b
    obtain ⟨F,H⟩ := h X A
    obtain ⟨_,_,t⟩ := H.full_faithful (F.map a)
    exact (t a rfl).trans (t b (by
      change (_ : ULift (PLift _)) = _
      exact Subsingleton.elim _ _)).symm
  have z : ∀ X, IsDiscreteGpd (C.Hom (L X) X) →
      Nonempty ((C.Hom (L X) (L X)).Hom (zeroMor21 C _ _) (C.id1 _)) := by
    intro X D
    obtain ⟨F,H⟩ := h X (L X)
    obtain ⟨a,_⟩ := H.full_faithful (x := zeroMor21 C _ _) (y := C.id1 _) ⟨⟨D _ _⟩⟩
    exact ⟨a⟩
  have t := (C.homToZero_contr C.zero).2
  refine ⟨d, fun X => ?_, fun s X => ?_⟩
  · obtain ⟨a⟩ := z (L X) (d _ X)
    exact ⟨⟨C.toZero _, C.fromZero _, a, (t _ _).choose⟩⟩
  obtain ⟨Y, ⟨e⟩⟩ := s X
  obtain ⟨Z, ⟨i⟩⟩ := s Y
  obtain ⟨a⟩ := z Y (disc i (d _ Z))
  refine ⟨⟨C.comp1 (C.toZero _) e.invFun, C.comp1 e.toFun (C.fromZero _),
    ?_, (t _ _).choose⟩⟩
  rw [C.comp1_assoc, ← C.comp1_assoc (C.fromZero _)]
  apply (C.Hom X X).comp e.rightInv
  have b := C.comp2 ((C.Hom _ _).id e.toFun) (C.comp2 a ((C.Hom _ _).id e.invFun))
  rw [C.id1_comp1] at b
  exact b


variable {G H K : AbGroup.{u}} {P Q A : PicObj.{u}}

lemma az (G : AbGroup) (x) : G.add x G.zero = x := by rw [G.add_comm, G.zero_add]
lemma an (G : AbGroup) (x) : G.add x (G.neg x) = G.zero := by rw [G.add_comm, G.add_left_neg]
lemma sub (G : AbGroup) {x y} (h : G.add x (G.neg y) = G.zero) : x = y := by
  have t := congrArg (fun z => G.add z y) h
  rw [G.add_assoc, G.add_left_neg, az, G.zero_add] at t
  exact t
lemma neg (G : AbGroup) {x y} (h : G.add x y = G.zero) : x = G.neg y := by
  have t := congrArg (fun z => G.add z (G.neg y)) h
  rw [G.add_assoc, an, az, G.zero_add] at t
  exact t
lemma mz (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h := f.map_add G.zero G.zero
  rw [G.zero_add] at h
  have t := congrArg (H.add (H.neg (f.toFun G.zero))) h
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at t
  exact t.symm
lemma mn (f : AbHom G H) (x) : f.toFun (G.neg x) = H.neg (f.toFun x) := by
  apply neg
  rw [← f.map_add, G.add_left_neg, mz]
lemma inj (f : AbHom G H) (h : ∀ x, f.toFun x = H.zero → x = G.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y e
  apply sub G
  apply h
  rw [f.map_add, mn, e, an]

lemma ae {f g : AbHom G H} (e : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext e

lemma pe {f g : PicHom P Q} (h : ∀ a, f.f1.toFun a = g.f1.toFun a)
    (k : ∀ x, f.f0.toFun x = g.f0.toFun x) : f = g := by
  cases f; cases g; congr 1
  · exact ae h
  · exact ae k

lemma ce {f g : PicHom P Q} {a b : Pic2Cell f g}
    (h : ∀ x, a.h.toFun x = b.h.toFun x) : a = b := by
  cases a; cases b; congr 1; exact ae h

lemma ev {f g : PicHom P Q} {a b : Pic2Cell f g} (e : a = b) (x) :
    a.h.toFun x = b.h.toFun x := congrArg (fun c => c.h.toFun x) e

lemma enrich (P Q : PicObj.{u}) :
    ∃ F : GpdFunctor (PicCat21.Hom P Q) (picToGpd (picInternalHom P Q)), IsGpdEquiv F := by
  refine ⟨{ obj := fun f => f
            map := fun a => ⟨a.h, pe a.cond1 a.cond0⟩
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }, ?_⟩
  refine ⟨fun {x y} b => ?_, fun y => ⟨y, ⟨(picToGpd _).id _⟩⟩⟩
  refine ⟨⟨b.1, fun t => congrArg (fun f : PicHom P Q => f.f0.toFun t) b.2,
    fun t => congrArg (fun f : PicHom P Q => f.f1.toFun t) b.2⟩, rfl, fun a e => ?_⟩
  exact ce fun x => congrArg (fun t => t.val.toFun x) e

lemma shuffle (G : AbGroup) (a b c d) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

def join (f : AbHom G K) (g : AbHom H K) : AbHom (prodAb G H) K :=
  ⟨fun x => K.add (f.toFun x.1) (g.toFun x.2), fun x y => by
    change K.add (f.toFun (G.add _ _)) (g.toFun (H.add _ _)) = _
    rw [f.map_add, g.map_add, shuffle]⟩

lemma sep (f : AbHom (prodAb G H) K) (x) :
    K.add (f.toFun (x.1,H.zero)) (f.toFun (G.zero,x.2)) = f.toFun x := by
  erw [← f.map_add]
  exact congrArg f.toFun (Prod.ext (az G _) (H.zero_add _))


def pair (f : AbHom K G) (g : AbHom K H) : AbHom K (prodAb G H) :=
  ⟨fun x => (f.toFun x,g.toFun x), fun x y => Prod.ext (f.map_add x y) (g.map_add x y)⟩

lemma bi (P Q : PicObj.{u}) :
    IsBiproduct21 PicCat21 P Q (picBiprod P Q)
      (picBiprodP1 P Q) (picBiprodP2 P Q) (picBiprodI1 P Q) (picBiprodI2 P Q) := by
  refine ⟨⟨(picHomGpd P P).id (PicCat21.id1 P)⟩, ⟨(picHomGpd Q Q).id (PicCat21.id1 Q)⟩,
    ⟨(picHomGpd Q P).id (zeroMor21 PicCat21 Q P)⟩,
    ⟨(picHomGpd P Q).id (zeroMor21 PicCat21 P Q)⟩, fun A => ?_, fun A => ?_⟩
  · refine ⟨fun {f g} b => ?_, fun b => ?_⟩
    · refine ⟨⟨pair b.1.h b.2.h, fun x => Prod.ext (b.1.cond0 x) (b.2.cond0 x),
        fun x => Prod.ext (b.1.cond1 x) (b.2.cond1 x)⟩,
        Prod.ext (ce fun x => az P.obj1 _) (ce fun x => az Q.obj1 _), fun a e => ?_⟩
      exact ce fun x => Prod.ext
        ((az P.obj1 _).symm.trans (ev (congrArg Prod.fst e) x))
        ((az Q.obj1 _).symm.trans (ev (congrArg Prod.snd e) x))
    · let f : PicHom A (picBiprod P Q) := ⟨pair b.1.f1 b.2.f1, pair b.1.f0 b.2.f0,
        fun a => Prod.ext (b.1.comm a) (b.2.comm a)⟩
      exact ⟨f, ⟨((picHomGpd A P).id b.1, (picHomGpd A Q).id b.2)⟩⟩
  · refine ⟨fun {f g} b => ?_, fun b => ?_⟩
    · have h0 (x : (picBiprod P Q).obj0.Carrier) :
          A.obj0.add (f.f0.toFun x) (A.d.toFun ((join b.1.h b.2.h).toFun x)) = g.f0.toFun x := by
        refine (congrArg (fun t => A.obj0.add t _) (sep f.f0 x)).symm.trans ?_
        refine Eq.trans ?_ (sep g.f0 x)
        dsimp only [join]
        erw [A.d.map_add, shuffle]
        exact congrArg₂ A.obj0.add (b.1.cond0 _) (b.2.cond0 _)
      have h1 (x : (picBiprod P Q).obj1.Carrier) :
          A.obj1.add (f.f1.toFun x) ((join b.1.h b.2.h).toFun ((picBiprod P Q).d.toFun x)) =
            g.f1.toFun x := by
        refine (congrArg (fun t => A.obj1.add t _) (sep f.f1 x)).symm.trans ?_
        refine Eq.trans ?_ (sep g.f1 x)
        dsimp only [join, picBiprod]
        erw [shuffle]
        exact congrArg₂ A.obj1.add (b.1.cond1 _) (b.2.cond1 _)
      refine ⟨⟨join b.1.h b.2.h,h0,h1⟩, Prod.ext (ce fun x => ?_) (ce fun x => ?_), fun a e => ?_⟩
      · exact (congrArg (fun t => A.obj1.add t _) (mz g.f1)).trans
          ((A.obj1.zero_add _).trans ((congrArg (A.obj1.add _) (mz b.2.h)).trans (az _ _)))
      · exact (congrArg (fun t => A.obj1.add t _) (mz g.f1)).trans
          ((A.obj1.zero_add _).trans ((congrArg (fun t => A.obj1.add t _) (mz b.1.h)).trans
            (A.obj1.zero_add _)))
      apply ce
      intro x
      refine (sep a.h x).symm.trans (congrArg₂ A.obj1.add ?_ ?_)
      · exact ((A.obj1.zero_add _).symm.trans
          (congrArg (fun t => A.obj1.add t _) (mz g.f1).symm)).trans (ev (congrArg Prod.fst e) x.1)
      · exact ((A.obj1.zero_add _).symm.trans
          (congrArg (fun t => A.obj1.add t _) (mz g.f1).symm)).trans (ev (congrArg Prod.snd e) x.2)
    · let f : PicHom (picBiprod P Q) A :=
        ⟨join b.1.f1 b.2.f1, join b.1.f0 b.2.f0, fun x =>
          (congrArg₂ A.obj0.add (b.1.comm x.1) (b.2.comm x.2)).trans (A.d.map_add _ _).symm⟩
      refine ⟨f, ⟨?_, ?_⟩⟩
      · suffices e : PicCat21.comp1 f (picBiprodI1 P Q) = b.1 by
          exact e ▸ (picHomGpd P A).id (PicCat21.comp1 f (picBiprodI1 P Q))
        apply pe <;> intro x <;> dsimp only [f, PicCat21, picBiprodI1, join] <;> erw [mz, az]
      · suffices e : PicCat21.comp1 f (picBiprodI2 P Q) = b.2 by
          exact e ▸ (picHomGpd Q A).id (PicCat21.comp1 f (picBiprodI2 P Q))
        apply pe <;> intro x <;> dsimp only [f, PicCat21, picBiprodI2, join] <;> erw [mz, AbGroup.zero_add]


lemma lc {X Y : PicObj.{u}} {f : PicHom X Y}
    (c : Pic2Cell (zeroMor21 PicCat21 X Y) f) (x) :
    Y.d.toFun (c.h.toFun x) = f.f0.toFun x :=
  (Y.obj0.zero_add _).symm.trans (c.cond0 x)

lemma ld {X Y : PicObj.{u}} {f : PicHom X Y}
    (c : Pic2Cell (zeroMor21 PicCat21 X Y) f) (x) :
    c.h.toFun (X.d.toFun x) = f.f1.toFun x :=
  (Y.obj1.zero_add _).symm.trans (c.cond1 x)

lemma ke {f : PicHom P Q} {x y : KerConeObj f A} {a b : KerConeHom x y}
    (e : a.θ = b.θ) : a = b := by
  cases a; cases b; dsimp only at e; cases e; rfl
lemma coe' {f : PicHom P Q} {x y : CokerConeObj f A} {a b : CokerConeHom x y}
    (e : a.θ = b.θ) : a = b := by
  cases a; cases b; dsimp only at e; cases e; rfl

lemma ker (f : PicHom P Q) : IsKernel21 f (picKer f) (picKerMap f) (picKerCell f) := by
  intro A
  refine ⟨fun {x y} b => ?_, fun c => ?_⟩
  · have h (t) : Q.obj1.add (x.f0.toFun t).1.2 (f.f1.toFun (b.θ.h.toFun t)) =
        (y.f0.toFun t).1.2 := by
      have e := ev b.compat t
      change Q.obj1.add (Q.obj1.add (f.f1.toFun P.obj1.zero) (x.f0.toFun t).1.2)
        (Q.obj1.add (f.f1.toFun (b.θ.h.toFun t)) Q.obj1.zero) =
        Q.obj1.add (f.f1.toFun P.obj1.zero) (y.f0.toFun t).1.2 at e
      simp only [mz, AbGroup.zero_add, az] at e
      exact e
    refine ⟨⟨b.θ.h, fun t => Subtype.ext (Prod.ext (b.θ.cond0 t) (h t)), b.θ.cond1⟩,
      ?_, fun a e => ?_⟩
    · apply ke; apply ce; intro t; exact az P.obj1 _
    · exact ce fun t => (az P.obj1 _).symm.trans (ev (congrArg KerConeHom.θ e) t)
  · let x : PicHom A (picKer f) :=
      ⟨c.g.f1, ⟨fun t => ⟨(c.g.f0.toFun t,c.α.h.toFun t), (lc c.α t).symm⟩,
        fun s t => Subtype.ext (Prod.ext (c.g.f0.map_add s t) (c.α.h.map_add s t))⟩,
        fun t => Subtype.ext (Prod.ext (c.g.comm t) (ld c.α t))⟩
    refine ⟨x, ⟨⟨(picHomGpd A P).id c.g, ?_⟩⟩⟩
    apply ce
    intro t
    dsimp only [PicCat21,picHomGpd,homAb,picKerCell,picKerMap,x]
    erw [mz f.f1, Q.obj1.zero_add, Q.obj1.zero_add, az]

def descend {f : PicHom P Q} (c : CokerConeObj f A) : PicHom (picCoker f) A where
  f0 := c.g.f0
  f1 :=
    { toFun := Quot.lift (r := CokerRel f)
        (fun p => A.obj1.add (c.β.h.toFun p.1) (c.g.f1.toFun p.2)) (by
          intro p q e
          obtain ⟨a,h,k⟩ := e
          have t : c.β.h.toFun (P.d.toFun a) = c.g.f1.toFun (f.f1.toFun a) := ld c.β a
          rw [← h, ← k, c.β.h.map_add, c.g.f1.map_add, mn, t, A.obj1.add_assoc,
            A.obj1.add_comm (c.g.f1.toFun p.2), ← A.obj1.add_assoc _ (A.obj1.neg _),
            an, A.obj1.zero_add])
      map_add := by
        intro x y
        induction x using Quot.ind with | _ p =>
        induction y using Quot.ind with | _ q =>
        exact (join c.β.h c.g.f1).map_add p q }
  comm := by
    intro z
    induction z using Quot.ind with | _ p =>
    exact (c.g.f0.map_add _ _).trans ((congrArg₂ A.obj0.add (lc c.β p.1).symm
      (c.g.comm p.2)).trans (A.d.map_add _ _).symm)

lemma splitC (f : PicHom P Q) (g : AbHom (picCoker f).obj1 G) (p : P.obj0.Carrier × Q.obj1.Carrier) :
    G.add (g.toFun (Quot.mk (CokerRel f) (p.1,Q.obj1.zero)))
      (g.toFun (Quot.mk (CokerRel f) (P.obj0.zero,p.2))) = g.toFun (Quot.mk (CokerRel f) p) := by
  erw [← g.map_add]
  exact congrArg g.toFun (congrArg (Quot.mk (CokerRel f)) (Prod.ext (az _ _) (Q.obj1.zero_add _)))

lemma coker (f : PicHom P Q) : IsCokernel21 f (picCoker f) (picCokerMap f) (picCokerCell f) := by
  intro A
  refine ⟨fun {x y} b => ?_, fun c => ?_⟩
  · have h (t) : A.obj1.add (x.f1.toFun ((picCokerCell f).h.toFun t))
        (b.θ.h.toFun (f.f0.toFun t)) = y.f1.toFun ((picCokerCell f).h.toFun t) := by
      have e := ev b.compat t
      dsimp only [PicCat21,picHomGpd,homAb,picCokerMap] at e
      erw [mz y.f1, A.obj1.zero_add] at e
      exact e
    refine ⟨⟨b.θ.h, b.θ.cond0, ?_⟩, ?_, fun a e => ?_⟩
    · intro z
      induction z using Quot.ind with | _ p =>
      refine (congrArg (fun t => A.obj1.add t _) (splitC f x.f1 p)).symm.trans ?_
      refine Eq.trans ?_ (splitC f y.f1 p)
      change A.obj1.add _ (b.θ.h.toFun (Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2))) = _
      erw [b.θ.h.map_add, shuffle]
      exact congrArg₂ A.obj1.add (h p.1) (b.θ.cond1 p.2)
    · apply coe'; apply ce; intro t
      exact (congrArg (fun s => A.obj1.add s _) (mz y.f1)).trans (A.obj1.zero_add _)
    · apply ce
      intro t
      exact ((A.obj1.zero_add _).symm.trans
        (congrArg (fun s => A.obj1.add s _) (mz y.f1).symm)).trans (ev (congrArg CokerConeHom.θ e) t)
  · have e : PicCat21.comp1 (descend c) (picCokerMap f) = c.g := by
      refine pe (fun a => ?_) (fun x => rfl)
      exact (congrArg (fun s => A.obj1.add s _) (mz c.β.h)).trans (A.obj1.zero_add _)
    let w : Pic2Cell (PicCat21.comp1 (descend c) (picCokerMap f)) c.g :=
      ⟨(homAb Q.obj0 A.obj1).zero, fun x => by
        change A.obj0.add (c.g.f0.toFun x) (A.d.toFun A.obj1.zero) = _
        rw [mz, az], fun a => (az _ _).trans (congrArg (fun g : PicHom Q A => g.f1.toFun a) e)⟩
    refine ⟨descend c, ⟨⟨w, ?_⟩⟩⟩
    apply ce
    intro t
    change A.obj1.add (A.obj1.add (c.β.h.toFun t) (c.g.f1.toFun Q.obj1.zero))
      (A.obj1.add (c.g.f1.toFun Q.obj1.zero) A.obj1.zero) = _
    rw [mz, az, az, az]


lemma discreteFun {D E : Groupoid.{u}} (d : ∀ {x y}, D.Hom x y → x = y)
    (u : IsDiscreteGpd D) (e : ∀ {x y}, E.Hom x y → x = y) (v : IsDiscreteGpd E)
    (F : D.Obj → E.Obj) (R : E.Obj → D.Obj) (l : ∀ x, R (F x) = x)
    (r : ∀ y, F (R y) = y) : ∃ T : GpdFunctor D E, IsGpdEquiv T := by
  refine ⟨{ obj := F
            map := fun {x y} a => by rw [d a]; exact E.id _
            map_id := fun _ => v _ _
            map_comp := fun _ _ => v _ _ }, ?_⟩
  refine ⟨fun {x y} b => ?_, fun y => ⟨R y, ⟨by change E.Hom (F _) y; rw [r]; exact E.id _⟩⟩⟩
  have t := (l x).symm.trans ((congrArg R (e b)).trans (l y))
  subst y
  exact ⟨D.id _, v _ _, fun a _ => u _ _⟩

abbrev Loop (P Q : PicObj.{u}) :=
  Pic2Cell (zeroMor21 PicCat21 P Q) (zeroMor21 PicCat21 P Q)

def pack (a : Loop P Q) : PicHom P (picOmega Q) :=
  ⟨⟨fun _ => PUnit.unit, fun _ _ => rfl⟩,
   ⟨fun x => ⟨(PUnit.unit,a.h.toFun x),(lc a x).symm⟩,
     fun x y => Subtype.ext (Prod.ext rfl (a.h.map_add x y))⟩,
   fun x => Subtype.ext (Prod.ext rfl (ld a x))⟩

def unpack (f : PicHom P (picOmega Q)) : Loop P Q :=
  ⟨⟨fun x => (f.f0.toFun x).1.2, fun x y => congrArg (fun p => p.1.2) (f.f0.map_add x y)⟩,
    fun x => (Q.obj0.zero_add _).trans (f.f0.toFun x).2.symm,
    fun a => (Q.obj1.zero_add _).trans (congrArg (fun p => p.1.2) (f.comm a))⟩

lemma od {x y : PicHom P (picOmega Q)} (a : Pic2Cell x y) : x = y :=
  pe (fun _ => rfl) (fun t => (az (picOmega Q).obj0 _).symm.trans (a.cond0 t))

lemma ou (P Q : PicObj.{u}) : IsDiscreteGpd (picHomGpd P (picOmega Q)) :=
  fun _ _ => ce fun _ => rfl

lemma loops (Q : PicObj.{u}) : IsHomotopyLoop21 PicCat21 Q (picOmega Q) := by
  intro P
  exact discreteFun od (ou P Q) (fun a => a.down.down)
    (fun a b => by change (_ : ULift (PLift _)) = _; exact Subsingleton.elim _ _)
    unpack pack (fun _ => rfl) (fun _ => rfl)

def susp (a : Loop P Q) : PicHom (picSigma P) Q :=
  descend (f := PicCat21.toZero P) ⟨PicCat21.fromZero Q,a⟩

def unsusp (f : PicHom (picSigma P) Q) : Loop P Q :=
  ⟨⟨fun x => f.f1.toFun ((picCokerCell (PicCat21.toZero P)).h.toFun x),
    fun x y => by erw [AbHom.map_add, f.f1.map_add]⟩,
   fun x => (Q.obj0.zero_add _).trans ((f.comm _).symm.trans (mz f.f0)),
   fun a => by
     have t := ld (picCokerCell (PicCat21.toZero P)) a
     change Q.obj1.add Q.obj1.zero (f.f1.toFun _) = Q.obj1.zero
     erw [Q.obj1.zero_add, t]
     exact mz f.f1⟩

lemma su (f : PicHom (picSigma P) Q) : susp (unsusp f) = f := by
  refine pe (fun z => ?_) (fun x => (mz f.f0).symm)
  induction z using Quot.ind with | _ p =>
  exact az Q.obj1 _

lemma adj (P Q : PicObj.{u}) :
    ∃ T : GpdFunctor (PicCat21.Hom (picSigma P) Q) (PicCat21.Hom P (picOmega Q)), IsGpdEquiv T := by
  refine discreteFun ?_ ?_ od (ou P Q) (fun f => pack (unsusp f))
    (fun g => susp (unpack g)) (fun f => su f) ?_
  · intro f g a
    refine pe (fun z => ?_) (fun x => (mz f.f0).trans (mz g.f0).symm)
    exact (az Q.obj1 _).symm.trans ((congrArg (Q.obj1.add _) (mz a.h).symm).trans (a.cond1 z))
  · intro f g a b
    exact ce fun x => (mz a.h).trans (mz b.h).symm
  · intro g
    exact pe (fun _ => rfl) (fun x => Subtype.ext (Prod.ext rfl (az Q.obj1 _)))

lemma squares (P : PicObj.{u}) :
    Nonempty (Equiv21 PicCat21.toCat21 (picOmega (picOmega P)) PicCat21.zero) ∧
    Nonempty (Equiv21 PicCat21.toCat21 (picSigma (picSigma P)) PicCat21.zero) := by
  refine ⟨?_, ?_⟩
  · let X := picOmega (picOmega P)
    have e : zeroMor21 PicCat21 X X = PicCat21.id1 X :=
      pe (fun _ => rfl) (fun _ => Subtype.ext rfl)
    exact ⟨⟨PicCat21.toZero X, PicCat21.fromZero X,
      by change Pic2Cell (zeroMor21 PicCat21 X X) _; rw [e]; exact (picHomGpd X X).id _,
      (picHomGpd picZero picZero).id (PicCat21.id1 picZero)⟩⟩
  · let X := picSigma (picSigma P)
    have e : zeroMor21 PicCat21 X X = PicCat21.id1 X := by
      refine pe (fun z => ?_) (fun _ => rfl)
      induction z using Quot.ind with | _ p => rfl
    exact ⟨⟨PicCat21.toZero X, PicCat21.fromZero X,
      by change Pic2Cell (zeroMor21 PicCat21 X X) _; rw [e]; exact (picHomGpd X X).id _,
      (picHomGpd picZero picZero).id (PicCat21.id1 picZero)⟩⟩


abbrev cl (P : PicObj.{u}) := Quot.mk (Pi0Rel P)
abbrev cq (f : PicHom P Q) := Quot.mk (CokerRel f)

lemma rel (P : PicObj.{u}) {x y} (e : cl P x = cl P y) : Pi0Rel P x y := by
  let s : Setoid P.obj0.Carrier :=
    ⟨Pi0Rel P, ⟨fun x => ⟨_, ((picToGpd P).id x).2⟩,
      fun {x y} ⟨a,h⟩ => ⟨_, ((picToGpd P).inv (X := x) (Y := y) ⟨a,h⟩).2⟩,
      fun {x y z} ⟨a,h⟩ ⟨b,k⟩ => ⟨_, ((picToGpd P).comp (X := x) (Y := y) (Z := z)
        ⟨b,k⟩ ⟨a,h⟩).2⟩⟩⟩
  exact @Quotient.exact _ s x y e

lemma lift0 (P : PicObj.{u}) {x} (e : cl P x = (pi0 P).zero) :
    ∃ a, P.d.toFun a = x := by
  obtain ⟨a,h⟩ := rel P (x := P.obj0.zero) (y := x) e.symm
  exact ⟨a, (P.obj0.zero_add _).symm.trans h⟩

lemma bound (P : PicObj.{u}) {x a} (e : P.d.toFun a = x) : cl P x = (pi0 P).zero :=
  (Quot.sound (r := Pi0Rel P) (a := P.obj0.zero) (b := x) ⟨a,(P.obj0.zero_add _).trans e⟩).symm

lemma cr (f : PicHom P Q) {x y} (h : cq f x = cq f y) : CokerRel f x y := by
  let n : AbHom P.obj1 Q.obj1 := (homAb P.obj1 Q.obj1).neg f.f1
  let T : PicObj := ⟨P.obj1, prodAb P.obj0 Q.obj1, pair P.d n⟩
  let m : Quot (CokerRel f) → Quot (Pi0Rel T) := Quot.lift (fun p => cl T p)
    (fun _ _ ⟨a,b,c⟩ => Quot.sound ⟨a,Prod.ext b c⟩)
  have t : Pi0Rel T x y := rel T (congrArg m h)
  obtain ⟨a,e⟩ := t
  exact ⟨a,congrArg Prod.fst e,congrArg Prod.snd e⟩


lemma ve {T : Type u} {r : T → Prop} {x y : Subtype r} (e : x = y) : x.val = y.val :=
  congrArg Subtype.val e

lemma proj0 (P : PicObj.{u}) : IsAbIso (pi0Map (picPostnikovProj P)) := by
  refine ⟨inj _ ?_, fun y => ?_⟩
  · intro x e
    induction x using Quot.ind with | _ t =>
    obtain ⟨a,h⟩ := lift0 (picOmega (picSigma P)) (x := (picPostnikovProj P).f0.toFun t) e
    have q : cq (PicCat21.toZero P) (P.obj0.zero,PUnit.unit) =
        cq (PicCat21.toZero P) (t,PUnit.unit) := congrArg (fun p => p.1.2) h
    obtain ⟨b,k,_⟩ := cr _ q
    exact (Quot.sound (r := Pi0Rel P) (a := P.obj0.zero) (b := t) ⟨b,k⟩).symm
  · induction y using Quot.ind with | _ p =>
    rcases p with ⟨⟨_,z⟩,_⟩
    induction z using Quot.ind with | _ p =>
    exact ⟨cl P p.1,rfl⟩

lemma incl1 (P : PicObj.{u}) : IsAbIso (pi1Map (picPostnikovIncl P)) := by
  refine ⟨inj _ ?_, fun b => ?_⟩
  · rintro ⟨z,h⟩ e
    induction z using Quot.ind with | _ p =>
    have t : p.1.1.2 = P.obj1.zero := congrArg Subtype.val e
    exact Subtype.ext (congrArg (cq (PicCat21.toZero (picOmega P)))
      (Prod.ext (Subtype.ext (Prod.ext rfl t)) rfl))
  · exact ⟨⟨cq (PicCat21.toZero (picOmega P)) (⟨(PUnit.unit,b.1),b.2.symm⟩,PUnit.unit),rfl⟩,
      Subtype.ext rfl⟩

lemma post (P : PicObj.{u}) :
    ((∀ a : (pi1 P).Carrier, a = (pi1 P).zero) → IsWeakEquivPic (picPostnikovProj P)) ∧
    ((∀ x : (pi0 P).Carrier, x = (pi0 P).zero) → IsWeakEquivPic (picPostnikovIncl P)) ∧
    IsWeakEquivPic (picPostnikovKerComp P) ∧
    IsWeakEquivPic (picPostnikovCokerComp P) := by
  have t := proj0 P
  have s := incl1 P
  have u : ∀ x : (pi0 (picSigma (picOmega P))).Carrier,
      x = (pi0 (picSigma (picOmega P))).zero := by
    intro x
    induction x using Quot.ind with | _ p => rfl
  refine ⟨fun h => ⟨⟨fun x y _ => (h x).trans (h y).symm,
    fun _ => ⟨(pi1 P).zero,Subtype.ext rfl⟩⟩,t⟩,
    fun h => ⟨s,fun x y _ => (u x).trans (u y).symm,fun y => ⟨_, (mz _).trans (h y).symm⟩⟩,
    ⟨⟨?_,?_⟩,fun x y _ => (u x).trans (u y).symm,?_⟩, ⟨⟨inj _ ?_,?_⟩,inj _ ?_,?_⟩⟩
  · exact fun a b e => s.1 a b (Subtype.ext (by have q := ve e; exact q))
  · intro b
    have h : P.d.toFun b.1 = P.obj0.zero := congrArg (fun p => p.1.1) b.2
    obtain ⟨a,e⟩ := s.2 ⟨b.1,h⟩
    exact ⟨a, Subtype.ext (by have q := ve e; exact q)⟩
  · intro y
    induction y using Quot.ind with | _ p =>
    have e : (pi0Map (picPostnikovProj P)).toFun (cl P p.1.1) = (pi0 (picOmega (picSigma P))).zero :=
      congrArg (cl (picOmega (picSigma P))) p.2
    obtain ⟨a,h⟩ := lift0 P (x := p.1.1) (t.1 _ _ (e.trans (mz _).symm))
    exact ⟨(pi0 (picSigma (picOmega P))).zero,
      (bound (picKer (picPostnikovProj P)) (a := a) (x := p) (Subtype.ext (Prod.ext h rfl))).symm⟩
  · rintro ⟨z,h⟩ _
    induction z using Quot.ind with | _ p =>
    have e : P.d.toFun p.2 = P.obj0.zero := (P.obj0.zero_add _).symm.trans h
    obtain ⟨a,k⟩ := s.2 ⟨p.2,e⟩
    apply Subtype.ext
    apply Quot.sound
    refine ⟨a.1,rfl,?_⟩
    have l : (picPostnikovIncl P).f1.toFun a.1 = p.2 := congrArg Subtype.val k
    exact (congrArg (fun x => P.obj1.add p.2 (P.obj1.neg x)) l).trans (an _ _)
  · exact fun _ => ⟨(pi1 (picCoker (picPostnikovIncl P))).zero,Subtype.ext rfl⟩
  · intro x h
    induction x using Quot.ind with | _ p =>
    have e := t.1 (cl P p) (pi0 P).zero (h.trans (mz _).symm)
    obtain ⟨a,k⟩ := lift0 P e
    exact bound (picCoker (picPostnikovIncl P))
      (a := cq (picPostnikovIncl P) (PUnit.unit,a)) ((P.obj0.zero_add _).trans k)
  · intro y
    obtain ⟨x,h⟩ := t.2 y
    induction x using Quot.ind with | _ p =>
    exact ⟨cl (picCoker (picPostnikovIncl P)) p,h⟩


lemma seqK (f : PicHom P Q) :
    (∀ a b, (pi1Map (picKerMap f)).toFun a = (pi1Map (picKerMap f)).toFun b → a = b) ∧
    IsExactAt (pi1Map (picKerMap f)) (pi1Map f) ∧
    IsExactAt (pi1Map f) (kerConnect f) ∧
    IsExactAt (kerConnect f) (pi0Map (picKerMap f)) ∧
    IsExactAt (pi0Map (picKerMap f)) (pi0Map f) := by
  refine ⟨fun a b h => Subtype.ext (by have t := ve h; exact t),
    ⟨fun a => Subtype.ext (congrArg (fun p => p.1.2) a.2), fun b h => ?_⟩,
    ⟨fun a => ?_, fun b h => ?_⟩, ⟨fun _ => rfl, fun z h => ?_⟩,
    fun z => ?_, fun z h => ?_⟩
  · have t := ve h
    exact ⟨⟨b.1,Subtype.ext (Prod.ext b.2 t)⟩, Subtype.ext rfl⟩
  · exact bound (picKer f) (a := a.1) (Subtype.ext (Prod.ext a.2 rfl))
  · let p : (picKer f).obj0.Carrier := ⟨(P.obj0.zero,b.1),(mz f.f0).trans b.2.symm⟩
    obtain ⟨a,t⟩ := lift0 (picKer f) (x := p) h
    exact ⟨⟨a,congrArg (fun x => x.1.1) t⟩, Subtype.ext (congrArg (fun x => x.1.2) t)⟩
  · induction z using Quot.ind with | _ p =>
    obtain ⟨a,t⟩ := rel P (x := p.1.1) (y := P.obj0.zero) h
    have e : Q.d.toFun (Q.obj1.add p.1.2 (f.f1.toFun a)) = Q.obj0.zero := by
      rw [Q.d.map_add, ← p.2, ← f.comm, ← f.f0.map_add, t, mz]
    refine ⟨⟨_,e⟩,?_⟩
    symm
    apply Quot.sound
    exact ⟨a,Subtype.ext (Prod.ext t rfl)⟩
  · induction z using Quot.ind with | _ p =>
    exact bound Q (a := p.1.2) p.2.symm
  · induction z using Quot.ind with | _ x =>
    obtain ⟨a,t⟩ := lift0 Q (x := f.f0.toFun x) h
    exact ⟨cl (picKer f) ⟨(x,a),t.symm⟩,rfl⟩

lemma seqC (f : PicHom P Q) :
    IsExactAt (pi1Map f) (pi1Map (picCokerMap f)) ∧
    IsExactAt (pi1Map (picCokerMap f)) (cokerConnect f) ∧
    IsExactAt (cokerConnect f) (pi0Map f) ∧
    IsExactAt (pi0Map f) (pi0Map (picCokerMap f)) ∧
    (∀ y, ∃ x, (pi0Map (picCokerMap f)).toFun x = y) := by
  refine ⟨⟨fun a => ?_, fun b h => ?_⟩,⟨fun _ => rfl,fun z h => ?_⟩,
    ⟨fun z => ?_,fun z h => ?_⟩,⟨fun z => ?_,fun z h => ?_⟩,fun y => ?_⟩
  · apply Subtype.ext
    apply Quot.sound
    exact ⟨a.1,(P.obj0.zero_add _).trans a.2,an Q.obj1 _⟩
  · have e := ve h
    obtain ⟨a,t,k⟩ := cr f (x := (P.obj0.zero,b.1)) (y := (P.obj0.zero,Q.obj1.zero)) e
    exact ⟨⟨a,(P.obj0.zero_add _).symm.trans t⟩,Subtype.ext (sub Q.obj1 k).symm⟩
  · rcases z with ⟨w,hw⟩
    induction w using Quot.ind with | _ p =>
    obtain ⟨a,t⟩ := rel P (x := p.1) (y := P.obj0.zero) h
    let b := Q.obj1.add p.2 (Q.obj1.neg (f.f1.toFun a))
    have e : cq f p = cq f (P.obj0.zero,b) := Quot.sound ⟨a,t,rfl⟩
    have k : Q.d.toFun b = Q.obj0.zero :=
      ((picCokerMap f).comm b).trans ((congrArg (picCoker f).d.toFun e.symm).trans hw)
    exact ⟨⟨b,k⟩,Subtype.ext e.symm⟩
  · rcases z with ⟨w,hw⟩
    induction w using Quot.ind with | _ p =>
    apply Quot.sound
    exact ⟨p.2,hw⟩
  · induction z using Quot.ind with | _ x =>
    obtain ⟨b,hb⟩ := rel Q (x := f.f0.toFun x) (y := Q.obj0.zero) h
    exact ⟨⟨cq f (x,b),hb⟩,rfl⟩
  · induction z using Quot.ind with | _ x =>
    exact bound (picCoker f) (a := (picCokerCell f).h.toFun x) (lc (picCokerCell f) x)
  · induction z using Quot.ind with | _ y =>
    obtain ⟨w,hw⟩ := lift0 (picCoker f) (x := y) h
    induction w using Quot.ind with | _ p =>
    exact ⟨cl P p.1, Quot.sound ⟨p.2,hw⟩⟩
  · induction y using Quot.ind with | _ p =>
    exact ⟨cl Q p,rfl⟩


lemma compareK (f : PicHom P Q) (h : IsWeaklyTrivialPic (picKer f)) :
    IsWeakEquivPic (toKerCoker f) := by
  obtain ⟨_,e,_,_,k⟩ := seqK f
  refine ⟨⟨inj _ ?_,fun b => ?_⟩,inj _ ?_,fun y => ?_⟩
  · intro a ha
    have t := ve ha
    obtain ⟨c,hc⟩ := e.2 a (Subtype.ext t)
    exact hc.symm.trans ((congrArg _ (h.1 c)).trans (mz _))
  · have t : Q.d.toFun b.1 = Q.obj0.zero := congrArg (fun p => p.1.1) b.2
    obtain ⟨a,ha⟩ := (seqC f).1.2 ⟨b.1,t⟩ (Subtype.ext (congrArg (fun p => p.1.2) b.2))
    have r := ve ha
    exact ⟨a,Subtype.ext r⟩
  · intro x hx
    induction x using Quot.ind with | _ p =>
    have t := congrArg (pi0Map (picKerMap (picCokerMap f))).toFun hx
    obtain ⟨c,hc⟩ := k.2 (cl P p) t
    exact hc.symm.trans ((congrArg _ (h.2 c)).trans (mz _))
  · induction y using Quot.ind with | _ p =>
    rcases p with ⟨⟨y,w⟩,hw⟩
    induction w using Quot.ind with | _ p =>
    refine ⟨cl P p.1,?_⟩
    apply Quot.sound
    exact ⟨p.2,Subtype.ext (Prod.ext hw.symm (congrArg (cq f)
      (Prod.ext (az P.obj0 _) (Q.obj1.zero_add _))))⟩

lemma compareC (f : PicHom P Q) (h : IsWeaklyTrivialPic (picCoker f)) :
    IsWeakEquivPic (fromCokerKer f) := by
  obtain ⟨e,_,_,k,_⟩ := seqC f
  refine ⟨⟨inj _ ?_,fun b => ?_⟩,inj _ ?_,fun y => ?_⟩
  · rintro ⟨w,hw⟩ t
    induction w using Quot.ind with | _ p =>
    have r := ve t
    apply Subtype.ext
    apply Quot.sound
    exact ⟨p.2,Subtype.ext (Prod.ext hw r),an P.obj1 _⟩
  · obtain ⟨a,ha⟩ := e.2 b (h.1 _)
    have r := ve ha
    exact ⟨(pi1Map (picCokerMap (picKerMap f))).toFun a,
      Subtype.ext ((Q.obj1.zero_add _).trans r)⟩
  · intro x hx
    induction x using Quot.ind with | _ p =>
    obtain ⟨z,t⟩ := (seqK f).2.2.2.2.2 (cl P p) hx
    have r := (seqC (picKerMap f)).2.2.2.1.1 z
    rw [t] at r
    exact r
  · obtain ⟨x,hx⟩ := k.2 y (h.2 _)
    induction x using Quot.ind with | _ p =>
    exact ⟨cl (picCoker (picKerMap f)) p,hx⟩

lemma examples :
    ¬ IsWeaklyTrivialPic picZ0 ∧
    ¬ IsWeaklyTrivialPic picZ1 ∧
    IsWeaklyTrivialPic (picCoker (picKerMap (PicCat21.toZero picZ0))) ∧
    ¬ IsWeaklyTrivialPic (picKer (picCokerMap (PicCat21.toZero picZ0))) := by
  have n : (0 : Int) ≠ 1 := by decide
  refine ⟨fun h => ?_,fun h => ?_,⟨?_,?_⟩,fun h => ?_⟩
  · obtain ⟨_,t⟩ := lift0 picZ0 (x := (1 : Int)) (h.2 _)
    exact n t
  · have t := ve (h.1 ⟨(1 : Int),rfl⟩)
    exact n t.symm
  · rintro ⟨w,hw⟩
    induction w using Quot.ind with | _ p =>
    have t : p.1.1.1 = (0 : Int) := (Int.add_zero _).symm.trans hw
    exact Subtype.ext (congrArg (cq (picKerMap (PicCat21.toZero picZ0)))
      (Prod.ext (Subtype.ext (Prod.ext t rfl)) rfl))
  · intro x
    induction x using Quot.ind with | _ p =>
    exact bound (picCoker (picKerMap (PicCat21.toZero picZ0))) (a := cq (picKerMap (PicCat21.toZero picZ0))
      (⟨(p,PUnit.unit),rfl⟩,PUnit.unit)) (Int.add_zero p)
  · let f : PicHom picZ0 picZero := PicCat21.toZero picZ0
    let x : (picKer (picCokerMap f)).obj0.Carrier :=
      ⟨(PUnit.unit,cq f ((1 : Int),PUnit.unit)),rfl⟩
    obtain ⟨a,t⟩ := lift0 (picKer (picCokerMap f)) (x := x) (h.2 _)
    have e : cq f ((0 : Int),PUnit.unit) = cq f ((1 : Int),PUnit.unit) :=
      congrArg (fun p => p.1.2) t
    obtain ⟨_,k,_⟩ := cr f e
    exact n k


end PicProof

open PicProof

theorem OMA.solution : type_of% @OMA.S_mo_180746.main := by
  refine ⟨PicProof.one, PicProof.two, fun P Q => ?_, fun P Q => ?_,
    (fun {P Q} f => ?_), PicProof.examples⟩
  · exact ⟨enrich P Q, bi P Q, fun f => ⟨ker f, coker f⟩⟩
  · exact ⟨loops P, (squares P).1, (squares P).2, adj P Q, post P⟩
  · obtain ⟨a,b,c,d,e⟩ := seqK f
    obtain ⟨g,h,i,j,k⟩ := seqC f
    exact ⟨a,b,c,d,e,g,h,i,j,k,compareK f,compareC f⟩
