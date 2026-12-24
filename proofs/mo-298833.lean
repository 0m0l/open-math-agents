import OMAStatements.S_mo_298833

open OMA.S_mo_298833

namespace OMA.P_mo_298833

theorem reflect {C D : Cat} {HC : HomotopyCat C} {HD : HomotopyCat D}
    {L : Functor C D} {R : Functor D C} (qa : QuillenAdjunction HC HD L R)
    (he : IsQuillenEquiv qa) {x y : D.Obj} (hx : HD.Fib x) (hy : HD.Fib y)
    (f : D.Hom x y) (hf : HC.W (R.map f)) : HD.W f := by
  let z := HC.Q (R.obj x)
  let g := (qa.adj.homEquiv z x).symm (HC.q_map (R.obj x))
  have hg : HC.W (qa.adj.homEquiv z x g) := by
    simpa [g] using HC.q_weq (R.obj x)
  have hw := (he (HC.q_cof (R.obj x)) hx g).mpr hg
  apply HD.w_of_comp_right hw
  apply (he (HC.q_cof (R.obj x)) hy (D.comp g f)).mpr
  rw [qa.adj.nat_right]
  exact HC.w_comp hg hf

theorem project {M1 M2 M3 : Cat}
    {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
    {L1 : Functor M3 M1} {R1 : Functor M1 M3}
    {L2 : Functor M3 M2} {R2 : Functor M2 M3}
    (qa1 : QuillenAdjunction HM3 HM1 L1 R1) (qa2 : QuillenAdjunction HM3 HM2 L2 R2)
    (he : IsQuillenEquiv qa2) {X Y : HoPullbackObj R1 R2}
    (hx : HoPullbackFib HM1 HM2 X) (hy : HoPullbackFib HM1 HM2 Y)
    (lx : HoPullbackLocal HM3 X) (ly : HoPullbackLocal HM3 Y)
    (f : HoPullbackHom X Y) : HoPullbackWeq HM1 HM2 HM3 f ↔ HM1.W f.f1 := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  have h3 : HM3.W f.f3 := by
    apply HM3.w_of_comp_left ly.1
    rw [f.comm_u]
    exact HM3.w_comp lx.1 (qa1.R_preserves_weq_fib hx.1 hy.1 h)
  have h2 : HM3.W (R2.map f.f2) := by
    apply HM3.w_of_comp_right lx.2
    rw [← f.comm_v]
    exact HM3.w_comp h3 ly.2
  exact ⟨h, reflect qa2 he hx.2 hy.2 f.f2 h2, h3⟩

def objBack {M1 M2 M3 : Cat}
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (a : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (b : Adjunction F2 G2)
    (X : HoPullbackObj G1 G2) : HoPushoutObj F1 F2 :=
  ⟨X.x1, X.x2, X.x3, (a.homEquiv _ _).symm X.u, (b.homEquiv _ _).symm X.v⟩

def homForward {M1 M2 M3 : Cat}
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (a : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (b : Adjunction F2 G2)
    {X Y : HoPushoutObj F1 F2} (f : HoPushoutHom X Y) :
    HoPullbackHom (hoPushoutToPullback a b X) (hoPushoutToPullback a b Y) where
  f1 := f.f1
  f2 := f.f2
  f3 := f.f3
  comm_u := by
    change M3.comp f.f3 (a.homEquiv _ _ Y.u) = M3.comp (a.homEquiv _ _ X.u) (G1.map f.f1)
    rw [← a.nat_left, ← a.nat_right, f.comm_u]
  comm_v := by
    change M3.comp f.f3 (b.homEquiv _ _ Y.v) = M3.comp (b.homEquiv _ _ X.v) (G2.map f.f2)
    rw [← b.nat_left, ← b.nat_right, f.comm_v]

def homBack {M1 M2 M3 : Cat}
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (a : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (b : Adjunction F2 G2)
    {X Y : HoPushoutObj F1 F2}
    (f : HoPullbackHom (hoPushoutToPullback a b X) (hoPushoutToPullback a b Y)) :
    HoPushoutHom X Y where
  f1 := f.f1
  f2 := f.f2
  f3 := f.f3
  comm_u := by
    apply (a.homEquiv _ _).injective
    exact (a.nat_right X.u f.f1).trans (f.comm_u.symm.trans (a.nat_left f.f3 Y.u).symm)
  comm_v := by
    apply (b.homEquiv _ _).injective
    exact (b.nat_right X.v f.f2).trans (f.comm_v.symm.trans (b.nat_left f.f3 Y.v).symm)

def qaIso : QuillenAdjunction UnitHC Iso2HC unitToIso2 (toUnitFunctor Iso2Cat) where
  adj := ⟨fun _ _ => Equiv.refl Unit, fun _ _ => rfl, fun _ _ => rfl⟩
  L_preserves_cof := fun _ => trivial
  R_preserves_fib := fun _ => trivial
  L_preserves_weq_cof := fun _ _ _ => trivial
  R_preserves_weq_fib := fun _ _ _ => trivial

def qaId : QuillenAdjunction ArrowHC ArrowHC (Functor.id ArrowCat) (Functor.id ArrowCat) where
  adj := ⟨fun _ _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  L_preserves_cof := fun h => h
  R_preserves_fib := fun h => h
  L_preserves_weq_cof := fun _ _ h => h
  R_preserves_weq_fib := fun _ _ h => h

def qaArrow : QuillenAdjunction UnitHC ArrowHC unitToArrow (toUnitFunctor ArrowCat) where
  adj := ⟨fun _ y => by cases y <;> exact Equiv.refl Unit,
    fun {x' x y} f g => by cases y <;> cases g <;> rfl,
    fun {x y y'} g h => by cases y <;> cases y' <;> first | rfl | exact Empty.elim h⟩
  L_preserves_cof := fun _ => trivial
  R_preserves_fib := fun _ => trivial
  L_preserves_weq_cof := fun _ _ _ => rfl
  R_preserves_weq_fib := fun _ _ _ => trivial

end OMA.P_mo_298833

open OMA.P_mo_298833

theorem OMA.solution : type_of% @OMA.S_mo_298833.main := by
  refine ⟨@project, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M1 M2 M3 H1 H2 H3 L1 R1 L2 R2 qa1 qa2 he x hx
    let z := H3.Q (R1.obj x)
    let y := H2.R (L2.obj z)
    refine ⟨⟨x, y, z, H3.q_map _, qa2.adj.homEquiv _ _ (H2.r_map _)⟩, rfl,
      ⟨hx, H2.r_fib _⟩, ⟨H3.q_weq _, ?_⟩, H3.q_cof _⟩
    exact (he (H3.q_cof _) (H2.r_fib _) _).mp (H2.r_weq _)
  · intro M1 M2 M3 H2 H3 R1 L2 R2 qa he X hx hc hl
    apply (he hc hx _).mpr
    simpa using hl.2
  · intro M1 M2 M3 F1 G1 a F2 G2 b
    refine ⟨⟨hoPushoutToPullback a b, objBack a b, ?_, ?_⟩, fun _ => rfl, ?_⟩
    · intro X
      cases X with
      | mk x y z u v =>
        simp [objBack, hoPushoutToPullback]
        exact ⟨(a.homEquiv z x).left_inv u, (b.homEquiv z y).left_inv v⟩
    · intro X
      cases X with
      | mk x y z u v =>
        simp [objBack, hoPushoutToPullback]
        exact ⟨(a.homEquiv z x).right_inv u, (b.homEquiv z y).right_inv v⟩
    · intro X Y
      exact ⟨⟨homForward a b, homBack a b, fun f => by cases f; rfl,
        fun f => by cases f; rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · intro M1 M2 M3 H1 H2 H3 F1 G1 F2 G2 qa1 qa2 he
    constructor
    · intro X Y hx1 hx2 hy1 hy2 lx ly f
      refine ⟨fun h => h.2.1, fun h => ?_⟩
      let p := homForward qa1.adj qa2.adj f
      let swap (Z : HoPullbackObj G1 G2) : HoPullbackObj G2 G1 :=
        ⟨Z.x2, Z.x1, Z.x3, Z.v, Z.u⟩
      let p' : HoPullbackHom (swap (hoPushoutToPullback qa1.adj qa2.adj X))
          (swap (hoPushoutToPullback qa1.adj qa2.adj Y)) :=
        ⟨p.f2, p.f1, p.f3, p.comm_v, p.comm_u⟩
      have w := (project qa2 qa1 he ⟨hx2,hx1⟩ ⟨hy2,hy1⟩ ⟨lx.2,lx.1⟩ ⟨ly.2,ly.1⟩ p').mpr h
      exact ⟨w.2.1,w.1,w.2.2⟩
    · intro x hx
      let z := H3.Q (G2.obj x)
      let y := H1.R (F1.obj z)
      refine ⟨⟨y, x, z, H1.r_map _, (qa2.adj.homEquiv _ _).symm (H3.q_map _)⟩, rfl,
        H1.r_fib _, hx, H3.q_cof _, H1.r_weq _, ?_, ?_⟩
      · exact (he (H3.q_cof _) (H1.r_fib _) _).mp (H1.r_weq _)
      · change H3.W (qa2.adj.homEquiv z x ((qa2.adj.homEquiv z x).symm (H3.q_map _)))
        simpa using H3.q_weq (G2.obj x)
  · refine ⟨qaIso, fun _ _ _ => Iff.rfl, ⟨false,false,(),(),()⟩,
      ⟨false,true,(),(),()⟩, ⟨(),(),(),rfl,rfl⟩, rfl, by exact Bool.noConfusion, ⟨trivial,trivial⟩,
      ⟨trivial,trivial⟩, ⟨rfl,trivial,trivial⟩⟩
  · refine ⟨qaId, fun _ _ _ => Iff.rfl, ⟨false,false,false,(),()⟩,
      ⟨false,true,false,(),()⟩, ⟨(),(),(),rfl,rfl⟩,
      ⟨trivial,trivial⟩, ⟨trivial,trivial⟩, rfl, ?_⟩
    exact fun h => Bool.noConfusion h.2.1
  · refine ⟨qaArrow, ?_, ⟨(),false,(),(),()⟩, ⟨(),true,(),(),()⟩,
      ⟨(),(),(),rfl,rfl⟩, ⟨trivial,trivial⟩, ⟨trivial,trivial⟩,
      ⟨trivial,trivial⟩, ⟨trivial,trivial⟩, trivial, ?_⟩
    · intro h
      have hh := h (x := ()) (y := true) trivial trivial ()
      exact Bool.noConfusion (hh.mpr trivial)
    · exact fun h => Bool.noConfusion h.2.1
