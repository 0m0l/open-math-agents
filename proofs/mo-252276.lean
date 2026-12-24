import OMAStatements.S_mo_252276

open OMA.S_mo_252276

namespace OMA.P_mo_252276

theorem add_neg_self' (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg x

theorem eq_of_sub (A : AbGroup) {x y : A.Carrier} (h : A.add x (A.neg y) = A.zero) : x = y := by
  have e : x = A.add (A.add x (A.neg y)) y := by
    rw [A.add_assoc, A.add_left_neg, A.add_zero]
  rw [e, h, A.zero_add]

theorem neg_zero' (A : AbGroup) : A.neg A.zero = A.zero := by
  have := A.add_left_neg A.zero
  rw [A.add_zero] at this
  exact this

theorem map_sub' {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.fn (A.add x (A.neg y)) = B.add (f.fn x) (B.neg (f.fn y)) := by
  rw [f.map_add, f.map_neg]

theorem inj_of_ker {A B : AbGroup} (f : AbHom A B) (h : ∀ x, f.fn x = B.zero → x = A.zero) :
    IsInjective f := by
  intro x y hxy
  apply eq_of_sub A
  apply h
  rw [map_sub', hxy, add_neg_self']

theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (φ1 : AbHom A1 B1) (φ2 : AbHom A2 B2) (φ3 : AbHom A3 B3)
    (φ4 : AbHom A4 B4) (φ5 : AbHom A5 B5)
    (e1 : ExactAt f1 f2) (e2 : ExactAt f2 f3) (e3 : ExactAt f3 f4)
    (k1 : ExactAt g1 g2) (k2 : ExactAt g2 g3) (k3 : ExactAt g3 g4)
    (c1 : ∀ x, φ2.fn (f1.fn x) = g1.fn (φ1.fn x))
    (c2 : ∀ x, φ3.fn (f2.fn x) = g2.fn (φ2.fn x))
    (c3 : ∀ x, φ4.fn (f3.fn x) = g3.fn (φ3.fn x))
    (c4 : ∀ x, φ5.fn (f4.fn x) = g4.fn (φ4.fn x))
    (s1 : IsSurjective φ1) (i2 : IsIso φ2) (i4 : IsIso φ4) (j5 : IsInjective φ5) :
    IsIso φ3 := by
  constructor
  · apply inj_of_ker
    intro x hx
    have h4 : f3.fn x = A4.zero := i4.1 _ _ (by rw [c3, hx, g3.map_zero, φ4.map_zero])
    obtain ⟨a2, ha2⟩ := (e2 x).1 h4
    have hg : g2.fn (φ2.fn a2) = B3.zero := by rw [← c2, ha2, hx]
    obtain ⟨b1, hb1⟩ := (k1 _).1 hg
    obtain ⟨a1, ha1⟩ := s1 b1
    have h12 : f1.fn a1 = a2 := i2.1 _ _ (by rw [c1, ha1, hb1])
    rw [← ha2]
    exact (e1 a2).2 ⟨a1, h12⟩
  · intro y
    obtain ⟨a4, ha4⟩ := i4.2 (g3.fn y)
    have h5 : f4.fn a4 = A5.zero := j5 _ _ (by
      rw [c4, ha4, φ5.map_zero]; exact (k3 (g3.fn y)).2 ⟨y, rfl⟩)
    obtain ⟨a3, ha3⟩ := (e3 a4).1 h5
    have hg : g3.fn (B3.add y (B3.neg (φ3.fn a3))) = B4.zero := by
      rw [map_sub', ← c3, ha3, ha4, add_neg_self']
    obtain ⟨b2, hb2⟩ := (k2 _).1 hg
    obtain ⟨a2, ha2⟩ := i2.2 b2
    refine ⟨A3.add a3 (f2.fn a2), ?_⟩
    rw [φ3.map_add, c2, ha2, hb2, B3.add_comm y, ← B3.add_assoc, add_neg_self', B3.zero_add]

theorem part2 (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (hτ : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n) := by
  intro X
  induction X with
  | empty =>
    intro n
    refine ⟨fun x y _ => by rw [E.empty_zero n x, E.empty_zero n y], fun y => ⟨(E.H _ n).zero, ?_⟩⟩
    rw [(τ.atObj _ n).map_zero, F.empty_zero n y]
  | attachCell X d K ih =>
    intro n
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    exact five (E.bdry X d K m) (E.incl X d K (m-1)) (E.quot X d K (m-1)) (E.bdry X d K (m-1))
      (F.bdry X d K m) (F.incl X d K (m-1)) (F.quot X d K (m-1)) (F.bdry X d K (m-1))
      (τ.atOrbit K (m - d)) (τ.atObj X (m-1)) (τ.atObj (ProperFinGCW.attachCell X d K) (m-1))
      (τ.atOrbit K (m - 1 - d)) (τ.atObj X (m-1-1))
      (E.exact_at_base X d K m) (E.exact_at_attach X d K (m-1)) (E.exact_at_orbit X d K (m-1))
      (F.exact_at_base X d K m) (F.exact_at_attach X d K (m-1)) (F.exact_at_orbit X d K (m-1))
      (τ.comm_bdry X d K m) (τ.comm_incl X d K (m-1)) (τ.comm_quot X d K (m-1))
      (τ.comm_bdry X d K (m-1)) (hτ K _).2 (ih _) (hτ K _) (ih _).1

theorem castIso {A A' B B' : AbGroup} (hA : A = A') (hB : B = B') (f : AbHom A B)
    (g : AbHom A' B') (h : ∀ x, (hB ▸ f.fn x : B'.Carrier) = g.fn (hA ▸ x)) (hg : IsIso g) :
    IsIso f := by
  subst hA; subst hB
  have h' : ∀ x, f.fn x = g.fn x := h
  exact ⟨fun x y hxy => hg.1 x y (by rw [← h' x, ← h' y, hxy]),
    fun y => let ⟨x, hx⟩ := hg.2 y; ⟨x, by rw [h' x, hx]⟩⟩

theorem colimEqv {D : DirectedIndex} (S : DirectSystem D) : Equivalence (ColimRel S) := by
  constructor
  · intro p; exact ⟨p.1, D.le_refl _, D.le_refl _, rfl⟩
  · intro p q ⟨k, h1, h2, e⟩; exact ⟨k, h2, h1, e.symm⟩
  · intro p q r ⟨k1, h1, h2, e1⟩ ⟨k2, h3, h4, e2⟩
    refine ⟨D.join k1 k2, D.le_trans h1 (D.le_join_left k1 k2),
      D.le_trans h4 (D.le_join_right k1 k2), ?_⟩
    rw [← S.map_comp h1 (D.le_join_left k1 k2), e1, S.map_comp h2 (D.le_join_left k1 k2),
      ← S.map_comp h4 (D.le_join_right k1 k2), ← e2, S.map_comp h3 (D.le_join_right k1 k2)]

theorem part3 (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (D : DirectedIndex) (n : Int) (sys : ProperGCWColimData τ D n)
    (hτ : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    (∀ x y, colimMapFn sys.mor x = colimMapFn sys.mor y → x = y) ∧
      (∀ y, ∃ x, colimMapFn sys.mor x = y) := by
  have hiso : ∀ i, IsIso (sys.mor.atIdx i) := fun i =>
    castIso (sys.objE i) (sys.objF i) _ _ (sys.mor_eq i) (part2 G E F τ hτ _ n)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    induction x using Quot.ind with
    | mk p =>
    induction y using Quot.ind with
    | mk q =>
    have h : ColimRel sys.sysF ⟨p.1, (sys.mor.atIdx p.1).fn p.2⟩
        ⟨q.1, (sys.mor.atIdx q.1).fn q.2⟩ :=
      Quotient.exact (s := ⟨ColimRel sys.sysF, colimEqv sys.sysF⟩) hxy
    obtain ⟨k, hik, hjk, e⟩ := h
    rw [← sys.mor.comm, ← sys.mor.comm] at e
    exact Quot.sound ⟨k, hik, hjk, (hiso k).1 _ _ e⟩
  · intro y
    induction y using Quot.ind with
    | mk q =>
    obtain ⟨x, hx⟩ := (hiso q.1).2 q.2
    refine ⟨Quot.mk _ ⟨q.1, x⟩, ?_⟩
    show Quot.mk (ColimRel sys.sysF) ⟨q.1, (sys.mor.atIdx q.1).fn x⟩ = _
    rw [hx]

theorem part4b (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (hX : ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n)) :
    ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k) := by
  intro K k
  obtain ⟨n, rfl⟩ : ∃ n : Int, k = n - ((0 : Nat) : Int) := ⟨k, by omega⟩
  have qsurj : ∀ T : EquivHomologyTheory G, IsSurjective (T.quot ProperFinGCW.empty 0 K n) :=
    fun T c => (T.exact_at_orbit ProperFinGCW.empty 0 K n c).1 (T.empty_zero _ _)
  have qinj : ∀ T : EquivHomologyTheory G, IsInjective (T.quot ProperFinGCW.empty 0 K n) := by
    intro T
    apply inj_of_ker
    intro x hx
    obtain ⟨a, rfl⟩ := (T.exact_at_attach ProperFinGCW.empty 0 K n x).1 hx
    rw [T.empty_zero n a, (T.incl _ _ _ _).map_zero]
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := qsurj E a
    obtain ⟨y, rfl⟩ := qsurj E b
    rw [τ.comm_quot, τ.comm_quot] at hab
    have h1 := qinj F _ _ hab
    have h2 := (hX _ n).1 _ _ h1
    rw [h2]
  · intro c
    obtain ⟨z, rfl⟩ := qsurj F c
    obtain ⟨x, rfl⟩ := (hX _ n).2 z
    exact ⟨(E.quot _ 0 K n).fn x, τ.comm_quot _ 0 K n x⟩

def unitAb : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add x := by cases x; rfl
  add_zero x := by cases x; rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

def prodAb (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add x := Prod.ext (A.zero_add _) (B.zero_add _)
  add_zero x := Prod.ext (A.add_zero _) (B.add_zero _)
  add_left_neg x := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm x y := Prod.ext (A.add_comm _ _) (B.add_comm _ _)

def baseAb (K : FinSubgroup z2Group) : AbGroup :=
  match K.elems with
  | [_, _] => intProdAbGroup
  | _ => intAbGroup

def orb (K : FinSubgroup z2Group) (k : Int) : AbGroup :=
  match k with
  | Int.ofNat 0 => baseAb K
  | _ => unitAb

def HE {G : DiscGroup} (O : FinSubgroup G → Int → AbGroup) : ProperFinGCW G → Int → AbGroup
  | ProperFinGCW.empty, _ => unitAb
  | ProperFinGCW.attachCell X d K, n => prodAb (HE O X n) (O K (n - (d : Int)))

def zeroHom (A B : AbGroup) : AbHom A B where
  fn _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add _).symm
  map_neg _ := (neg_zero' B).symm

def theoryE {G : DiscGroup} (O : FinSubgroup G → Int → AbGroup) : EquivHomologyTheory G where
  H := HE O
  orbitH := O
  empty_zero _ x := by cases x; rfl
  incl X d K n :=
    { fn := fun x => ((x, (O K (n - (d : Int))).zero) : (prodAb (HE O X n) (O K (n - (d : Int)))).Carrier)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl ((O K _).zero_add _).symm
      map_neg := fun _ => Prod.ext rfl (neg_zero' _).symm }
  quot X d K n :=
    { fn := fun (p : (prodAb (HE O X n) (O K (n - (d : Int)))).Carrier) => p.2
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  bdry X d K n := zeroHom _ _
  exact_at_attach X d K n b := by
    constructor
    · intro h; exact ⟨b.1, Prod.ext rfl h.symm⟩
    · rintro ⟨a, rfl⟩; rfl
  exact_at_orbit X d K n c := ⟨fun _ => ⟨((HE O X n).zero, c), rfl⟩, fun _ => rfl⟩
  exact_at_base X d K n b := by
    constructor
    · intro h; exact ⟨(O K _).zero, (congrArg Prod.fst h).symm⟩
    · rintro ⟨a, ha⟩; subst ha; rfl

def idHom (A : AbGroup) : AbHom A A where
  fn x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

theorem idHom_iso (A : AbGroup) : IsIso (idHom A) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

def idTrans {G : DiscGroup} (E : EquivHomologyTheory G) : HomologyNatTrans E E where
  atObj X n := idHom _
  atOrbit K k := idHom _
  comm_incl _ _ _ _ _ := rfl
  comm_quot _ _ _ _ _ := rfl
  comm_bdry _ _ _ _ _ := rfl

def zeroTrans {G : DiscGroup} (E : EquivHomologyTheory G) : HomologyNatTrans E E where
  atObj X n := zeroHom _ _
  atOrbit K k := zeroHom _ _
  comm_incl _ _ _ _ _ := ((E.incl _ _ _ _).map_zero).symm
  comm_quot _ _ _ _ _ := ((E.quot _ _ _ _).map_zero).symm
  comm_bdry _ _ _ _ _ := ((E.bdry _ _ _ _).map_zero).symm

end OMA.P_mo_252276

open OMA.P_mo_252276 in
theorem OMA.solution : type_of% @OMA.S_mo_252276.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact @five
  · exact fun G E F τ h => part2 G E F τ h
  · exact fun G E F τ D n sys h => part3 G E F τ D n sys h
  · refine ⟨theoryE orb, theoryE orb, idTrans _, ⟨idHom intAbGroup, idHom_iso _⟩,
      ⟨idHom intProdAbGroup, idHom_iso _⟩, ?_, fun _ _ => idHom_iso _, ⟨zeroTrans _, ?_⟩⟩
    · intro x; cases x; rfl
    · intro h
      have h1 := h.1 (((), ((1 : Int), (0 : Int))) : Unit × (Int × Int))
        (((), ((0 : Int), (0 : Int))) : Unit × (Int × Int)) rfl
      have h2 := congrArg (fun p : Unit × (Int × Int) => p.2.1) h1
      exact absurd h2 (by decide)
  · exact fun G E F τ h => part4b G E F τ h
