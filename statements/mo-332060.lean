import Mathlib.Init

namespace OMA.S_mo_332060

/-- A commutative group, modeling sections of an abelian scheme `A`, the multiplicative
group `G_m`, or a sheaf of abelian groups. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  add_neg : ∀ x : Carrier, add x (neg x) = zero

/-- A homomorphism of commutative groups. -/
structure AbHom (A B : AbGrp) where
  fn : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, fn (A.add x y) = B.add (fn x) (fn y)

/-- The zero group homomorphism. -/
def AbHom.zero (A B : AbGrp) : AbHom A B where
  fn _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

/-- Injectivity of a group homomorphism. -/
def IsInj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ x y : A.Carrier, f.fn x = f.fn y → x = y

/-- Surjectivity of a group homomorphism. -/
def IsSurj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ b : B.Carrier, ∃ a : A.Carrier, f.fn a = b

/-- Exactness of `A --f--> B --g--> C` at `B`: `im(f) = ker(g)`. -/
def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.Carrier, g.fn b = C.zero ↔ ∃ a : A.Carrier, f.fn a = b

/-- Injectivity of an object `I` in `AbGrp`: homomorphisms out of a subgroup extend. -/
def IsInjectiveObj (I : AbGrp) : Prop :=
  ∀ (X Y : AbGrp) (i : AbHom X Y), IsInj i →
    ∀ (f : AbHom X I), ∃ g : AbHom Y I, ∀ x : X.Carrier, g.fn (i.fn x) = f.fn x

/-- A Yoneda 1-extension `0 → G --i--> E --p--> A → 0` of `A` by `G`. -/
structure AbExt (A G : AbGrp) where
  E : AbGrp
  i : AbHom G E
  p : AbHom E A
  i_inj : IsInj i
  p_surj : IsSurj p
  exact : IsExactAt i p

/-- A morphism of extensions `e1 → e2` fixing `G` and `A`. -/
structure ExtHom {A G : AbGrp} (e1 e2 : AbExt A G) where
  hom : AbHom e1.E e2.E
  comm_i : ∀ g : G.Carrier, hom.fn (e1.i.fn g) = e2.i.fn g
  comm_p : ∀ x : e1.E.Carrier, e2.p.fn (hom.fn x) = e1.p.fn x

/-- Equivalence of two extensions `0 → G → E → A → 0`. -/
def ExtEquiv (A G : AbGrp) (e1 e2 : AbExt A G) : Prop :=
  Nonempty (ExtHom e1 e2)

/-- The Yoneda group `Ext^1(A, G)` of equivalence classes of extensions of `A` by `G`. -/
def Ext1 (A G : AbGrp) : Type 1 :=
  Quot (ExtEquiv A G)

/-- The trivial split extension `0 → G → G × A → A → 0`. -/
def splitExt (A G : AbGrp) : AbExt A G where
  E := {
    Carrier := G.Carrier × A.Carrier
    zero := (G.zero, A.zero)
    add := fun x y => (G.add x.1 y.1, A.add x.2 y.2)
    neg := fun x => (G.neg x.1, A.neg x.2)
    add_assoc := fun x y z => Prod.ext (G.add_assoc x.1 y.1 z.1) (A.add_assoc x.2 y.2 z.2)
    add_comm := fun x y => Prod.ext (G.add_comm x.1 y.1) (A.add_comm x.2 y.2)
    zero_add := fun x => Prod.ext (G.zero_add x.1) (A.zero_add x.2)
    add_neg := fun x => Prod.ext (G.add_neg x.1) (A.add_neg x.2)
  }
  i := {
    fn := fun g => (g, A.zero)
    map_add := fun _ _ => Prod.ext rfl (A.zero_add A.zero).symm
  }
  p := {
    fn := fun x => x.2
    map_add := fun _ _ => rfl
  }
  i_inj := fun _ _ h => congrArg Prod.fst h
  p_surj := fun a => ⟨(G.zero, a), rfl⟩
  exact := fun x => ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨_, hg⟩ => (congrArg Prod.snd hg).symm⟩

/-- The anti-diagonal relation on the fiber product `E1 ×_A E2` defining the Baer sum. -/
def BaerRel {A G : AbGrp} (e1 e2 : AbExt A G)
    (q1 q2 : { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }) : Prop :=
  ∃ g : G.Carrier,
    q2.val.1 = e1.E.add q1.val.1 (e1.i.fn g) ∧
    q2.val.2 = e2.E.add q1.val.2 (e2.E.neg (e2.i.fn g))

/-- An injective resolution prefix `0 → G --eps--> I0 --d0--> I1 --d1--> I2` with `I0` injective. -/
structure InjResPrefix (G : AbGrp) where
  I0 : AbGrp
  I1 : AbGrp
  I2 : AbGrp
  eps : AbHom G I0
  d0 : AbHom I0 I1
  d1 : AbHom I1 I2
  eps_inj : IsInj eps
  exact0 : IsExactAt eps d0
  exact1 : IsExactAt d0 d1
  I0_inj : IsInjectiveObj I0

/-- 1-cocycles in `Hom(A, I1)` for an injective resolution prefix of `G`. -/
def DerZ1 (A : AbGrp) {G : AbGrp} (res : InjResPrefix G) : Type :=
  { f : AbHom A res.I1 // ∀ a : A.Carrier, res.d1.fn (f.fn a) = res.I2.zero }

/-- Coboundary equivalence on 1-cocycles: `f1 - f2 ∈ im(d0_*)`. -/
def DerB1Rel (A : AbGrp) {G : AbGrp} (res : InjResPrefix G)
    (f1 f2 : DerZ1 A res) : Prop :=
  ∃ h : AbHom A res.I0, ∀ a : A.Carrier,
    res.I1.add (f1.val.fn a) (res.I1.neg (f2.val.fn a)) = res.d0.fn (h.fn a)

/-- First right derived functor `R^1 Hom(A, G) = ker(d1_*) / im(d0_*)`. -/
def R1Hom (A : AbGrp) {G : AbGrp} (res : InjResPrefix G) : Type :=
  Quot (DerB1Rel A res)

/-- Zero element of `R^1 Hom(A, G)`. -/
def r1Zero (A : AbGrp) {G : AbGrp} (res : InjResPrefix G) : R1Hom A res :=
  Quot.mk _ ⟨AbHom.zero A res.I1, fun _ => by
    have h := res.d1.map_add res.I1.zero res.I1.zero
    rw [res.I1.zero_add] at h
    have h1 := congrArg (res.I2.add (res.I2.neg (res.d1.fn res.I1.zero))) h
    rw [res.I2.add_comm (res.I2.neg _) (res.d1.fn res.I1.zero), res.I2.add_neg] at h1
    rw [← res.I2.add_assoc, res.I2.add_comm (res.I2.neg _) (res.d1.fn res.I1.zero),
        res.I2.add_neg, res.I2.zero_add] at h1
    exact h1.symm⟩

/-- The fiber-product commutative group `{(x, a) ∈ I0 × A | d0(x) = f(a)}`. -/
def pullbackGrp {A G : AbGrp} (res : InjResPrefix G) (f : DerZ1 A res) : AbGrp :=
  have hz0 : res.d0.fn res.I0.zero = res.I1.zero := by
    have h := res.d0.map_add res.I0.zero res.I0.zero
    rw [res.I0.zero_add] at h
    have h1 := congrArg (res.I1.add (res.I1.neg (res.d0.fn res.I0.zero))) h
    rw [res.I1.add_comm (res.I1.neg _) (res.d0.fn res.I0.zero), res.I1.add_neg] at h1
    rw [← res.I1.add_assoc, res.I1.add_comm (res.I1.neg _) (res.d0.fn res.I0.zero),
        res.I1.add_neg, res.I1.zero_add] at h1
    exact h1.symm
  have hzf : f.val.fn A.zero = res.I1.zero := by
    have h := f.val.map_add A.zero A.zero
    rw [A.zero_add] at h
    have h1 := congrArg (res.I1.add (res.I1.neg (f.val.fn A.zero))) h
    rw [res.I1.add_comm (res.I1.neg _) (f.val.fn A.zero), res.I1.add_neg] at h1
    rw [← res.I1.add_assoc, res.I1.add_comm (res.I1.neg _) (f.val.fn A.zero),
        res.I1.add_neg, res.I1.zero_add] at h1
    exact h1.symm
  {
    Carrier := { q : res.I0.Carrier × A.Carrier // res.d0.fn q.1 = f.val.fn q.2 }
    zero := ⟨(res.I0.zero, A.zero), Eq.trans hz0 hzf.symm⟩
    add := fun x y => ⟨(res.I0.add x.val.1 y.val.1, A.add x.val.2 y.val.2), by
      rw [res.d0.map_add, f.val.map_add, x.property, y.property]⟩
    neg := fun x => ⟨(res.I0.neg x.val.1, A.neg x.val.2), by
      have hn0 : res.d0.fn (res.I0.neg x.val.1) = res.I1.neg (res.d0.fn x.val.1) := by
        have hsum : res.I1.add (res.d0.fn x.val.1) (res.d0.fn (res.I0.neg x.val.1)) = res.I1.zero := by
          rw [← res.d0.map_add, res.I0.add_neg, hz0]
        have h1 := congrArg (res.I1.add (res.I1.neg (res.d0.fn x.val.1))) hsum
        rw [← res.I1.add_assoc, res.I1.add_comm (res.I1.neg _) (res.d0.fn x.val.1),
            res.I1.add_neg, res.I1.zero_add, res.I1.add_comm, res.I1.zero_add] at h1
        exact h1
      have hnf : f.val.fn (A.neg x.val.2) = res.I1.neg (f.val.fn x.val.2) := by
        have hsum : res.I1.add (f.val.fn x.val.2) (f.val.fn (A.neg x.val.2)) = res.I1.zero := by
          rw [← f.val.map_add, A.add_neg, hzf]
        have h1 := congrArg (res.I1.add (res.I1.neg (f.val.fn x.val.2))) hsum
        rw [← res.I1.add_assoc, res.I1.add_comm (res.I1.neg _) (f.val.fn x.val.2),
            res.I1.add_neg, res.I1.zero_add, res.I1.add_comm, res.I1.zero_add] at h1
        exact h1
      rw [hn0, hnf, x.property]⟩
    add_assoc := fun x y z => Subtype.ext (Prod.ext (res.I0.add_assoc _ _ _) (A.add_assoc _ _ _))
    add_comm := fun x y => Subtype.ext (Prod.ext (res.I0.add_comm _ _) (A.add_comm _ _))
    zero_add := fun x => Subtype.ext (Prod.ext (res.I0.zero_add _) (A.zero_add _))
    add_neg := fun x => Subtype.ext (Prod.ext (res.I0.add_neg _) (A.add_neg _))
  }

/-- Pullback extension `0 → G → E_f → A → 0` associated to a 1-cocycle `f ∈ ker(d1_*)`. -/
def pullbackExt {A G : AbGrp} (res : InjResPrefix G) (f : DerZ1 A res) : AbExt A G :=
  have hzf : f.val.fn A.zero = res.I1.zero := by
    have h := f.val.map_add A.zero A.zero
    rw [A.zero_add] at h
    have h1 := congrArg (res.I1.add (res.I1.neg (f.val.fn A.zero))) h
    rw [res.I1.add_comm (res.I1.neg _) (f.val.fn A.zero), res.I1.add_neg] at h1
    rw [← res.I1.add_assoc, res.I1.add_comm (res.I1.neg _) (f.val.fn A.zero),
        res.I1.add_neg, res.I1.zero_add] at h1
    exact h1.symm
  {
    E := pullbackGrp res f
    i := {
      fn := fun g => ⟨(res.eps.fn g, A.zero),
        Eq.trans ((res.exact0 (res.eps.fn g)).mpr ⟨g, rfl⟩) hzf.symm⟩
      map_add := fun g1 g2 => Subtype.ext (Prod.ext (res.eps.map_add g1 g2) (A.zero_add A.zero).symm)
    }
    p := {
      fn := fun x => x.val.2
      map_add := fun _ _ => rfl
    }
    i_inj := fun g1 g2 h => res.eps_inj g1 g2 (congrArg (fun q => q.val.1) h)
    p_surj := fun a => by
      obtain ⟨x0, hx0⟩ := (res.exact1 (f.val.fn a)).mp (f.property a)
      exact ⟨⟨(x0, a), hx0⟩, rfl⟩
    exact := fun x => by
      constructor
      · intro hx
        change x.val.2 = A.zero at hx
        have hd0 : res.d0.fn x.val.1 = res.I1.zero := by
          rw [x.property, hx, hzf]
        obtain ⟨g, hg⟩ := (res.exact0 x.val.1).mp hd0
        exact ⟨g, Subtype.ext (Prod.ext hg hx.symm)⟩
      · rintro ⟨g, hg⟩
        exact (congrArg (fun q => q.val.2) hg).symm
  }

/-- Rosenlicht rigidity data for an abelian scheme `A` and `G = G_m`: regular maps
`A^n → G` (`n = 1, 2, 3`) sending `0 ↦ 0_G` are identically zero. -/
structure RigiditySystem (A G : AbGrp) where
  IsReg1 : (A.Carrier → G.Carrier) → Prop
  IsReg2 : (A.Carrier → A.Carrier → G.Carrier) → Prop
  IsReg3 : (A.Carrier → A.Carrier → A.Carrier → G.Carrier) → Prop
  reg1_zero : IsReg1 (fun _ => G.zero)
  reg2_zero : IsReg2 (fun _ _ => G.zero)
  reg3_zero : IsReg3 (fun _ _ _ => G.zero)
  rigid1 : ∀ f, IsReg1 f → f A.zero = G.zero → ∀ a, f a = G.zero
  rigid2 : ∀ f, IsReg2 f → f A.zero A.zero = G.zero → ∀ a b, f a b = G.zero
  rigid3 : ∀ f, IsReg3 f → f A.zero A.zero A.zero = G.zero → ∀ a b c, f a b c = G.zero

/-- A rigidified `G`-torsor over `A` equipped with a regular `G`-biequivariant
Theorem-of-the-Square map `mul : P × P → P` (modeling an element of `Pic^0_{A/S}`).
Associativity, commutativity, unitality, and inverses of `mul` are NOT assumed:
they are derived from `RigiditySystem`. -/
structure PicZeroObj {A G : AbGrp} (R : RigiditySystem A G) where
  Carrier : Type
  proj : Carrier → A.Carrier
  act : G.Carrier → Carrier → Carrier
  rig : Carrier
  proj_rig : proj rig = A.zero
  proj_act : ∀ g x, proj (act g x) = proj x
  act_zero : ∀ x, act G.zero x = x
  act_add : ∀ g h x, act (G.add g h) x = act g (act h x)
  proj_surj : ∀ a, ∃ x, proj x = a
  act_free : ∀ g x, act g x = x → g = G.zero
  act_trans : ∀ x y, proj x = proj y → ∃ g, act g x = y
  mul : Carrier → Carrier → Carrier
  proj_mul : ∀ x y, proj (mul x y) = A.add (proj x) (proj y)
  mul_rig : mul rig rig = rig
  mul_act_left : ∀ g x y, mul (act g x) y = act g (mul x y)
  mul_act_right : ∀ g x y, mul x (act g y) = act g (mul x y)
  reg_unit_left : ∃ u : A.Carrier → G.Carrier, R.IsReg1 u ∧
    ∀ x, mul rig x = act (u (proj x)) x
  reg_unit_right : ∃ u : A.Carrier → G.Carrier, R.IsReg1 u ∧
    ∀ x, mul x rig = act (u (proj x)) x
  reg_comm : ∃ c : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 c ∧
    ∀ x y, mul x y = act (c (proj x) (proj y)) (mul y x)
  reg_assoc : ∃ α : A.Carrier → A.Carrier → A.Carrier → G.Carrier, R.IsReg3 α ∧
    ∀ x y z, mul (mul x y) z = act (α (proj x) (proj y) (proj z)) (mul x (mul y z))

/-- A regular isomorphism of rigidified `G`-torsors over `A` (NOT assumed to preserve `mul`). -/
structure PicZeroIso {A G : AbGrp} {R : RigiditySystem A G}
    (P1 P2 : PicZeroObj R) where
  fn : P1.Carrier → P2.Carrier
  proj_eq : ∀ x, P2.proj (fn x) = P1.proj x
  act_eq : ∀ g x, fn (P1.act g x) = P2.act g (fn x)
  rig_eq : fn P1.rig = P2.rig
  reg_mul_diff : ∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
    ∀ x y, fn (P1.mul x y) = P2.act (δ (P1.proj x) (P1.proj y)) (P2.mul (fn x) (fn y))

/-- Equivalence of objects in `Pic^0_{A/S}`: isomorphism of rigidified `G`-torsors. -/
def PicZeroEquiv {A G : AbGrp} (R : RigiditySystem A G)
    (P1 P2 : PicZeroObj R) : Prop :=
  Nonempty (PicZeroIso P1 P2)

/-- The relative Picard group `Pic^0(A, G)` of isomorphism classes of rigidified
`G`-torsors over `A` satisfying the Theorem of the Square. -/
def PicZero {A G : AbGrp} (R : RigiditySystem A G) : Type 1 :=
  Quot (PicZeroEquiv R)

/-- Main theorem for MO-332060 (Barsotti-Weil formula `A^v = Pic^0_{A/S} ≅ Ext^1(A, G_m)`):
1. Short Five Lemma and Baer sum abelian group structure on Yoneda `Ext^1(A, G)`, with
   explicit Baer-sum quotient carrier `Quot (BaerRel e1 e2)` and identity `splitExt A G`.
2. Right derived functor identification: for any injective resolution prefix
   `0 → G → I0 → I1 → I2`, the pullback map `R^1 Hom(A, G) → Ext^1(A, G)` is a
   bijective abelian group homomorphism.
3. Barsotti-Weil theorem: under Rosenlicht rigidity `R : RigiditySystem A G`,
   (a) the Theorem-of-the-Square multiplication `mul` on a rigidified `G`-torsor `P` is
       unique and automatically equips `P` with a commutative group law fitting into an
       extension `0 → G → P → A → 0`, and any rigidified torsor isomorphism automatically
       preserves `mul`;
   (b) `PicZero R` carries an abelian group structure (tensor/contracted product of
       rigidified `G`-torsors) and admits a canonical bijective group homomorphism
       `Phi : PicZero R → Ext1 A G` (Barsotti-Weil isomorphism).
4. Concrete nontrivial realization: there exist `A G : AbGrp` and `R : RigiditySystem A G`
   with `Hom(A, G) = 0` yet `PicZero R ≅ Ext1 A G` contains a nonzero element of order 2. -/
theorem main :
    (∀ (A G : AbGrp),
      (∀ (e1 e2 : AbExt A G) (φ : ExtHom e1 e2), IsInj φ.hom ∧ IsSurj φ.hom) ∧
      (∃ (addE : Ext1 A G → Ext1 A G → Ext1 A G) (negE : Ext1 A G → Ext1 A G),
        (∀ e1 e2 : AbExt A G,
          ∃ e12 : AbExt A G,
            e12.E.Carrier = Quot (BaerRel e1 e2) ∧
            addE (Quot.mk _ e1) (Quot.mk _ e2) = Quot.mk _ e12) ∧
        (∀ x y z : Ext1 A G, addE (addE x y) z = addE x (addE y z)) ∧
        (∀ x y : Ext1 A G, addE x y = addE y x) ∧
        (∀ x : Ext1 A G, addE (Quot.mk _ (splitExt A G)) x = x) ∧
        (∀ x : Ext1 A G, addE x (negE x) = Quot.mk _ (splitExt A G)) ∧
        (∀ (res : InjResPrefix G),
          ∃ (addR : R1Hom A res → R1Hom A res → R1Hom A res)
            (Psi : R1Hom A res → Ext1 A G),
            (∀ f : DerZ1 A res, Psi (Quot.mk _ f) = Quot.mk _ (pullbackExt res f)) ∧
            Psi (r1Zero A res) = Quot.mk _ (splitExt A G) ∧
            (∀ x y : R1Hom A res, Psi (addR x y) = addE (Psi x) (Psi y)) ∧
            (∀ x y : R1Hom A res, Psi x = Psi y → x = y) ∧
            (∀ e : Ext1 A G, ∃ x : R1Hom A res, Psi x = e)) ∧
        (∀ (R : RigiditySystem A G),
          (∀ (P : PicZeroObj R),
            (∀ x, P.mul P.rig x = x) ∧
            (∀ x, P.mul x P.rig = x) ∧
            (∀ x y, P.mul x y = P.mul y x) ∧
            (∀ x y z, P.mul (P.mul x y) z = P.mul x (P.mul y z)) ∧
            (∀ x, ∃ y, P.mul x y = P.rig) ∧
            (∀ (mul' : P.Carrier → P.Carrier → P.Carrier),
              (∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
                ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y)) →
              mul' P.rig P.rig = P.rig →
              ∀ x y, mul' x y = P.mul x y)) ∧
          (∀ (P1 P2 : PicZeroObj R) (φ : PicZeroIso P1 P2),
            ∀ x y, φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y)) ∧
          (∃ (addP : PicZero R → PicZero R → PicZero R)
             (zeroP : PicZero R)
             (negP : PicZero R → PicZero R)
             (Phi : PicZero R → Ext1 A G),
            (∀ x y z : PicZero R, addP (addP x y) z = addP x (addP y z)) ∧
            (∀ x y : PicZero R, addP x y = addP y x) ∧
            (∀ x : PicZero R, addP zeroP x = x) ∧
            (∀ x : PicZero R, addP x (negP x) = zeroP) ∧
            Phi zeroP = Quot.mk _ (splitExt A G) ∧
            (∀ x y : PicZero R, Phi (addP x y) = addE (Phi x) (Phi y)) ∧
            (∀ x y : PicZero R, Phi x = Phi y → x = y) ∧
            (∀ e : Ext1 A G, ∃ x : PicZero R, Phi x = e)))))
    ∧
    (∃ (A G : AbGrp) (R : RigiditySystem A G),
      (∀ f : AbHom A G, ∀ a : A.Carrier, f.fn a = G.zero) ∧
      (∃ (e : AbExt A G) (P : PicZeroObj R),
        ¬ ExtEquiv A G e (splitExt A G) ∧
        (∃ (e2 : AbExt A G),
          e2.E.Carrier = Quot (BaerRel e e) ∧
          ExtEquiv A G e2 (splitExt A G)) ∧
        (∃ (eP : AbExt A G),
          eP.E.Carrier = P.Carrier ∧
          ExtEquiv A G eP e))) := by
  sorry

end OMA.S_mo_332060
