import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_396141

/-!
# MathOverflow 396141: Distinguished triangle and hypercohomology

Let $G$ be a group and $d : A \to B$ a homomorphism of $G$-modules, viewed as a
two-term cochain complex (1-motive) $[A \xrightarrow{d} B]$ concentrated in
cohomological degrees $-1$ and $0$.

We formalize the two questions of MathOverflow 396141:
1. Why $A[0] \xrightarrow{d} B[0] \to [A \xrightarrow{d} B] \to A[1]$ is a
   distinguished triangle even though it is not an exact sequence of complexes:
   it fits into a degreewise short exact sequence
   $0 \to B[0] \to [A \xrightarrow{d} B] \to A[1] \to 0$ and is isomorphic to
   the standard mapping cone triangle of $d[0] : A[0] \to B[0]$.
2. Why $H^1(G, B) = 0$ (which holds for permutation modules over torsion/finite
   groups by Shapiro's lemma and $H^1(H, \mathbb{Z}) = 0$) yields the
   Harari-Szamuely isomorphism
   $\mathbf{H}^1(G, [A \xrightarrow{d} B]) \cong \ker(H^2(G, A) \to H^2(G, B))$,
   together with non-degenerate positive and negative witnesses.
-/

/-! ## 1. Groups, G-modules, and homomorphisms -/

/-- A group structure packaged explicitly. -/
structure GrpData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Natural-number power in a `GrpData`. -/
def GrpData.pow (G : GrpData) (g : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul (G.pow g n) g

/-- A subgroup of `G`, specified by a predicate closed under the group operations. -/
structure Subgrp (G : GrpData) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- The `GrpData` induced on the subtype of a subgroup `H`. -/
def Subgrp.toGrp {G : GrpData} (H : Subgrp G) : GrpData where
  Carrier := { g : G.Carrier // H.mem g }
  one := ⟨G.one, H.one_mem⟩
  mul x y := ⟨G.mul x.1 y.1, H.mul_mem x.2 y.2⟩
  inv x := ⟨G.inv x.1, H.inv_mem x.2⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (G.one_mul a.1)
  mul_one a := Subtype.ext (G.mul_one a.1)
  mul_left_inv a := Subtype.ext (G.mul_left_inv a.1)

/-- Coercion from an element of `H.toGrp.Carrier` to `G.Carrier`. -/
def Subgrp.val {G : GrpData} {H : Subgrp G} (h : H.toGrp.Carrier) : G.Carrier :=
  Subtype.val h

/-- A group is torsion if every element has a positive natural power equal to `1`. -/
def IsTorsion (G : GrpData) : Prop :=
  ∀ g : G.Carrier, ∃ n : Nat, 0 < n ∧ G.pow g n = G.one

/-- A left `G`-module (abelian group with a linear left `G`-action). -/
structure GMod (G : GrpData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  act : G.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_act : ∀ a, act G.one a = a
  mul_act : ∀ g h a, act (G.mul g h) a = act g (act h a)
  act_add : ∀ g a b, act g (add a b) = add (act g a) (act g b)

/-- Subtraction in a `G`-module. -/
def GMod.sub {G : GrpData} (M : GMod G) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

/-- A `G`-equivariant additive homomorphism between `G`-modules. -/
structure GModHom {G : GrpData} (A B : GMod G) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (A.act g x) = B.act g (toFun x)

/-- Identity morphism of `G`-modules. -/
def GModHom.id {G : GrpData} (A : GMod G) : GModHom A A where
  toFun x := x
  map_add _ _ := rfl
  map_act _ _ := rfl

/-- Zero morphism of `G`-modules. -/
def GModHom.zero {G : GrpData} (A B : GMod G) : GModHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm
  map_act g _ := by
    have h1 := B.act_add g B.zero B.zero
    rw [B.zero_add] at h1
    have h2 := congrArg (B.add (B.neg (B.act g B.zero))) h1
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2

/-- Composition of `G`-module homomorphisms. -/
def GModHom.comp {G : GrpData} {A B C : GMod G} (f : GModHom B C) (e : GModHom A B) :
    GModHom A C where
  toFun x := f.toFun (e.toFun x)
  map_add x y := by rw [e.map_add, f.map_add]
  map_act g x := by rw [e.map_act, f.map_act]

/-- Direct product of two `G`-modules. -/
def GMod.prod {G : GrpData} (A B : GMod G) : GMod G where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  act g x := (A.act g x.1, B.act g x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  one_act x := Prod.ext (A.one_act x.1) (B.one_act x.2)
  mul_act g h x := Prod.ext (A.mul_act g h x.1) (B.mul_act g h x.2)
  act_add g x y := Prod.ext (A.act_add g x.1 y.1) (B.act_add g x.2 y.2)

/-- The trivial zero `G`-module. -/
def zeroMod (G : GrpData) : GMod G where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  act _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_act _ := rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl

/-- The integers with trivial `G`-action. -/
def intTrivMod (G : GrpData) : GMod G where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  act _ n := n
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_act _ := rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl

/-! ## 2. Cochain complexes, shift, mapping cone, and 1-motives -/

/-- A cochain complex of `G`-modules indexed by `Int`. -/
structure CochainCpx (G : GrpData) where
  obj : Int → GMod G
  d : ∀ n : Int, GModHom (obj n) (obj (n + 1))
  d_comp_d : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A morphism of cochain complexes of `G`-modules. -/
structure CpxHom {G : GrpData} (X Y : CochainCpx G) where
  f : ∀ n : Int, GModHom (X.obj n) (Y.obj n)
  comm : ∀ n x, (Y.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((X.d n).toFun x)

/-- Pointwise equality of morphisms of cochain complexes. -/
def CpxHom.eqv {G : GrpData} {X Y : CochainCpx G} (u v : CpxHom X Y) : Prop :=
  ∀ n x, (u.f n).toFun x = (v.f n).toFun x

/-- Identity morphism of cochain complexes. -/
def CpxHom.id {G : GrpData} (X : CochainCpx G) : CpxHom X X where
  f n := GModHom.id (X.obj n)
  comm _ _ := rfl

/-- Composition of morphisms of cochain complexes. -/
def CpxHom.comp {G : GrpData} {X Y Z : CochainCpx G} (v : CpxHom Y Z) (u : CpxHom X Y) :
    CpxHom X Z where
  f n := GModHom.comp (v.f n) (u.f n)
  comm n x := by
    change (Z.d n).toFun ((v.f n).toFun ((u.f n).toFun x)) =
      (v.f (n + 1)).toFun ((u.f (n + 1)).toFun ((X.d n).toFun x))
    rw [v.comm, u.comm]

/-- An isomorphism of cochain complexes. -/
structure CpxIso {G : GrpData} (X Y : CochainCpx G) where
  hom : CpxHom X Y
  inv : CpxHom Y X
  inv_hom : CpxHom.eqv (CpxHom.comp inv hom) (CpxHom.id X)
  hom_inv : CpxHom.eqv (CpxHom.comp hom inv) (CpxHom.id Y)

/-- A degreewise short exact sequence of cochain complexes `0 -> X -> Y -> Z -> 0`. -/
def IsShortExactCpx {G : GrpData} {X Y Z : CochainCpx G}
    (i : CpxHom X Y) (p : CpxHom Y Z) : Prop :=
  ∀ n : Int,
    (∀ x₁ x₂, (i.f n).toFun x₁ = (i.f n).toFun x₂ → x₁ = x₂) ∧
    (∀ y, (p.f n).toFun y = (Z.obj n).zero ↔ ∃ x, (i.f n).toFun x = y) ∧
    (∀ z, ∃ y, (p.f n).toFun y = z)

/-- The shifted complex `X[1]` with `(X[1])^n = X^{n+1}` and differential `-d^{n+1}`. -/
def shiftCpx {G : GrpData} (X : CochainCpx G) : CochainCpx G where
  obj n := X.obj (n + 1)
  d n :=
    { toFun := fun x => (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun x)
      map_add := fun x y => by
        rw [(X.d (n + 1)).map_add]
        let M := X.obj (n + 1 + 1)
        let u := (X.d (n + 1)).toFun x
        let v := (X.d (n + 1)).toFun y
        change M.neg (M.add u v) = M.add (M.neg u) (M.neg v)
        have hsum : M.add (M.add u v) (M.add (M.neg u) (M.neg v)) = M.zero := by
          rw [M.add_assoc u v, ← M.add_assoc v (M.neg u), M.add_comm v (M.neg u),
              M.add_assoc (M.neg u) v, M.add_comm v (M.neg v), M.add_left_neg,
              M.add_comm (M.neg u) M.zero, M.zero_add, M.add_comm u (M.neg u), M.add_left_neg]
        have h := congrArg (M.add (M.neg (M.add u v))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h
        exact h.symm
      map_act := fun g x => by
        rw [(X.d (n + 1)).map_act]
        let M := X.obj (n + 1 + 1)
        let u := (X.d (n + 1)).toFun x
        change M.neg (M.act g u) = M.act g (M.neg u)
        have hz : M.act g M.zero = M.zero := by
          have h1 := M.act_add g M.zero M.zero
          rw [M.zero_add] at h1
          have h2 := congrArg (M.add (M.neg (M.act g M.zero))) h1
          rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
          exact h2.symm
        have hsum : M.add (M.act g u) (M.act g (M.neg u)) = M.zero := by
          rw [← M.act_add, M.add_comm u (M.neg u), M.add_left_neg, hz]
        have h := congrArg (M.add (M.neg (M.act g u))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h
        exact h.symm }
  d_comp_d n x := by
    let M := X.obj (n + 1 + 1)
    let N := X.obj (n + 1 + 1 + 1)
    let f := X.d (n + 1 + 1)
    let u := (X.d (n + 1)).toFun x
    change N.neg (f.toFun (M.neg u)) = N.zero
    have hz : f.toFun M.zero = N.zero := by
      have h1 := f.map_add M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
      exact h2.symm
    have hmap_neg : f.toFun (M.neg u) = N.neg (f.toFun u) := by
      have hsum : N.add (f.toFun u) (f.toFun (M.neg u)) = N.zero := by
        rw [← f.map_add, M.add_comm u (M.neg u), M.add_left_neg, hz]
      have h := congrArg (N.add (N.neg (f.toFun u))) hsum
      rw [← N.add_assoc, N.add_left_neg, N.zero_add, N.add_comm _ N.zero, N.zero_add] at h
      exact h
    have hneg_neg : N.neg (N.neg (f.toFun u)) = f.toFun u := by
      have h := congrArg (N.add (N.neg (N.neg (f.toFun u)))) (N.add_left_neg (f.toFun u))
      rw [← N.add_assoc, N.add_left_neg, N.zero_add, N.add_comm _ N.zero, N.zero_add] at h
      exact h.symm
    rw [hmap_neg, hneg_neg]
    exact X.d_comp_d (n + 1) x

/-- The standard mapping cone `Cone(u)` of `u : X -> Y`, with
`Cone(u)^n = X^{n+1} × Y^n` and differential `(x, y) ↦ (-d_X x, u(x) + d_Y y)`. -/
def mappingCone {G : GrpData} {X Y : CochainCpx G} (u : CpxHom X Y) : CochainCpx G where
  obj n := GMod.prod (X.obj (n + 1)) (Y.obj n)
  d n :=
    { toFun := fun p =>
        (((shiftCpx X).d n).toFun p.1,
         (Y.obj (n + 1)).add ((u.f (n + 1)).toFun p.1) ((Y.d n).toFun p.2))
      map_add := fun p q => by
        apply Prod.ext
        · exact ((shiftCpx X).d n).map_add p.1 q.1
        · let M := Y.obj (n + 1)
          change M.add ((u.f (n + 1)).toFun ((X.obj (n + 1)).add p.1 q.1))
              ((Y.d n).toFun ((Y.obj n).add p.2 q.2)) =
            M.add (M.add ((u.f (n + 1)).toFun p.1) ((Y.d n).toFun p.2))
              (M.add ((u.f (n + 1)).toFun q.1) ((Y.d n).toFun q.2))
          rw [(u.f (n + 1)).map_add, (Y.d n).map_add]
          let a1 := (u.f (n + 1)).toFun p.1
          let a2 := (u.f (n + 1)).toFun q.1
          let b1 := (Y.d n).toFun p.2
          let b2 := (Y.d n).toFun q.2
          change M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2)
          rw [M.add_assoc a1 a2, ← M.add_assoc a2 b1, M.add_comm a2 b1,
              M.add_assoc b1 a2, ← M.add_assoc a1 b1]
      map_act := fun g p => by
        apply Prod.ext
        · exact ((shiftCpx X).d n).map_act g p.1
        · change (Y.obj (n + 1)).add ((u.f (n + 1)).toFun ((X.obj (n + 1)).act g p.1))
              ((Y.d n).toFun ((Y.obj n).act g p.2)) =
            (Y.obj (n + 1)).act g
              ((Y.obj (n + 1)).add ((u.f (n + 1)).toFun p.1) ((Y.d n).toFun p.2))
          rw [(u.f (n + 1)).map_act, (Y.d n).map_act, (Y.obj (n + 1)).act_add] }
  d_comp_d n p := by
    apply Prod.ext
    · exact (shiftCpx X).d_comp_d n p.1
    · let M := Y.obj (n + 1 + 1)
      let Xn2 := X.obj (n + 1 + 1)
      let g := u.f (n + 1 + 1)
      let v := (X.d (n + 1)).toFun p.1
      change M.add (g.toFun (Xn2.neg v))
          ((Y.d (n + 1)).toFun ((Y.obj (n + 1)).add ((u.f (n + 1)).toFun p.1) ((Y.d n).toFun p.2))) =
        M.zero
      have hz : g.toFun Xn2.zero = M.zero := by
        have h1 := g.map_add Xn2.zero Xn2.zero
        rw [Xn2.zero_add] at h1
        have h2 := congrArg (M.add (M.neg (g.toFun Xn2.zero))) h1
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
        exact h2.symm
      have hmap_neg : g.toFun (Xn2.neg v) = M.neg (g.toFun v) := by
        have hsum : M.add (g.toFun v) (g.toFun (Xn2.neg v)) = M.zero := by
          rw [← g.map_add, Xn2.add_comm v (Xn2.neg v), Xn2.add_left_neg, hz]
        have h := congrArg (M.add (M.neg (g.toFun v))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h
        exact h
      rw [hmap_neg, (Y.d (n + 1)).map_add, u.comm (n + 1) p.1, Y.d_comp_d n p.2,
          M.add_comm _ M.zero, M.zero_add, M.add_left_neg]

/-- Canonical inclusion `Y -> Cone(u)`. -/
def coneInl {G : GrpData} {X Y : CochainCpx G} (u : CpxHom X Y) : CpxHom Y (mappingCone u) where
  f n :=
    { toFun := fun y => ((X.obj (n + 1)).zero, y)
      map_add := fun _ _ => Prod.ext ((X.obj (n + 1)).zero_add _).symm rfl
      map_act := fun g _ => by
        apply Prod.ext
        · let M := X.obj (n + 1)
          have h1 := M.act_add g M.zero M.zero
          rw [M.zero_add] at h1
          have h2 := congrArg (M.add (M.neg (M.act g M.zero))) h1
          rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
          exact h2
        · rfl }
  comm n y := by
    apply Prod.ext
    · let A0 := (shiftCpx X).obj n
      let M := (shiftCpx X).obj (n + 1)
      let f := (shiftCpx X).d n
      have h1 := f.map_add A0.zero A0.zero
      rw [A0.zero_add] at h1
      have h2 := congrArg (M.add (M.neg (f.toFun A0.zero))) h1
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
      exact h2.symm
    · let N := Y.obj (n + 1)
      let f := u.f (n + 1)
      have hz : f.toFun (X.obj (n + 1)).zero = N.zero := by
        have h1 := f.map_add (X.obj (n + 1)).zero (X.obj (n + 1)).zero
        rw [(X.obj (n + 1)).zero_add] at h1
        have h2 := congrArg (N.add (N.neg (f.toFun (X.obj (n + 1)).zero))) h1
        rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
        exact h2.symm
      change N.add (f.toFun (X.obj (n + 1)).zero) ((Y.d n).toFun y) = (Y.d n).toFun y
      rw [hz, N.zero_add]

/-- Canonical projection `Cone(u) -> X[1]`. -/
def coneProj {G : GrpData} {X Y : CochainCpx G} (u : CpxHom X Y) :
    CpxHom (mappingCone u) (shiftCpx X) where
  f _ :=
    { toFun := fun p => p.1
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  comm _ _ := rfl

/-- A `G`-module `M` concentrated in cohomological degree `0`. -/
def deg0Cpx {G : GrpData} (M : GMod G) : CochainCpx G where
  obj
    | (0 : Int) => M
    | _ => zeroMod G
  d _ := GModHom.zero _ _
  d_comp_d _ _ := rfl

/-- The cochain map `d[0] : A[0] -> B[0]` induced by `d : A -> B`. -/
def deg0Map {G : GrpData} {A B : GMod G} (d : GModHom A B) : CpxHom (deg0Cpx A) (deg0Cpx B) where
  f
    | (0 : Int) => d
    | _ => GModHom.zero _ _
  comm n _ := by
    cases n with
    | ofNat _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        change B.zero = d.toFun A.zero
        have h1 := d.map_add A.zero A.zero
        rw [A.zero_add] at h1
        have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2
      | succ _ => rfl

/-- The two-term complex (1-motive) `[A --d--> B]` placed in degrees `-1` and `0`. -/
def oneMotiveCpx {G : GrpData} {A B : GMod G} (d : GModHom A B) : CochainCpx G where
  obj
    | (-1 : Int) => A
    | (0 : Int) => B
    | _ => zeroMod G
  d
    | (-1 : Int) => d
    | _ => GModHom.zero _ _
  d_comp_d n _ := by
    cases n with
    | ofNat _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero =>
          change d.toFun A.zero = B.zero
          have h1 := d.map_add A.zero A.zero
          rw [A.zero_add] at h1
          have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
          rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
          exact h2.symm
        | succ _ => rfl

/-- Canonical inclusion `B[0] -> [A --d--> B]`. -/
def oneMotiveInl {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (deg0Cpx B) (oneMotiveCpx d) where
  f
    | (0 : Int) => GModHom.id B
    | _ => GModHom.zero _ _
  comm n _ := by
    cases n with
    | ofNat _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        change d.toFun A.zero = B.zero
        have h1 := d.map_add A.zero A.zero
        rw [A.zero_add] at h1
        have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      | succ _ => rfl

/-- Canonical projection `[A --d--> B] -> A[1]`. -/
def oneMotiveProj {G : GrpData} {A B : GMod G} (d : GModHom A B) :
    CpxHom (oneMotiveCpx d) (shiftCpx (deg0Cpx A)) where
  f
    | (-1 : Int) => GModHom.id A
    | _ => GModHom.zero _ _
  comm n _ := by
    cases n with
    | ofNat _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero =>
          change A.neg A.zero = A.zero
          have h := A.add_left_neg A.zero
          rw [A.add_comm _ A.zero, A.zero_add] at h
          exact h
        | succ _ => rfl

/-! ## 3. Group cohomology H^1, H^2 and hypercohomology H^1(G, [A -> B]) -/

/-- The coboundary `δ⁰ : M -> C¹(G, M)`, `(δ⁰ m)(g) = g·m - m`. -/
def delta0 {G : GrpData} (M : GMod G) (m : M.Carrier) (g : G.Carrier) : M.Carrier :=
  M.sub (M.act g m) m

/-- The coboundary `δ¹ : C¹(G, M) -> C²(G, M)`, `(δ¹ f)(g, h) = g·f(h) - f(gh) + f(g)`. -/
def delta1 {G : GrpData} (M : GMod G) (f : G.Carrier → M.Carrier) (g h : G.Carrier) : M.Carrier :=
  M.add (M.sub (M.act g (f h)) (f (G.mul g h))) (f g)

/-- The coboundary `δ² : C²(G, M) -> C³(G, M)`. -/
def delta2 {G : GrpData} (M : GMod G) (c : G.Carrier → G.Carrier → M.Carrier)
    (g h k : G.Carrier) : M.Carrier :=
  M.sub
    (M.add (M.sub (M.act g (c h k)) (c (G.mul g h) k)) (c g (G.mul h k)))
    (c g h)

/-- 1-cocycles `Z¹(G, M)` (crossed homomorphisms `f(gh) = g·f(h) + f(g)`). -/
structure Z1 (G : GrpData) (M : GMod G) where
  fn : G.Carrier → M.Carrier
  cocycle : ∀ g h, delta1 M fn g h = M.zero

/-- Predicate that a 1-cocycle is a 1-coboundary. -/
def IsB1 (G : GrpData) (M : GMod G) (z : Z1 G M) : Prop :=
  ∃ m : M.Carrier, ∀ g, z.fn g = delta0 M m g

/-- Cohomologous relation on `Z¹(G, M)`. -/
def Z1Rel (G : GrpData) (M : GMod G) (z₁ z₂ : Z1 G M) : Prop :=
  ∃ m : M.Carrier, ∀ g, M.sub (z₁.fn g) (z₂.fn g) = delta0 M m g

/-- First group cohomology `H¹(G, M) = Z¹(G, M) / B¹(G, M)`. -/
def H1 (G : GrpData) (M : GMod G) : Type :=
  Quot (Z1Rel G M)

/-- 2-cocycles `Z²(G, M)`. -/
structure Z2 (G : GrpData) (M : GMod G) where
  fn : G.Carrier → G.Carrier → M.Carrier
  cocycle : ∀ g h k, delta2 M fn g h k = M.zero

/-- Cohomologous relation on `Z²(G, M)`. -/
def Z2Rel (G : GrpData) (M : GMod G) (c₁ c₂ : Z2 G M) : Prop :=
  ∃ f : G.Carrier → M.Carrier, ∀ g h, M.sub (c₁.fn g h) (c₂.fn g h) = delta1 M f g h

/-- Second group cohomology `H²(G, M) = Z²(G, M) / B²(G, M)`. -/
def H2 (G : GrpData) (M : GMod G) : Type :=
  Quot (Z2Rel G M)

/-- The zero 2-cocycle. -/
def Z2.zero (G : GrpData) (M : GMod G) : Z2 G M where
  fn _ _ := M.zero
  cocycle g _ _ := by
    have haz : M.act g M.zero = M.zero := by
      have h1 := M.act_add g M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (M.add (M.neg (M.act g M.zero))) h1
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
      exact h2.symm
    have hnz : M.neg M.zero = M.zero := by
      have h := M.add_left_neg M.zero
      rw [M.add_comm _ M.zero, M.zero_add] at h
      exact h
    change M.add (M.add (M.add (M.act g M.zero) (M.neg M.zero)) M.zero) (M.neg M.zero) = M.zero
    rw [haz, hnz, M.zero_add, M.zero_add, M.zero_add]

/-- The zero class in `H²(G, M)`. -/
def H2.zero (G : GrpData) (M : GMod G) : H2 G M :=
  Quot.mk _ (Z2.zero G M)

/-- Pushforward of a 2-cocycle along `d : A -> B`. -/
def Z2.map {G : GrpData} {A B : GMod G} (d : GModHom A B) (c : Z2 G A) : Z2 G B where
  fn g h := d.toFun (c.fn g h)
  cocycle g h k := by
    have hdz : d.toFun A.zero = B.zero := by
      have h1 := d.map_add A.zero A.zero
      rw [A.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
    have hdneg : ∀ x, d.toFun (A.neg x) = B.neg (d.toFun x) := by
      intro x
      have hsum : B.add (d.toFun x) (d.toFun (A.neg x)) = B.zero := by
        rw [← d.map_add, A.add_comm x (A.neg x), A.add_left_neg, hdz]
      have h := congrArg (B.add (B.neg (d.toFun x))) hsum
      rw [← B.add_assoc, B.add_left_neg, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h
      exact h
    have hmap := congrArg d.toFun (c.cocycle g h k)
    rw [hdz] at hmap
    change B.add (B.add (B.add (B.act g (d.toFun (c.fn h k))) (B.neg (d.toFun (c.fn (G.mul g h) k))))
        (d.toFun (c.fn g (G.mul h k)))) (B.neg (d.toFun (c.fn g h))) = B.zero
    rw [← d.map_act, ← hdneg, ← d.map_add, ← d.map_add, ← hdneg, ← d.map_add]
    exact hmap

/-- Induced map `d_* : H²(G, A) -> H²(G, B)`. -/
def H2.map {G : GrpData} {A B : GMod G} (d : GModHom A B) : H2 G A → H2 G B :=
  Quot.lift (fun c => Quot.mk _ (Z2.map d c)) (by
    intro c₁ c₂ h
    apply Quot.sound
    rcases h with ⟨f, hf⟩
    have hdz : d.toFun A.zero = B.zero := by
      have h1 := d.map_add A.zero A.zero
      rw [A.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
    have hdneg : ∀ x, d.toFun (A.neg x) = B.neg (d.toFun x) := by
      intro x
      have hsum : B.add (d.toFun x) (d.toFun (A.neg x)) = B.zero := by
        rw [← d.map_add, A.add_comm x (A.neg x), A.add_left_neg, hdz]
      have h := congrArg (B.add (B.neg (d.toFun x))) hsum
      rw [← B.add_assoc, B.add_left_neg, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h
      exact h
    refine ⟨fun g => d.toFun (f g), fun g h => ?_⟩
    have h1 := congrArg d.toFun (hf g h)
    change B.add (d.toFun (c₁.fn g h)) (B.neg (d.toFun (c₂.fn g h))) =
      B.add (B.add (B.act g (d.toFun (f h))) (B.neg (d.toFun (f (G.mul g h))))) (d.toFun (f g))
    rw [← hdneg, ← d.map_add, ← d.map_act, ← hdneg, ← d.map_add, ← d.map_add]
    exact h1)

/-- Pointwise sum of two 2-cocycles. -/
def Z2.add {G : GrpData} {M : GMod G} (c₁ c₂ : Z2 G M) : Z2 G M where
  fn g h := M.add (c₁.fn g h) (c₂.fn g h)
  cocycle g h k := by
    have h1 := c₁.cocycle g h k
    have h2 := c₂.cocycle g h k
    have swap4 : ∀ x1 x2 y1 y2 : M.Carrier,
        M.add (M.add x1 x2) (M.add y1 y2) = M.add (M.add x1 y1) (M.add x2 y2) := by
      intro x1 x2 y1 y2
      rw [M.add_assoc x1 x2, ← M.add_assoc x2 y1, M.add_comm x2 y1,
          M.add_assoc y1 x2, ← M.add_assoc x1 y1]
    have hneg_add : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
      intro u v
      have hsum : M.add (M.add u v) (M.add (M.neg u) (M.neg v)) = M.zero := by
        rw [swap4, M.add_comm u (M.neg u), M.add_left_neg, M.add_comm v (M.neg v),
            M.add_left_neg, M.zero_add]
      have h := congrArg (M.add (M.neg (M.add u v))) hsum
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h
      exact h.symm
    change M.add
        (M.add
          (M.add (M.act g (M.add (c₁.fn h k) (c₂.fn h k)))
            (M.neg (M.add (c₁.fn (G.mul g h) k) (c₂.fn (G.mul g h) k))))
          (M.add (c₁.fn g (G.mul h k)) (c₂.fn g (G.mul h k))))
        (M.neg (M.add (c₁.fn g h) (c₂.fn g h))) = M.zero
    rw [M.act_add, hneg_add, hneg_add]
    rw [swap4 (M.act g (c₁.fn h k)) (M.act g (c₂.fn h k)),
        swap4 (M.add (M.act g (c₁.fn h k)) _) (M.add (M.act g (c₂.fn h k)) _),
        swap4 (M.add (M.add (M.act g (c₁.fn h k)) _) _) (M.add (M.add (M.act g (c₂.fn h k)) _) _)]
    change M.add (delta2 M c₁.fn g h k) (delta2 M c₂.fn g h k) = M.zero
    rw [h1, h2, M.zero_add]

/-- Addition on `H²(G, M)`. -/
def H2.add {G : GrpData} {M : GMod G} : H2 G M → H2 G M → H2 G M :=
  Quot.lift
    (fun c₁ => Quot.lift (fun c₂ => Quot.mk _ (Z2.add c₁ c₂)) (by
      intro c₂ c₂' h
      apply Quot.sound
      rcases h with ⟨f, hf⟩
      refine ⟨f, fun g h => ?_⟩
      have swap4 : ∀ x1 x2 y1 y2 : M.Carrier,
          M.add (M.add x1 x2) (M.add y1 y2) = M.add (M.add x1 y1) (M.add x2 y2) := by
        intro x1 x2 y1 y2
        rw [M.add_assoc x1 x2, ← M.add_assoc x2 y1, M.add_comm x2 y1,
            M.add_assoc y1 x2, ← M.add_assoc x1 y1]
      have hneg_add : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
        intro u v
        have hsum : M.add (M.add u v) (M.add (M.neg u) (M.neg v)) = M.zero := by
          rw [swap4, M.add_comm u (M.neg u), M.add_left_neg, M.add_comm v (M.neg v),
              M.add_left_neg, M.zero_add]
        have h' := congrArg (M.add (M.neg (M.add u v))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h'
        exact h'.symm
      change M.add (M.add (c₁.fn g h) (c₂.fn g h)) (M.neg (M.add (c₁.fn g h) (c₂'.fn g h))) =
        delta1 M f g h
      rw [hneg_add, swap4, M.add_comm (c₁.fn g h) (M.neg (c₁.fn g h)), M.add_left_neg, M.zero_add]
      exact hf g h))
    (by
      intro c₁ c₁' h
      funext q₂
      induction q₂ using Quot.ind with
      | _ c₂ =>
        apply Quot.sound
        rcases h with ⟨f, hf⟩
        refine ⟨f, fun g h => ?_⟩
        have swap4 : ∀ x1 x2 y1 y2 : M.Carrier,
            M.add (M.add x1 x2) (M.add y1 y2) = M.add (M.add x1 y1) (M.add x2 y2) := by
          intro x1 x2 y1 y2
          rw [M.add_assoc x1 x2, ← M.add_assoc x2 y1, M.add_comm x2 y1,
              M.add_assoc y1 x2, ← M.add_assoc x1 y1]
        have hneg_add : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
          intro u v
          have hsum : M.add (M.add u v) (M.add (M.neg u) (M.neg v)) = M.zero := by
            rw [swap4, M.add_comm u (M.neg u), M.add_left_neg, M.add_comm v (M.neg v),
                M.add_left_neg, M.zero_add]
          have h' := congrArg (M.add (M.neg (M.add u v))) hsum
          rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h'
          exact h'.symm
        change M.add (M.add (c₁.fn g h) (c₂.fn g h)) (M.neg (M.add (c₁'.fn g h) (c₂.fn g h))) =
          delta1 M f g h
        rw [hneg_add, swap4, M.add_comm (c₂.fn g h) (M.neg (c₂.fn g h)), M.add_left_neg,
            M.add_comm _ M.zero, M.zero_add]
        exact hf g h)

/-- Hyper-1-cocycles `Z¹(G, [A --d--> B])` in the total complex `Tot(C•(G, [A -> B]))`,
consisting of `(α, β) ∈ C²(G, A) × C¹(G, B)` with `δ² α = 0` and `δ¹ β + d ∘ α = 0`. -/
structure HyperZ1 {G : GrpData} {A B : GMod G} (d : GModHom A B) where
  α : Z2 G A
  β : G.Carrier → B.Carrier
  compat : ∀ g h, B.add (delta1 B β g h) (d.toFun (α.fn g h)) = B.zero

/-- Hyper-coboundary equivalence relation on `HyperZ1 d`:
`(α₁, β₁) ~ (α₂, β₂)` iff `α₁ - α₂ = δ¹ a₁` and `β₁ - β₂ = δ⁰ b₀ - d ∘ a₁`. -/
def HyperZ1Rel {G : GrpData} {A B : GMod G} (d : GModHom A B) (z₁ z₂ : HyperZ1 d) : Prop :=
  ∃ (a₁ : G.Carrier → A.Carrier) (b₀ : B.Carrier),
    (∀ g h, A.sub (z₁.α.fn g h) (z₂.α.fn g h) = delta1 A a₁ g h) ∧
    (∀ g, B.sub (z₁.β g) (z₂.β g) = B.sub (delta0 B b₀ g) (d.toFun (a₁ g)))

/-- First hypercohomology `H¹(G, [A --d--> B])` of the 1-motive `[A -> B]`. -/
def HyperH1 {G : GrpData} {A B : GMod G} (d : GModHom A B) : Type :=
  Quot (HyperZ1Rel d)

/-- The zero hyper-1-cocycle. -/
def HyperZ1.zero {G : GrpData} {A B : GMod G} (d : GModHom A B) : HyperZ1 d where
  α := Z2.zero G A
  β _ := B.zero
  compat g _ := by
    have haz : B.act g B.zero = B.zero := by
      have h1 := B.act_add g B.zero B.zero
      rw [B.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (B.act g B.zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
    have hnz : B.neg B.zero = B.zero := by
      have h := B.add_left_neg B.zero
      rw [B.add_comm _ B.zero, B.zero_add] at h
      exact h
    have hdz : d.toFun A.zero = B.zero := by
      have h1 := d.map_add A.zero A.zero
      rw [A.zero_add] at h1
      have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
      rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
      exact h2.symm
    change B.add (B.add (B.add (B.act g B.zero) (B.neg B.zero)) B.zero) (d.toFun A.zero) = B.zero
    rw [haz, hnz, hdz, B.zero_add, B.zero_add, B.zero_add]

/-- The zero class in `H¹(G, [A --d--> B])`. -/
def HyperH1.zero {G : GrpData} {A B : GMod G} (d : GModHom A B) : HyperH1 d :=
  Quot.mk _ (HyperZ1.zero d)

/-- Pointwise sum of two hyper-1-cocycles. -/
def HyperZ1.add {G : GrpData} {A B : GMod G} {d : GModHom A B}
    (z₁ z₂ : HyperZ1 d) : HyperZ1 d where
  α := Z2.add z₁.α z₂.α
  β g := B.add (z₁.β g) (z₂.β g)
  compat g h := by
    have h1 := z₁.compat g h
    have h2 := z₂.compat g h
    have swap4 : ∀ x1 x2 y1 y2 : B.Carrier,
        B.add (B.add x1 x2) (B.add y1 y2) = B.add (B.add x1 y1) (B.add x2 y2) := by
      intro x1 x2 y1 y2
      rw [B.add_assoc x1 x2, ← B.add_assoc x2 y1, B.add_comm x2 y1,
          B.add_assoc y1 x2, ← B.add_assoc x1 y1]
    have hneg_add : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
      intro u v
      have hsum : B.add (B.add u v) (B.add (B.neg u) (B.neg v)) = B.zero := by
        rw [swap4, B.add_comm u (B.neg u), B.add_left_neg, B.add_comm v (B.neg v),
            B.add_left_neg, B.zero_add]
      have h' := congrArg (B.add (B.neg (B.add u v))) hsum
      rw [← B.add_assoc, B.add_left_neg, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h'
      exact h'.symm
    change B.add
        (B.add (B.add (B.act g (B.add (z₁.β h) (z₂.β h)))
          (B.neg (B.add (z₁.β (G.mul g h)) (z₂.β (G.mul g h)))))
          (B.add (z₁.β g) (z₂.β g)))
        (d.toFun (A.add (z₁.α.fn g h) (z₂.α.fn g h))) = B.zero
    rw [B.act_add, hneg_add, d.map_add,
        swap4 (B.act g (z₁.β h)) (B.act g (z₂.β h)),
        swap4 (B.add (B.act g (z₁.β h)) _) (B.add (B.act g (z₂.β h)) _),
        swap4 (B.add (B.add (B.act g (z₁.β h)) _) _) (B.add (B.add (B.act g (z₂.β h)) _) _)]
    change B.add (B.add (delta1 B z₁.β g h) (d.toFun (z₁.α.fn g h)))
        (B.add (delta1 B z₂.β g h) (d.toFun (z₂.α.fn g h))) = B.zero
    rw [h1, h2, B.zero_add]

/-- Addition on `H¹(G, [A --d--> B])`. -/
def HyperH1.add {G : GrpData} {A B : GMod G} {d : GModHom A B} :
    HyperH1 d → HyperH1 d → HyperH1 d :=
  Quot.lift
    (fun z₁ => Quot.lift (fun z₂ => Quot.mk _ (HyperZ1.add z₁ z₂)) (by
      intro z₂ z₂' h
      apply Quot.sound
      rcases h with ⟨a₁, b₀, hα, hβ⟩
      refine ⟨a₁, b₀, ?_, ?_⟩
      · intro g h
        have swap4 : ∀ x1 x2 y1 y2 : A.Carrier,
            A.add (A.add x1 x2) (A.add y1 y2) = A.add (A.add x1 y1) (A.add x2 y2) := by
          intro x1 x2 y1 y2
          rw [A.add_assoc x1 x2, ← A.add_assoc x2 y1, A.add_comm x2 y1,
              A.add_assoc y1 x2, ← A.add_assoc x1 y1]
        have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
          intro u v
          have hsum : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
            rw [swap4, A.add_comm u (A.neg u), A.add_left_neg, A.add_comm v (A.neg v),
                A.add_left_neg, A.zero_add]
          have h' := congrArg (A.add (A.neg (A.add u v))) hsum
          rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h'
          exact h'.symm
        change A.add (A.add (z₁.α.fn g h) (z₂.α.fn g h))
            (A.neg (A.add (z₁.α.fn g h) (z₂'.α.fn g h))) = delta1 A a₁ g h
        rw [hneg_add, swap4, A.add_comm (z₁.α.fn g h) (A.neg (z₁.α.fn g h)),
            A.add_left_neg, A.zero_add]
        exact hα g h
      · intro g
        have swap4 : ∀ x1 x2 y1 y2 : B.Carrier,
            B.add (B.add x1 x2) (B.add y1 y2) = B.add (B.add x1 y1) (B.add x2 y2) := by
          intro x1 x2 y1 y2
          rw [B.add_assoc x1 x2, ← B.add_assoc x2 y1, B.add_comm x2 y1,
              B.add_assoc y1 x2, ← B.add_assoc x1 y1]
        have hneg_add : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
          intro u v
          have hsum : B.add (B.add u v) (B.add (B.neg u) (B.neg v)) = B.zero := by
            rw [swap4, B.add_comm u (B.neg u), B.add_left_neg, B.add_comm v (B.neg v),
                B.add_left_neg, B.zero_add]
          have h' := congrArg (B.add (B.neg (B.add u v))) hsum
          rw [← B.add_assoc, B.add_left_neg, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h'
          exact h'.symm
        change B.add (B.add (z₁.β g) (z₂.β g))
            (B.neg (B.add (z₁.β g) (z₂'.β g))) = B.sub (delta0 B b₀ g) (d.toFun (a₁ g))
        rw [hneg_add, swap4, B.add_comm (z₁.β g) (B.neg (z₁.β g)), B.add_left_neg, B.zero_add]
        exact hβ g))
    (by
      intro z₁ z₁' h
      funext q₂
      induction q₂ using Quot.ind with
      | _ z₂ =>
        apply Quot.sound
        rcases h with ⟨a₁, b₀, hα, hβ⟩
        refine ⟨a₁, b₀, ?_, ?_⟩
        · intro g h
          have swap4 : ∀ x1 x2 y1 y2 : A.Carrier,
              A.add (A.add x1 x2) (A.add y1 y2) = A.add (A.add x1 y1) (A.add x2 y2) := by
            intro x1 x2 y1 y2
            rw [A.add_assoc x1 x2, ← A.add_assoc x2 y1, A.add_comm x2 y1,
                A.add_assoc y1 x2, ← A.add_assoc x1 y1]
          have hneg_add : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
            intro u v
            have hsum : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
              rw [swap4, A.add_comm u (A.neg u), A.add_left_neg, A.add_comm v (A.neg v),
                  A.add_left_neg, A.zero_add]
            have h' := congrArg (A.add (A.neg (A.add u v))) hsum
            rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h'
            exact h'.symm
          change A.add (A.add (z₁.α.fn g h) (z₂.α.fn g h))
              (A.neg (A.add (z₁'.α.fn g h) (z₂.α.fn g h))) = delta1 A a₁ g h
          rw [hneg_add, swap4, A.add_comm (z₂.α.fn g h) (A.neg (z₂.α.fn g h)),
              A.add_left_neg, A.add_comm _ A.zero, A.zero_add]
          exact hα g h
        · intro g
          have swap4 : ∀ x1 x2 y1 y2 : B.Carrier,
              B.add (B.add x1 x2) (B.add y1 y2) = B.add (B.add x1 y1) (B.add x2 y2) := by
            intro x1 x2 y1 y2
            rw [B.add_assoc x1 x2, ← B.add_assoc x2 y1, B.add_comm x2 y1,
                B.add_assoc y1 x2, ← B.add_assoc x1 y1]
          have hneg_add : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
            intro u v
            have hsum : B.add (B.add u v) (B.add (B.neg u) (B.neg v)) = B.zero := by
              rw [swap4, B.add_comm u (B.neg u), B.add_left_neg, B.add_comm v (B.neg v),
                  B.add_left_neg, B.zero_add]
            have h' := congrArg (B.add (B.neg (B.add u v))) hsum
            rw [← B.add_assoc, B.add_left_neg, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h'
            exact h'.symm
          change B.add (B.add (z₁.β g) (z₂.β g))
              (B.neg (B.add (z₁'.β g) (z₂.β g))) = B.sub (delta0 B b₀ g) (d.toFun (a₁ g))
          rw [hneg_add, swap4, B.add_comm (z₂.β g) (B.neg (z₂.β g)),
              B.add_left_neg, B.add_comm _ B.zero, B.zero_add]
          exact hβ g)

/-- The canonical map `i_* : H¹(G, B) -> H¹(G, [A --d--> B])` sending `[β] ↦ [(0, β)]`. -/
def hyperInl {G : GrpData} {A B : GMod G} (d : GModHom A B) : H1 G B → HyperH1 d :=
  Quot.lift
    (fun z => Quot.mk _
      { α := Z2.zero G A
        β := z.fn
        compat := fun g h => by
          have hdz : d.toFun A.zero = B.zero := by
            have h1 := d.map_add A.zero A.zero
            rw [A.zero_add] at h1
            have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
            rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
            exact h2.symm
          change B.add (delta1 B z.fn g h) (d.toFun A.zero) = B.zero
          rw [z.cocycle g h, hdz, B.zero_add] })
    (by
      intro z₁ z₂ h
      apply Quot.sound
      rcases h with ⟨b₀, hb⟩
      refine ⟨fun _ => A.zero, b₀, ?_, ?_⟩
      · intro g _
        have haz : A.act g A.zero = A.zero := by
          have h1 := A.act_add g A.zero A.zero
          rw [A.zero_add] at h1
          have h2 := congrArg (A.add (A.neg (A.act g A.zero))) h1
          rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
          exact h2.symm
        have hnz : A.neg A.zero = A.zero := by
          have h' := A.add_left_neg A.zero
          rw [A.add_comm _ A.zero, A.zero_add] at h'
          exact h'
        change A.add A.zero (A.neg A.zero) =
          A.add (A.add (A.act g A.zero) (A.neg A.zero)) A.zero
        rw [haz, hnz, A.zero_add, A.zero_add]
      · intro g
        have hdz : d.toFun A.zero = B.zero := by
          have h1 := d.map_add A.zero A.zero
          rw [A.zero_add] at h1
          have h2 := congrArg (B.add (B.neg (d.toFun A.zero))) h1
          rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
          exact h2.symm
        have hnz : B.neg B.zero = B.zero := by
          have h' := B.add_left_neg B.zero
          rw [B.add_comm _ B.zero, B.zero_add] at h'
          exact h'
        change B.sub (z₁.fn g) (z₂.fn g) = B.add (delta0 B b₀ g) (B.neg (d.toFun A.zero))
        rw [hdz, hnz, B.add_comm _ B.zero, B.zero_add]
        exact hb g)

/-- The canonical map `p_* : H¹(G, [A --d--> B]) -> H²(G, A)` sending `[(α, β)] ↦ [α]`. -/
def hyperProj {G : GrpData} {A B : GMod G} (d : GModHom A B) : HyperH1 d → H2 G A :=
  Quot.lift
    (fun z => Quot.mk _ z.α)
    (by
      intro z₁ z₂ h
      apply Quot.sound
      rcases h with ⟨a₁, _, hα, _⟩
      exact ⟨a₁, hα⟩)

/-! ## 4. Coinduced modules, Shapiro's lemma, and permutation modules -/

/-- The coinduced `G`-module `CoInd_H^G(N) = { φ : G -> N | ∀ h ∈ H, g ∈ G, φ(hg) = h·φ(g) }`
with left `G`-action `(g₁ · φ)(g₂) = φ(g₂ g₁)`. -/
def coindMod {G : GrpData} (H : Subgrp G) (N : GMod H.toGrp) : GMod G where
  Carrier := { φ : G.Carrier → N.Carrier //
    ∀ (h : H.toGrp.Carrier) (g : G.Carrier), φ (G.mul (Subgrp.val h) g) = N.act h (φ g) }
  zero := ⟨fun _ => N.zero, fun h _ => by
    have h1 := N.act_add h N.zero N.zero
    rw [N.zero_add] at h1
    have h2 := congrArg (N.add (N.neg (N.act h N.zero))) h1
    rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2⟩
  add φ ψ := ⟨fun g => N.add (φ.1 g) (ψ.1 g), fun h g => by
    change N.add (φ.1 (G.mul (Subgrp.val h) g)) (ψ.1 (G.mul (Subgrp.val h) g)) =
      N.act h (N.add (φ.1 g) (ψ.1 g))
    rw [N.act_add, φ.2 h g, ψ.2 h g]⟩
  neg φ := ⟨fun g => N.neg (φ.1 g), fun h g => by
    change N.neg (φ.1 (G.mul (Subgrp.val h) g)) = N.act h (N.neg (φ.1 g))
    rw [φ.2 h g]
    have hz : N.act h N.zero = N.zero := by
      have h1 := N.act_add h N.zero N.zero
      rw [N.zero_add] at h1
      have h2 := congrArg (N.add (N.neg (N.act h N.zero))) h1
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
      exact h2.symm
    have hsum : N.add (N.act h (φ.1 g)) (N.act h (N.neg (φ.1 g))) = N.zero := by
      rw [← N.act_add, N.add_comm (φ.1 g) (N.neg (φ.1 g)), N.add_left_neg, hz]
    have h' := congrArg (N.add (N.neg (N.act h (φ.1 g)))) hsum
    rw [← N.add_assoc, N.add_left_neg, N.zero_add, N.add_comm _ N.zero, N.zero_add] at h'
    exact h'.symm⟩
  act g₁ φ := ⟨fun g₂ => φ.1 (G.mul g₂ g₁), fun h g₂ => by
    change φ.1 (G.mul (G.mul (Subgrp.val h) g₂) g₁) = N.act h (φ.1 (G.mul g₂ g₁))
    rw [G.mul_assoc, φ.2 h (G.mul g₂ g₁)]⟩
  add_assoc φ ψ χ := Subtype.ext (funext fun g => N.add_assoc (φ.1 g) (ψ.1 g) (χ.1 g))
  zero_add φ := Subtype.ext (funext fun g => N.zero_add (φ.1 g))
  add_comm φ ψ := Subtype.ext (funext fun g => N.add_comm (φ.1 g) (ψ.1 g))
  add_left_neg φ := Subtype.ext (funext fun g => N.add_left_neg (φ.1 g))
  one_act φ := Subtype.ext (funext fun g => by show φ.1 (G.mul g G.one) = φ.1 g; rw [G.mul_one])
  mul_act g₁ g₂ φ := Subtype.ext (funext fun g => by
    show φ.1 (G.mul g (G.mul g₁ g₂)) = φ.1 (G.mul (G.mul g g₁) g₂)
    rw [G.mul_assoc])
  act_add g₁ φ ψ := Subtype.ext (funext fun _ => rfl)

/-- Indexed product of `G`-modules `∏_{i : I} M i`. -/
def piMod {G : GrpData} {I : Type} (M : I → GMod G) : GMod G where
  Carrier := ∀ i : I, (M i).Carrier
  zero i := (M i).zero
  add f₁ f₂ i := (M i).add (f₁ i) (f₂ i)
  neg f i := (M i).neg (f i)
  act g f i := (M i).act g (f i)
  add_assoc f₁ f₂ f₃ := funext fun i => (M i).add_assoc (f₁ i) (f₂ i) (f₃ i)
  zero_add f := funext fun i => (M i).zero_add (f i)
  add_comm f₁ f₂ := funext fun i => (M i).add_comm (f₁ i) (f₂ i)
  add_left_neg f := funext fun i => (M i).add_left_neg (f i)
  one_act f := funext fun i => (M i).one_act (f i)
  mul_act g h f := funext fun i => (M i).mul_act g h (f i)
  act_add g f₁ f₂ := funext fun i => (M i).act_add g (f₁ i) (f₂ i)

/-- A product of coinduced trivial integer modules `∏_{i : I} CoInd_{H_i}^G(ℤ)`,
capturing permutation modules over finite/torsion groups. -/
def permProdMod {G : GrpData} {I : Type} (H : I → Subgrp G) : GMod G :=
  piMod (fun i => coindMod (H i) (intTrivMod (H i).toGrp))

/-- Shapiro restriction map `H¹(G, CoInd_H^G(N)) -> H¹(H, N)` sending `[F] ↦ [h ↦ F(h)(1)]`. -/
def shapiroH1 {G : GrpData} (H : Subgrp G) (N : GMod H.toGrp) :
    H1 G (coindMod H N) → H1 H.toGrp N :=
  Quot.lift
    (fun F => Quot.mk _
      { fn := fun h => (F.fn (Subgrp.val h)).1 G.one
        cocycle := fun h₁ h₂ => by
          have hc := congrArg (fun φ => φ.1 G.one) (F.cocycle (Subgrp.val h₁) (Subgrp.val h₂))
          change N.add (N.add (N.act h₁ ((F.fn (Subgrp.val h₂)).1 G.one))
              (N.neg ((F.fn (G.mul (Subgrp.val h₁) (Subgrp.val h₂))).1 G.one)))
              ((F.fn (Subgrp.val h₁)).1 G.one) = N.zero
          have heq : N.act h₁ ((F.fn (Subgrp.val h₂)).1 G.one) =
              (F.fn (Subgrp.val h₂)).1 (G.mul G.one (Subgrp.val h₁)) := by
            rw [G.one_mul, ← (F.fn (Subgrp.val h₂)).2 h₁ G.one, G.mul_one]
          rw [heq]
          exact hc })
    (by
      intro F₁ F₂ h
      apply Quot.sound
      rcases h with ⟨φ, hφ⟩
      refine ⟨φ.1 G.one, fun h => ?_⟩
      have h1 := congrArg (fun ψ => ψ.1 G.one) (hφ (Subgrp.val h))
      change N.add ((F₁.fn (Subgrp.val h)).1 G.one) (N.neg ((F₂.fn (Subgrp.val h)).1 G.one)) =
        N.add (N.act h (φ.1 G.one)) (N.neg (φ.1 G.one))
      have heq : N.act h (φ.1 G.one) = φ.1 (G.mul G.one (Subgrp.val h)) := by
        rw [G.one_mul, ← φ.2 h G.one, G.mul_one]
      rw [heq]
      exact h1)

/-! ## 5. Concrete Z/2Z witnesses -/

/-- The cyclic group `ℤ/2ℤ` on `Bool` under `xor`. -/
def z2Grp : GrpData where
  Carrier := Bool
  one := false
  mul := Bool.xor
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_left_inv a := by cases a <;> rfl

/-- The trivial subgroup `{0} ≤ ℤ/2ℤ`. -/
def z2TrivSubgrp : Subgrp z2Grp where
  mem b := b = false
  one_mem := rfl
  mul_mem ha hb := by rw [ha, hb]; rfl
  inv_mem ha := ha

/-- The regular permutation module `CoInd_{1}^{ℤ/2}(ℤ) ≅ ℤ[ℤ/2]`. -/
def z2RegPerm : GMod z2Grp :=
  coindMod z2TrivSubgrp (intTrivMod z2TrivSubgrp.toGrp)

/-- The `ℤ/2`-equivariant diagonal embedding `ℤ_triv -> CoInd_{1}^{ℤ/2}(ℤ)`. -/
def z2DiagMap : GModHom (intTrivMod z2Grp) z2RegPerm where
  toFun n := ⟨fun _ => n, fun _ _ => rfl⟩
  map_add _ _ := Subtype.ext (funext fun _ => rfl)
  map_act _ _ := Subtype.ext (funext fun _ => rfl)

/-- The sign module `ℤ_sign` for `ℤ/2ℤ`, where `true · n = -n`. -/
def z2SignMod : GMod z2Grp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  act b n := match b with | true => Int.neg n | false => n
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_act _ := rfl
  mul_act g h n := by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (Int.neg_neg n).symm
  act_add g a b := by
    cases g
    · rfl
    · exact Int.neg_add

/-! ## 6. Main theorem -/

/--
Main theorem for MathOverflow 396141 (*Distinguished triangle and hypercohomology*):

1. **Distinguished triangle of a 1-motive (Question 1)**: For any group `G` and
   `G`-module map `d : A -> B`, the sequence `0 -> B[0] -> [A -> B] -> A[1] -> 0`
   is a degreewise short exact sequence of cochain complexes, and there is a
   cochain-complex isomorphism `Cone(d[0]) ≅ [A -> B]` identifying the 1-motive
   triangle `A[0] -> B[0] -> [A -> B] -> A[1]` with the standard mapping cone
   distinguished triangle.
2. **Hypercohomology exact sequence and Harari-Szamuely isomorphism (Question 2a)**:
   For any `d : A -> B`, the sequence
   `H¹(G, B) --i_*--> H¹(G, [A -> B]) --p_*--> H²(G, A) --d_*--> H²(G, B)`
   is exact at `H¹(G, [A -> B])` and `H²(G, A)`, `p_*` is additive, and whenever
   `H¹(G, B) = 0`, `p_*` is a bijection onto `ker(d_*)`.
3. **Shapiro's lemma and permutation module vanishing (Question 2b)**:
   For any subgroup `H ≤ G` and `H`-module `N`, `shapiroH1 : H¹(G, CoInd_H^G(N)) -> H¹(H, N)`
   is injective; for any torsion subgroup `H`, `H¹(H, ℤ) = 0` and `H¹(G, CoInd_H^G(ℤ)) = 0`;
   consequently, for any family of torsion subgroups `H_i ≤ G` and any map
   `d : A -> ∏_i CoInd_{H_i}^G(ℤ)`, `p_*` is a bijection from `H¹(G, [A -> B])`
   onto `ker(d_* : H²(G, A) -> H²(G, B))`.
4. **Non-degenerate positive and negative witnesses**:
   - The 1-motive map `z2DiagMap : ℤ_triv -> ℤ[ℤ/2]` is not surjective (so the
     triangle itself is not a short exact sequence), yet fits into a mapping-cone
     distinguished triangle;
   - `H¹(ℤ/2, [ℤ_triv --z2DiagMap--> ℤ[ℤ/2]])` contains a non-zero class whose
     image under `p_*` is a non-zero element of `ker(d_*) ⊆ H²(ℤ/2, ℤ_triv)`;
   - For the non-permutation sign module `ℤ_sign`, `H¹(ℤ/2, ℤ_sign) ≠ 0` and
     `p_* : H¹(ℤ/2, [0 -> ℤ_sign]) -> H²(ℤ/2, 0)` fails to be injective.
-/
theorem main :
    -- (1) Distinguished triangle of a 1-motive [A --d--> B]
    (∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      IsShortExactCpx (oneMotiveInl d) (oneMotiveProj d) ∧
      ∃ e : CpxIso (mappingCone (deg0Map d)) (oneMotiveCpx d),
        CpxHom.eqv (CpxHom.comp e.hom (coneInl (deg0Map d))) (oneMotiveInl d) ∧
        CpxHom.eqv (CpxHom.comp (oneMotiveProj d) e.hom) (coneProj (deg0Map d))) ∧
    -- (2) Hypercohomology exact sequence and Harari-Szamuely isomorphism
    (∀ (G : GrpData) (A B : GMod G) (d : GModHom A B),
      (∀ x y : HyperH1 d,
        hyperProj d (HyperH1.add x y) = H2.add (hyperProj d x) (hyperProj d y)) ∧
      (∀ x : HyperH1 d,
        hyperProj d x = H2.zero G A ↔ ∃ b : H1 G B, hyperInl d b = x) ∧
      (∀ c : H2 G A,
        H2.map d c = H2.zero G B ↔ ∃ x : HyperH1 d, hyperProj d x = c) ∧
      ((∀ z : Z1 G B, IsB1 G B z) →
        (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
        (∀ c : H2 G A, H2.map d c = H2.zero G B → ∃ x : HyperH1 d, hyperProj d x = c))) ∧
    -- (3) Shapiro's lemma, torsion vanishing H¹(H, ℤ) = 0, and permutation-module corollary
    ((∀ (G : GrpData) (H : Subgrp G) (N : GMod H.toGrp) (x₁ x₂ : H1 G (coindMod H N)),
        shapiroH1 H N x₁ = shapiroH1 H N x₂ → x₁ = x₂) ∧
     (∀ (G : GrpData) (H : Subgrp G),
        IsTorsion H.toGrp →
        (∀ z : Z1 H.toGrp (intTrivMod H.toGrp), IsB1 H.toGrp (intTrivMod H.toGrp) z) ∧
        (∀ z : Z1 G (coindMod H (intTrivMod H.toGrp)),
          IsB1 G (coindMod H (intTrivMod H.toGrp)) z)) ∧
     (∀ (G : GrpData) (I : Type) (H : I → Subgrp G)
        (_ : ∀ i, IsTorsion (H i).toGrp)
        (A : GMod G) (d : GModHom A (permProdMod H)),
        (∀ x₁ x₂ : HyperH1 d, hyperProj d x₁ = hyperProj d x₂ → x₁ = x₂) ∧
        (∀ c : H2 G A, H2.map d c = H2.zero G (permProdMod H) →
          ∃ x : HyperH1 d, hyperProj d x = c))) ∧
    -- (4) Non-degenerate positive and negative witnesses
    ((∃ y : z2RegPerm.Carrier, ∀ x : (intTrivMod z2Grp).Carrier, z2DiagMap.toFun x ≠ y) ∧
     (∃ x : HyperH1 z2DiagMap,
        x ≠ HyperH1.zero z2DiagMap ∧
        hyperProj z2DiagMap x ≠ H2.zero z2Grp (intTrivMod z2Grp) ∧
        H2.map z2DiagMap (hyperProj z2DiagMap x) = H2.zero z2Grp z2RegPerm) ∧
     (∃ x : HyperH1 (GModHom.zero (zeroMod z2Grp) z2SignMod),
        x ≠ HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod) ∧
        hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod) x =
          hyperProj (GModHom.zero (zeroMod z2Grp) z2SignMod)
            (HyperH1.zero (GModHom.zero (zeroMod z2Grp) z2SignMod)))) := by
  sorry

end OMA.S_mo_396141
