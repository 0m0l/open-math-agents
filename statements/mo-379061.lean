import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_379061

/-!
# MathOverflow 379061: Higher version of the 3x3 lemma for chain complexes

We formalize cochain complexes over abelian groups, chain maps, chain homotopies,
mapping cones, homotopy-commutative squares (`HomotopySquare`), homotopy-commutative
cubes (`HomotopyCube`), and higher 2-homotopy fillings (`CubeFilling`).

Main results established in `main`:
1. **Classical 3x3 lemma**: For any `HomotopySquare` with homotopy `s : v ∘ f ~ g ∘ u`,
   the induced cone map `coneMapHoriz sq : Cone(f) → Cone(g)` commutes strictly with
   canonical inclusions and projections, and the two iterated mapping cones
   `Cone(coneMapHoriz sq)` and `Cone(coneMapHoriz sq.transpose)` are canonically strictly
   chain-isomorphic via `doubleConeMap`.
2. **Higher 3x3x3 lemma**: Given any `HomotopyCube` equipped with a higher 2-homotopy
   filling `H` (`d H - H d = cubeObstruction`), taking mapping cones along the x-axis
   yields a homotopy-commutative cone square with an explicit induced 1-homotopy `R`
   strictly compatible with canonical inclusions and projections, completing to a
   canonical strict chain isomorphism between the two triple mapping cones.
3. **Necessity of the higher 2-homotopy (positive & negative witnesses)**:
   - A non-degenerate `HomotopyCube` with non-zero filling exists.
   - There exists a `HomotopyCube` all six of whose faces commute up to homotopy, yet
     no `CubeFilling` exists and the induced x-cone square admits no chain homotopy
     between `H_1 ∘ G_0` and `G_1 ∘ H_0`.
-/

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero

/-- Subtraction in an abelian group. -/
def AbGroup.sub (A : AbGroup) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

private def ab_add_zero (A : AbGroup) (a : A.Carrier) : PLift (A.add a A.zero = a) :=
  ⟨by rw [A.add_comm, A.zero_add]⟩

private def ab_add_right_neg (A : AbGroup) (a : A.Carrier) : PLift (A.add a (A.neg a) = A.zero) :=
  ⟨by rw [A.add_comm, A.add_left_neg]⟩

private def ab_neg_zero (A : AbGroup) : PLift (A.neg A.zero = A.zero) :=
  ⟨by have h := A.add_left_neg A.zero; rw [(ab_add_zero A _).down] at h; exact h⟩

private def ab_neg_add (A : AbGroup) (u v : A.Carrier) :
    PLift (A.neg (A.add u v) = A.add (A.neg u) (A.neg v)) :=
  ⟨by
    have h1 : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc (A.neg v) u v, A.add_comm (A.neg v) u,
          A.add_assoc u (A.neg v) v, A.add_left_neg v, (ab_add_zero A _).down, A.add_left_neg u]
    have h2 : A.add (A.add (A.add (A.neg u) (A.neg v)) (A.add u v)) (A.neg (A.add u v)) =
        A.add A.zero (A.neg (A.add u v)) :=
      congrArg (fun z => A.add z (A.neg (A.add u v))) h1
    rw [A.add_assoc, (ab_add_right_neg A _).down, (ab_add_zero A _).down, A.zero_add] at h2
    exact h2.symm⟩

/-- Direct sum (biproduct) of two abelian groups. -/
def AbGroup.prod (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_left_neg a := Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

private def abHom_map_zero {A B : AbGroup} (f : AbHom A B) : PLift (f.toFun A.zero = B.zero) :=
  ⟨by
    have h1 := f.map_add A.zero A.zero
    rw [A.zero_add] at h1
    have h2 : B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) =
        B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) :=
      congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h1
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2.symm⟩

private def abHom_map_neg {A B : AbGroup} (f : AbHom A B) (u : A.Carrier) :
    PLift (f.toFun (A.neg u) = B.neg (f.toFun u)) :=
  ⟨by
    have h1 := f.map_add (A.neg u) u
    rw [A.add_left_neg, (abHom_map_zero f).down] at h1
    have h2 : B.add B.zero (B.neg (f.toFun u)) =
        B.add (B.add (f.toFun (A.neg u)) (f.toFun u)) (B.neg (f.toFun u)) :=
      congrArg (fun z => B.add z (B.neg (f.toFun u))) h1
    rw [B.add_assoc, (ab_add_right_neg B _).down, (ab_add_zero B _).down, B.zero_add] at h2
    exact h2.symm⟩

/-- A `ℤ`-graded cochain complex of abelian groups with differential `d^n : obj n → obj (n+1)`. -/
structure Cochain where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- Transport an element along an equality of degrees `k1 = k2`. -/
def degCast (X : Cochain) {k1 k2 : Int} (h : k1 = k2) (x : (X.obj k1).Carrier) :
    (X.obj k2).Carrier :=
  cast (congrArg (fun k => (X.obj k).Carrier) h) x

private def degCast_add (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x y : (X.obj k1).Carrier) :
    PLift (degCast X h ((X.obj k1).add x y) =
      (X.obj k2).add (degCast X h x) (degCast X h y)) :=
  ⟨by subst h; rfl⟩

private def degCast_neg (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x : (X.obj k1).Carrier) :
    PLift (degCast X h ((X.obj k1).neg x) = (X.obj k2).neg (degCast X h x)) :=
  ⟨by subst h; rfl⟩

private def degCast_d (X : Cochain) {k1 k2 : Int} (h : k1 = k2)
    (x : (X.obj k1).Carrier) :
    PLift ((X.d k2).toFun (degCast X h x) =
      degCast X (congrArg (· + 1) h) ((X.d k1).toFun x)) :=
  ⟨by subst h; rfl⟩

/-- Shift `X[1]` of a cochain complex (`(X[1])^n = X^{n+1}`, `d^n = -d_X^{n+1}`). -/
def Cochain.shift (X : Cochain) : Cochain where
  obj n := X.obj (n + 1)
  d n :=
    { toFun := fun x => (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun x)
      map_add := fun x y => by
        rw [(X.d (n + 1)).map_add, (ab_neg_add _ _ _).down] }
  d_sq n x := by
    have hneg := (abHom_map_neg (X.d (n + 1 + 1)) ((X.d (n + 1)).toFun x)).down
    have hsq := X.d_sq (n + 1) x
    have h1 : (X.obj (n + 1 + 1 + 1)).neg
        ((X.d (n + 1 + 1)).toFun ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun x))) =
        (X.obj (n + 1 + 1 + 1)).zero := by
      rw [hneg, hsq, (ab_neg_zero _).down, (ab_neg_zero _).down]
    exact h1

/-- A chain map `f : X → Y` of cochain complexes. -/
structure ChainMap (X Y : Cochain) where
  f : ∀ n : Int, AbHom (X.obj n) (Y.obj n)
  comm : ∀ (n : Int) (x : (X.obj n).Carrier),
    (Y.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((X.d n).toFun x)

/-- Composition of chain maps `g ∘ f`. -/
def ChainMap.comp {X Y Z : Cochain} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f n :=
    { toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
      map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add] }
  comm n x := by
    change (Z.d n).toFun ((g.f n).toFun ((f.f n).toFun x)) =
      (g.f (n + 1)).toFun ((f.f (n + 1)).toFun ((X.d n).toFun x))
    rw [g.comm n ((f.f n).toFun x), f.comm n x]

/-- Shift `f[1] : X[1] → Y[1]` of a chain map. -/
def ChainMap.shift {X Y : Cochain} (f : ChainMap X Y) : ChainMap X.shift Y.shift where
  f n := f.f (n + 1)
  comm n x := by
    change (Y.obj (n + 1 + 1)).neg ((Y.d (n + 1)).toFun ((f.f (n + 1)).toFun x)) =
      (f.f (n + 1 + 1)).toFun ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun x))
    rw [f.comm (n + 1) x, (abHom_map_neg _ _).down]

/-- Strict isomorphism of cochain complexes. -/
structure ChainIso (X Y : Cochain) where
  toMap : ChainMap X Y
  invMap : ChainMap Y X
  left_inv : ∀ (n : Int) (x : (X.obj n).Carrier), (invMap.f n).toFun ((toMap.f n).toFun x) = x
  right_inv : ∀ (n : Int) (y : (Y.obj n).Carrier), (toMap.f n).toFun ((invMap.f n).toFun y) = y

/-- A chain homotopy `h : f ~ g` (`f^n - g^n = d_Y^{n-1} ∘ h^n + h^{n+1} ∘ d_X^n`). -/
structure ChainHomotopy {X Y : Cochain} (f g : ChainMap X Y) where
  h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n - 1))
  homotopy : ∀ (n : Int) (x : (X.obj n).Carrier),
    (Y.obj n).sub ((f.f n).toFun x) ((g.f n).toFun x) =
      (Y.obj n).add
        (degCast Y (by omega : n - 1 + 1 = n) ((Y.d (n - 1)).toFun ((h n).toFun x)))
        (degCast Y (by omega : n + 1 - 1 = n) ((h (n + 1)).toFun ((X.d n).toFun x)))

/-- Mapping cone `Cone(f)` of a chain map `f : X → Y`, with `Cone(f)^n = Y^n ⊕ X^{n+1}`
and differential `(y, x) ↦ (d_Y y + f x, -d_X x)`. -/
def mappingCone {X Y : Cochain} (f : ChainMap X Y) : Cochain where
  obj n := AbGroup.prod (Y.obj n) (X.obj (n + 1))
  d n :=
    { toFun := fun p =>
        ((Y.obj (n + 1)).add ((Y.d n).toFun p.1) ((f.f (n + 1)).toFun p.2),
         (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun p.2))
      map_add := fun p q => by
        apply Prod.ext
        · dsimp only [AbGroup.prod]
          rw [(Y.d n).map_add, (f.f (n + 1)).map_add]
          let A := Y.obj (n + 1)
          let a := (Y.d n).toFun p.1
          let b := (Y.d n).toFun q.1
          let c := (f.f (n + 1)).toFun p.2
          let d := (f.f (n + 1)).toFun q.2
          change A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d)
          rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
        · dsimp only [AbGroup.prod]
          rw [(X.d (n + 1)).map_add, (ab_neg_add _ _ _).down] }
  d_sq n p := by
    apply Prod.ext
    · dsimp only [AbGroup.prod]
      rw [(Y.d (n + 1)).map_add, Y.d_sq n p.1, (Y.obj (n + 1 + 1)).zero_add,
          f.comm (n + 1) p.2, (abHom_map_neg _ _).down, (ab_add_right_neg _ _).down]
    · dsimp only [AbGroup.prod]
      have h1 : (X.obj (n + 1 + 1 + 1)).neg
          ((X.d (n + 1 + 1)).toFun ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).toFun p.2))) =
          (X.obj (n + 1 + 1 + 1)).zero := by
        rw [(abHom_map_neg _ _).down, X.d_sq (n + 1) p.2, (ab_neg_zero _).down, (ab_neg_zero _).down]
      exact h1

/-- Canonical inclusion `ι_f : Y → Cone(f)`, `y ↦ (y, 0)`. -/
def coneIn {X Y : Cochain} (f : ChainMap X Y) : ChainMap Y (mappingCone f) where
  f n :=
    { toFun := fun y => (y, (X.obj (n + 1)).zero)
      map_add := fun _ _ => by
        dsimp only [mappingCone, AbGroup.prod]
        rw [(X.obj (n + 1)).zero_add] }
  comm n _ := by
    apply Prod.ext
    · dsimp only [mappingCone]
      rw [(abHom_map_zero _).down, (ab_add_zero _ _).down]
    · dsimp only [mappingCone]
      rw [(abHom_map_zero _).down, (ab_neg_zero _).down]

/-- Canonical projection `π_f : Cone(f) → X[1]`, `(y, x) ↦ x`. -/
def coneOut {X Y : Cochain} (f : ChainMap X Y) : ChainMap (mappingCone f) X.shift where
  f _ :=
    { toFun := fun p => p.2
      map_add := fun _ _ => rfl }
  comm _ _ := rfl

/-- A square of cochain complexes commuting up to an explicit chain homotopy `s : v ∘ f ~ g ∘ u`. -/
structure HomotopySquare where
  A : Cochain
  B : Cochain
  C : Cochain
  D : Cochain
  f : ChainMap A B
  g : ChainMap C D
  u : ChainMap A C
  v : ChainMap B D
  s : ChainHomotopy (ChainMap.comp v f) (ChainMap.comp g u)

/-- Induced chain map `Cone(f) → Cone(g)` from a homotopy square `(b, a) ↦ (v b + s a, u a)`. -/
def coneMapHoriz (sq : HomotopySquare) : ChainMap (mappingCone sq.f) (mappingCone sq.g) where
  f n :=
    { toFun := fun p =>
        ((sq.D.obj n).add ((sq.v.f n).toFun p.1)
          (degCast sq.D (by omega : n + 1 - 1 = n) ((sq.s.h (n + 1)).toFun p.2)),
         (sq.u.f (n + 1)).toFun p.2)
      map_add := fun p q => by
        apply Prod.ext
        · dsimp only [mappingCone, AbGroup.prod]
          rw [(sq.v.f n).map_add, (sq.s.h (n + 1)).map_add, (degCast_add _ _ _ _).down]
          let M := sq.D.obj n
          let a := (sq.v.f n).toFun p.1
          let b := (sq.v.f n).toFun q.1
          let c := degCast sq.D (by omega : n + 1 - 1 = n) ((sq.s.h (n + 1)).toFun p.2)
          let d := degCast sq.D (by omega : n + 1 - 1 = n) ((sq.s.h (n + 1)).toFun q.2)
          change M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)
          rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
        · dsimp only [mappingCone, AbGroup.prod]
          exact (sq.u.f (n + 1)).map_add p.2 q.2 }
  comm n p := by
    apply Prod.ext
    · dsimp only [mappingCone]
      rw [(sq.D.d n).map_add, (sq.v.f (n + 1)).map_add, sq.v.comm n p.1,
          (abHom_map_neg _ _).down, (degCast_d _ _ _).down, (degCast_neg _ _ _).down]
      have hhom := sq.s.homotopy (n + 1) p.2
      dsimp only [ChainMap.comp, AbGroup.sub] at hhom
      let M := sq.D.obj (n + 1)
      let x1 := (sq.v.f (n + 1)).toFun ((sq.B.d n).toFun p.1)
      let x2 := degCast sq.D (by omega : n + 1 - 1 + 1 = n + 1)
        ((sq.D.d (n + 1 - 1)).toFun ((sq.s.h (n + 1)).toFun p.2))
      let x3 := (sq.g.f (n + 1)).toFun ((sq.u.f (n + 1)).toFun p.2)
      let x4 := (sq.v.f (n + 1)).toFun ((sq.f.f (n + 1)).toFun p.2)
      let x5 := degCast sq.D (by omega : n + 1 + 1 - 1 = n + 1)
        ((sq.s.h (n + 1 + 1)).toFun ((sq.A.d (n + 1)).toFun p.2))
      change M.add (M.add x1 x2) x3 = M.add (M.add x1 x4) (M.neg x5)
      change M.add x4 (M.neg x3) = M.add x2 x5 at hhom
      have hmid : M.add x2 x3 = M.add x4 (M.neg x5) := by
        have h1 : M.add (M.add x4 (M.neg x3)) (M.add x3 (M.neg x5)) =
            M.add (M.add x2 x5) (M.add x3 (M.neg x5)) :=
          congrArg (fun z => M.add z (M.add x3 (M.neg x5))) hhom
        have hl : M.add (M.add x4 (M.neg x3)) (M.add x3 (M.neg x5)) = M.add x4 (M.neg x5) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg x3) x3 (M.neg x5), M.add_left_neg, M.zero_add]
        have hr : M.add (M.add x2 x5) (M.add x3 (M.neg x5)) = M.add x2 x3 := by
          rw [M.add_assoc, M.add_comm x3 (M.neg x5), ← M.add_assoc x5 (M.neg x5) x3,
              (ab_add_right_neg _ _).down, M.zero_add]
        rw [hl, hr] at h1
        exact h1.symm
      rw [M.add_assoc, hmid, ← M.add_assoc]
    · dsimp only [mappingCone]
      rw [sq.u.comm (n + 1) p.2, (abHom_map_neg _ _).down]

/-- Transpose of a `HomotopySquare` (swapping horizontal and vertical directions, negating `s`). -/
def HomotopySquare.transpose (sq : HomotopySquare) : HomotopySquare where
  A := sq.A
  B := sq.C
  C := sq.B
  D := sq.D
  f := sq.u
  g := sq.v
  u := sq.f
  v := sq.g
  s :=
    { h := fun n =>
        { toFun := fun x => (sq.D.obj (n - 1)).neg ((sq.s.h n).toFun x)
          map_add := fun x y => by rw [(sq.s.h n).map_add, (ab_neg_add _ _ _).down] }
      homotopy := fun n x => by
        have hhom := sq.s.homotopy n x
        dsimp only [ChainMap.comp, AbGroup.sub] at hhom ⊢
        rw [(abHom_map_neg _ _).down, (degCast_neg _ _ _).down, (degCast_neg _ _ _).down]
        let M := sq.D.obj n
        let u1 := (sq.g.f n).toFun ((sq.u.f n).toFun x)
        let u2 := (sq.v.f n).toFun ((sq.f.f n).toFun x)
        let v1 := degCast sq.D (by omega : n - 1 + 1 = n)
          ((sq.D.d (n - 1)).toFun ((sq.s.h n).toFun x))
        let v2 := degCast sq.D (by omega : n + 1 - 1 = n)
          ((sq.s.h (n + 1)).toFun ((sq.A.d n).toFun x))
        change M.add u1 (M.neg u2) = M.add (M.neg v1) (M.neg v2)
        change M.add u2 (M.neg u1) = M.add v1 v2 at hhom
        have hsum : M.add (M.add u1 (M.neg u2)) (M.add u2 (M.neg u1)) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg u2) u2 (M.neg u1), M.add_left_neg,
              M.zero_add, (ab_add_right_neg _ _).down]
        have hsum2 : M.add (M.add (M.neg v1) (M.neg v2)) (M.add v1 v2) = M.zero := by
          rw [← (ab_neg_add _ _ _).down, M.add_left_neg]
        rw [hhom] at hsum
        have h3 : M.add (M.add (M.add u1 (M.neg u2)) (M.add v1 v2))
            (M.add (M.neg v1) (M.neg v2)) =
            M.add M.zero (M.add (M.neg v1) (M.neg v2)) :=
          congrArg (fun z => M.add z (M.add (M.neg v1) (M.neg v2))) hsum
        rw [M.add_assoc, M.add_comm (M.add v1 v2), hsum2, (ab_add_zero _ _).down, M.zero_add] at h3
        exact h3 }

/-- A 3-dimensional cube of cochain complexes whose 6 faces commute up to explicit 1-homotopies. -/
structure HomotopyCube where
  X000 : Cochain
  X100 : Cochain
  X010 : Cochain
  X001 : Cochain
  X110 : Cochain
  X101 : Cochain
  X011 : Cochain
  X111 : Cochain
  f00 : ChainMap X000 X100
  f10 : ChainMap X010 X110
  f01 : ChainMap X001 X101
  f11 : ChainMap X011 X111
  g00 : ChainMap X000 X010
  g10 : ChainMap X100 X110
  g01 : ChainMap X001 X011
  g11 : ChainMap X101 X111
  h00 : ChainMap X000 X001
  h10 : ChainMap X100 X101
  h01 : ChainMap X010 X011
  h11 : ChainMap X110 X111
  s0 : ChainHomotopy (ChainMap.comp g10 f00) (ChainMap.comp f10 g00)
  s1 : ChainHomotopy (ChainMap.comp g11 f01) (ChainMap.comp f11 g01)
  t0 : ChainHomotopy (ChainMap.comp h10 f00) (ChainMap.comp f01 h00)
  t1 : ChainHomotopy (ChainMap.comp h11 f10) (ChainMap.comp f11 h01)
  r0 : ChainHomotopy (ChainMap.comp h01 g00) (ChainMap.comp g01 h00)
  r1 : ChainHomotopy (ChainMap.comp h11 g10) (ChainMap.comp g11 h10)

/-- The 4 faces of a `HomotopyCube` along the x-axis as `HomotopySquare`s. -/
def HomotopyCube.xyFace0 (C : HomotopyCube) : HomotopySquare :=
  ⟨C.X000, C.X100, C.X010, C.X110, C.f00, C.f10, C.g00, C.g10, C.s0⟩

def HomotopyCube.xyFace1 (C : HomotopyCube) : HomotopySquare :=
  ⟨C.X001, C.X101, C.X011, C.X111, C.f01, C.f11, C.g01, C.g11, C.s1⟩

def HomotopyCube.xzFace0 (C : HomotopyCube) : HomotopySquare :=
  ⟨C.X000, C.X100, C.X001, C.X101, C.f00, C.f01, C.h00, C.h10, C.t0⟩

def HomotopyCube.xzFace1 (C : HomotopyCube) : HomotopySquare :=
  ⟨C.X010, C.X110, C.X011, C.X111, C.f10, C.f11, C.h01, C.h11, C.t1⟩

/-- The degree `-1` obstruction map `Ω^n : X000^n → X111^{n-1}` measuring failure of the
6 face homotopies to assemble into a coherent 3-cube. -/
def cubeObstruction (C : HomotopyCube) (n : Int) (x : (C.X000.obj n).Carrier) :
    (C.X111.obj (n - 1)).Carrier :=
  let M := C.X111.obj (n - 1)
  let a1 := (C.h11.f (n - 1)).toFun ((C.s0.h n).toFun x)
  let a2 := (C.t1.h n).toFun ((C.g00.f n).toFun x)
  let a3 := (C.g11.f (n - 1)).toFun ((C.t0.h n).toFun x)
  let a4 := (C.s1.h n).toFun ((C.h00.f n).toFun x)
  let a5 := (C.f11.f (n - 1)).toFun ((C.r0.h n).toFun x)
  let a6 := (C.r1.h n).toFun ((C.f00.f n).toFun x)
  M.add (M.add (M.sub a1 a3) (M.sub a2 a4)) (M.sub a5 a6)

/-- A higher 2-homotopy filling `H^n : X000^n → X111^{n-2}` of a `HomotopyCube`,
satisfying `d H - H d = cubeObstruction`. -/
structure CubeFilling (C : HomotopyCube) where
  H : ∀ n : Int, AbHom (C.X000.obj n) (C.X111.obj (n - 2))
  filling : ∀ (n : Int) (x : (C.X000.obj n).Carrier),
    (C.X111.obj (n - 1)).sub
      (degCast C.X111 (by omega : n - 2 + 1 = n - 1) ((C.X111.d (n - 2)).toFun ((H n).toFun x)))
      (degCast C.X111 (by omega : n + 1 - 2 = n - 1) ((H (n + 1)).toFun ((C.X000.d n).toFun x))) =
    cubeObstruction C n x

/-- Canonical strict chain isomorphism `Cone(coneMapHoriz sq) ≅ Cone(coneMapHoriz sq.transpose)`
given by `((d, c), (b, a)) ↦ ((d, b), (c, -a))`. -/
def doubleConeMap (sq : HomotopySquare) (n : Int) :
    ((mappingCone (coneMapHoriz sq)).obj n).Carrier →
    ((mappingCone (coneMapHoriz sq.transpose)).obj n).Carrier :=
  fun p => ((p.1.1, p.2.1), (p.1.2, (sq.A.obj (n + 1 + 1)).neg p.2.2))

theorem main :
    -- Part 1: Classical 3x3 lemma with strict cone commutativity and canonical double-cone iso
    (∀ sq : HomotopySquare,
      (∀ n y, ((ChainMap.comp (coneMapHoriz sq) (coneIn sq.f)).f n).toFun y =
        ((ChainMap.comp (coneIn sq.g) sq.v).f n).toFun y) ∧
      (∀ n p, ((ChainMap.comp (coneOut sq.g) (coneMapHoriz sq)).f n).toFun p =
        ((ChainMap.comp (ChainMap.shift sq.u) (coneOut sq.f)).f n).toFun p) ∧
      (∃ iso : ChainIso (mappingCone (coneMapHoriz sq))
          (mappingCone (coneMapHoriz sq.transpose)),
        ∀ n p, (iso.toMap.f n).toFun p = doubleConeMap sq n p)) ∧
    -- Part 2: Higher 3x3x3 lemma from any HomotopyCube with a higher 2-homotopy filling
    (∀ (C : HomotopyCube) (fill : CubeFilling C),
      ∃ R : ChainHomotopy
          (ChainMap.comp (coneMapHoriz C.xzFace1) (coneMapHoriz C.xyFace0))
          (ChainMap.comp (coneMapHoriz C.xyFace1) (coneMapHoriz C.xzFace0)),
        (∀ n y,
          (R.h n).toFun (((coneIn C.f00).f n).toFun y) =
            ((coneIn C.f11).f (n - 1)).toFun ((C.r1.h n).toFun y)) ∧
        (∀ n p,
          ((coneOut C.f11).f (n - 1)).toFun ((R.h n).toFun p) =
            (C.X011.obj (n - 1 + 1)).neg
              (degCast C.X011 (by omega : n + 1 - 1 = n - 1 + 1)
                ((C.r0.h (n + 1)).toFun (((coneOut C.f00).f n).toFun p)))) ∧
        (let coneSq : HomotopySquare :=
          ⟨mappingCone C.f00, mappingCone C.f10, mappingCone C.f01, mappingCone C.f11,
           coneMapHoriz C.xyFace0, coneMapHoriz C.xyFace1,
           coneMapHoriz C.xzFace0, coneMapHoriz C.xzFace1, R⟩
         ∃ iso3 : ChainIso (mappingCone (coneMapHoriz coneSq))
             (mappingCone (coneMapHoriz coneSq.transpose)),
           ∀ n p, (iso3.toMap.f n).toFun p = doubleConeMap coneSq n p)) ∧
    -- Part 3: Positive witness (non-degenerate filled cube) and negative witness (unfillable cube)
    ((∃ (C : HomotopyCube) (fill : CubeFilling C) (x : (C.X000.obj 0).Carrier),
        x ≠ (C.X000.obj 0).zero ∧
        (fill.H 0).toFun x ≠ (C.X111.obj (0 - 2)).zero) ∧
     (∃ (C : HomotopyCube),
        (IsEmpty (CubeFilling C)) ∧
        (IsEmpty (ChainHomotopy
          (ChainMap.comp (coneMapHoriz C.xzFace1) (coneMapHoriz C.xyFace0))
          (ChainMap.comp (coneMapHoriz C.xyFace1) (coneMapHoriz C.xzFace0)))))) := by
  sorry

end OMA.S_mo_379061
