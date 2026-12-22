import Mathlib.Init

/-!
# MathOverflow 261550: Relation between Galois and Etale Cohomologies

This file formalizes the canonical comparison maps
`alpha^i : H^i(pi, Z/n) -> H^i_et(X, Z/n)` between Galois (group) cohomology of the
etale fundamental group `pi` and etale cohomology of `X` (e.g., `X = Spec O_F`):

1. **Bar-to-Cech Cochain Isomorphism for Galois Covers**: For any group `G` and `G`-module `M`,
   the inhomogeneous bar cochain complex `C^n(G, M)` is canonically isomorphic as a cochain
   complex to the homogeneous Galois Cech cochain complex `Cech^n(G, M)` of a `G`-torsor,
   inducing natural cohomology isomorphisms in every degree `i >= 0`.
2. **Cartan-Leray / Hochschild-Serre Edge Maps & Inflation Naturality**: For any first-quadrant
   bicomplex `K^{p,q}` (in particular the Cartan-Leray bicomplex `K^{p,q} = C^p(G, I^q)` of an
   acyclic resolution `I^bullet` on a Galois cover `Y -> X`), the canonical edge cochain map
   `vertKerComplex K -> totComplex K` induces comparison maps `alpha^i : H^i(G, M) -> H^i(Tot K)`
   in all degrees `i >= 0`, natural under inflation along group homomorphisms `phi : G' -> G`.
3. **Hochschild-Serre Five-Term Exact Sequence**: Directly from the bicomplex `K^{p,q}`:
   - `alpha^0` is bijective;
   - `alpha^1` is always injective, with `im(alpha^1) = ker(res^1)`;
   - the transgression relation `d_2^{0,1} : E_2^{0,1} -> E_2^{2,0}` is functional (`exists!`)
     with `im(res^1) = ker(d_2^{0,1})` and `ker(alpha^2) = im(d_2^{0,1})`;
   - consequently, when `H^1_v(K, 0) = 0` (as in the universal etale cover limit where
     `lim H^1_et(Y, Z/n) = 0`), `alpha^1` is an isomorphism and `alpha^2` is injective.
4. **Concrete `Z/2Z` Witnesses**:
   - Trivial group `G = 1` with `H^2_v = Z/2Z` (mirroring `X = Spec Z`): `alpha^2` is
     injective yet not surjective (`H^2(Tot K)` has distinct elements while `H^2(1, Z/2)` is trivial).
   - Nontrivial `G = Z/2Z` acting trivially on `Z/2Z`: explicit nonzero classes in
     `H^1(Z/2, Z/2)` and `H^2(Z/2, Z/2)` mapped to distinct classes under `alpha^1` and `alpha^2`.
-/

namespace OMA.S_mo_261550

/-- An abelian group from first principles. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ a b : A.Carrier, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- A group from first principles. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A homomorphism of groups. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A left `G`-module structure on an abelian group. -/
structure GrpMod (G : Grp) where
  ab : AbGroup
  act : G.Carrier → ab.Carrier → ab.Carrier
  act_one : ∀ m : ab.Carrier, act G.one m = m
  act_mul : ∀ (g h : G.Carrier) (m : ab.Carrier), act (G.mul g h) m = act g (act h m)
  act_add : ∀ (g : G.Carrier) (m1 m2 : ab.Carrier),
    act g (ab.add m1 m2) = ab.add (act g m1) (act g m2)

/-- A `G`-equivariant homomorphism of `G`-modules. -/
structure GrpModHom {G : Grp} (M N : GrpMod G) where
  toAbHom : AbHom M.ab N.ab
  map_act : ∀ (g : G.Carrier) (m : M.ab.Carrier),
    toAbHom.toFun (M.act g m) = N.act g (toAbHom.toFun m)

/-- Pullback (restriction) of a `G`-module along a group homomorphism `phi : G' -> G`. -/
def restrictMod {G' G : Grp} (phi : GrpHom G' G) (M : GrpMod G) : GrpMod G' where
  ab := M.ab
  act := fun g m => M.act (phi.toFun g) m
  act_one := fun m => by rw [phi.map_one, M.act_one]
  act_mul := fun g h m => by rw [phi.map_mul, M.act_mul]
  act_add := fun g m1 m2 => M.act_add (phi.toFun g) m1 m2

/-- Trivial `G`-module structure on an abelian group `A`. -/
def trivialMod (G : Grp) (A : AbGroup) : GrpMod G where
  ab := A
  act := fun _ a => a
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl

/-- A cochain complex of abelian groups concentrated in degrees `>= 0`. -/
structure CochainComplex where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Nat) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- A cochain complex structure on a prescribed sequence of abelian groups. -/
structure CochainComplexOn (Obj : Nat → AbGroup) where
  d : ∀ n : Nat, AbHom (Obj n) (Obj (n + 1))
  d_sq : ∀ (n : Nat) (x : (Obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (Obj (n + 2)).zero

/-- Convert a `CochainComplexOn Obj` to a `CochainComplex`. -/
def CochainComplexOn.toCC {Obj : Nat → AbGroup} (C : CochainComplexOn Obj) : CochainComplex where
  obj := Obj
  d := C.d
  d_sq := C.d_sq

/-- A morphism of cochain complexes. -/
structure CochainMap (C D : CochainComplex) where
  f : ∀ n : Nat, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj n).Carrier),
    (D.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((C.d n).toFun x)

/-- An isomorphism of cochain complexes. -/
structure CochainIso (C D : CochainComplex) where
  toMap : CochainMap C D
  invMap : CochainMap D C
  left_inv : ∀ (n : Nat) (x : (C.obj n).Carrier),
    (invMap.f n).toFun ((toMap.f n).toFun x) = x
  right_inv : ∀ (n : Nat) (y : (D.obj n).Carrier),
    (toMap.f n).toFun ((invMap.f n).toFun y) = y

/-- A cochain complex of `G`-modules (modeling a resolution on a Galois cover `Y -> X`). -/
structure GrpModComplex (G : Grp) where
  obj : Nat → GrpMod G
  d : ∀ n : Nat, GrpModHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Nat) (x : (obj n).ab.Carrier),
    (d (n + 1)).toAbHom.toFun ((d n).toAbHom.toFun x) = (obj (n + 2)).ab.zero

/-- Pullback of a complex of `G`-modules along `phi : G' -> G`. -/
def restrictModComplex {G' G : Grp} (phi : GrpHom G' G) (I : GrpModComplex G) :
    GrpModComplex G' where
  obj := fun q => restrictMod phi (I.obj q)
  d := fun q =>
    { toAbHom := (I.d q).toAbHom
      map_act := fun g m => (I.d q).map_act (phi.toFun g) m }
  d_sq := I.d_sq

/-- `n`-cocycles of a cochain complex. -/
def Cocycle (C : CochainComplex) (n : Nat) : Type :=
  { x : (C.obj n).Carrier // (C.d n).toFun x = (C.obj (n + 1)).zero }

/-- Cohomologous relation on `n`-cocycles. -/
def Cohomologous (C : CochainComplex) (n : Nat) (z1 z2 : Cocycle C n) : Prop :=
  match n, z1, z2 with
  | 0, z1, z2 => z1.1 = z2.1
  | k + 1, z1, z2 =>
      ∃ b : (C.obj k).Carrier,
        (C.d k).toFun b = (C.obj (k + 1)).add z1.1 ((C.obj (k + 1)).neg z2.1)

/-- The `n`-th cohomology set `H^n(C)`. -/
def Cohomology (C : CochainComplex) (n : Nat) : Type :=
  Quot (Cohomologous C n)

/-- Zero cohomology class in `H^n(C)`. -/
def cohZero (C : CochainComplex) (n : Nat) : Cohomology C n :=
  Quot.mk (Cohomologous C n)
    ⟨(C.obj n).zero, by
      have h0 : (C.d n).toFun (C.obj n).zero =
          (C.obj (n + 1)).add ((C.d n).toFun (C.obj n).zero) ((C.d n).toFun (C.obj n).zero) := by
        rw [← (C.d n).map_add, (C.obj n).zero_add]
      have h1 := congrArg (fun u => (C.obj (n + 1)).add u ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))) h0
      rw [(C.obj (n + 1)).add_neg, (C.obj (n + 1)).add_assoc, (C.obj (n + 1)).add_neg,
          (C.obj (n + 1)).add_comm, (C.obj (n + 1)).zero_add] at h1
      exact h1.symm⟩

/-- Induced map on cohomology `H^n(C) -> H^n(D)` from a cochain map. -/
def cohomologyMap {C D : CochainComplex} (φ : CochainMap C D) (n : Nat) :
    Cohomology C n → Cohomology D n :=
  Quot.lift
    (fun z => Quot.mk (Cohomologous D n)
      ⟨(φ.f n).toFun z.1, by
        rw [φ.comm n z.1, z.2]
        have h0 : (φ.f (n + 1)).toFun (C.obj (n + 1)).zero =
            (D.obj (n + 1)).add ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero)
              ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero) := by
          rw [← (φ.f (n + 1)).map_add, (C.obj (n + 1)).zero_add]
        have h1 := congrArg (fun u => (D.obj (n + 1)).add u
            ((D.obj (n + 1)).neg ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero))) h0
        rw [(D.obj (n + 1)).add_neg, (D.obj (n + 1)).add_assoc, (D.obj (n + 1)).add_neg,
            (D.obj (n + 1)).add_comm, (D.obj (n + 1)).zero_add] at h1
        exact h1.symm⟩)
    (fun z1 z2 h => by
      apply Quot.sound
      cases n with
      | zero =>
          exact congrArg (φ.f 0).toFun h
      | succ k =>
          rcases h with ⟨b, hb⟩
          refine ⟨(φ.f k).toFun b, ?_⟩
          rw [φ.comm k b, hb, (φ.f (k + 1)).map_add]
          have hneg : (φ.f (k + 1)).toFun ((C.obj (k + 1)).neg z2.1) =
              (D.obj (k + 1)).neg ((φ.f (k + 1)).toFun z2.1) := by
            have hsum : (D.obj (k + 1)).add ((φ.f (k + 1)).toFun z2.1)
                ((φ.f (k + 1)).toFun ((C.obj (k + 1)).neg z2.1)) = (D.obj (k + 1)).zero := by
              rw [← (φ.f (k + 1)).map_add, (C.obj (k + 1)).add_neg]
              have h0 : (φ.f (k + 1)).toFun (C.obj (k + 1)).zero =
                  (D.obj (k + 1)).add ((φ.f (k + 1)).toFun (C.obj (k + 1)).zero)
                    ((φ.f (k + 1)).toFun (C.obj (k + 1)).zero) := by
                rw [← (φ.f (k + 1)).map_add, (C.obj (k + 1)).zero_add]
              have h1 := congrArg (fun u => (D.obj (k + 1)).add u
                  ((D.obj (k + 1)).neg ((φ.f (k + 1)).toFun (C.obj (k + 1)).zero))) h0
              rw [(D.obj (k + 1)).add_neg, (D.obj (k + 1)).add_assoc, (D.obj (k + 1)).add_neg,
                  (D.obj (k + 1)).add_comm, (D.obj (k + 1)).zero_add] at h1
              exact h1.symm
            have h2 := congrArg (fun u => (D.obj (k + 1)).add ((D.obj (k + 1)).neg ((φ.f (k + 1)).toFun z2.1)) u) hsum
            rw [← (D.obj (k + 1)).add_assoc, (D.obj (k + 1)).add_comm ((D.obj (k + 1)).neg _),
                (D.obj (k + 1)).add_neg, (D.obj (k + 1)).zero_add,
                (D.obj (k + 1)).add_comm, (D.obj (k + 1)).zero_add] at h2
            exact h2
          rw [hneg])

/-- Alternating sum `a_0 - a_1 + a_2 - ...` in an abelian group. -/
def altSum (A : AbGroup) : ∀ {k : Nat}, (Fin k → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | _ + 1, a => A.add (a ⟨0, Nat.zero_lt_succ _⟩) (A.neg (altSum A (fun j => a j.succ)))

/-- Skip index `i : Fin (n + 2)` in `Fin (n + 1) -> Fin (n + 2)`. -/
def skipFin {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) : Fin (n + 2) :=
  if _ : j.val < i.val then
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Homogeneous `n`-cochains of a Galois `G`-torsor: `G`-equivariant maps `G^{n+1} -> M`. -/
def CechCochain (G : Grp) (M : GrpMod G) (n : Nat) : Type :=
  { F : (Fin (n + 1) → G.Carrier) → M.ab.Carrier //
    ∀ (g : G.Carrier) (x : Fin (n + 1) → G.Carrier),
      F (fun i => G.mul g (x i)) = M.act g (F x) }

/-- Inhomogeneous bar `n`-cochains: arbitrary functions `G^n -> M`. -/
def BarCochain (G : Grp) (M : GrpMod G) (n : Nat) : Type :=
  (Fin n → G.Carrier) → M.ab.Carrier

/-- Abelian group structure on inhomogeneous bar `n`-cochains. -/
def barAb (G : Grp) (M : GrpMod G) (n : Nat) : AbGroup where
  Carrier := BarCochain G M n
  zero := fun _ => M.ab.zero
  add := fun f1 f2 g => M.ab.add (f1 g) (f2 g)
  neg := fun f g => M.ab.neg (f g)
  add_assoc := fun a b c => funext fun g => M.ab.add_assoc (a g) (b g) (c g)
  add_comm := fun a b => funext fun g => M.ab.add_comm (a g) (b g)
  zero_add := fun a => funext fun g => M.ab.zero_add (a g)
  add_neg := fun a => funext fun g => M.ab.add_neg (a g)

/-- Abelian group structure on homogeneous Cech `n`-cochains. -/
def cechAb (G : Grp) (M : GrpMod G) (n : Nat) : AbGroup where
  Carrier := CechCochain G M n
  zero := ⟨fun _ => M.ab.zero, fun g _ => by
    have h0 : M.act g M.ab.zero = M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero) := by
      rw [← M.act_add, M.ab.zero_add]
    have h1 := congrArg (fun u => M.ab.add u (M.ab.neg (M.act g M.ab.zero))) h0
    rw [M.ab.add_neg, M.ab.add_assoc, M.ab.add_neg, M.ab.add_comm, M.ab.zero_add] at h1
    exact h1⟩
  add := fun F1 F2 => ⟨fun x => M.ab.add (F1.1 x) (F2.1 x), fun g x => by
    dsimp only
    rw [F1.2 g x, F2.2 g x, M.act_add]⟩
  neg := fun F => ⟨fun x => M.ab.neg (F.1 x), fun g x => by
    dsimp only
    rw [F.2 g x]
    have hsum : M.ab.add (M.act g (F.1 x)) (M.act g (M.ab.neg (F.1 x))) = M.ab.zero := by
      rw [← M.act_add, M.ab.add_neg]
      have h0 : M.act g M.ab.zero = M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero) := by
        rw [← M.act_add, M.ab.zero_add]
      have h1 := congrArg (fun u => M.ab.add u (M.ab.neg (M.act g M.ab.zero))) h0
      rw [M.ab.add_neg, M.ab.add_assoc, M.ab.add_neg, M.ab.add_comm, M.ab.zero_add] at h1
      exact h1.symm
    have h2 := congrArg (fun u => M.ab.add (M.ab.neg (M.act g (F.1 x))) u) hsum
    rw [← M.ab.add_assoc, M.ab.add_comm (M.ab.neg _), M.ab.add_neg, M.ab.zero_add,
        M.ab.add_comm, M.ab.zero_add] at h2
    exact h2.symm⟩
  add_assoc := fun a b c => Subtype.ext (funext fun x => M.ab.add_assoc (a.1 x) (b.1 x) (c.1 x))
  add_comm := fun a b => Subtype.ext (funext fun x => M.ab.add_comm (a.1 x) (b.1 x))
  zero_add := fun a => Subtype.ext (funext fun x => M.ab.zero_add (a.1 x))
  add_neg := fun a => Subtype.ext (funext fun x => M.ab.add_neg (a.1 x))

/-- Standard inhomogeneous bar coboundary `d^n : C^n(G, M) -> C^{n+1}(G, M)`. -/
def barDiffFun (G : Grp) (M : GrpMod G) (n : Nat) (f : BarCochain G M n)
    (g : Fin (n + 1) → G.Carrier) : M.ab.Carrier :=
  altSum M.ab (fun i : Fin (n + 2) =>
    if _ : i.val = 0 then
      M.act (g ⟨0, Nat.zero_lt_succ n⟩) (f (fun j => g j.succ))
    else if _ : i.val = n + 1 then
      f (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    else
      f (fun j =>
        if _ : j.val + 1 < i.val then
          g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        else if _ : j.val + 1 = i.val then
          G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        else
          g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

/-- Standard homogeneous Cech coboundary `delta^n : Cech^n(G, M) -> Cech^{n+1}(G, M)`. -/
def cechDiffFun (G : Grp) (M : GrpMod G) (n : Nat) (F : CechCochain G M n)
    (x : Fin (n + 2) → G.Carrier) : M.ab.Carrier :=
  altSum M.ab (fun i : Fin (n + 2) => F.1 (fun j => x (skipFin i j)))

/-- A first-quadrant commuting bicomplex `K^{p,q}` (`p, q >= 0`). -/
structure FirstQuadBicomplex where
  obj : Nat → Nat → AbGroup
  dh : ∀ p q : Nat, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p q : Nat, AbHom (obj p q) (obj p (q + 1))
  dh_sq : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (dh (p + 1) q).toFun ((dh p q).toFun x) = (obj (p + 2) q).zero
  dv_sq : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (dv p (q + 1)).toFun ((dv p q).toFun x) = (obj p (q + 2)).zero
  comm : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (dv (p + 1) q).toFun ((dh p q).toFun x) = (dh p (q + 1)).toFun ((dv p q).toFun x)

/-- A first-quadrant commuting bicomplex on prescribed abelian groups `Obj p q`. -/
structure FirstQuadBicomplexOn (Obj : Nat → Nat → AbGroup) where
  dh : ∀ p q : Nat, AbHom (Obj p q) (Obj (p + 1) q)
  dv : ∀ p q : Nat, AbHom (Obj p q) (Obj p (q + 1))
  dh_sq : ∀ (p q : Nat) (x : (Obj p q).Carrier),
    (dh (p + 1) q).toFun ((dh p q).toFun x) = (Obj (p + 2) q).zero
  dv_sq : ∀ (p q : Nat) (x : (Obj p q).Carrier),
    (dv p (q + 1)).toFun ((dv p q).toFun x) = (Obj p (q + 2)).zero
  comm : ∀ (p q : Nat) (x : (Obj p q).Carrier),
    (dv (p + 1) q).toFun ((dh p q).toFun x) = (dh p (q + 1)).toFun ((dv p q).toFun x)

/-- Convert a `FirstQuadBicomplexOn Obj` to a `FirstQuadBicomplex`. -/
def FirstQuadBicomplexOn.toBC {Obj : Nat → Nat → AbGroup} (K : FirstQuadBicomplexOn Obj) :
    FirstQuadBicomplex where
  obj := Obj
  dh := K.dh
  dv := K.dv
  dh_sq := K.dh_sq
  dv_sq := K.dv_sq
  comm := K.comm

/-- A morphism of first-quadrant bicomplexes. -/
structure BicomplexMap (K L : FirstQuadBicomplex) where
  f : ∀ p q : Nat, AbHom (K.obj p q) (L.obj p q)
  comm_h : ∀ (p q : Nat) (x : (K.obj p q).Carrier),
    (L.dh p q).toFun ((f p q).toFun x) = (f (p + 1) q).toFun ((K.dh p q).toFun x)
  comm_v : ∀ (p q : Nat) (x : (K.obj p q).Carrier),
    (L.dv p q).toFun ((f p q).toFun x) = (f p (q + 1)).toFun ((K.dv p q).toFun x)

/-- The `p`-th vertical column `K^{p, bullet}` as a cochain complex. -/
def colComplex (K : FirstQuadBicomplex) (p : Nat) : CochainComplex where
  obj := fun q => K.obj p q
  d := fun q => K.dv p q
  d_sq := fun q x => K.dv_sq p q x

/-- The `E_2^{0,1}` term: classes in `H^1(K^{0, bullet})` killed by `d_h` in `H^1(K^{1, bullet})`. -/
def E201 (K : FirstQuadBicomplex) : Type :=
  let dhMap : CochainMap (colComplex K 0) (colComplex K 1) :=
    { f := fun q => K.dh 0 q
      comm := fun q x => K.comm 0 q x }
  { c : Cohomology (colComplex K 0) 1 //
    cohomologyMap dhMap 1 c = cohZero (colComplex K 1) 1 }

/-- Total `n`-cochains of a first-quadrant bicomplex: families `x_{p,q}` for `p + q = n`. -/
def TotObj (K : FirstQuadBicomplex) (n : Nat) : Type :=
  ∀ (p q : Nat), p + q = n → (K.obj p q).Carrier

/-- Cyclic group `Z/2Z` on `Bool`. -/
def z2Ab : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

/-- Cyclic group `Z/2Z` as a multiplicative group on `Bool`. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Trivial group `1` on `Unit`. -/
def unitGrp : Grp where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

/-- Main theorem for MathOverflow 261550:
First-principles construction and exactness properties of the canonical comparison maps
`H^i(pi, Z/n) -> H^i_et(X, Z/n)` from Galois cohomology to etale cohomology. -/
theorem main :
    ∃ (barComplex : ∀ (G : Grp) (M : GrpMod G), CochainComplexOn (barAb G M))
      (cechComplex : ∀ (G : Grp) (M : GrpMod G), CochainComplexOn (cechAb G M))
      (vertKerComplex : FirstQuadBicomplex → CochainComplex)
      (totComplex : FirstQuadBicomplex → CochainComplex)
      (edgeMap : ∀ K : FirstQuadBicomplex, CochainMap (vertKerComplex K) (totComplex K))
      (cartanLeray : ∀ (G : Grp) (I : GrpModComplex G),
        FirstQuadBicomplexOn (fun p q => barAb G (I.obj q) p))
      (inflationBicomplex : ∀ {G' G : Grp} (phi : GrpHom G' G) (I : GrpModComplex G),
        BicomplexMap (cartanLeray G I).toBC (cartanLeray G' (restrictModComplex phi I)).toBC)
      (res1 : ∀ K : FirstQuadBicomplex, Cohomology (totComplex K) 1 → E201 K)
      (transgressionRel : ∀ K : FirstQuadBicomplex,
        E201 K → Cohomology (vertKerComplex K) 2 → Prop),
      -- Part 1: Exact bar-to-Cech cochain isomorphism for every group G and G-module M.
      (∀ (G : Grp) (M : GrpMod G),
        (∀ n (f : BarCochain G M n) (g : Fin (n + 1) → G.Carrier),
          ((barComplex G M).d n).toFun f g = barDiffFun G M n f g) ∧
        (∀ n (F : CechCochain G M n) (x : Fin (n + 2) → G.Carrier),
          (((cechComplex G M).d n).toFun F).1 x = cechDiffFun G M n F x) ∧
        Nonempty (CochainIso (barComplex G M).toCC (cechComplex G M).toCC)) ∧
      -- Part 2: Cartan-Leray bicomplex & natural edge comparison maps under inflation.
      (∀ (K : FirstQuadBicomplex) (n : Nat),
        ((vertKerComplex K).obj n).Carrier =
          { x : (K.obj n 0).Carrier // (K.dv n 0).toFun x = (K.obj n 1).zero } ∧
        ((totComplex K).obj n).Carrier = TotObj K n) ∧
      (∀ {G' G : Grp} (phi : GrpHom G' G) (I : GrpModComplex G),
        (∀ (p q : Nat) (f : BarCochain G (I.obj q) p) (g : Fin p → G'.Carrier),
          ((inflationBicomplex phi I).f p q).toFun f g = f (fun i => phi.toFun (g i))) ∧
        ∃ (infVert : CochainMap (vertKerComplex (cartanLeray G I).toBC)
            (vertKerComplex (cartanLeray G' (restrictModComplex phi I)).toBC))
          (infTot : CochainMap (totComplex (cartanLeray G I).toBC)
            (totComplex (cartanLeray G' (restrictModComplex phi I)).toBC)),
          ∀ (n : Nat) (c : Cohomology (vertKerComplex (cartanLeray G I).toBC) n),
            cohomologyMap infTot n (cohomologyMap (edgeMap (cartanLeray G I).toBC) n c) =
              cohomologyMap (edgeMap (cartanLeray G' (restrictModComplex phi I)).toBC) n
                (cohomologyMap infVert n c)) ∧
      -- Part 3: Hochschild-Serre five-term exact sequence for every first-quadrant bicomplex K.
      (∀ K : FirstQuadBicomplex,
        let a0 := cohomologyMap (edgeMap K) 0
        let a1 := cohomologyMap (edgeMap K) 1
        let a2 := cohomologyMap (edgeMap K) 2
        -- (3a) alpha^0 is bijective
        (∀ x y, a0 x = a0 y → x = y) ∧
        (∀ y, ∃ x, a0 x = y) ∧
        -- (3b) alpha^1 is injective and im(alpha^1) = ker(res^1)
        (∀ x y, a1 x = a1 y → x = y) ∧
        (∀ u, (∃ x, a1 x = u) ↔ (res1 K u).1 = cohZero (colComplex K 0) 1) ∧
        -- (3c) transgression d_2^{0,1} is functional, exact at E_2^{0,1} and E_2^{2,0}
        (∀ c : E201 K, ∃ z : Cohomology (vertKerComplex K) 2,
          transgressionRel K c z ∧ ∀ z', transgressionRel K c z' → z' = z) ∧
        (∀ c : E201 K, (∃ u, res1 K u = c) ↔
          transgressionRel K c (cohZero (vertKerComplex K) 2)) ∧
        (∀ z : Cohomology (vertKerComplex K) 2,
          a2 z = cohZero (totComplex K) 2 ↔ ∃ c : E201 K, transgressionRel K c z) ∧
        -- (3d) Universal-cover corollary: H^1_v(K, 0) = 0 => alpha^1 bijective & alpha^2 injective
        ((∀ c : Cohomology (colComplex K 0) 1, c = cohZero (colComplex K 0) 1) →
          (∀ u, ∃ x, a1 x = u) ∧ (∀ z1 z2, a2 z1 = a2 z2 → z1 = z2))) ∧
      -- Part 4: Concrete Z/2Z witnesses (non-surjectivity of alpha^2 for G = 1;
      -- nontrivial alpha^1 and alpha^2 for G = Z/2Z).
      (∃ I1 : GrpModComplex unitGrp,
        let K1 := (cartanLeray unitGrp I1).toBC
        (∀ z : Cohomology (vertKerComplex K1) 2, z = cohZero (vertKerComplex K1) 2) ∧
        (∃ u : Cohomology (totComplex K1) 2, u ≠ cohZero (totComplex K1) 2)) ∧
      (∃ I2 : GrpModComplex z2Grp,
        let K2 := (cartanLeray z2Grp I2).toBC
        I2.obj 0 = trivialMod z2Grp z2Ab ∧
        (∃ z1 : Cohomology (vertKerComplex K2) 1,
          cohomologyMap (edgeMap K2) 1 z1 ≠ cohZero (totComplex K2) 1) ∧
        (∃ z2 : Cohomology (vertKerComplex K2) 2,
          cohomologyMap (edgeMap K2) 2 z2 ≠ cohZero (totComplex K2) 2)) := by
  sorry

end OMA.S_mo_261550
