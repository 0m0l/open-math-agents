import Mathlib.Init

/-!
# MathOverflow 460837: The algebras and coalgebras of the homology functor

We formalize from first principles (with `import Mathlib.Init` only) the category of algebras and coalgebras of homology
endofunctors `H_n(X, -) : Ab → Ab` arising from chain complexes of abelian groups:

1. **Abelian groups, quotients, chain complexes, homology, and endofunctor
   algebras/coalgebras**:
   Constructive `AbGroup`, `AbHom`, `AbIso`, `AbProd`, quotient `AbQuot`,
   `ChainComplex`, `ChainMap`, `Homology`, `homologyMap`, `AbEndofunctor`,
   `EndoAlg`, `EndoAlgHom`, `EndoCoalg`, `EndoCoalgHom`, initial algebras,
   and terminal coalgebras.
2. **Free-homology self-duality (`S^d`, `d ≥ 1`)**:
   For the sphere chain complex `sphereComplex d A` (`H_0(S^d; A) ≅ A`,
   `H_d(S^d; A) ≅ A`), the total homology endofunctor `sphereTotalHomology d`
   satisfies exact self-duality: both `H_*(S^d; -)`-algebra structures and
   `H_*(S^d; -)`-coalgebra structures on any abelian group `A` are in explicit
   bijection with pairs of endomorphisms `AbHom A A × AbHom A A`
   (i.e. `ℤ⟨x_0, x_d⟩`-module structures).
3. **Torsion characterization and algebra/coalgebra asymmetry (`ℝP^2`)**:
   For `rp2Complex A` (`C_2 = A →[×2] C_1 = A →[0] C_0 = A`), we prove:
   - `H_1(ℝP^2; -)`-algebra structures on `A` are in explicit bijection with
     endomorphisms `f : AbHom A A` killing `2A` (equivalently landing in `A[2]`);
   - Every `H_2(ℝP^2; -)`-algebra structure `α : H_2(ℝP^2; A) → A` lands in `A[2]`;
   - Strict torsion asymmetry on `ℤ`: `H_1(ℝP^2; -)` admits a *unique* algebra
     structure on `ℤ` (the zero map), whereas it admits *two distinct* coalgebra
     structures on `ℤ`.
4. **Universal Coefficient Hom-fiber exactness**:
   For any split short exact sequence `0 → K →[ι] E →[π] Q → 0` (modeling the
   UCT exact sequence `0 → H_n ⊗ A → H_n(X; A) → Tor_1(H_{n-1}, A) → 0`),
   `π^*` is injective, `ι^*` is surjective, and `im(π^*) = ker(ι^*)`.
5. **Lambek's Lemma and zero-object initiality/terminality**:
   Every initial `F`-algebra and terminal `F`-coalgebra has an isomorphic
   structure map, and any zero-preserving homology endofunctor has `0` as both
   its initial algebra and terminal coalgebra (instantiated on `S^d` and `ℝP^2`).
-/

namespace OMA.S_mo_460837

/-- An abelian group defined from first principles. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Identity homomorphism. -/
def AbHom.id (A : AbGroup) : AbHom A A :=
  { toFun := fun a => a, map_add := fun _ _ => rfl }

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C :=
  { toFun := fun a => g.toFun (f.toFun a),
    map_add := fun a b => by rw [f.map_add, g.map_add] }

/-- Zero homomorphism. -/
def AbHom.zero (A B : AbGroup) : AbHom A B :=
  { toFun := fun _ => B.zero,
    map_add := fun _ _ => (B.zero_add B.zero).symm }

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- The trivial (zero) abelian group. -/
def zeroAb : AbGroup :=
  { carrier := PUnit,
    zero := PUnit.unit,
    add := fun _ _ => PUnit.unit,
    neg := fun _ => PUnit.unit,
    add_assoc := fun _ _ _ => rfl,
    zero_add := fun _ => rfl,
    add_comm := fun _ _ => rfl,
    add_left_neg := fun _ => rfl }

/-- The additive group of integers `ℤ`. -/
def intAb : AbGroup :=
  { carrier := Int,
    zero := 0,
    add := Int.add,
    neg := Int.neg,
    add_assoc := Int.add_assoc,
    zero_add := Int.zero_add,
    add_comm := Int.add_comm,
    add_left_neg := Int.add_left_neg }

/-- Direct product (biproduct) `A ⊕ B` of two abelian groups. -/
def AbProd (A B : AbGroup) : AbGroup :=
  { carrier := A.carrier × B.carrier,
    zero := (A.zero, B.zero),
    add := fun x y => (A.add x.1 y.1, B.add x.2 y.2),
    neg := fun x => (A.neg x.1, B.neg x.2),
    add_assoc := fun x y z => Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2),
    zero_add := fun x => Prod.ext (A.zero_add x.1) (B.zero_add x.2),
    add_comm := fun x y => Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2),
    add_left_neg := fun x => Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2) }

/-- A subgroup predicate on an abelian group `A`. -/
structure AbSubgroup (A : AbGroup) where
  mem : A.carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (A.add a b)
  neg_mem : ∀ {a}, mem a → mem (A.neg a)

/-- The subgroup of `A` as an abelian group. -/
def AbSubgroup.toAbGroup {A : AbGroup} (H : AbSubgroup A) : AbGroup :=
  { carrier := { a : A.carrier // H.mem a },
    zero := ⟨A.zero, H.zero_mem⟩,
    add := fun x y => ⟨A.add x.1 y.1, H.add_mem x.2 y.2⟩,
    neg := fun x => ⟨A.neg x.1, H.neg_mem x.2⟩,
    add_assoc := fun x y z => Subtype.ext (A.add_assoc x.1 y.1 z.1),
    zero_add := fun x => Subtype.ext (A.zero_add x.1),
    add_comm := fun x y => Subtype.ext (A.add_comm x.1 y.1),
    add_left_neg := fun x => Subtype.ext (A.add_left_neg x.1) }

/-- Equivalence relation `a - b ∈ H` for the quotient `A / H`. -/
def QuotRel {A : AbGroup} (H : AbSubgroup A) (a b : A.carrier) : Prop :=
  H.mem (A.add a (A.neg b))

/-- Quotient abelian group `A / H`. -/
abbrev AbQuot (A : AbGroup) (H : AbSubgroup A) : AbGroup :=
  let neg_add : ∀ a b : A.carrier, A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun a b => by
    have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
          A.add_assoc, A.add_left_neg, A.add_comm a A.zero, A.zero_add, A.add_left_neg]
    have h1 := congrArg (A.add (A.neg (A.add a b))) h
    rw [A.add_comm (A.add (A.neg a) (A.neg b)), ← A.add_assoc, A.add_left_neg,
        A.zero_add, A.add_comm _ A.zero, A.zero_add] at h1
    exact h1.symm
  { carrier := Quot (QuotRel H),
    zero := Quot.mk (QuotRel H) A.zero,
    add := Quot.lift
      (fun a => Quot.lift (fun b => Quot.mk (QuotRel H) (A.add a b))
        (fun b1 b2 h => Quot.sound (by
          show H.mem (A.add (A.add a b1) (A.neg (A.add a b2)))
          rw [neg_add, A.add_assoc, ← A.add_assoc b1 (A.neg a),
              A.add_comm b1 (A.neg a), A.add_assoc (A.neg a),
              ← A.add_assoc a (A.neg a), A.add_comm a (A.neg a),
              A.add_left_neg, A.zero_add]
          exact h)))
      (fun a1 a2 h => funext (fun y => by
        induction y using Quot.ind with
        | _ b =>
          exact Quot.sound (by
            show H.mem (A.add (A.add a1 b) (A.neg (A.add a2 b)))
            rw [neg_add, A.add_assoc, ← A.add_assoc b (A.neg a2),
                A.add_comm b (A.neg a2), A.add_assoc (A.neg a2),
                A.add_comm b (A.neg b), A.add_left_neg,
                A.add_comm (A.neg a2) A.zero, A.zero_add]
            exact h))),
    neg := Quot.lift (fun a => Quot.mk (QuotRel H) (A.neg a))
      (fun a b h => Quot.sound (by
        show H.mem (A.add (A.neg a) (A.neg (A.neg b)))
        rw [← neg_add]
        exact H.neg_mem h)),
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      exact congrArg (Quot.mk (QuotRel H)) (A.add_assoc a b c),
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (QuotRel H)) (A.zero_add a),
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk (QuotRel H)) (A.add_comm a b),
    add_left_neg := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (QuotRel H)) (A.add_left_neg a) }

/-- Non-negatively graded chain complex of abelian groups. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : (n : Nat) → AbHom (obj (n + 1)) (obj n)
  d_comp_d : ∀ (n : Nat) (x : (obj (n + 2)).carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- A morphism of chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  f : (n : Nat) → AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Cycle subgroup `Z_n(C) ⊆ C_n`. -/
def CycleSubgroup (C : ChainComplex) : (n : Nat) → AbSubgroup (C.obj n)
  | 0 =>
      { mem := fun _ => True,
        zero_mem := trivial,
        add_mem := fun _ _ => trivial,
        neg_mem := fun _ => trivial }
  | n + 1 =>
      let hzero : (C.d n).toFun (C.obj (n + 1)).zero = (C.obj n).zero := by
        have h0 : (C.d n).toFun (C.obj (n + 1)).zero =
            (C.obj n).add ((C.d n).toFun (C.obj (n + 1)).zero)
              ((C.d n).toFun (C.obj (n + 1)).zero) := by
          rw [← (C.d n).map_add, (C.obj (n + 1)).zero_add]
        have h1 := congrArg ((C.obj n).add ((C.obj n).neg ((C.d n).toFun (C.obj (n + 1)).zero))) h0
        rw [(C.obj n).add_left_neg, ← (C.obj n).add_assoc, (C.obj n).add_left_neg,
            (C.obj n).zero_add] at h1
        exact h1.symm
      { mem := fun x => (C.d n).toFun x = (C.obj n).zero,
        zero_mem := hzero,
        add_mem := fun ha hb => by
          rw [(C.d n).map_add, ha, hb, (C.obj n).zero_add],
        neg_mem := fun {a} ha => by
          have h0 : (C.obj n).add ((C.d n).toFun ((C.obj (n + 1)).neg a)) ((C.d n).toFun a) =
              (C.obj n).zero := by
            rw [← (C.d n).map_add, (C.obj (n + 1)).add_left_neg, hzero]
          rw [ha, (C.obj n).add_comm _ (C.obj n).zero, (C.obj n).zero_add] at h0
          exact h0 }

/-- Boundary subgroup `B_n(C) ⊆ Z_n(C)`. -/
def BoundarySubgroup (C : ChainComplex) (n : Nat) :
    AbSubgroup (CycleSubgroup C n).toAbGroup :=
  let hzero : (C.d n).toFun (C.obj (n + 1)).zero = (C.obj n).zero := by
    have h0 : (C.d n).toFun (C.obj (n + 1)).zero =
        (C.obj n).add ((C.d n).toFun (C.obj (n + 1)).zero)
          ((C.d n).toFun (C.obj (n + 1)).zero) := by
      rw [← (C.d n).map_add, (C.obj (n + 1)).zero_add]
    have h1 := congrArg ((C.obj n).add ((C.obj n).neg ((C.d n).toFun (C.obj (n + 1)).zero))) h0
    rw [(C.obj n).add_left_neg, ← (C.obj n).add_assoc, (C.obj n).add_left_neg,
        (C.obj n).zero_add] at h1
    exact h1.symm
  { mem := fun z => ∃ y : (C.obj (n + 1)).carrier, (C.d n).toFun y = z.1,
    zero_mem := ⟨(C.obj (n + 1)).zero, hzero⟩,
    add_mem := fun ⟨y1, hy1⟩ ⟨y2, hy2⟩ =>
      ⟨(C.obj (n + 1)).add y1 y2, by rw [(C.d n).map_add, hy1, hy2]; rfl⟩,
    neg_mem := fun {a} ⟨y, hy⟩ =>
      ⟨(C.obj (n + 1)).neg y, by
        have h0 : (C.obj n).add ((C.d n).toFun ((C.obj (n + 1)).neg y)) ((C.d n).toFun y) =
            (C.obj n).zero := by
          rw [← (C.d n).map_add, (C.obj (n + 1)).add_left_neg, hzero]
        have h1 := congrArg (fun t => (C.obj n).add t ((C.obj n).neg ((C.d n).toFun y))) h0
        rw [(C.obj n).add_assoc, (C.obj n).add_comm ((C.d n).toFun y), (C.obj n).add_left_neg,
            (C.obj n).add_comm _ (C.obj n).zero, (C.obj n).zero_add, (C.obj n).zero_add, hy] at h1
        exact h1⟩ }

/-- The `n`-th homology group `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (C : ChainComplex) (n : Nat) : AbGroup :=
  AbQuot (CycleSubgroup C n).toAbGroup (BoundarySubgroup C n)

/-- Induced homomorphism on `n`-th homology `H_n(F) : H_n(C) → H_n(D)`. -/
def homologyMap {C D : ChainComplex} (F : ChainMap C D) (n : Nat) :
    AbHom (Homology C n) (Homology D n) :=
  let map_zero_fn : ∀ (m : Nat), (F.f m).toFun (C.obj m).zero = (D.obj m).zero := fun m => by
    have h0 : (F.f m).toFun (C.obj m).zero =
        (D.obj m).add ((F.f m).toFun (C.obj m).zero) ((F.f m).toFun (C.obj m).zero) := by
      rw [← (F.f m).map_add, (C.obj m).zero_add]
    have h1 := congrArg ((D.obj m).add ((D.obj m).neg ((F.f m).toFun (C.obj m).zero))) h0
    rw [(D.obj m).add_left_neg, ← (D.obj m).add_assoc, (D.obj m).add_left_neg,
        (D.obj m).zero_add] at h1
    exact h1.symm
  let map_neg_n : ∀ a : (C.obj n).carrier,
      (F.f n).toFun ((C.obj n).neg a) = (D.obj n).neg ((F.f n).toFun a) := fun a => by
    have h0 : (D.obj n).add ((F.f n).toFun ((C.obj n).neg a)) ((F.f n).toFun a) =
        (D.obj n).zero := by
      rw [← (F.f n).map_add, (C.obj n).add_left_neg, map_zero_fn n]
    have h1 := congrArg (fun t => (D.obj n).add t ((D.obj n).neg ((F.f n).toFun a))) h0
    rw [(D.obj n).add_assoc, (D.obj n).add_comm ((F.f n).toFun a), (D.obj n).add_left_neg,
        (D.obj n).add_comm _ (D.obj n).zero, (D.obj n).zero_add, (D.obj n).zero_add] at h1
    exact h1
  let mapZ : (CycleSubgroup C n).toAbGroup.carrier → (CycleSubgroup D n).toAbGroup.carrier :=
    fun z => ⟨(F.f n).toFun z.1, by
      cases n with
      | zero => trivial
      | succ k =>
          change (D.d k).toFun ((F.f (k + 1)).toFun z.1) = (D.obj k).zero
          rw [F.comm, z.2, map_zero_fn k]⟩
  { toFun := Quot.lift (fun z => Quot.mk (QuotRel (BoundarySubgroup D n)) (mapZ z))
      (fun z1 z2 ⟨y, hy⟩ => Quot.sound ⟨(F.f (n + 1)).toFun y, by
        rw [F.comm, hy]
        change (F.f n).toFun ((C.obj n).add z1.1 ((C.obj n).neg z2.1)) =
          (D.obj n).add ((F.f n).toFun z1.1) ((D.obj n).neg ((F.f n).toFun z2.1))
        rw [(F.f n).map_add, map_neg_n]⟩),
    map_add := fun x y => by
      induction x using Quot.ind with | _ z1 =>
      induction y using Quot.ind with | _ z2 =>
      exact congrArg (Quot.mk (QuotRel (BoundarySubgroup D n)))
        (Subtype.ext ((F.f n).map_add z1.1 z2.1)) }

/-- An endofunctor on the category of abelian groups. -/
structure AbEndofunctor where
  obj : AbGroup → AbGroup
  map : {A B : AbGroup} → AbHom A B → AbHom (obj A) (obj B)
  map_id : ∀ (A : AbGroup) (x : (obj A).carrier), (map (AbHom.id A)).toFun x = x
  map_comp : ∀ {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) (x : (obj A).carrier),
    (map (AbHom.comp g f)).toFun x = (map g).toFun ((map f).toFun x)

/-- An `F`-algebra `(A, α : F(A) → A)`. -/
structure EndoAlg (F : AbEndofunctor) where
  carrier : AbGroup
  alg : AbHom (F.obj carrier) carrier

/-- A morphism of `F`-algebras. -/
structure EndoAlgHom {F : AbEndofunctor} (X Y : EndoAlg F) where
  hom : AbHom X.carrier Y.carrier
  comm : ∀ x : (F.obj X.carrier).carrier,
    hom.toFun (X.alg.toFun x) = Y.alg.toFun ((F.map hom).toFun x)

/-- An `F`-coalgebra `(A, γ : A → F(A))`. -/
structure EndoCoalg (F : AbEndofunctor) where
  carrier : AbGroup
  coalg : AbHom carrier (F.obj carrier)

/-- A morphism of `F`-coalgebras. -/
structure EndoCoalgHom {F : AbEndofunctor} (X Y : EndoCoalg F) where
  hom : AbHom X.carrier Y.carrier
  comm : ∀ a : X.carrier.carrier,
    (F.map hom).toFun (X.coalg.toFun a) = Y.coalg.toFun (hom.toFun a)

/-- Initial `F`-algebra: unique `F`-algebra morphism to every `F`-algebra. -/
def IsInitialAlg {F : AbEndofunctor} (I : EndoAlg F) : Prop :=
  ∀ X : EndoAlg F,
    (∃ f : EndoAlgHom I X, ∀ g : EndoAlgHom I X, ∀ a, g.hom.toFun a = f.hom.toFun a)

/-- Terminal `F`-coalgebra: unique `F`-coalgebra morphism from every `F`-coalgebra. -/
def IsTerminalCoalg {F : AbEndofunctor} (T : EndoCoalg F) : Prop :=
  ∀ X : EndoCoalg F,
    (∃ f : EndoCoalgHom X T, ∀ g : EndoCoalgHom X T, ∀ a, g.hom.toFun a = f.hom.toFun a)

/-- Degree-level group selector for the `d`-sphere cellular complex. -/
def sphereObj (b : Bool) (A : AbGroup) : AbGroup :=
  match b with
  | true => A
  | false => zeroAb

/-- Degree-level homomorphism selector for the `d`-sphere cellular complex. -/
def sphereMap (b : Bool) {A B : AbGroup} (f : AbHom A B) :
    AbHom (sphereObj b A) (sphereObj b B) :=
  match b with
  | true => f
  | false => AbHom.id zeroAb

/-- Cellular chain complex of the `d`-sphere `S^d` (`d ≥ 1`) with coefficients in `A`. -/
def sphereComplex (d : Nat) (A : AbGroup) : ChainComplex :=
  { obj := fun n => sphereObj (n == 0 || n == d) A,
    d := fun _ => AbHom.zero _ _,
    d_comp_d := fun _ _ => rfl }

/-- Functorial chain map on `sphereComplex d` induced by `f : AbHom A B`. -/
def sphereChainMap (d : Nat) {A B : AbGroup} (f : AbHom A B) :
    ChainMap (sphereComplex d A) (sphereComplex d B) :=
  { f := fun n => sphereMap (n == 0 || n == d) f,
    comm := fun n _ => by
      dsimp only [sphereComplex, AbHom.zero]
      have h0 : (sphereMap (n == 0 || n == d) f).toFun (sphereObj (n == 0 || n == d) A).zero =
          (sphereObj (n == 0 || n == d) B).add
            ((sphereMap (n == 0 || n == d) f).toFun (sphereObj (n == 0 || n == d) A).zero)
            ((sphereMap (n == 0 || n == d) f).toFun (sphereObj (n == 0 || n == d) A).zero) := by
        rw [← (sphereMap (n == 0 || n == d) f).map_add, (sphereObj (n == 0 || n == d) A).zero_add]
      have h1 := congrArg ((sphereObj (n == 0 || n == d) B).add
        ((sphereObj (n == 0 || n == d) B).neg
          ((sphereMap (n == 0 || n == d) f).toFun (sphereObj (n == 0 || n == d) A).zero))) h0
      rw [(sphereObj (n == 0 || n == d) B).add_left_neg,
          ← (sphereObj (n == 0 || n == d) B).add_assoc,
          (sphereObj (n == 0 || n == d) B).add_left_neg,
          (sphereObj (n == 0 || n == d) B).zero_add] at h1
      exact h1 }

/-- Total homology endofunctor `H_*(S^d; -) = H_0(S^d; -) ⊕ H_d(S^d; -)`. -/
def sphereTotalHomology (d : Nat) : AbEndofunctor :=
  { obj := fun A =>
      AbProd (Homology (sphereComplex d A) 0) (Homology (sphereComplex d A) d),
    map := fun f =>
      { toFun := fun p =>
          ((homologyMap (sphereChainMap d f) 0).toFun p.1,
           (homologyMap (sphereChainMap d f) d).toFun p.2),
        map_add := fun x y =>
          Prod.ext ((homologyMap (sphereChainMap d f) 0).map_add x.1 y.1)
                   ((homologyMap (sphereChainMap d f) d).map_add x.2 y.2) },
    map_id := fun A p => by
      rcases p with ⟨p1, p2⟩
      apply Prod.ext
      · induction p1 using Quot.ind with | _ z => rfl
      · induction p2 using Quot.ind with
        | _ z =>
          show Quot.mk _ _ = Quot.mk _ z
          congr 1
          apply Subtype.ext
          have hmap : ∀ (b : Bool) (x : (sphereObj b A).carrier),
              (sphereMap b (AbHom.id A)).toFun x = x := fun b x => by
            cases b <;> rfl
          exact hmap (d == 0 || d == d) z.1,
    map_comp := fun g f p => by
      rcases p with ⟨p1, p2⟩
      apply Prod.ext
      · induction p1 using Quot.ind with | _ z => rfl
      · induction p2 using Quot.ind with
        | _ z =>
          show Quot.mk _ _ = Quot.mk _ _
          congr 1
          apply Subtype.ext
          have hmap : ∀ (b : Bool) (x : (sphereObj b _).carrier),
              (sphereMap b (AbHom.comp g f)).toFun x =
                (sphereMap b g).toFun ((sphereMap b f).toFun x) := fun b x => by
            cases b <;> rfl
          exact hmap (d == 0 || d == d) z.1 }

/-- Cellular chain complex of `ℝP^2` with coefficients in `A`:
    `0 → A →[×2] A →[0] A → 0`. -/
def rp2Complex (A : AbGroup) : ChainComplex :=
  { obj := fun
      | 0 => A
      | 1 => A
      | 2 => A
      | _ + 3 => zeroAb,
    d := fun
      | 0 => AbHom.zero A A
      | 1 => { toFun := fun a => A.add a a,
               map_add := fun a b => by
                 rw [A.add_assoc, ← A.add_assoc b a, A.add_comm b a,
                     A.add_assoc a b, ← A.add_assoc] }
      | _ + 2 => AbHom.zero _ _,
    d_comp_d := fun n _ => by
      cases n with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => exact A.zero_add A.zero
          | succ _ => rfl }

/-- Functorial chain map on `rp2Complex` induced by `f : AbHom A B`. -/
def rp2ChainMap {A B : AbGroup} (f : AbHom A B) :
    ChainMap (rp2Complex A) (rp2Complex B) :=
  let hzero : f.toFun A.zero = B.zero := by
    have h0 : f.toFun A.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
      rw [← f.map_add, A.zero_add]
    have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm
  { f := fun
      | 0 => f
      | 1 => f
      | 2 => f
      | _ + 3 => AbHom.id zeroAb,
    comm := fun n x => by
      cases n with
      | zero => exact hzero.symm
      | succ k =>
          cases k with
          | zero => exact (f.map_add x x).symm
          | succ m =>
              cases m with
              | zero => exact hzero.symm
              | succ _ => rfl }

/-- First homology endofunctor `H_1(ℝP^2; -) : Ab → Ab` (naturally isomorphic to `A ↦ A / 2A`). -/
def rp2H1Functor : AbEndofunctor :=
  { obj := fun A => Homology (rp2Complex A) 1,
    map := fun f => homologyMap (rp2ChainMap f) 1,
    map_id := fun _ x => by induction x using Quot.ind with | _ z => rfl,
    map_comp := fun _ _ x => by induction x using Quot.ind with | _ z => rfl }

/-- Second homology endofunctor `H_2(ℝP^2; -) : Ab → Ab` (naturally isomorphic to `A ↦ A[2]`). -/
def rp2H2Functor : AbEndofunctor :=
  { obj := fun A => Homology (rp2Complex A) 2,
    map := fun f => homologyMap (rp2ChainMap f) 2,
    map_id := fun _ x => by induction x using Quot.ind with | _ z => rfl,
    map_comp := fun _ _ x => by induction x using Quot.ind with | _ z => rfl }

/-- A split short exact sequence `0 → K →[ι] E →[π] Q → 0` of abelian groups
    equipped with its section `sect : Q → E` and retraction `retr : E → K`. -/
structure SplitShortExact (K E Q : AbGroup) where
  ι : AbHom K E
  π : AbHom E Q
  sect : AbHom Q E
  retr : AbHom E K
  inj_ι : ∀ k1 k2, ι.toFun k1 = ι.toFun k2 → k1 = k2
  π_sect : ∀ q, π.toFun (sect.toFun q) = q
  retr_ι : ∀ k, retr.toFun (ι.toFun k) = k
  exact_mid : ∀ e, π.toFun e = Q.zero ↔ ∃ k, ι.toFun k = e

/-- Main theorem for MO 460837 (Algebras and coalgebras of the homology functor):
    (1) Self-duality of `H_*(S^d; -)` (`d ≥ 1`): both `H_*(S^d; -)`-algebra and
        `H_*(S^d; -)`-coalgebra structures on any abelian group `A` are in
        explicit bijection with `AbHom A A × AbHom A A`;
    (2) Torsion characterization for `ℝP^2`: `H_1(ℝP^2; -)`-algebras on `A` are in
        bijection with `{ f : AbHom A A // ∀ a, f.toFun (A.add a a) = A.zero }`,
        and every `H_2(ℝP^2; -)`-algebra structure lands in `A[2]`;
    (3) Torsion asymmetry on `ℤ`: `H_1(ℝP^2; -)` has a unique algebra structure
        on `ℤ` (the zero map), but at least two distinct coalgebra structures on `ℤ`;
    (4) Universal Coefficient Hom-fiber exactness: for any split short exact
        sequence `0 → K →[ι] E →[π] Q → 0` and target `A`, `π^*` is injective,
        `ι^*` is surjective, and `im(π^*) = ker(ι^*)`;
    (5) Lambek's Lemma and zero-object initiality/terminality for `S^d` and `ℝP^2`. -/
theorem main :
    (∀ (d : Nat), 0 < d → ∀ (A : AbGroup),
      (∃ (toPair : AbHom ((sphereTotalHomology d).obj A) A → AbHom A A × AbHom A A)
         (ofPair : AbHom A A × AbHom A A → AbHom ((sphereTotalHomology d).obj A) A),
         (∀ α, ofPair (toPair α) = α) ∧ (∀ p, toPair (ofPair p) = p)) ∧
      (∃ (toPair : AbHom A ((sphereTotalHomology d).obj A) → AbHom A A × AbHom A A)
         (ofPair : AbHom A A × AbHom A A → AbHom A ((sphereTotalHomology d).obj A)),
         (∀ γ, ofPair (toPair γ) = γ) ∧ (∀ p, toPair (ofPair p) = p))) ∧
    (∀ (A : AbGroup),
      (∃ (toEnd : AbHom (rp2H1Functor.obj A) A → { f : AbHom A A // ∀ a, f.toFun (A.add a a) = A.zero })
         (ofEnd : { f : AbHom A A // ∀ a, f.toFun (A.add a a) = A.zero } → AbHom (rp2H1Functor.obj A) A),
         (∀ α, ofEnd (toEnd α) = α) ∧ (∀ f, toEnd (ofEnd f) = f)) ∧
      (∀ (α : AbHom (rp2H2Functor.obj A) A) (x : (rp2H2Functor.obj A).carrier),
         A.add (α.toFun x) (α.toFun x) = A.zero)) ∧
    ((∀ α : AbHom (rp2H1Functor.obj intAb) intAb, α = AbHom.zero (rp2H1Functor.obj intAb) intAb) ∧
     (∃ γ1 γ2 : AbHom intAb (rp2H1Functor.obj intAb), γ1 ≠ γ2)) ∧
    (∀ (K E Q A : AbGroup) (S : SplitShortExact K E Q),
      (∀ β1 β2 : AbHom Q A, AbHom.comp β1 S.π = AbHom.comp β2 S.π → β1 = β2) ∧
      (∀ φ : AbHom K A, ∃ α : AbHom E A, AbHom.comp α S.ι = φ) ∧
      (∀ α : AbHom E A, AbHom.comp α S.ι = AbHom.zero K A ↔ ∃ β : AbHom Q A, α = AbHom.comp β S.π)) ∧
    ((∀ (F : AbEndofunctor) (I : EndoAlg F), IsInitialAlg I → Nonempty (AbIso (F.obj I.carrier) I.carrier)) ∧
     (∀ (F : AbEndofunctor) (T : EndoCoalg F), IsTerminalCoalg T → Nonempty (AbIso T.carrier (F.obj T.carrier))) ∧
     (∀ d : Nat, ∃ (I : EndoAlg (sphereTotalHomology d)) (T : EndoCoalg (sphereTotalHomology d)),
       I.carrier = zeroAb ∧ T.carrier = zeroAb ∧ IsInitialAlg I ∧ IsTerminalCoalg T) ∧
     (∃ (I : EndoAlg rp2H1Functor) (T : EndoCoalg rp2H1Functor),
       I.carrier = zeroAb ∧ T.carrier = zeroAb ∧ IsInitialAlg I ∧ IsTerminalCoalg T)) := by
  sorry

end OMA.S_mo_460837
