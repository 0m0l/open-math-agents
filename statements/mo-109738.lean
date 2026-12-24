import Mathlib

/-!
# MathOverflow 109738 (Question 2)

Given an additive, multiplicative homology theory `H` and a space `X` with flat homology `H_*(X)`
over `H_*(pt)`, the external multiplication induces an isomorphism
`H_*(X) ⊗_{H_*(pt)} H_*(Y) ≅ H_*(X × Y)` whenever `Y` is a cell complex (or whenever `H` sends
weak homotopy equivalences to isomorphisms). Question 2 asks whether this holds for a general
topological space `Y`.

Note: Question 1 of MathOverflow 109738 is an expository construction request (how to define
the connecting map for this generalized Mayer-Vietoris sequence); the binary mathematical
question in the post is Question 2, formalized as `main` below.
-/

namespace OMA.S_mo_109738

open scoped TensorProduct

/-- The inclusion of a subspace `A : Set X` as a continuous map. -/
def inclSub {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction of a continuous map of pairs `(X, A) → (Y, B)` to `A → B`. -/
def restrictPair {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) :=
  ⟨Set.MapsTo.restrict f A B hf, f.continuous.subtype_map hf⟩

/-- Continuous map `X → Y` at time `0` of a homotopy `X × I → Y`. -/
def homotopyZero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X × Set.Icc (0 : ℝ) 1, Y)) : C(X, Y) :=
  F.comp ⟨fun x => (x, ⟨0, unitInterval.zero_mem⟩),
    continuous_id.prodMk continuous_const⟩

/-- Continuous map `X → Y` at time `1` of a homotopy `X × I → Y`. -/
def homotopyOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X × Set.Icc (0 : ℝ) 1, Y)) : C(X, Y) :=
  F.comp ⟨fun x => (x, ⟨1, unitInterval.one_mem⟩),
    continuous_id.prodMk continuous_const⟩

/-- Canonical continuous map `X × B → ↥(Set.univ ×ˢ B)`. -/
def prodSubRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (B : Set Y) :
    C(X × B, ↥((Set.univ : Set X) ×ˢ B)) :=
  ⟨fun p => ⟨(p.1, p.2.1), ⟨Set.mem_univ p.1, p.2.2⟩⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- Associator `(X × Y) × Z → X × (Y × Z)` as a continuous map. -/
def prodAssocMap (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z, X × (Y × Z)) :=
  ⟨fun p => (p.1.1, (p.1.2, p.2)),
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩

/-- Coordinate swap `X × Y → Y × X` as a continuous map. -/
def prodSwapMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, Y × X) :=
  ⟨Prod.swap, continuous_swap⟩

/-- Left unitor `PUnit × X → X` as a continuous map. -/
def prodPUnitLeft (X : Type) [TopologicalSpace X] : C(PUnit × X, X) :=
  ⟨Prod.snd, continuous_snd⟩

/-- Right unitor `X × PUnit → X` as a continuous map. -/
def prodPUnitRight (X : Type) [TopologicalSpace X] : C(X × PUnit, X) :=
  ⟨Prod.fst, continuous_fst⟩

/-- Canonical inclusion of a summand into a disjoint union. -/
def sigmaMkMap {ι : Type} (Y : ι → Type) [∀ i, TopologicalSpace (Y i)] (i : ι) :
    C(Y i, Σ j, Y j) :=
  ⟨Sigma.mk i, continuous_sigmaMk⟩

/-- An additive, multiplicative (generalized) homology theory on topological pairs:
Eilenberg-Steenrod axioms (functoriality, exactness of the long exact sequence of a pair,
homotopy invariance, excision), Milnor additivity on arbitrary disjoint unions, and a
natural, associative, unital, graded-commutative external product compatible with the
relative connecting homomorphism. -/
structure AdditiveMultiplicativeHomologyTheory where
  /-- Homology groups `H_n(X, A)`. -/
  H : ℕ → (X : Type) → [TopologicalSpace X] → Set X → Type
  /-- Abelian group structure on `H_n(X, A)`. -/
  [instGroup : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X), AddCommGroup (H n X A)]
  /-- Induced homomorphism of a continuous map of pairs `(X, A) → (Y, B)`. -/
  map : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)), Set.MapsTo f A B → H n X A →+ H n Y B
  /-- Functoriality: identity maps induce the identity. -/
  map_id : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X),
    map n (ContinuousMap.id X) (Set.mapsTo_id A) = AddMonoidHom.id (H n X A)
  /-- Functoriality: composition. -/
  map_comp : ∀ (n : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B),
    map n (g.comp f) (hg.comp hf) = (map n g hg).comp (map n f hf)
  /-- Connecting homomorphism `∂ : H_{n+1}(X, A) → H_n(A, ∅)`. -/
  boundary : ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X),
    H (n + 1) X A →+ H n A ∅
  /-- Naturality of the connecting homomorphism. -/
  boundary_natural : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B),
    (map n (restrictPair f hf) (Set.mapsTo_empty _ ∅)).comp (boundary n A) =
      (boundary n B).comp (map (n + 1) f hf)
  /-- Exactness of the pair sequence at `H_n(X, ∅)`. -/
  exact_at_X : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) (x : H n X ∅),
    map n (ContinuousMap.id X) (Set.mapsTo_empty _ A) x = 0 ↔
      ∃ a : H n A ∅, map n (inclSub A) (Set.mapsTo_empty _ ∅) a = x
  /-- Exactness of the pair sequence at `H_{n+1}(X, A)`. -/
  exact_at_XA : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) (x : H (n + 1) X A),
    boundary n A x = 0 ↔
      ∃ y : H (n + 1) X ∅, map (n + 1) (ContinuousMap.id X) (Set.mapsTo_empty _ A) y = x
  /-- Exactness at `H_0(X, A)` (surjectivity of `H_0(X, ∅) → H_0(X, A)`). -/
  surj_at_XA_zero : ∀ (X : Type) [TopologicalSpace X] (A : Set X) (x : H 0 X A),
    ∃ y : H 0 X ∅, map 0 (ContinuousMap.id X) (Set.mapsTo_empty _ A) y = x
  /-- Exactness of the pair sequence at `H_n(A, ∅)`. -/
  exact_at_A : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) (a : H n A ∅),
    map n (inclSub A) (Set.mapsTo_empty _ ∅) a = 0 ↔
      ∃ x : H (n + 1) X A, boundary n A x = a
  /-- Homotopy invariance for maps of pairs. -/
  homotopy_inv : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (F : C(X × Set.Icc (0 : ℝ) 1, Y))
    (hF : ∀ x ∈ A, ∀ t : Set.Icc (0 : ℝ) 1, F (x, t) ∈ B),
    map n (homotopyZero F) (fun x hx => hF x hx ⟨0, unitInterval.zero_mem⟩) =
      map n (homotopyOne F) (fun x hx => hF x hx ⟨1, unitInterval.one_mem⟩)
  /-- Excision: if `closure U ⊆ interior A`, then `H_n(X \ U, A \ U) → H_n(X, A)` is bijective. -/
  excision : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U A : Set X),
    closure U ⊆ interior A →
      Function.Bijective (map n (inclSub Uᶜ) (B := A) (A := Subtype.val ⁻¹' A) (fun _ hx => hx))
  /-- Milnor additivity on arbitrary disjoint unions. -/
  additivity : ∀ (n : ℕ) (ι : Type) [DecidableEq ι] (Y : ι → Type) [∀ i, TopologicalSpace (Y i)],
    Function.Bijective
      (DirectSum.toAddMonoid fun i : ι =>
        map n (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅))
  /-- Absolute external multiplication `H_p(X) × H_q(Y) → H_{p+q}(X × Y)`. -/
  mul : ∀ (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    H p X ∅ →+ H q Y ∅ →+ H (p + q) (X × Y) ∅
  /-- Relative external multiplication `H_p(X) × H_q(Y, B) → H_{p+q}(X × Y, X × B)`. -/
  mulRelRight : ∀ (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (B : Set Y),
    H p X ∅ →+ H q Y B →+ H (p + q) (X × Y) ((Set.univ : Set X) ×ˢ B)
  /-- Compatibility of relative and absolute external multiplication. -/
  mulRelRight_comp : ∀ (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : H p X ∅) (y : H q Y ∅),
    mulRelRight p q B x (map q (ContinuousMap.id Y) (Set.mapsTo_empty _ B) y) =
      map (p + q) (ContinuousMap.id (X × Y)) (Set.mapsTo_empty _ ((Set.univ : Set X) ×ˢ B))
        (mul p q x y)
  /-- Naturality of the external multiplication. -/
  mul_natural : ∀ (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : H p X ∅) (y : H q Y ∅),
    map (p + q) (f.prodMap g) (Set.mapsTo_empty _ ∅) (mul p q x y) =
      mul p q (map p f (Set.mapsTo_empty _ ∅) x) (map q g (Set.mapsTo_empty _ ∅) y)
  /-- Naturality of the relative external multiplication. -/
  mulRelRight_natural : ∀ (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {B : Set Y} {B' : Set Y'}
    (f : C(X, X')) (g : C(Y, Y')) (hg : Set.MapsTo g B B') (x : H p X ∅) (y : H q Y B),
    map (p + q) (f.prodMap g) (Set.MapsTo.prodMap (Set.mapsTo_univ f Set.univ) hg)
        (mulRelRight p q B x y) =
      mulRelRight p q B' (map p f (Set.mapsTo_empty _ ∅) x) (map q g hg y)
  /-- Compatibility of the relative external multiplication with the connecting homomorphism. -/
  boundary_mulRelRight : ∀ (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : H p X ∅) (y : H (q + 1) Y B),
    boundary (p + q) ((Set.univ : Set X) ×ˢ B) (mulRelRight p (q + 1) B x y) =
      ((-1 : ℤ) ^ p) •
        map (p + q) (prodSubRight B) (Set.mapsTo_empty _ ∅) (mul p q x (boundary q B y))
  /-- Multiplicative unit in `H_0(pt)`. -/
  one : H 0 PUnit ∅
  /-- Associativity of external multiplication on total homology. -/
  mul_assoc : ∀ (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : H p X ∅) (y : H q Y ∅) (z : H r Z ∅),
    DirectSum.map (fun n => map n (prodAssocMap X Y Z) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => H n ((X × Y) × Z) ∅) ((p + q) + r)
          (mul (p + q) r (mul p q x y) z)) =
      DirectSum.of (fun n => H n (X × (Y × Z)) ∅) (p + (q + r))
        (mul p (q + r) x (mul q r y z))
  /-- Left unitality of external multiplication. -/
  one_mul : ∀ (q : ℕ) {Y : Type} [TopologicalSpace Y] (y : H q Y ∅),
    DirectSum.map (fun n => map n (prodPUnitLeft Y) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => H n (PUnit × Y) ∅) (0 + q) (mul 0 q one y)) =
      DirectSum.of (fun n => H n Y ∅) q y
  /-- Right unitality of external multiplication. -/
  mul_one : ∀ (p : ℕ) {X : Type} [TopologicalSpace X] (x : H p X ∅),
    map p (prodPUnitRight X) (Set.mapsTo_empty _ ∅) (mul p 0 x one) = x
  /-- Graded commutativity of external multiplication. -/
  mul_comm : ∀ (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : H p X ∅) (y : H q Y ∅),
    DirectSum.map (fun n => map n (prodSwapMap X Y) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => H n (X × Y) ∅) (p + q) (mul p q x y)) =
      ((-1 : ℤ) ^ (p * q)) •
        DirectSum.of (fun n => H n (Y × X) ∅) (q + p) (mul q p y x)

instance (H : AdditiveMultiplicativeHomologyTheory) (n : ℕ) (X : Type)
    [TopologicalSpace X] (A : Set X) : AddCommGroup (H.H n X A) :=
  H.instGroup n X A

/-- Total absolute homology `H_*(X) = ⨁_{n : ℕ} H_n(X, ∅)`. -/
abbrev TotalH (H : AdditiveMultiplicativeHomologyTheory) (X : Type) [TopologicalSpace X] : Type :=
  DirectSum ℕ (fun n => H.H n X ∅)

/-- Induced homomorphism on total homology `H_*(X) →+ H_*(Y)`. -/
def totalMap (H : AdditiveMultiplicativeHomologyTheory) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    TotalH H X →+ TotalH H Y :=
  DirectSum.map fun n => H.map n f (Set.mapsTo_empty _ ∅)

/-- Question 2 of MathOverflow 109738: for an additive, multiplicative homology theory `H`
whose coefficient ring `H_*(pt)` is a commutative ring `R`, and spaces `X, Y` with `H_*(X)`
flat over `R`, does the external multiplication always induce an `R`-linear isomorphism
`H_*(X) ⊗_R H_*(Y) ≅ H_*(X × Y)` without assuming `Y` is a cell complex (or that `H` sends
weak homotopy equivalences to isomorphisms)? -/
theorem main :
    ∀ (H : AdditiveMultiplicativeHomologyTheory) (R : Type) [CommRing R]
      (ringIso : TotalH H PUnit ≃+ R),
      ringIso (DirectSum.of (fun n => H.H n PUnit ∅) 0 H.one) = 1 →
      (∀ (p q : ℕ) (a : H.H p PUnit ∅) (b : H.H q PUnit ∅),
        ringIso (totalMap H (prodPUnitLeft PUnit)
          (DirectSum.of (fun n => H.H n (PUnit × PUnit) ∅) (p + q) (H.mul p q a b))) =
          ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) *
            ringIso (DirectSum.of (fun n => H.H n PUnit ∅) q b)) →
      ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        [Module R (TotalH H X)] [Module R (TotalH H Y)] [Module R (TotalH H (X × Y))],
        (∀ (p q : ℕ) (a : H.H p PUnit ∅) (x : H.H q X ∅),
          ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
              DirectSum.of (fun n => H.H n X ∅) q x =
            totalMap H (prodPUnitLeft X)
              (DirectSum.of (fun n => H.H n (PUnit × X) ∅) (p + q) (H.mul p q a x))) →
        (∀ (p q : ℕ) (a : H.H p PUnit ∅) (y : H.H q Y ∅),
          ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
              DirectSum.of (fun n => H.H n Y ∅) q y =
            totalMap H (prodPUnitLeft Y)
              (DirectSum.of (fun n => H.H n (PUnit × Y) ∅) (p + q) (H.mul p q a y))) →
        (∀ (p q : ℕ) (a : H.H p PUnit ∅) (z : H.H q (X × Y) ∅),
          ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
              DirectSum.of (fun n => H.H n (X × Y) ∅) q z =
            totalMap H (prodPUnitLeft (X × Y))
              (DirectSum.of (fun n => H.H n (PUnit × (X × Y)) ∅) (p + q) (H.mul p q a z))) →
        Module.Flat R (TotalH H X) →
        ∃ (μ : TotalH H X ⊗[R] TotalH H Y →ₗ[R] TotalH H (X × Y)),
          (∀ (p q : ℕ) (x : H.H p X ∅) (y : H.H q Y ∅),
            μ ((DirectSum.of (fun n => H.H n X ∅) p x) ⊗ₜ[R]
                (DirectSum.of (fun n => H.H n Y ∅) q y)) =
              DirectSum.of (fun n => H.H n (X × Y) ∅) (p + q) (H.mul p q x y)) ∧
          Function.Bijective μ := by sorry

end OMA.S_mo_109738
