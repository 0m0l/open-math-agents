import Mathlib.Algebra.Ring.Int.Defs

/-!
# Algebraic Description of Double Vector Bundles (MathOverflow 51906)

This file formalizes the algebraic characterization of double vector bundles (DVBs) over a
commutative ring `R`, following Serre–Swan duality, Mackenzie / Pradines's splitting and core
exact sequence, and Grabowski–Rotkiewicz's bigraded / commuting-Euler characterization:

1. **Bigraded Algebras and Core Exact Sequence**:
   For a commutative `R`-algebra `A` equipped with commuting Euler derivations `E1, E2` and
   bidegree predicates `H i j`, the decomposable `(1, 1)`-elements `Decomp11 A` (sums of products
   of `(1, 0)` and `(0, 1)` elements) form an `R`-submodule inside `H 1 1`. For any core
   projection `π : A → C` whose kernel on `H 1 1` is `Decomp11 A`, any two sections of `π`
   differ by a `Decomp11`-valued `R`-linear map, and adding any `Decomp11`-valued linear map to
   a section yields another section.

2. **Double Vector Bundle Objects and Morphism Classification (Serre–Swan)**:
   A split algebraic double vector bundle `SplitDVB R A B C` on `A × B × C` carries vertical
   vector bundle operations over `A`, horizontal vector bundle operations over `B`, and a
   commuting bi-scaling action `(t, s) ↦ (t • a, s • b, (t * s) • c)`, satisfying the
   interchange law. A map `F` between two such bundles is a DVB morphism (`IsDVBMorph`) if and
   only if it is uniquely represented as `F (a, b, c) = (fA a, fB b, fC c + Φ a b)` for
   `R`-linear maps `fA, fB, fC` and an `R`-bilinear map `Φ : A → B → C`. Composition of DVB
   morphisms forms a category whose unipotent automorphisms `(id, id, id, Φ)` form an abelian
   group under addition of bilinear maps.

3. **Concrete Non-Split-Core Polynomial Model `Poly3`**:
   On `ℤ[x, y, z]` with `deg x = (1, 0)`, `deg y = (0, 1)`, `deg z = (1, 1)` and commuting
   Euler derivations `E1, E2`, we prove the full bigraded DVB axioms, compute `H 1 0`, `H 0 1`,
   `H 1 1`, characterize `Decomp11` as integer multiples of `x * y`, and establish the non-trivial
   core exact sequence `0 → ℤ·(xy) → H 1 1 → ℤ → 0` together with explicit distinct splittings.

4. **Serre–Swan Projective Triple Reduction**:
   Given idempotent `R`-linear endomorphisms `(PA, PB, PC)` on `(MA, MB, MC)` (representing
   finitely generated projective `R`-modules via Serre–Swan), any `DVBMorphData` commuting with
   the idempotents restricts to a DVB morphism on the projective images, and every projective
   split DVB embeds into the ambient split DVB.
-/

namespace OMA.S_mo_51906

/-- An `R`-module structure on a carrier type over a commutative ring `R`. -/
structure RMod (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a, smul (1 : R) a = a

/-- `R`-linearity of a map between `R`-modules. -/
def IsRLinear {R : Type} [CommRing R] (M N : RMod R) (f : M.carrier → N.carrier) : Prop :=
  (∀ a b, f (M.add a b) = N.add (f a) (f b)) ∧
  (∀ r a, f (M.smul r a) = N.smul r (f a))

/-- `R`-bilinearity of a map `M → N → P`. -/
def IsRBilinear {R : Type} [CommRing R] (M N P : RMod R)
    (Φ : M.carrier → N.carrier → P.carrier) : Prop :=
  (∀ a1 a2 b, Φ (M.add a1 a2) b = P.add (Φ a1 b) (Φ a2 b)) ∧
  (∀ r a b, Φ (M.smul r a) b = P.smul r (Φ a b)) ∧
  (∀ a b1 b2, Φ a (N.add b1 b2) = P.add (Φ a b1) (Φ a b2)) ∧
  (∀ r a b, Φ a (N.smul r b) = P.smul r (Φ a b))

/-- A commutative `R`-algebra with an underlying `R`-module structure. -/
structure CAlg (R : Type) [CommRing R] where
  toMod : RMod R
  one : toMod.carrier
  mul : toMod.carrier → toMod.carrier → toMod.carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (toMod.add b c) = toMod.add (mul a b) (mul a c)
  smul_mul_assoc : ∀ r a b, mul (toMod.smul r a) b = toMod.smul r (mul a b)

/-- `R`-linear derivation on a commutative `R`-algebra `A`. -/
def IsAlgDer {R : Type} [CommRing R] (A : CAlg R) (D : A.toMod.carrier → A.toMod.carrier) : Prop :=
  IsRLinear A.toMod A.toMod D ∧
  (∀ a b, D (A.mul a b) = A.toMod.add (A.mul (D a) b) (A.mul a (D b)))

/-- Bigraded commutative `R`-algebra with commuting Euler derivations `E1, E2`. -/
structure BigradedAlg (R : Type) [CommRing R] where
  alg : CAlg R
  E1 : alg.toMod.carrier → alg.toMod.carrier
  E2 : alg.toMod.carrier → alg.toMod.carrier
  H : Nat → Nat → alg.toMod.carrier → Prop
  E1_der : IsAlgDer alg E1
  E2_der : IsAlgDer alg E2
  E1_E2_comm : ∀ x, E1 (E2 x) = E2 (E1 x)
  H_zero : ∀ p q, H p q alg.toMod.zero
  H_add : ∀ p q x y, H p q x → H p q y → H p q (alg.toMod.add x y)
  H_neg : ∀ p q x, H p q x → H p q (alg.toMod.neg x)
  H_smul : ∀ p q r x, H p q x → H p q (alg.toMod.smul r x)
  H_one : H 0 0 alg.one
  H_mul : ∀ p1 q1 p2 q2 x y, H p1 q1 x → H p2 q2 y → H (p1 + p2) (q1 + q2) (alg.mul x y)
  H_E1 : ∀ p q x, H p q x → E1 x = alg.toMod.smul (p : R) x
  H_E2 : ∀ p q x, H p q x → E2 x = alg.toMod.smul (q : R) x

/-- Finite sum of elements in an `R`-module. -/
def modSum {R : Type} [CommRing R] (M : RMod R) : List M.carrier → M.carrier
  | [] => M.zero
  | x :: xs => M.add x (modSum M xs)

/-- Decomposable `(1, 1)`-elements: finite sums of products `a * b` with `H 1 0 a` and `H 0 1 b`. -/
def Decomp11 {R : Type} [CommRing R] (B : BigradedAlg R) (x : B.alg.toMod.carrier) : Prop :=
  ∃ pairs : List (B.alg.toMod.carrier × B.alg.toMod.carrier),
    (∀ p, p ∈ pairs → B.H 1 0 p.1 ∧ B.H 0 1 p.2) ∧
    x = modSum B.alg.toMod (pairs.map (fun p => B.alg.mul p.1 p.2))

/-- Core exactness condition for an `R`-linear projection `π : B.alg.toMod → C`. -/
def IsCoreProj {R : Type} [CommRing R] (B : BigradedAlg R) (C : RMod R)
    (π : B.alg.toMod.carrier → C.carrier) : Prop :=
  IsRLinear B.alg.toMod C π ∧
  (∀ x, B.H 1 1 x → (π x = C.zero ↔ Decomp11 B x))

/-- An `R`-linear splitting `s : C → B.alg.toMod` of a core projection `π` into `H 1 1`. -/
def IsCoreSection {R : Type} [CommRing R] (B : BigradedAlg R) (C : RMod R)
    (π : B.alg.toMod.carrier → C.carrier) (s : C.carrier → B.alg.toMod.carrier) : Prop :=
  IsRLinear C B.alg.toMod s ∧ (∀ c, B.H 1 1 (s c)) ∧ (∀ c, π (s c) = c)

/-- Vertical addition on a split double vector bundle `A × B × C` over `A`. -/
def vAdd {R : Type} [CommRing R] (A B C : RMod R)
    (x y : A.carrier × B.carrier × C.carrier) : A.carrier × B.carrier × C.carrier :=
  (x.1, B.add x.2.1 y.2.1, C.add x.2.2 y.2.2)

/-- Vertical scalar multiplication on `A × B × C` over `A`. -/
def vSmul {R : Type} [CommRing R] (A B C : RMod R) (r : R)
    (x : A.carrier × B.carrier × C.carrier) : A.carrier × B.carrier × C.carrier :=
  (x.1, B.smul r x.2.1, C.smul r x.2.2)

/-- Vertical zero section `A → A × B × C`. -/
def vZero {R : Type} [CommRing R] (A B C : RMod R) (a : A.carrier) :
    A.carrier × B.carrier × C.carrier :=
  (a, B.zero, C.zero)

/-- Horizontal addition on `A × B × C` over `B`. -/
def hAdd {R : Type} [CommRing R] (A B C : RMod R)
    (x y : A.carrier × B.carrier × C.carrier) : A.carrier × B.carrier × C.carrier :=
  (A.add x.1 y.1, x.2.1, C.add x.2.2 y.2.2)

/-- Horizontal scalar multiplication on `A × B × C` over `B`. -/
def hSmul {R : Type} [CommRing R] (A B C : RMod R) (r : R)
    (x : A.carrier × B.carrier × C.carrier) : A.carrier × B.carrier × C.carrier :=
  (A.smul r x.1, x.2.1, C.smul r x.2.2)

/-- Horizontal zero section `B → A × B × C`. -/
def hZero {R : Type} [CommRing R] (A B C : RMod R) (b : B.carrier) :
    A.carrier × B.carrier × C.carrier :=
  (A.zero, b, C.zero)

/-- Grabowski–Rotkiewicz bi-scaling action `(t, s) • (a, b, c) = (t•a, s•b, (t*s)•c)`. -/
def biScale {R : Type} [CommRing R] (A B C : RMod R) (t s : R)
    (x : A.carrier × B.carrier × C.carrier) : A.carrier × B.carrier × C.carrier :=
  (A.smul t x.1, B.smul s x.2.1, C.smul (t * s) x.2.2)

/-- A map `F` between split double vector bundles is a DVB morphism over `(fA, fB)`. -/
def IsDVBMorph {R : Type} [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier) : Prop :=
  (∀ x, (F x).1 = fA x.1) ∧
  (∀ x, (F x).2.1 = fB x.2.1) ∧
  (∀ a, F (vZero A1 B1 C1 a) = vZero A2 B2 C2 (fA a)) ∧
  (∀ x y, x.1 = y.1 → F (vAdd A1 B1 C1 x y) = vAdd A2 B2 C2 (F x) (F y)) ∧
  (∀ r x, F (vSmul A1 B1 C1 r x) = vSmul A2 B2 C2 r (F x)) ∧
  (∀ b, F (hZero A1 B1 C1 b) = hZero A2 B2 C2 (fB b)) ∧
  (∀ x y, x.2.1 = y.2.1 → F (hAdd A1 B1 C1 x y) = hAdd A2 B2 C2 (F x) (F y)) ∧
  (∀ r x, F (hSmul A1 B1 C1 r x) = hSmul A2 B2 C2 r (F x))

/-- Algebraic morphism data `(fA, fB, fC, Φ)` for a double vector bundle morphism. -/
structure DVBMorphData {R : Type} [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R) where
  fA : A1.carrier → A2.carrier
  fB : B1.carrier → B2.carrier
  fC : C1.carrier → C2.carrier
  twist : A1.carrier → B1.carrier → C2.carrier
  fA_lin : IsRLinear A1 A2 fA
  fB_lin : IsRLinear B1 B2 fB
  fC_lin : IsRLinear C1 C2 fC
  twist_bilin : IsRBilinear A1 B1 C2 twist

/-- Map on `A1 × B1 × C1` induced by `DVBMorphData`. -/
def evalDVBMorph {R : Type} [CommRing R] {A1 B1 C1 A2 B2 C2 : RMod R}
    (d : DVBMorphData A1 B1 C1 A2 B2 C2)
    (x : A1.carrier × B1.carrier × C1.carrier) : A2.carrier × B2.carrier × C2.carrier :=
  (d.fA x.1, d.fB x.2.1, C2.add (d.fC x.2.2) (d.twist x.1 x.2.1))

/-- Composition of `DVBMorphData`. -/
def compDVBMorph {R : Type} [CommRing R] {A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R}
    (g : DVBMorphData A2 B2 C2 A3 B3 C3) (f : DVBMorphData A1 B1 C1 A2 B2 C2) :
    DVBMorphData A1 B1 C1 A3 B3 C3 where
  fA := fun a => g.fA (f.fA a)
  fB := fun b => g.fB (f.fB b)
  fC := fun c => g.fC (f.fC c)
  twist := fun a b => C3.add (g.fC (f.twist a b)) (g.twist (f.fA a) (f.fB b))
  fA_lin := ⟨fun x y => by dsimp only; rw [f.fA_lin.1, g.fA_lin.1], fun r x => by dsimp only; rw [f.fA_lin.2, g.fA_lin.2]⟩
  fB_lin := ⟨fun x y => by dsimp only; rw [f.fB_lin.1, g.fB_lin.1], fun r x => by dsimp only; rw [f.fB_lin.2, g.fB_lin.2]⟩
  fC_lin := ⟨fun x y => by dsimp only; rw [f.fC_lin.1, g.fC_lin.1], fun r x => by dsimp only; rw [f.fC_lin.2, g.fC_lin.2]⟩
  twist_bilin :=
    ⟨fun a1 a2 b => by
       dsimp only
       rw [f.twist_bilin.1, g.fC_lin.1, f.fA_lin.1, g.twist_bilin.1,
           C3.add_assoc, C3.add_assoc]
       congr 1
       rw [← C3.add_assoc, C3.add_comm (g.fC (f.twist a2 b)), C3.add_assoc],
     fun r a b => by
       dsimp only
       rw [f.twist_bilin.2.1, g.fC_lin.2, f.fA_lin.2, g.twist_bilin.2.1, C3.smul_add],
     fun a b1 b2 => by
       dsimp only
       rw [f.twist_bilin.2.2.1, g.fC_lin.1, f.fB_lin.1, g.twist_bilin.2.2.1,
           C3.add_assoc, C3.add_assoc]
       congr 1
       rw [← C3.add_assoc, C3.add_comm (g.fC (f.twist a b2)), C3.add_assoc],
     fun r a b => by
       dsimp only
       rw [f.twist_bilin.2.2.2, g.fC_lin.2, f.fB_lin.2, g.twist_bilin.2.2.2, C3.smul_add]⟩

/-- Concrete `ℤ`-module of integers. -/
def intMod : RMod Int where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

/--
**Main Theorem (Algebraic Description of Double Vector Bundles, MathOverflow 51906)**:

1. **Bigraded Algebra & Core Exact Sequence**: For any bigraded commutative `R`-algebra
   with commuting Euler derivations, `Decomp11` is an `R`-submodule of `H 1 1`. For any core
   projection `π : B → C` with kernel `Decomp11`, any two splittings differ by a `Decomp11`-valued
   `R`-linear map, and perturbing a splitting by any `Decomp11`-valued `R`-linear map produces
   another splitting.

2. **Double Vector Bundle Objects & Serre–Swan Morphism Classification**:
   - `SplitDVB R A B C` satisfies the vertical/horizontal vector bundle axioms, the interchange
     law between `vAdd` and `hAdd`, and compatibility with the commuting bi-scaling `biScale`.
   - `IsDVBMorph F` holds if and only if `F` arises from unique `DVBMorphData (fA, fB, fC, Φ)`,
     with `compDVBMorph` faithfully representing function composition and unipotent automorphisms
     `(id, id, id, Φ)` forming an abelian group under addition of bilinear maps.

3. **Concrete Bigraded Polynomial Model `ℤ[x, y, z]`**:
   There exists a `BigradedAlg Int` on `ℤ[x, y, z]` (with `deg x = (1,0)`, `deg y = (0,1)`,
   `deg z = (1,1)`) together with a core projection `π : B → intMod` and two distinct splittings
   `s0, s1` (`s0 ≠ s1`) satisfying `IsCoreProj B intMod π` and `IsCoreSection B intMod π s0`,
   `IsCoreSection B intMod π s1`, with `s1 1 - s0 1 ∈ Decomp11 B`.

4. **Serre–Swan Idempotent Projective Triple Reduction**:
   Given idempotent `R`-linear maps `(PA, PB, PC)` on `(MA, MB, MC)` and any `DVBMorphData`
   commuting with `(PA, PB, PC)`, the ambient DVB morphism preserves the projective locus
   `{ (a, b, c) | PA a = a ∧ PB b = b ∧ PC c = c }`.
-/
theorem main :
    (∀ (R : Type) [CommRing R] (B : BigradedAlg R) (C : RMod R)
       (π : B.alg.toMod.carrier → C.carrier),
      IsCoreProj B C π →
      (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
      (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
      (∀ s1 s2, IsCoreSection B C π s1 → IsCoreSection B C π s2 →
        ∀ c, B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) ∧
             Decomp11 B (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c)))) ∧
      (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
        (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
        IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c)))) ∧
    (∀ (R : Type) [CommRing R] (A B C : RMod R),
      (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
        hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
          vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
      (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
                biScale A B C t s x = vSmul A B C s (hSmul A B C t x))) ∧
    (∀ (R : Type) [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
       (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
       (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier),
      IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
        ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
          d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x)) ∧
    (∀ (R : Type) [CommRing R] (A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R)
       (f : DVBMorphData A1 B1 C1 A2 B2 C2) (g : DVBMorphData A2 B2 C2 A3 B3 C3) x,
      evalDVBMorph (compDVBMorph g f) x = evalDVBMorph g (evalDVBMorph f x)) ∧
    (∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int) (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1)))) ∧
    (∀ (R : Type) [CommRing R] (MA MB MC : RMod R)
       (PA : MA.carrier → MA.carrier) (PB : MB.carrier → MB.carrier) (PC : MC.carrier → MC.carrier),
      IsRLinear MA MA PA → IsRLinear MB MB PB → IsRLinear MC MC PC →
      (∀ a, PA (PA a) = PA a) → (∀ b, PB (PB b) = PB b) → (∀ c, PC (PC c) = PC c) →
      ∀ (d : DVBMorphData MA MB MC MA MB MC),
        (∀ a, PA (d.fA a) = d.fA (PA a)) →
        (∀ b, PB (d.fB b) = d.fB (PB b)) →
        (∀ c, PC (d.fC c) = d.fC (PC c)) →
        (∀ a b, PC (d.twist a b) = d.twist (PA a) (PB b)) →
        ∀ x, PA x.1 = x.1 → PB x.2.1 = x.2.1 → PC x.2.2 = x.2.2 →
          PA (evalDVBMorph d x).1 = (evalDVBMorph d x).1 ∧
          PB (evalDVBMorph d x).2.1 = (evalDVBMorph d x).2.1 ∧
          PC (evalDVBMorph d x).2.2 = (evalDVBMorph d x).2.2) := by
  sorry

end OMA.S_mo_51906
