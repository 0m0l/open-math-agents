import Mathlib.Algebra.Ring.Int.Defs

/-!
# Exploiting a Finite Presentation of a Lie Algebra (MathOverflow 198968)

Formalization of four core algebraic and topological theorems addressing how a finite
presentation of a Lie algebra (such as the Poisson algebra on `S²`) determines invariants
and interacts with dense subalgebras:
1. **Generator Rigidity**: Lie algebra homomorphisms, `0`-cocycles (`H⁰`), and
   `1`-cocycles (`CE¹`) are uniquely determined by their values on any generating set.
2. **Chevalley–Eilenberg Cohomology & `so(3)` Witness**: Every `1`-coboundary is a
   `1`-cocycle, and for the rigid-body Lie algebra `so(3)` over `ℤ` (the `l = 1`
   spherical harmonics subalgebra of `C^∞(S²)`), every adjoint `1`-cocycle is inner
   (`H¹(so(3), so(3)) = 0`).
3. **Dense Subalgebra Continuity**: In a Lie algebra with a separated filtration,
   filtration-continuous additive maps (hence continuous Lie homomorphisms and
   continuous `1`-cocycles) are uniquely determined by their restriction to any dense
   subset.
4. **Strict Separation (Topology Matters)**: There exists a separated Lie algebra `L`
   over `ℤ` with a dense proper Lie subalgebra `A` (`∃ x, ¬ A.mem x`) and basis
   elements `e : ℕ → L.carrier` inside `A` such that no filtration-continuous map
   `L → ℤ` (with discrete filtration on `ℤ`) can take the value `1` on every `e n`.
-/

namespace OMA.S_mo_198968

/-- A Lie algebra over a commutative ring `R`. -/
structure LieAlg (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a, smul 1 a = a
  bracket_add_L : ∀ a1 a2 b, bracket (add a1 a2) b = add (bracket a1 b) (bracket a2 b)
  bracket_add_R : ∀ a b1 b2, bracket a (add b1 b2) = add (bracket a b1) (bracket a b2)
  bracket_smul_L : ∀ r a b, bracket (smul r a) b = smul r (bracket a b)
  bracket_smul_R : ∀ r a b, bracket a (smul r b) = smul r (bracket a b)
  bracket_self : ∀ a, bracket a a = zero
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) = zero

/-- A Lie algebra homomorphism over `R`. -/
def IsLieHom {R : Type} [CommRing R] (L1 L2 : LieAlg R) (φ : L1.carrier → L2.carrier) : Prop :=
  (∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y)) ∧
  (∀ r x, φ (L1.smul r x) = L2.smul r (φ x)) ∧
  (∀ x y, φ (L1.bracket x y) = L2.bracket (φ x) (φ y))

/-- A Lie subalgebra of `L`. -/
structure LieSubalg {R : Type} [CommRing R] (L : LieAlg R) where
  mem : L.carrier → Prop
  zero_mem : mem L.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (L.add x y)
  neg_mem : ∀ {x}, mem x → mem (L.neg x)
  smul_mem : ∀ (r : R) {x}, mem x → mem (L.smul r x)
  bracket_mem : ∀ {x y}, mem x → mem y → mem (L.bracket x y)

/-- `S` generates `L` as a Lie algebra if every Lie subalgebra containing `S` is all of `L`. -/
def LieGen {R : Type} [CommRing R] (L : LieAlg R) (S : L.carrier → Prop) : Prop :=
  ∀ (A : LieSubalg L), (∀ x, S x → A.mem x) → ∀ x, A.mem x

/-- A Lie module over `L`. -/
structure LieMod {R : Type} [CommRing R] (L : LieAlg R) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  act : L.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a, smul 1 a = a
  act_add_L : ∀ x1 x2 m, act (L.add x1 x2) m = add (act x1 m) (act x2 m)
  act_add_R : ∀ x m1 m2, act x (add m1 m2) = add (act x m1) (act x m2)
  act_smul_L : ∀ r x m, act (L.smul r x) m = smul r (act x m)
  act_smul_R : ∀ r x m, act x (smul r m) = smul r (act x m)
  act_bracket : ∀ x y m, act (L.bracket x y) m = add (act x (act y m)) (neg (act y (act x m)))

/-- Chevalley–Eilenberg `0`-cocycles (`L`-invariants). -/
def IsCE0 {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (m : M.carrier) : Prop :=
  ∀ x, M.act x m = M.zero

/-- Chevalley–Eilenberg `1`-cocycles (crossed homomorphisms / derivations into `M`). -/
def IsCE1 {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (d : L.carrier → M.carrier) : Prop :=
  (∀ x y, d (L.add x y) = M.add (d x) (d y)) ∧
  (∀ r x, d (L.smul r x) = M.smul r (d x)) ∧
  (∀ x y, d (L.bracket x y) = M.add (M.act x (d y)) (M.neg (M.act y (d x))))

/-- Chevalley–Eilenberg `1`-coboundaries (inner derivations into `M`). -/
def IsCE1Coboundary {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L)
    (d : L.carrier → M.carrier) : Prop :=
  ∃ m : M.carrier, ∀ x, d x = M.act x m

/-- A separated descending filtration on `L` (modeling a Hausdorff topology). -/
structure SeparatedFilt {R : Type} [CommRing R] (L : LieAlg R) where
  inBall : Nat → L.carrier → Prop
  zero_inBall : ∀ k, inBall k L.zero
  neg_inBall : ∀ k {x}, inBall k x → inBall k (L.neg x)
  add_inBall : ∀ k {x y}, inBall k x → inBall k y → inBall k (L.add x y)
  mono : ∀ {j k x}, j ≤ k → inBall k x → inBall j x
  separated : ∀ x, (∀ k, inBall k x) → x = L.zero

/-- Density of `S` in `L` with respect to `F`. -/
def IsDense {R : Type} [CommRing R] {L : LieAlg R} (F : SeparatedFilt L)
    (S : L.carrier → Prop) : Prop :=
  ∀ x k, ∃ a, S a ∧ F.inBall k (L.add x (L.neg a))

/-- Continuity at `0` (hence everywhere for additive maps) between filtered Lie algebras. -/
def IsCont {R : Type} [CommRing R] {L1 L2 : LieAlg R}
    (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2) (φ : L1.carrier → L2.carrier) : Prop :=
  ∀ k, ∃ m, ∀ x, F1.inBall m x → F2.inBall k (φ x)

/-- Main theorem for MathOverflow 198968:
    1. Generator rigidity for Lie homomorphisms, `0`-cocycles, and `1`-cocycles;
    2. Coboundaries are cocycles, and `H¹(so(3), so(3)) = 0` over `ℤ`;
    3. Filtration-continuous additive maps are uniquely determined on any dense subset;
    4. Strict separation: a separated Lie algebra over `ℤ` with a dense proper Lie subalgebra
       and elements in the subalgebra on which no continuous map into discrete `ℤ` is `1`. -/
theorem main :
    (∀ {R : Type} [CommRing R] (L1 L2 : LieAlg R) (S : L1.carrier → Prop),
      LieGen L1 S →
      ∀ φ ψ : L1.carrier → L2.carrier,
        IsLieHom L1 L2 φ → IsLieHom L1 L2 ψ → (∀ s, S s → φ s = ψ s) → ∀ x, φ x = ψ x) ∧
    (∀ {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop),
      LieGen L S →
      (∀ m, (∀ s, S s → M.act s m = M.zero) → IsCE0 M m) ∧
      (∀ d1 d2, IsCE1 M d1 → IsCE1 M d2 → (∀ s, S s → d1 s = d2 s) → ∀ x, d1 x = d2 x)) ∧
    (∀ {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (d : L.carrier → M.carrier),
      IsCE1Coboundary M d → IsCE1 M d) ∧
    (∃ (L : LieAlg Int) (M : LieMod L) (e1 e2 e3 : L.carrier)
      (ι : L.carrier → M.carrier) (κ : M.carrier → L.carrier),
      e1 ≠ L.zero ∧
      L.bracket e1 e2 = e3 ∧ L.bracket e2 e3 = e1 ∧ L.bracket e3 e1 = e2 ∧
      (∀ x, κ (ι x) = x) ∧ (∀ m, ι (κ m) = m) ∧
      (∀ x y, ι (L.bracket x y) = M.act x (ι y)) ∧
      (∀ d : L.carrier → M.carrier, IsCE1 M d → IsCE1Coboundary M d)) ∧
    (∀ {R : Type} [CommRing R] (L1 L2 : LieAlg R)
      (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2) (S : L1.carrier → Prop),
      IsDense F1 S →
      ∀ φ ψ : L1.carrier → L2.carrier,
        (∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y)) →
        (∀ x y, ψ (L1.add x y) = L2.add (ψ x) (ψ y)) →
        IsCont F1 F2 φ → IsCont F1 F2 ψ →
        (∀ s, S s → φ s = ψ s) → ∀ x, φ x = ψ x) ∧
    (∃ (L1 L2 : LieAlg Int) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2)
      (A : LieSubalg L1) (e : Nat → L1.carrier) (u : L2.carrier),
      IsDense F1 A.mem ∧ (∃ x, ¬ A.mem x) ∧ u ≠ L2.zero ∧ (∀ n, A.mem (e n)) ∧
      ¬ ∃ ψ : L1.carrier → L2.carrier, IsCont F1 F2 ψ ∧ ∀ n, ψ (e n) = u) := by
  sorry

end OMA.S_mo_198968
