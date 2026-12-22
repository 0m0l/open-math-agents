import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #498432: Non-Abelian Extensions and Compatible Lie Brackets on Direct Sums

Reference: https://mathoverflow.net/questions/498432

Given two Lie algebras `g` and `m` over a commutative ring `R`, we classify all Lie algebra
brackets on the direct sum `g × m` whose `g`-projection on `g × g` coincides with the bracket
of `g` and whose `m`-projection on `m × m` coincides with the bracket of `m`.

Main theorem (`OMA.S_mo_498432.main`):
1. **Double-Twisted / Bicrossed Jacobi Characterization**: Compatible Lie brackets on `g × m`
   are in explicit bijection with 4-tuples `(α, β, θ, ω)` (two mutual actions and two
   alternating 2-cochains) satisfying the 8 coupled Jacobi equations across the four triple
   types `(g,g,g)`, `(g,g,m)`, `(g,m,m)`, and `(m,m,m)`.
2. **Non-Abelian Extensions & `H^2_nab(g, m)` Classification**:
   - Compatible brackets making `m` an ideal (`β = 0`, `ω = 0`) correspond bijectively to
     non-abelian 2-cocycles `(α, θ)` (derivation, curvature/outer-action, and twisted 2-cocycle
     identities).
   - Equivalence classes of non-abelian extensions `0 -> m -> (g × m) -> g -> 0` (modulo
     `R`-linear Lie isomorphisms commuting with inclusion of `m` and projection to `g`) are in
     bijection with the non-abelian second cohomology set `H2Nab g m`, which reduces to
     Chevalley-Eilenberg cohomology when `m` is abelian.
3. **Matched Pairs Specialization**: Compatible brackets making both `g` and `m` Lie
   subalgebras (`θ = 0`, `ω = 0`) are in explicit bijection with Takeuchi-Majid matched pairs
   `MatchedPair g m`.
4. **Non-Degenerate Positive and Negative Witnesses**:
   - The integer Heisenberg extension `h3(Z)` of `Z^2` by `Z` represents a non-trivial class
     in `H2Nab`.
   - A genuine non-abelian extension of `Z^2` by the non-abelian 2D affine Lie algebra
     `aff1(Z)` exhibits non-zero curvature where `α` fails to be a Lie action on its own.
   - A 1D + 1D matched pair on `Z × Z` has both mutual actions `α` and `β` non-zero.
   - A coupling-obstruction counterexample on `Z^3 × Z` shows that combining a valid
     non-abelian 2-cocycle `(0, θ)` with a valid matched pair `(0, β)` can fail the Jacobi
     identity due to the cross-coupling term `∑_cyc β(θ(y, z), x) ≠ 0`.
-/

namespace OMA.S_mo_498432

/-! ### 1. Commutative Rings, Modules, and Lie Algebras -/

/-- A commutative ring with additive and multiplicative structure. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A Lie algebra over a commutative ring `R`. -/
structure LieAlg (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ r x y, bracket (smul r x) y = smul r (bracket x y)
  bracket_smul_right : ∀ r x y, bracket x (smul r y) = smul r (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
      (bracket z (bracket x y)) = zero

/-- An `R`-linear map between underlying modules of two Lie algebras. -/
structure LinMap {R : CommRingData} (g m : LieAlg R) where
  toFun : g.Carrier → m.Carrier
  map_add : ∀ x y, toFun (g.add x y) = m.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (g.smul r x) = m.smul r (toFun x)

/-- An `R`-bilinear map `g × m → k`. -/
structure BilinMap {R : CommRingData} (g m k : LieAlg R) where
  toFun : g.Carrier → m.Carrier → k.Carrier
  map_add_left : ∀ x y z, toFun (g.add x y) z = k.add (toFun x z) (toFun y z)
  map_add_right : ∀ x y z, toFun x (m.add y z) = k.add (toFun x y) (toFun x z)
  map_smul_left : ∀ r x y, toFun (g.smul r x) y = k.smul r (toFun x y)
  map_smul_right : ∀ r x y, toFun x (m.smul r y) = k.smul r (toFun x y)

/-- An alternating `R`-bilinear map `g × g → m`. -/
structure AltBilinMap {R : CommRingData} (g m : LieAlg R) extends BilinMap g g m where
  alt : ∀ x, toFun x x = m.zero

/-! ### 2. Compatible Lie Brackets on the Direct Sum `g × m` -/

/-- Addition on the direct sum `g.Carrier × m.Carrier`. -/
def sumAdd {R : CommRingData} {g m : LieAlg R}
    (u v : g.Carrier × m.Carrier) : g.Carrier × m.Carrier :=
  (g.add u.1 v.1, m.add u.2 v.2)

/-- Zero element of the direct sum `g.Carrier × m.Carrier`. -/
def sumZero {R : CommRingData} (g m : LieAlg R) : g.Carrier × m.Carrier :=
  (g.zero, m.zero)

/-- Scalar multiplication on the direct sum `g.Carrier × m.Carrier`. -/
def sumSmul {R : CommRingData} {g m : LieAlg R}
    (r : R.Carrier) (u : g.Carrier × m.Carrier) : g.Carrier × m.Carrier :=
  (g.smul r u.1, m.smul r u.2)

/-- A Lie bracket on `g × m` whose `g`-component on `(g, 0) × (g, 0)` coincides with
`g.bracket` and whose `m`-component on `(0, m) × (0, m)` coincides with `m.bracket`. -/
structure CompatBracket {R : CommRingData} (g m : LieAlg R) where
  br : g.Carrier × m.Carrier → g.Carrier × m.Carrier → g.Carrier × m.Carrier
  br_add_left : ∀ u v w, br (sumAdd u v) w = sumAdd (br u w) (br v w)
  br_add_right : ∀ u v w, br u (sumAdd v w) = sumAdd (br u v) (br u w)
  br_smul_left : ∀ r u v, br (sumSmul r u) v = sumSmul r (br u v)
  br_smul_right : ∀ r u v, br u (sumSmul r v) = sumSmul r (br u v)
  br_self : ∀ u, br u u = sumZero g m
  br_jacobi : ∀ u v w,
    sumAdd (sumAdd (br u (br v w)) (br v (br w u))) (br w (br u v)) = sumZero g m
  compat_g : ∀ x y, (br (x, m.zero) (y, m.zero)).1 = g.bracket x y
  compat_m : ∀ a b, (br (g.zero, a) (g.zero, b)).2 = m.bracket a b

/-! ### 3. Double-Twisted Datum `(α, β, θ, ω)` and Coupled Jacobi Equations -/

/-- A raw 4-tuple `(α, β, θ, ω)` encoding the off-diagonal components of a compatible
alternating bilinear bracket on `g × m`. -/
structure RawDoubleDatum {R : CommRingData} (g m : LieAlg R) where
  α : BilinMap g m m
  β : BilinMap m g g
  θ : AltBilinMap g m
  ω : AltBilinMap m g

/-- The 8 coupled Jacobi equations for a raw 4-tuple `(α, β, θ, ω)`, corresponding to the
`g`- and `m`-components of the Jacobiator on `(g,g,g)`, `(g,g,m)`, `(g,m,m)`, `(m,m,m)`. -/
def IsDoubleTwistedDatum {R : CommRingData} {g m : LieAlg R}
    (D : RawDoubleDatum g m) : Prop :=
  -- (ggg)-g: coupling between β and θ
  (∀ x y z,
    g.add (g.add (D.β.toFun (D.θ.toFun y z) x) (D.β.toFun (D.θ.toFun z x) y))
      (D.β.toFun (D.θ.toFun x y) z) = g.zero) ∧
  -- (ggg)-m: twisted 2-cocycle condition for θ
  (∀ x y z,
    m.add
      (m.add
        (m.add (D.θ.toFun x (g.bracket y z)) (D.α.toFun x (D.θ.toFun y z)))
        (m.add (D.θ.toFun y (g.bracket z x)) (D.α.toFun y (D.θ.toFun z x))))
      (m.add (D.θ.toFun z (g.bracket x y)) (D.α.toFun z (D.θ.toFun x y))) = m.zero) ∧
  -- (ggm)-g: derivation-like compatibility for β with back-action α and ω-twist
  (∀ x y a,
    g.add
      (g.add
        (g.add (g.bracket x (g.neg (D.β.toFun a y))) (g.neg (D.β.toFun (D.α.toFun y a) x)))
        (g.add (g.bracket y (D.β.toFun a x)) (D.β.toFun (D.α.toFun x a) y)))
      (g.add (D.β.toFun a (g.bracket x y)) (D.ω.toFun a (D.θ.toFun x y))) = g.zero) ∧
  -- (ggm)-m: curvature / outer-action equation for α twisted by θ and β
  (∀ x y a,
    m.add
      (m.add
        (m.add (D.θ.toFun x (g.neg (D.β.toFun a y))) (D.α.toFun x (D.α.toFun y a)))
        (m.add (D.θ.toFun y (D.β.toFun a x)) (m.neg (D.α.toFun y (D.α.toFun x a)))))
      (m.add (m.neg (D.α.toFun (g.bracket x y) a)) (m.bracket a (D.θ.toFun x y))) = m.zero) ∧
  -- (gmm)-g: curvature / outer-action equation for β twisted by ω and α
  (∀ x a b,
    g.add
      (g.add
        (g.add (g.bracket x (D.ω.toFun a b)) (g.neg (D.β.toFun (m.bracket a b) x)))
        (g.add (D.β.toFun a (D.β.toFun b x)) (D.ω.toFun a (m.neg (D.α.toFun x b)))))
      (g.add (g.neg (D.β.toFun b (D.β.toFun a x))) (D.ω.toFun b (D.α.toFun x a))) = g.zero) ∧
  -- (gmm)-m: derivation-like compatibility for α with back-action β and θ-twist
  (∀ x a b,
    m.add
      (m.add
        (m.add (D.θ.toFun x (D.ω.toFun a b)) (D.α.toFun x (m.bracket a b)))
        (m.add (m.neg (D.α.toFun (D.β.toFun b x) a)) (m.bracket a (m.neg (D.α.toFun x b)))))
      (m.add (D.α.toFun (D.β.toFun a x) b) (m.bracket b (D.α.toFun x a))) = m.zero) ∧
  -- (mmm)-g: twisted 2-cocycle condition for ω
  (∀ a b c,
    g.add
      (g.add
        (g.add (D.β.toFun a (D.ω.toFun b c)) (D.ω.toFun a (m.bracket b c)))
        (g.add (D.β.toFun b (D.ω.toFun c a)) (D.ω.toFun b (m.bracket c a))))
      (g.add (D.β.toFun c (D.ω.toFun a b)) (D.ω.toFun c (m.bracket a b))) = g.zero) ∧
  -- (mmm)-m: coupling between α and ω
  (∀ a b c,
    m.add (m.add (D.α.toFun (D.ω.toFun b c) a) (D.α.toFun (D.ω.toFun c a) b))
      (D.α.toFun (D.ω.toFun a b) c) = m.zero)

/-- A double-twisted datum `(α, β, θ, ω)` satisfying all 8 coupled Jacobi equations. -/
structure DoubleTwistedDatum {R : CommRingData} (g m : LieAlg R) extends
    RawDoubleDatum g m where
  jacobi_cond : IsDoubleTwistedDatum toRawDoubleDatum

/-! ### 4. Non-Abelian Extensions and `H^2_nab(g, m)` -/

/-- A compatible bracket on `g × m` where `m` is an ideal (`(0, m)` is closed under
bracketing with all of `g × m`), i.e., a non-abelian extension `0 → m → (g × m) → g → 0`. -/
structure NonAbExt {R : CommRingData} (g m : LieAlg R) extends CompatBracket g m where
  ideal_g : ∀ x a, (br (x, m.zero) (g.zero, a)).1 = g.zero
  ideal_m : ∀ a b, (br (g.zero, a) (g.zero, b)).1 = g.zero

/-- Equivalence of non-abelian extensions via an `R`-linear Lie isomorphism
`Φ_χ(x, a) = (x, a + χ(x))` commuting with inclusion of `m` and projection to `g`. -/
def NonAbExtEquiv {R : CommRingData} {g m : LieAlg R}
    (E₁ E₂ : NonAbExt g m) : Prop :=
  ∃ χ : LinMap g m, ∀ u v : g.Carrier × m.Carrier,
    let phi := fun w : g.Carrier × m.Carrier => (w.1, m.add w.2 (χ.toFun w.1))
    phi (E₁.br u v) = E₂.br (phi u) (phi v)

/-- Equivalence classes of non-abelian extensions `0 → m → (g × m) → g → 0`. -/
def ExtClass {R : CommRingData} (g m : LieAlg R) : Type :=
  Quot (@NonAbExtEquiv R g m)

/-- A non-abelian 2-cocycle `(α, θ)` of `g` with coefficients in `m`
(Eilenberg-MacLane / Hochschild-Serre / Inassaridze). -/
structure NonAbCocycle {R : CommRingData} (g m : LieAlg R) where
  α : BilinMap g m m
  θ : AltBilinMap g m
  /-- `α(x, -)` is a derivation of `m`. -/
  α_deriv : ∀ x a b,
    α.toFun x (m.bracket a b) = m.add (m.bracket (α.toFun x a) b) (m.bracket a (α.toFun x b))
  /-- Curvature / outer-action identity: failure of `α` to be a Lie homomorphism is inner `ad(θ)`. -/
  α_curv : ∀ x y a,
    m.add (α.toFun x (α.toFun y a)) (m.neg (α.toFun y (α.toFun x a))) =
    m.add (α.toFun (g.bracket x y) a) (m.bracket (θ.toFun x y) a)
  /-- Twisted 2-cocycle identity for `θ`. -/
  θ_cocycle : ∀ x y z,
    m.add
      (m.add
        (m.add (θ.toFun x (g.bracket y z)) (α.toFun x (θ.toFun y z)))
        (m.add (θ.toFun y (g.bracket z x)) (α.toFun y (θ.toFun z x))))
      (m.add (θ.toFun z (g.bracket x y)) (α.toFun z (θ.toFun x y))) = m.zero

/-- Gauge equivalence of non-abelian 2-cocycles via an `R`-linear 1-cochain `χ : g → m`. -/
def NonAbCocycleEquiv {R : CommRingData} {g m : LieAlg R}
    (C₁ C₂ : NonAbCocycle g m) : Prop :=
  ∃ χ : LinMap g m,
    (∀ x a, C₁.α.toFun x a = m.add (C₂.α.toFun x a) (m.bracket (χ.toFun x) a)) ∧
    (∀ x y,
      m.add (C₁.θ.toFun x y) (χ.toFun (g.bracket x y)) =
      m.add
        (m.add (C₂.θ.toFun x y) (m.add (C₂.α.toFun x (χ.toFun y)) (m.neg (C₂.α.toFun y (χ.toFun x)))))
        (m.bracket (χ.toFun x) (χ.toFun y)))

/-- The non-abelian second cohomology set `H^2_nab(g, m)`. -/
def H2Nab {R : CommRingData} (g m : LieAlg R) : Type :=
  Quot (@NonAbCocycleEquiv R g m)

/-- A classical Lie module action of `g` on an abelian Lie algebra `m`, together with a
Chevalley-Eilenberg 2-cocycle. -/
structure CECocycle {R : CommRingData} (g m : LieAlg R) where
  α : BilinMap g m m
  θ : AltBilinMap g m
  α_act : ∀ x y a,
    m.add (α.toFun x (α.toFun y a)) (m.neg (α.toFun y (α.toFun x a))) =
    α.toFun (g.bracket x y) a
  θ_cocycle : ∀ x y z,
    m.add
      (m.add
        (m.add (θ.toFun x (g.bracket y z)) (α.toFun x (θ.toFun y z)))
        (m.add (θ.toFun y (g.bracket z x)) (α.toFun y (θ.toFun z x))))
      (m.add (θ.toFun z (g.bracket x y)) (α.toFun z (θ.toFun x y))) = m.zero

/-- Classical Chevalley-Eilenberg coboundary equivalence for fixed action `α`. -/
def CECocycleEquiv {R : CommRingData} {g m : LieAlg R}
    (C₁ C₂ : CECocycle g m) : Prop :=
  (∀ x a, C₁.α.toFun x a = C₂.α.toFun x a) ∧
  ∃ χ : LinMap g m, ∀ x y,
    m.add (C₁.θ.toFun x y) (χ.toFun (g.bracket x y)) =
    m.add (C₂.θ.toFun x y) (m.add (C₂.α.toFun x (χ.toFun y)) (m.neg (C₂.α.toFun y (χ.toFun x))))

/-! ### 5. Matched Pairs of Lie Algebras -/

/-- A compatible bracket on `g × m` in which both `g × {0}` and `{0} × m` are Lie subalgebras. -/
structure SubalgCompatBracket {R : CommRingData} (g m : LieAlg R) extends
    CompatBracket g m where
  subalg_g : ∀ x y, (br (x, m.zero) (y, m.zero)).2 = m.zero
  subalg_m : ∀ a b, (br (g.zero, a) (g.zero, b)).1 = g.zero

/-- A Takeuchi-Majid matched pair of Lie algebras `(g, m, α, β)`. -/
structure MatchedPair {R : CommRingData} (g m : LieAlg R) where
  α : BilinMap g m m
  β : BilinMap m g g
  α_act : ∀ x y a,
    m.add (α.toFun x (α.toFun y a)) (m.neg (α.toFun y (α.toFun x a))) =
    α.toFun (g.bracket x y) a
  β_act : ∀ a b x,
    g.add (β.toFun a (β.toFun b x)) (g.neg (β.toFun b (β.toFun a x))) =
    β.toFun (m.bracket a b) x
  compat_α : ∀ x a b,
    α.toFun x (m.bracket a b) =
    m.add (m.add (m.bracket (α.toFun x a) b) (m.bracket a (α.toFun x b)))
      (m.add (α.toFun (β.toFun b x) a) (m.neg (α.toFun (β.toFun a x) b)))
  compat_β : ∀ a x y,
    β.toFun a (g.bracket x y) =
    g.add (g.add (g.bracket (β.toFun a x) y) (g.bracket x (β.toFun a y)))
      (g.add (β.toFun (α.toFun y a) x) (g.neg (β.toFun (α.toFun x a) y)))

/-! ### 6. Concrete Ground Ring `ℤ` and Witness Lie Algebras -/

/-- The commutative ring of integers `ℤ`. -/
abbrev intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- The 1-dimensional abelian Lie algebra `ℤ`. -/
abbrev abelZ1 : LieAlg intRing where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r * a
  bracket _ _ := 0
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  bracket_add_left _ _ _ := rfl
  bracket_add_right _ _ _ := rfl
  bracket_smul_left r _ _ := (Int.mul_zero r).symm
  bracket_smul_right r _ _ := (Int.mul_zero r).symm
  bracket_self _ := rfl
  jacobi _ _ _ := rfl

/-- The 2-dimensional abelian Lie algebra `ℤ²`. -/
abbrev abelZ2 : LieAlg intRing where
  Carrier := Int × Int
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  smul r u := (r * u.1, r * u.2)
  bracket _ _ := (0, 0)
  add_assoc u v w := Prod.ext (Int.add_assoc u.1 v.1 w.1) (Int.add_assoc u.2 v.2 w.2)
  zero_add u := Prod.ext (Int.zero_add u.1) (Int.zero_add u.2)
  add_neg u := Prod.ext (Int.add_right_neg u.1) (Int.add_right_neg u.2)
  add_comm u v := Prod.ext (Int.add_comm u.1 v.1) (Int.add_comm u.2 v.2)
  smul_add r u v := Prod.ext (Int.mul_add r u.1 v.1) (Int.mul_add r u.2 v.2)
  add_smul r s u := Prod.ext (Int.add_mul r s u.1) (Int.add_mul r s u.2)
  mul_smul r s u := Prod.ext (Int.mul_assoc r s u.1) (Int.mul_assoc r s u.2)
  one_smul u := Prod.ext (Int.one_mul u.1) (Int.one_mul u.2)
  bracket_add_left _ _ _ := rfl
  bracket_add_right _ _ _ := rfl
  bracket_smul_left r _ _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  bracket_smul_right r _ _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  bracket_self _ := rfl
  jacobi _ _ _ := rfl

/-- The 3-dimensional abelian Lie algebra `ℤ³`. -/
abbrev abelZ3 : LieAlg intRing where
  Carrier := Int × Int × Int
  zero := (0, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2)
  smul r u := (r * u.1, r * u.2.1, r * u.2.2)
  bracket _ _ := (0, 0, 0)
  add_assoc _ _ _ := Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  zero_add _ := Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_neg _ := Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _))
  add_comm _ _ := Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  smul_add _ _ _ := Prod.ext (Int.mul_add _ _ _) (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _))
  add_smul _ _ _ := Prod.ext (Int.add_mul _ _ _) (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _))
  mul_smul _ _ _ := Prod.ext (Int.mul_assoc _ _ _) (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _))
  one_smul _ := Prod.ext (Int.one_mul _) (Prod.ext (Int.one_mul _) (Int.one_mul _))
  bracket_add_left _ _ _ := rfl
  bracket_add_right _ _ _ := rfl
  bracket_smul_left r _ _ :=
    Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm)
  bracket_smul_right r _ _ :=
    Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm)
  bracket_self _ := rfl
  jacobi _ _ _ := rfl

/-- The 2-dimensional non-abelian affine Lie algebra `aff1(ℤ)` on `ℤ × ℤ` with
`[(a₁, b₁), (a₂, b₂)] = (0, a₁ b₂ - a₂ b₁)`. -/
abbrev aff1Z : LieAlg intRing where
  Carrier := Int × Int
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  smul r u := (r * u.1, r * u.2)
  bracket u v := (0, u.1 * v.2 - v.1 * u.2)
  add_assoc u v w := Prod.ext (Int.add_assoc u.1 v.1 w.1) (Int.add_assoc u.2 v.2 w.2)
  zero_add u := Prod.ext (Int.zero_add u.1) (Int.zero_add u.2)
  add_neg u := Prod.ext (Int.add_right_neg u.1) (Int.add_right_neg u.2)
  add_comm u v := Prod.ext (Int.add_comm u.1 v.1) (Int.add_comm u.2 v.2)
  smul_add r u v := Prod.ext (Int.mul_add r u.1 v.1) (Int.mul_add r u.2 v.2)
  add_smul r s u := Prod.ext (Int.add_mul r s u.1) (Int.add_mul r s u.2)
  mul_smul r s u := Prod.ext (Int.mul_assoc r s u.1) (Int.mul_assoc r s u.2)
  one_smul u := Prod.ext (Int.one_mul u.1) (Int.one_mul u.2)
  bracket_add_left u v w := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      rw [Int.add_mul, Int.mul_add]
      omega
  bracket_add_right u v w := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      rw [Int.mul_add, Int.add_mul]
      omega
  bracket_smul_left r u v := by
    apply Prod.ext
    · exact (Int.mul_zero r).symm
    · dsimp only
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm v.1 r u.2]
  bracket_smul_right r u v := by
    apply Prod.ext
    · exact (Int.mul_zero r).symm
    · dsimp only
      rw [Int.mul_sub, Int.mul_left_comm u.1 r v.2, Int.mul_assoc]
  bracket_self u := by
    apply Prod.ext
    · exact rfl
    · exact Int.sub_self (u.1 * u.2)
  jacobi u v w := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      simp only [Int.zero_mul, Int.sub_zero]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : v.1 * u.1 = u.1 * v.1 := Int.mul_comm v.1 u.1
      have h2 : w.1 * u.1 = u.1 * w.1 := Int.mul_comm w.1 u.1
      have h3 : w.1 * v.1 = v.1 * w.1 := Int.mul_comm w.1 v.1
      rw [h1, h2, h3]
      omega

/-- The trivial non-abelian 2-cocycle `(0, 0)` of `g` with values in `m`. -/
def trivialNonAbCocycle {R : CommRingData} (g m : LieAlg R) : NonAbCocycle g m where
  α :=
    { toFun := fun _ _ => m.zero
      map_add_left := fun _ _ _ => (m.zero_add m.zero).symm
      map_add_right := fun _ _ _ => (m.zero_add m.zero).symm
      map_smul_left := fun r _ _ => by
        have hz : m.smul r m.zero = m.zero := by
          have h := m.smul_add r m.zero m.zero
          rw [m.zero_add] at h
          have h2 := congrArg (fun t => m.add t (m.neg (m.smul r m.zero))) h
          rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
          exact h2.symm
        exact hz.symm
      map_smul_right := fun r _ _ => by
        have hz : m.smul r m.zero = m.zero := by
          have h := m.smul_add r m.zero m.zero
          rw [m.zero_add] at h
          have h2 := congrArg (fun t => m.add t (m.neg (m.smul r m.zero))) h
          rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
          exact h2.symm
        exact hz.symm }
  θ :=
    { toFun := fun _ _ => m.zero
      map_add_left := fun _ _ _ => (m.zero_add m.zero).symm
      map_add_right := fun _ _ _ => (m.zero_add m.zero).symm
      map_smul_left := fun r _ _ => by
        have hz : m.smul r m.zero = m.zero := by
          have h := m.smul_add r m.zero m.zero
          rw [m.zero_add] at h
          have h2 := congrArg (fun t => m.add t (m.neg (m.smul r m.zero))) h
          rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
          exact h2.symm
        exact hz.symm
      map_smul_right := fun r _ _ => by
        have hz : m.smul r m.zero = m.zero := by
          have h := m.smul_add r m.zero m.zero
          rw [m.zero_add] at h
          have h2 := congrArg (fun t => m.add t (m.neg (m.smul r m.zero))) h
          rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
          exact h2.symm
        exact hz.symm
      alt := fun _ => rfl }
  α_deriv _ a b := by
    have hzl : m.bracket m.zero b = m.zero := by
      have h := m.bracket_add_left m.zero m.zero b
      rw [m.zero_add] at h
      have h2 := congrArg (fun t => m.add t (m.neg (m.bracket m.zero b))) h
      rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
      exact h2.symm
    have hzr : m.bracket a m.zero = m.zero := by
      have h := m.bracket_add_right a m.zero m.zero
      rw [m.zero_add] at h
      have h2 := congrArg (fun t => m.add t (m.neg (m.bracket a m.zero))) h
      rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
      exact h2.symm
    dsimp only; rw [hzl, hzr, m.zero_add]
  α_curv _ _ a := by
    have hzl : m.bracket m.zero a = m.zero := by
      have h := m.bracket_add_left m.zero m.zero a
      rw [m.zero_add] at h
      have h2 := congrArg (fun t => m.add t (m.neg (m.bracket m.zero a))) h
      rw [m.add_neg, m.add_assoc, m.add_neg, m.add_comm _ m.zero, m.zero_add] at h2
      exact h2.symm
    have hneg0 : m.neg m.zero = m.zero := by
      have h := m.add_neg m.zero
      rw [m.zero_add] at h
      exact h
    rw [hzl, hneg0, m.zero_add]
  θ_cocycle _ _ _ := by
    dsimp only; rw [m.zero_add, m.zero_add, m.zero_add]

/-- Witness 1: The Heisenberg 2-cocycle `θ((x₁, x₂), (y₁, y₂)) = x₁ y₂ - x₂ y₁`
of `ℤ²` with values in `ℤ`. -/
def heisenbergCocycle : NonAbCocycle abelZ2 abelZ1 where
  α :=
    { toFun := fun _ _ => 0
      map_add_left := fun _ _ _ => rfl
      map_add_right := fun _ _ _ => rfl
      map_smul_left := fun r _ _ => (Int.mul_zero r).symm
      map_smul_right := fun r _ _ => (Int.mul_zero r).symm }
  θ :=
    { toFun := fun x y => x.1 * y.2 - x.2 * y.1
      map_add_left := fun x y z => by dsimp only; rw [Int.add_mul, Int.add_mul]; omega
      map_add_right := fun x y z => by dsimp only; rw [Int.mul_add, Int.mul_add]; omega
      map_smul_left := fun r x y => by
        dsimp only
        rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
      map_smul_right := fun r x y => by
        dsimp only
        rw [Int.mul_sub, Int.mul_left_comm x.1 r y.2, Int.mul_left_comm x.2 r y.1]
      alt := fun x => by
        dsimp only
        rw [Int.mul_comm x.2 x.1, Int.sub_self] }
  α_deriv _ _ _ := rfl
  α_curv _ _ _ := rfl
  θ_cocycle _ _ _ := by dsimp only; simp only [Int.mul_zero]; rfl

/-- Witness 2: A non-abelian 2-cocycle of `ℤ²` with values in the non-abelian Lie algebra
`aff1(ℤ)`, where `α((x₁, x₂), (a, b)) = (0, x₁ b - x₂ a)` fails to be a Lie action and
its curvature is cancelled by `ad(θ)` with `θ((x₁, x₂), (y₁, y₂)) = (0, x₁ y₂ - x₂ y₁)`. -/
def curvedAffCocycle : NonAbCocycle abelZ2 aff1Z where
  α :=
    { toFun := fun x m => (0, x.1 * m.2 - x.2 * m.1)
      map_add_left := fun x y m => Prod.ext rfl (by dsimp only; rw [Int.add_mul, Int.add_mul]; omega)
      map_add_right := fun x m n => Prod.ext rfl (by dsimp only; rw [Int.mul_add, Int.mul_add]; omega)
      map_smul_left := fun r x m =>
        Prod.ext (Int.mul_zero r).symm (by dsimp only; rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc])
      map_smul_right := fun r x m =>
        Prod.ext (Int.mul_zero r).symm (by
          dsimp only
          rw [Int.mul_sub, Int.mul_left_comm x.1 r m.2, Int.mul_left_comm x.2 r m.1]) }
  θ :=
    { toFun := fun x y => (0, x.1 * y.2 - x.2 * y.1)
      map_add_left := fun x y z => Prod.ext rfl (by dsimp only; rw [Int.add_mul, Int.add_mul]; omega)
      map_add_right := fun x y z => Prod.ext rfl (by dsimp only; rw [Int.mul_add, Int.mul_add]; omega)
      map_smul_left := fun r x y =>
        Prod.ext (Int.mul_zero r).symm (by dsimp only; rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc])
      map_smul_right := fun r x y =>
        Prod.ext (Int.mul_zero r).symm (by
          dsimp only
          rw [Int.mul_sub, Int.mul_left_comm x.1 r y.2, Int.mul_left_comm x.2 r y.1])
      alt := fun x => Prod.ext rfl (by dsimp only; rw [Int.mul_comm x.2 x.1, Int.sub_self]) }
  α_deriv x a b := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.zero_sub]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_left_comm x.1 a.1 b.2, Int.mul_left_comm x.1 b.1 a.2,
          Int.mul_left_comm a.1 x.2 b.1, Int.mul_left_comm b.1 x.2 a.1]
      rw [Int.mul_comm b.1 a.1]
      omega
  α_curv x y a := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.zero_sub]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : y.1 * x.1 = x.1 * y.1 := Int.mul_comm y.1 x.1
      have h2 : y.1 * x.2 = x.2 * y.1 := Int.mul_comm y.1 x.2
      have h3 : a.1 * x.1 * y.2 = x.1 * y.2 * a.1 := by
        rw [Int.mul_comm a.1 x.1, Int.mul_assoc, Int.mul_comm a.1 y.2, ← Int.mul_assoc]
      have h4 : a.1 * x.2 * y.1 = x.2 * y.1 * a.1 := by
        rw [Int.mul_comm a.1 x.2, Int.mul_assoc, Int.mul_comm a.1 y.1, ← Int.mul_assoc]
      rw [h1, h2, h3, h4]
      omega
  θ_cocycle x y z := by
    apply Prod.ext
    · exact rfl
    · dsimp only
      simp only [Int.mul_zero, Int.sub_zero]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : y.1 * z.1 * x.2 = z.1 * y.1 * x.2 := by rw [Int.mul_comm y.1 z.1]
      have h2 : y.1 * z.2 * x.1 = x.1 * y.1 * z.2 := by
        rw [Int.mul_comm (y.1 * z.2) x.1, ← Int.mul_assoc]
      have h3 : z.1 * x.1 * y.2 = x.1 * z.1 * y.2 := by rw [Int.mul_comm z.1 x.1]
      have h4 : z.1 * x.2 * y.1 = y.1 * z.1 * x.2 := by
        rw [Int.mul_comm (z.1 * x.2) y.1, ← Int.mul_assoc, Int.mul_comm y.1 z.1]
      have h5 : x.1 * y.2 * z.1 = x.1 * z.1 * y.2 := by
        rw [Int.mul_assoc, Int.mul_comm y.2 z.1, ← Int.mul_assoc]
      rw [h2, h3, h4, h5]
      omega

/-- Witness 3: A non-trivial matched pair on `ℤ × ℤ` with both mutual actions non-zero
(`α(a, b) = a * b`, `β(b, a) = b * a`). -/
def nontrivialMatchedPairZ : MatchedPair abelZ1 abelZ1 where
  α :=
    { toFun := fun a b => a * b
      map_add_left := fun a b c => Int.add_mul a b c
      map_add_right := fun a b c => Int.mul_add a b c
      map_smul_left := fun r a b => Int.mul_assoc r a b
      map_smul_right := fun r a b => Int.mul_left_comm a r b }
  β :=
    { toFun := fun b a => b * a
      map_add_left := fun a b c => Int.add_mul a b c
      map_add_right := fun a b c => Int.mul_add a b c
      map_smul_left := fun r a b => Int.mul_assoc r a b
      map_smul_right := fun r a b => Int.mul_left_comm a r b }
  α_act x y a := by
    dsimp only
    rw [Int.mul_left_comm x y a, Int.add_right_neg, Int.zero_mul]
  β_act a b x := by
    dsimp only
    rw [Int.mul_left_comm a b x, Int.add_right_neg, Int.zero_mul]
  compat_α x a b := by
    dsimp only
    rw [Int.mul_zero, Int.zero_add, Int.zero_add, Int.mul_comm (b * x) a,
        Int.mul_assoc a x b, Int.mul_comm x b, Int.add_right_neg]
  compat_β a x y := by
    dsimp only
    rw [Int.mul_zero, Int.zero_add, Int.zero_add, Int.mul_comm (y * a) x,
        Int.mul_assoc x a y, Int.mul_comm a y, Int.add_right_neg]

/-- Witness 4 (Negative): Raw 4-tuple on `ℤ³ × ℤ` combining a valid non-abelian 2-cocycle
`θ((x₁,x₂,x₃), (y₁,y₂,y₃)) = x₁ y₂ - x₂ y₁` with a valid Lie action
`β(m, (x₁,x₂,x₃)) = (0, 0, m x₃)` (and `α = 0`, `ω = 0`), which violates the coupling
equation `∑_cyc β(θ(y, z), x) = 0`. -/
def obstructedCocycle : NonAbCocycle abelZ3 abelZ1 where
  α :=
    { toFun := fun _ _ => 0
      map_add_left := fun _ _ _ => rfl
      map_add_right := fun _ _ _ => rfl
      map_smul_left := fun r _ _ => (Int.mul_zero r).symm
      map_smul_right := fun r _ _ => (Int.mul_zero r).symm }
  θ :=
    { toFun := fun x y => x.1 * y.2.1 - x.2.1 * y.1
      map_add_left := fun x y z => by dsimp only; rw [Int.add_mul, Int.add_mul]; omega
      map_add_right := fun x y z => by dsimp only; rw [Int.mul_add, Int.mul_add]; omega
      map_smul_left := fun r x y => by
        dsimp only; rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
      map_smul_right := fun r x y => by
        dsimp only; rw [Int.mul_sub, Int.mul_left_comm x.1 r y.2.1, Int.mul_left_comm x.2.1 r y.1]
      alt := fun x => by dsimp only; rw [Int.mul_comm x.2.1 x.1, Int.sub_self] }
  α_deriv _ _ _ := rfl
  α_curv _ _ _ := rfl
  θ_cocycle _ _ _ := by dsimp only; simp only [Int.mul_zero]; rfl

/-- Witness 4's valid matched pair `(0, β)` on `ℤ³ × ℤ`. -/
def obstructedMatchedPair : MatchedPair abelZ3 abelZ1 where
  α := obstructedCocycle.α
  β :=
    { toFun := fun m x => (0, 0, m * x.2.2)
      map_add_left := fun a b x => Prod.ext rfl (Prod.ext rfl (Int.add_mul a b x.2.2))
      map_add_right := fun a x y => Prod.ext rfl (Prod.ext rfl (Int.mul_add a x.2.2 y.2.2))
      map_smul_left := fun r a x =>
        Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_assoc r a x.2.2))
      map_smul_right := fun r a x =>
        Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_left_comm a r x.2.2)) }
  α_act _ _ _ := rfl
  β_act a b x :=
    Prod.ext rfl (Prod.ext rfl (by dsimp only; rw [Int.mul_left_comm a b x.2.2, Int.add_right_neg, Int.zero_mul]))
  compat_α _ _ _ := by dsimp only [obstructedCocycle]; rfl
  compat_β _ x y :=
    Prod.ext rfl (Prod.ext rfl (by dsimp only [obstructedCocycle]; simp only [Int.mul_zero, Int.zero_mul]; rfl))

/-- Witness 4's combined raw datum `(0, β, θ, 0)` on `ℤ³ × ℤ`. -/
def obstructedRawDatum : RawDoubleDatum abelZ3 abelZ1 where
  α := obstructedCocycle.α
  β := obstructedMatchedPair.β
  θ := obstructedCocycle.θ
  ω :=
    { toFun := fun _ _ => (0, 0, 0)
      map_add_left := fun _ _ _ => rfl
      map_add_right := fun _ _ _ => rfl
      map_smul_left := fun r _ _ =>
        Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm)
      map_smul_right := fun r _ _ =>
        Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm)
      alt := fun _ => rfl }

/-! ### 7. Main Theorem -/

/-- Main theorem for MathOverflow #498432:
1. Complete bijection between compatible Lie brackets on `g × m` and double-twisted
   data `(α, β, θ, ω)` satisfying the 8 coupled Jacobi equations.
2. Exact classification of non-abelian Lie extensions `0 → m → (g × m) → g → 0`:
   - `NonAbExt g m ≃ NonAbCocycle g m`,
   - `ExtClass g m ≃ H2Nab g m`,
   - exact reduction to Chevalley-Eilenberg cocycles and coboundary equivalence when `m`
     is abelian.
3. Exact bijection `SubalgCompatBracket g m ≃ MatchedPair g m` for matched pairs.
4. Non-degenerate positive and negative witnesses:
   - non-triviality of the Heisenberg extension class in `H2Nab abelZ2 abelZ1`,
   - non-abelian curved extension `curvedAffCocycle` on `aff1Z` whose `α` is not a Lie action,
   - non-trivial mutual matched pair `nontrivialMatchedPairZ` with `α ≠ 0` and `β ≠ 0`,
   - coupling obstruction `¬ IsDoubleTwistedDatum obstructedRawDatum` despite both
     components `(0, θ)` and `(0, β)` being individually valid. -/
theorem main :
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (CompatBracket g m ≃ DoubleTwistedDatum g m)) ∧
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (NonAbExt g m ≃ NonAbCocycle g m) ∧
      Nonempty (ExtClass g m ≃ H2Nab g m) ∧
      ((∀ a b : m.Carrier, m.bracket a b = m.zero) →
        ∃ e : NonAbCocycle g m ≃ CECocycle g m,
          ∀ C₁ C₂, NonAbCocycleEquiv C₁ C₂ ↔ CECocycleEquiv (e C₁) (e C₂))) ∧
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (SubalgCompatBracket g m ≃ MatchedPair g m)) ∧
    (Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) heisenbergCocycle ≠
      Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) (trivialNonAbCocycle abelZ2 abelZ1)) ∧
    (∃ x y a,
      aff1Z.add (curvedAffCocycle.α.toFun x (curvedAffCocycle.α.toFun y a))
        (aff1Z.neg (curvedAffCocycle.α.toFun y (curvedAffCocycle.α.toFun x a))) ≠
      curvedAffCocycle.α.toFun (abelZ2.bracket x y) a) ∧
    (nontrivialMatchedPairZ.α.toFun 1 1 ≠ 0 ∧ nontrivialMatchedPairZ.β.toFun 1 1 ≠ 0) ∧
    (¬ IsDoubleTwistedDatum obstructedRawDatum) := by
  sorry

end OMA.S_mo_498432
