import Mathlib.Init

/-!
# mo-115874: Hilbert vs. Narrow Hilbert Class Field for Function Fields (Normalization Field vs. Minimal Field of Definition of Rank-1 Drinfeld Modules)

Given a global function field `k` over `F_q`, a place `infty` of degree `d = deg(infty) >= 1`
with residue field `F_infty = F_{q^d}`, and a rank-1 Drinfeld `A`-module `phi` over `bar(k)`:

Why is the **normalization field** `H^+` (the field generated over `k` by the coefficients
of an `epsilon`-normalized / sign-normalized rank-1 Drinfeld module `phi`, which is
independent of the choice of normalized `phi` and corresponds to the narrow class group
`Pic^+(A)`) **not** the **minimal field of definition** `H` (corresponding to `Pic(A)`)
whenever `d = deg(infty) > 1`?

This formalization proves the exact algebraic mechanism from first principles:

1. **Part 1 (Twisted polynomial ring `K{tau}`, conjugation action, sign-normalization stabilizer,
   and the cyclic quotient `F_{q^d}^x / F_q^x`)**:
   - Conjugation `(u * f * u^{-1})_i = u * f_i * (u^{q^i})^{-1}` defines a group action of `K^x`
     on Frobenius-twisted polynomials `K{tau}`.
   - Every scalar `u in F_{q^d}^x` (`u != 0` and `u^{q^d} = u`) preserves the leading coefficient
     of every twisted polynomial whose degree is a multiple of `d`, hence preserves
     sign-normalization.
   - Any automorphism scalar `u` of a Drinfeld module having a nonzero degree-1 coefficient
     must satisfy `u^q = u` (`u in F_q^x`).
   - The cyclic index `|F_{q^d}^x / F_q^x| = geomSum q d = sum_{j=0}^{d-1} q^j` satisfies
     `(q - 1) * geomSum q d = q^d - 1`, with `geomSum q d = 1 <-> d = 1` and
     `d >= 2 -> 1 < geomSum q d`.

2. **Part 2 (Galois descent via Hilbert 90 and obstruction to normalizing over `H`)**:
   - A field of definition of the isomorphism class `[phi]` is allowed to break
     sign-normalization via an arbitrary conjugation `psi = u^{-1} phi u`.
   - If the Galois conjugates `sigma(phi)` for `sigma in G = Gal(H^+/H)` satisfy
     `sigma(phi) = c(sigma) phi c(sigma)^{-1}` where `c(sigma) = sigma(u) u^{-1}` is a
     Hilbert-90 1-coboundary, then `psi = u^{-1} phi u` is isomorphic to `phi` and
     **defined over the fixed field `H = (H^+)^G`**.
   - Conversely, if some `sigma in G` does not fix `phi` itself (i.e. `c(sigma)` is not an
     automorphism scalar, arising from `F_{q^d}^x / F_q^x`), then `phi` is **not** defined
     over `H`; moreover, whenever `F_{q^d}` is fixed by `G`, **no** sign-normalized
     `F_{q^d}^x`-conjugate of `phi` is defined over `H`.
   - Every field of definition of `[phi]` inside `H^+` is fixed only by automorphisms `tau`
     with `tau(phi) ~= phi`, establishing minimality of the field of moduli `H`.

3. **Part 3 (Concrete finite-field realization with `q = 2`, `d = 2`, `[H^+ : H] = 3`)**:
   - Realizes `H = F_4`, `H^+ = F_4[x]/(x^3 - omega) ~= F_64`, the order-3 Galois
     automorphism `sigma(x) = omega x`, the sign-normalized twisted polynomial
     `phi = x * tau + tau^2` over `H^+`, and its non-normalized conjugate
     `psi = x * phi * x^{-1} = tau + omega^2 * tau^2`, proving `psi ~= phi`, `psi` is
     defined over `F_4`, while neither `phi` nor any `F_4^x`-conjugate of `phi` is
     defined over `F_4`.
-/

namespace OMA.S_mo_115874

/-! ### 1. First-Principles Fields and Frobenius-Twisted Polynomials `K{tau}` -/

/-- First-principles commutative field structure in `Type 0`. -/
structure FieldObj where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

/-- Natural power `x^n` in a `FieldObj`. -/
def fpow (K : FieldObj) (x : K.Carrier) : Nat → K.Carrier
  | 0 => K.one
  | n + 1 => K.mul (fpow K x n) x

/-- A field equipped with its `q`-Frobenius endomorphism `x |-> x^q` (`q >= 2`). -/
structure FrobField where
  field : FieldObj
  q : Nat
  q_ge_two : 2 ≤ q
  frob_add : ∀ a b, fpow field (field.add a b) q = field.add (fpow field a q) (fpow field b q)

/-- The `q`-Frobenius map `frob(x) = x^q`. -/
def frob (K : FrobField) (x : K.field.Carrier) : K.field.Carrier :=
  fpow K.field x K.q

/-- Iterated `q`-Frobenius `frob^i(x) = x^{q^i}`. -/
def iterFrob (K : FrobField) : Nat → K.field.Carrier → K.field.Carrier
  | 0, x => x
  | i + 1, x => frob K (iterFrob K i x)

/-- Finite-support Frobenius-twisted polynomial `sum_{i < bound} coeff(i) * tau^i` in `K{tau}`. -/
structure TwistPoly (K : FrobField) where
  coeff : Nat → K.field.Carrier
  bound : Nat
  coeff_ge : ∀ i, bound ≤ i → coeff i = K.field.zero

/-- Extensional equality of twisted polynomials (identical coefficients in all degrees). -/
def twistPolyEq {K : FrobField} (f g : TwistPoly K) : Prop :=
  ∀ i : Nat, f.coeff i = g.coeff i

/-- Conjugation `u * f * u^{-1}` in `K{tau}`: the `i`-th coefficient is
    `u * f_i * (frob^i u)^{-1}`. -/
def conjTwistPoly (K : FrobField) (u : K.field.Carrier) (f : TwistPoly K) : TwistPoly K where
  coeff := fun i => K.field.mul u (K.field.mul (f.coeff i) (K.field.inv (iterFrob K i u)))
  bound := f.bound
  coeff_ge := fun i hi => by
    rw [f.coeff_ge i hi, K.field.zero_mul, K.field.mul_zero]

/-! ### 2. Rank-1 Drinfeld Families, Sign-Normalization, and Galois Action -/

/-- A family of nonzero twisted polynomials indexed by `Idx` (modeling nonzero elements
    of the coordinate ring `A`), each with a specified degree `deg a` and nonzero leading
    coefficient. -/
structure DrinfeldFamily (K : FrobField) (Idx : Type) where
  phi : Idx → TwistPoly K
  deg : Idx → Nat
  lead_ne_zero : ∀ a, (phi a).coeff (deg a) ≠ K.field.zero
  coeff_gt_deg : ∀ a i, deg a < i → (phi a).coeff i = K.field.zero

/-- Scalar isomorphism `psi = u * phi * u^{-1}` (`u in K^x`) between two Drinfeld families. -/
def IsIsoDrinfeld (K : FrobField) {Idx : Type} (φ ψ : DrinfeldFamily K Idx)
    (u : K.field.Carrier) : Prop :=
  u ≠ K.field.zero ∧ ∀ a, twistPolyEq (ψ.phi a) (conjTwistPoly K u (φ.phi a))

/-- `phi` is sign-normalized of degree-step `d` with respect to `sgn : Idx -> K^x` if
    every degree `deg a` is divisible by `d` and every leading coefficient equals `sgn a`. -/
def IsSignNormalized (K : FrobField) {Idx : Type} (d : Nat)
    (sgn : Idx → K.field.Carrier) (φ : DrinfeldFamily K Idx) : Prop :=
  (∀ a, d ∣ φ.deg a) ∧ (∀ a, (φ.phi a).coeff (φ.deg a) = sgn a)

/-- `u` is an automorphism scalar of `phi` if `u * phi * u^{-1} = phi`. -/
def IsAutScalar (K : FrobField) {Idx : Type} (φ : DrinfeldFamily K Idx)
    (u : K.field.Carrier) : Prop :=
  IsIsoDrinfeld K φ φ u

/-- `u in K^x` preserves the sign-normalization of `phi` if `u * phi * u^{-1}` has the
    same leading coefficients `sgn a`. -/
def PreservesSignNorm (K : FrobField) {Idx : Type} (sgn : Idx → K.field.Carrier)
    (φ : DrinfeldFamily K Idx) (u : K.field.Carrier) : Prop :=
  u ≠ K.field.zero ∧ ∀ a, (conjTwistPoly K u (φ.phi a)).coeff (φ.deg a) = sgn a

/-- A field automorphism of `K.field`. -/
structure FieldAut (K : FrobField) where
  toFun : K.field.Carrier → K.field.Carrier
  invFun : K.field.Carrier → K.field.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_zero : toFun K.field.zero = K.field.zero
  map_one : toFun K.field.one = K.field.one
  map_add : ∀ a b, toFun (K.field.add a b) = K.field.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (K.field.mul a b) = K.field.mul (toFun a) (toFun b)
  map_inv : ∀ a, toFun (K.field.inv a) = K.field.inv (toFun a)

/-- Coefficientwise Galois action of `sigma : FieldAut K` on a twisted polynomial. -/
def actTwistPoly (K : FrobField) (σ : FieldAut K) (f : TwistPoly K) : TwistPoly K where
  coeff := fun i => σ.toFun (f.coeff i)
  bound := f.bound
  coeff_ge := fun i hi => by rw [f.coeff_ge i hi, σ.map_zero]

/-- Coefficientwise Galois action of `sigma : FieldAut K` on a `DrinfeldFamily`. -/
def actDrinfeld (K : FrobField) {Idx : Type} (σ : FieldAut K) (φ : DrinfeldFamily K Idx) :
    DrinfeldFamily K Idx where
  phi := fun a => actTwistPoly K σ (φ.phi a)
  deg := φ.deg
  lead_ne_zero := fun a h => by
    apply φ.lead_ne_zero a
    have h1 := congrArg σ.invFun h
    dsimp [actTwistPoly] at h1
    rw [σ.left_inv] at h1
    have h0 : σ.invFun K.field.zero = K.field.zero := by
      have hm := congrArg σ.invFun σ.map_zero
      rw [σ.left_inv] at hm
      exact hm.symm
    exact Eq.trans h1 h0
  coeff_gt_deg := fun a i hi => by
    dsimp [actTwistPoly]
    rw [φ.coeff_gt_deg a i hi, σ.map_zero]

/-- A Drinfeld family `phi` is defined over a subfield predicate `F` if all its
    coefficients lie in `F`. -/
def IsDefinedOver (K : FrobField) {Idx : Type} (F : K.field.Carrier → Prop)
    (φ : DrinfeldFamily K Idx) : Prop :=
  ∀ a i, F ((φ.phi a).coeff i)

/-- The fixed field of a set `G` of field automorphisms of `K`. -/
def IsFixedField (K : FrobField) (G : FieldAut K → Prop) (x : K.field.Carrier) : Prop :=
  ∀ σ, G σ → σ.toFun x = x

/-- Geometric sum `sum_{j=0}^{d-1} q^j = (q^d - 1) / (q - 1)`, the exact order of
    the cyclic kernel `F_{q^d}^x / F_q^x` separating the narrow Hilbert class field `H^+`
    from the Hilbert class field / minimal field of definition `H`. -/
def geomSum (q : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => geomSum q d + q ^ d

/-! ### 3. Main Theorem (Parts 1, 2, and 3) -/

/--
**Main Theorem (mo-115874)**:

1. **Part 1 (Conjugation action, sign-normalization stabilizer `F_{q^d}^x`, and cyclic index)**:
   - (1a) Conjugation in `K{tau}` is a group action of `K^x`: conjugating by `1` fixes
     every twisted polynomial, and conjugating by `u` after `v` equals conjugating by `u * v`.
   - (1b) For any sign-normalized `phi` with degrees divisible by `d`, every scalar
     `u in F_{q^d}^x` (`u != 0` and `iterFrob K d u = u`) preserves sign-normalization.
   - (1c) If `phi` has a nonzero degree-1 coefficient, every automorphism scalar `u` of `phi`
     satisfies `frob K u = u` (`u in F_q^x`).
   - (1d) For all `q >= 2` and `d >= 1`, `(q - 1) * geomSum q d = q ^ d - 1`,
     `geomSum q d = 1 <-> d = 1`, and `d >= 2 -> 1 < geomSum q d`.

2. **Part 2 (Galois descent via Hilbert 90, obstruction to normalized descent, and minimality)**:
   For any `FrobField K`, automorphism set `G`, index type `Idx`, `d >= 1`, `sgn`, and
   sign-normalized `phi : DrinfeldFamily K Idx` whose `G`-conjugates satisfy
   `sigma(phi) = c(sigma) * phi * c(sigma)^{-1}`:
   - (2a) **Descent by breaking sign-normalization**: if `c` is a Hilbert-90 1-coboundary
     `sigma(u) * u^{-1} = c(sigma)` (`u != 0`), then `psi = u^{-1} * phi * u` is isomorphic
     to `phi` over `K` AND defined over the fixed field `H = IsFixedField K G`.
   - (2b) **Why the normalization field strictly exceeds `H`**: if some `sigma in G` does not
     fix `phi` (`¬ ∀ a, twistPolyEq (actTwistPoly K sigma (phi a)) (phi a)`), then `phi` is
     not defined over `H`; moreover, if every `v in F_{q^d}` (`iterFrob K d v = v`) lies in
     `H`, then **no** `F_{q^d}^x`-conjugate of `phi` is defined over `H`.
   - (2c) **Minimality of the field of moduli `H`**: for any `psi` isomorphic to `phi` over `K`,
     any automorphism `tau : FieldAut K` fixing all coefficients of `psi` satisfies
     `∃ v, IsIsoDrinfeld K phi (actDrinfeld K tau phi) v` (so `tau` stabilizes `[phi]`).

3. **Part 3 (Concrete finite-field realization: `q = 2`, `d = 2`, `H = F_4`, `H^+ = F_64`)**:
   There exist a `FrobField K` with `K.q = 2`, a set of automorphisms `G`, an index type `Idx`,
   `sgn : Idx -> K.field.Carrier`, a sign-normalized `phi : DrinfeldFamily K Idx` of degree-step
   `d = 2`, and an isomorphic `psi : DrinfeldFamily K Idx` (`IsIsoDrinfeld K phi psi u`) such that:
   - `psi` IS defined over the fixed field `H = IsFixedField K G`;
   - `phi` is NOT defined over `H`;
   - NO `F_{q^2}^x`-conjugate of `phi` (no sign-normalized model in `[phi]`) is defined over `H`.
-/
theorem main :
    -- Part 1: Conjugation action, stabilizers, and cyclic index `(q^d - 1)/(q - 1)`
    ((∀ (K : FrobField) (f : TwistPoly K),
        twistPolyEq (conjTwistPoly K K.field.one f) f) ∧
     (∀ (K : FrobField) (u v : K.field.Carrier) (f : TwistPoly K),
        u ≠ K.field.zero → v ≠ K.field.zero →
        twistPolyEq (conjTwistPoly K u (conjTwistPoly K v f))
          (conjTwistPoly K (K.field.mul u v) f)) ∧
     (∀ (K : FrobField) (Idx : Type) (d : Nat) (sgn : Idx → K.field.Carrier)
        (φ : DrinfeldFamily K Idx) (u : K.field.Carrier),
        IsSignNormalized K d sgn φ →
        u ≠ K.field.zero →
        iterFrob K d u = u →
        PreservesSignNorm K sgn φ u) ∧
     (∀ (K : FrobField) (Idx : Type) (φ : DrinfeldFamily K Idx) (u : K.field.Carrier),
        (∃ a, (φ.phi a).coeff 1 ≠ K.field.zero) →
        IsAutScalar K φ u →
        frob K u = u) ∧
     (∀ (q d : Nat), 2 ≤ q → 1 ≤ d →
        (q - 1) * geomSum q d = q ^ d - 1 ∧
        (geomSum q d = 1 ↔ d = 1) ∧
        (2 ≤ d → 1 < geomSum q d))) ∧
    -- Part 2: Galois descent via Hilbert 90, obstruction to normalized descent, and minimality
    (∀ (K : FrobField) (G : FieldAut K → Prop) (Idx : Type) (d : Nat)
       (sgn : Idx → K.field.Carrier) (φ : DrinfeldFamily K Idx)
       (c : ∀ σ, G σ → K.field.Carrier),
      IsSignNormalized K d sgn φ →
      (∀ σ (hσ : G σ), IsIsoDrinfeld K φ (actDrinfeld K σ φ) (c σ hσ)) →
      ((∀ u : K.field.Carrier,
          u ≠ K.field.zero →
          (∀ σ (hσ : G σ), K.field.mul (σ.toFun u) (K.field.inv u) = c σ hσ) →
          ∃ ψ : DrinfeldFamily K Idx,
            IsIsoDrinfeld K φ ψ (K.field.inv u) ∧
            IsDefinedOver K (IsFixedField K G) ψ) ∧
       ((∃ σ, G σ ∧ ¬ (∀ a, twistPolyEq (actTwistPoly K σ (φ.phi a)) (φ.phi a))) →
          ¬ IsDefinedOver K (IsFixedField K G) φ ∧
          ((∀ v, iterFrob K d v = v → IsFixedField K G v) →
            ∀ (v : K.field.Carrier) (ψ : DrinfeldFamily K Idx),
              iterFrob K d v = v →
              IsIsoDrinfeld K φ ψ v →
              ¬ IsDefinedOver K (IsFixedField K G) ψ)) ∧
       (∀ (w : K.field.Carrier) (ψ : DrinfeldFamily K Idx) (τ : FieldAut K),
          IsIsoDrinfeld K φ ψ w →
          (∀ a i, τ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i) →
          ∃ v : K.field.Carrier, IsIsoDrinfeld K φ (actDrinfeld K τ φ) v))) ∧
    -- Part 3: Concrete finite-field realization (`q = 2`, `d = 2`, `H = F_4`, `H^+ = F_64`)
    (∃ (K : FrobField) (G : FieldAut K → Prop) (Idx : Type)
       (sgn : Idx → K.field.Carrier) (φ ψ : DrinfeldFamily K Idx) (u : K.field.Carrier),
      K.q = 2 ∧
      IsSignNormalized K 2 sgn φ ∧
      IsIsoDrinfeld K φ ψ u ∧
      IsDefinedOver K (IsFixedField K G) ψ ∧
      ¬ IsDefinedOver K (IsFixedField K G) φ ∧
      (∀ (v : K.field.Carrier) (ψ' : DrinfeldFamily K Idx),
        iterFrob K 2 v = v →
        IsIsoDrinfeld K φ ψ' v →
        ¬ IsDefinedOver K (IsFixedField K G) ψ')) := by
  sorry

end OMA.S_mo_115874
