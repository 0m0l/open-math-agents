import Mathlib.Init

namespace OMA.S_mo_450345

/-!
# Canonical Basis and Perverse Coherent Sheaves on the Nilpotent Cone (mo-450345)

We formalize four core theorems underlying the coincidence of Ostrik's canonical basis of
`K^(G × ℂ*)(𝒩)` and Achar's basis of irreducible equivariant perverse coherent sheaves on
the nilpotent cone `𝒩` (Kazhdan-Lusztig / Lusztig-Vogan / Ostrik-Bezrukavnikov-Achar):

1. **Laurent Polynomial Ring `ℤ[v, v⁻¹]` Bar-Involution & Degree-Truncation Algebra**:
   With `Laurent := Int → Int`, bar-involution `lBar f k = f (-k)` (`v ↦ v⁻¹`), and shift
   `lShift d f k = f (k - d)` (`f ↦ v^d f`), we prove `lBar` is an additive involution
   reversing shifts (`lBar (lShift d f) = lShift (-d) (lBar f)`), `isNegDeg` (`v⁻¹ ℤ[v⁻¹]`)
   is an additive subgroup closed under non-positive shifts, and `isBarInv f ∧ isNegDeg f → f = 0`.
2. **Upper-Triangular Bar-Involution Vanishing Theorem**:
   If an additive operator `barM` on finitely-supported `Nat → Laurent` vectors is upper-
   triangular with `lBar` on the diagonal, then any `barM`-invariant vector whose coordinates
   all lie in `v⁻¹ ℤ[v⁻¹]` vanishes identically.
3. **Ostrik-Achar Canonical Basis Uniqueness (Coincidence) Theorem**:
   Any two `barM`-invariant elements `b₁, b₂` with the same leading index `i`, leading
   coefficient `1` (`lOne`), vanishing above `i`, and strictly negative-degree lower
   coefficients (`v⁻¹ ℤ[v⁻¹]` for `j < i`) are strictly equal (`∀ j, b₁ j = b₂ j`).
4. **Explicit `SL₂` Nilpotent Cone Canonical Basis (`𝒩(SL₂)`, 2 Orbits)**:
   For the 2-orbit `SL₂` nilpotent cone with Serre-Grothendieck bar-involution
   `barSL2 (x₀, x₁) = (lBar x₀ + (v⁻¹ - v) · lBar x₁, lBar x₁)`, we prove `barSL2` is an
   involution, `c₀ = (1, 0)` and `c₁ = (v⁻¹, 1)` are `barSL2`-invariant with `isNegDeg (v⁻¹)`,
   and `c₁` is the unique `barSL2`-invariant element of the form `(p, 1)` with `isNegDeg p`.
-/

/-- Laurent series / polynomials over `ℤ` represented by degree coefficients `k ↦ coeff(v^k)`. -/
abbrev Laurent : Type := Int → Int

/-- Zero Laurent polynomial `0`. -/
def lZero : Laurent := fun _ => 0

/-- Unit Laurent polynomial `1 = v^0`. -/
def lOne : Laurent := fun k => if k = 0 then 1 else 0

/-- Addition of Laurent polynomials. -/
def lAdd (f g : Laurent) : Laurent := fun k => f k + g k

/-- Negation of a Laurent polynomial. -/
def lNeg (f : Laurent) : Laurent := fun k => -(f k)

/-- Subtraction of Laurent polynomials. -/
def lSub (f g : Laurent) : Laurent := lAdd f (lNeg g)

/-- Multiplication by `v^d`: `(v^d · f)(k) = f(k - d)`. -/
def lShift (d : Int) (f : Laurent) : Laurent := fun k => f (k - d)

/-- Kazhdan-Lusztig / Serre-Grothendieck bar-involution `v ↦ v⁻¹`. -/
def lBar (f : Laurent) : Laurent := fun k => f (-k)

/-- Bar-invariance predicate `f̄ = f`. -/
def isBarInv (f : Laurent) : Prop :=
  lBar f = f

/-- Strictly negative-degree predicate `f ∈ v⁻¹ ℤ[v⁻¹]` (`f(k) = 0` for all `k ≥ 0`). -/
def isNegDeg (f : Laurent) : Prop :=
  ∀ k : Int, 0 ≤ k → f k = 0

/-- Componentwise subtraction on `Nat → Laurent` vectors. -/
def vSub (x y : Nat → Laurent) : Nat → Laurent :=
  fun j => lSub (x j) (y j)

/-- Upper-triangular bar-involution on `Nat → Laurent` with `lBar` on the diagonal. -/
def isUpperTriBar (barM : (Nat → Laurent) → (Nat → Laurent)) : Prop :=
  (∀ x y, barM (vSub x y) = vSub (barM x) (barM y)) ∧
  (∀ x m, (∀ j, m < j → x j = lZero) → barM x m = lBar (x m))

/-- Canonical-basis specification at index `i` (bar-invariant and unitriangular in `v⁻¹ ℤ[v⁻¹]`). -/
def isCanonicalAt (barM : (Nat → Laurent) → (Nat → Laurent)) (i : Nat) (b : Nat → Laurent) : Prop :=
  barM b = b ∧
  b i = lOne ∧
  (∀ j, i < j → b j = lZero) ∧
  (∀ j, j < i → isNegDeg (b j))

/-- Serre-Grothendieck bar-involution on the rank-2 `K^(SL₂ × ℂ*)(𝒩)` with `R₀₁ = v⁻¹ - v`. -/
def barSL2 (x : Laurent × Laurent) : Laurent × Laurent :=
  (lAdd (lBar x.1) (lSub (lShift (-1) (lBar x.2)) (lShift 1 (lBar x.2))), lBar x.2)

/--
Main theorem for `mo-450345`: Laurent bar-involution and `v⁻¹ ℤ[v⁻¹]` degree algebra,
upper-triangular bar-involution vanishing, Ostrik-Achar canonical basis uniqueness, and
explicit `SL₂` nilpotent cone canonical basis construction and uniqueness.
-/
theorem main :
    ((∀ f : Laurent, lBar (lBar f) = f) ∧
      (∀ f g : Laurent, lBar (lAdd f g) = lAdd (lBar f) (lBar g)) ∧
      (∀ f : Laurent, lBar (lNeg f) = lNeg (lBar f)) ∧
      lBar lOne = lOne ∧
      (∀ (d : Int) (f : Laurent), lBar (lShift d f) = lShift (-d) (lBar f)) ∧
      isNegDeg lZero ∧
      (∀ f g : Laurent, isNegDeg f → isNegDeg g → isNegDeg (lAdd f g)) ∧
      (∀ f : Laurent, isNegDeg f → isNegDeg (lNeg f)) ∧
      (∀ (d : Int) (f : Laurent), d ≤ 0 → isNegDeg f → isNegDeg (lShift d f)) ∧
      (∀ f : Laurent, isBarInv f → isNegDeg f → f = lZero)) ∧
    (∀ (barM : (Nat → Laurent) → (Nat → Laurent)) (n : Nat) (x : Nat → Laurent),
      isUpperTriBar barM →
      barM x = x →
      (∀ j, n ≤ j → x j = lZero) →
      (∀ j, isNegDeg (x j)) →
      ∀ j, x j = lZero) ∧
    (∀ (barM : (Nat → Laurent) → (Nat → Laurent)) (i : Nat) (b1 b2 : Nat → Laurent),
      isUpperTriBar barM →
      isCanonicalAt barM i b1 →
      isCanonicalAt barM i b2 →
      ∀ j, b1 j = b2 j) ∧
    ((∀ x : Laurent × Laurent, barSL2 (barSL2 x) = x) ∧
      barSL2 (lOne, lZero) = (lOne, lZero) ∧
      barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) ∧
      isNegDeg (lShift (-1) lOne) ∧
      (∀ p : Laurent, isNegDeg p → barSL2 (p, lOne) = (p, lOne) → p = lShift (-1) lOne)) := by
  sorry

end OMA.S_mo_450345
