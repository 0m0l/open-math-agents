import Mathlib

/-!
# Conditions for a minimal derived A∞-algebra to be bounded

Source: https://mathoverflow.net/questions/409626

A question of Javi (MathOverflow 409626) asks for conditions on a dg-algebra `A` over a commutative
ring `R` ensuring that a minimal derived `A∞`-model of `A` (in the sense of Sagave, *DG-algebras
and derived A∞-algebras*) is bounded, i.e., `m_{i,j} = 0` for `i + j` sufficiently large.

This formalization characterizes when a dg-algebra `A` over a commutative ring `R` admits a
minimal, projective, bounded derived `A∞`-model concentrated in vertical degree `0` and horizontal
degrees `{0, 1}` (in particular with every operation `m_{i,j}` for `i + j ≥ 3` vanishing):
it does so if and only if
1. the homology of `A` is concentrated in degree `0`,
2. the canonical quotient map `Z₀(A) → H₀(A)` admits a unital `R`-algebra section, and
3. `H₀(A)` has projective dimension at most `1` as an `R`-module.

Formalization notes:
* `DGAlgebra R` is a unital associative `ℤ`-graded dg-algebra over `R` with homological
  differential `d` of degree `-1`, graded Leibniz rule using `Int.negOnePow`, and internal
  direct-sum decomposition `DirectSum.IsInternal grade`.
* `cyclesZero A` is the unital `R`-subalgebra `Z₀(A) = {x ∈ A₀ | d x = 0}`.
* `boundariesCon A` is the ring congruence on `Z₀(A)` defined by `B₀(A) = d(A₁)`, and `HZero A`
  is the quotient `R`-algebra `Z₀(A) ⧸ B₀(A)`.
* `MinimalBoundedDAInftyAlgebra R` records a bigraded `R`-module projective in every bidegree,
  supported in horizontal degrees `{0, 1}` and vertical degree `0`, with operations `m01`, `m11`,
  `m02`, and higher multilinear operations `m i j` of bidegree `(-i, i + j - 2)`, satisfying
  minimality (`m01 = 0`), boundedness (`m i j = 0` for `i + j ≥ 3`), and the derived `A∞`
  relations (differential square-zero, Leibniz rule, associativity, and unitality).
* `StrictModel A M` is a strict morphism `f : M → A` (supported in bidegree `(0, 0)`) inducing
  an isomorphism on homology in every bidegree `(p, q)`.
-/

universe u

namespace OMA.S_mo_409626

/-- A unital associative `ℤ`-graded dg-algebra over a commutative ring `R` with homological
differential of degree `-1`. -/
structure DGAlgebra (R : Type u) [CommRing R] where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra R carrier]
  grade : ℤ → Submodule R carrier
  isInternal : DirectSum.IsInternal grade
  one_mem : (1 : carrier) ∈ grade 0
  mul_mem : ∀ {p q : ℤ} {x y : carrier}, x ∈ grade p → y ∈ grade q → x * y ∈ grade (p + q)
  d : carrier →ₗ[R] carrier
  d_sq : ∀ x : carrier, d (d x) = 0
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ grade n → d x ∈ grade (n - 1)
  d_leibniz : ∀ {n : ℤ} {x y : carrier}, x ∈ grade n →
    d (x * y) = d x * y + (n.negOnePow : ℤ) • (x * d y)

instance {R : Type u} [CommRing R] (A : DGAlgebra R) : Ring A.carrier := A.ring
instance {R : Type u} [CommRing R] (A : DGAlgebra R) : Algebra R A.carrier := A.algebra

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : DGAlgebra R)

/-- The unital `R`-subalgebra of `0`-cycles `Z₀(A) = {x ∈ A₀ | d x = 0}`. -/
def cyclesZero : Subalgebra R A.carrier where
  carrier := {x | x ∈ A.grade 0 ∧ A.d x = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨by simpa using A.mul_mem ha.1 hb.1, ?_⟩
    rw [A.d_leibniz ha.1, ha.2, hb.2]
    simp
  one_mem' := by
    refine ⟨A.one_mem, ?_⟩
    have h := A.d_leibniz (y := 1) A.one_mem
    simp only [mul_one, one_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
    exact left_eq_add.mp h
  add_mem' {a b} ha hb := ⟨(A.grade 0).add_mem ha.1 hb.1, by simp [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨(A.grade 0).zero_mem, map_zero A.d⟩
  algebraMap_mem' r := by
    refine ⟨?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact (A.grade 0).smul_mem r A.one_mem
    · have h1 : A.d 1 = 0 := by
        have h := A.d_leibniz (y := 1) A.one_mem
        simp only [mul_one, one_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
        exact left_eq_add.mp h
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- The ring congruence on `Z₀(A)` defined by the two-sided ideal of `0`-boundaries
`B₀(A) = d(A₁)`. -/
def boundariesCon : RingCon A.cyclesZero where
  r a b := ∃ y ∈ A.grade 1, A.d y = a.1 - b.1
  iseqv :=
    { refl := fun a => ⟨0, (A.grade 1).zero_mem, by simp⟩
      symm := fun {a b} ⟨y, hy, h⟩ =>
        ⟨-y, (A.grade 1).neg_mem hy, by rw [map_neg, h, neg_sub]⟩
      trans := fun {a b c} ⟨y, hy, h1⟩ ⟨z, hz, h2⟩ =>
        ⟨y + z, (A.grade 1).add_mem hy hz, by rw [map_add, h1, h2]; abel⟩ }
  add' := fun {a₁ a₂ b₁ b₂} ⟨y, hy, h1⟩ ⟨z, hz, h2⟩ =>
    ⟨y + z, (A.grade 1).add_mem hy hz, by
      rw [map_add, h1, h2]
      change a₁.1 - a₂.1 + (b₁.1 - b₂.1) = (a₁.1 + b₁.1) - (a₂.1 + b₂.1)
      abel⟩
  mul' := fun {a₁ a₂ b₁ b₂} ⟨y, hy, h1⟩ ⟨z, hz, h2⟩ =>
    ⟨y * b₁.1 + a₂.1 * z,
      (A.grade 1).add_mem (by simpa using A.mul_mem hy b₁.2.1)
        (by simpa using A.mul_mem a₂.2.1 hz), by
      rw [map_add, A.d_leibniz hy, A.d_leibniz a₂.2.1, a₂.2.2, b₁.2.2, h1, h2]
      simp only [mul_zero, zero_mul, smul_zero, add_zero, zero_add, Int.negOnePow_zero,
        Units.val_one, one_smul]
      change (a₁.1 - a₂.1) * b₁.1 + a₂.1 * (b₁.1 - b₂.1) = a₁.1 * b₁.1 - a₂.1 * b₂.1
      noncomm_ring⟩

/-- The degree-zero homology `R`-algebra `H₀(A) = Z₀(A) ⧸ B₀(A)`. -/
def HZero : Type u := A.boundariesCon.Quotient

instance : Ring A.HZero :=
  inferInstanceAs (Ring A.boundariesCon.Quotient)

instance : Algebra R A.HZero where
  smul r x := Quotient.liftOn' x (fun a => RingCon.mk' A.boundariesCon (r • a))
    fun a b ⟨y, hy, h⟩ =>
      Quotient.sound' ⟨r • y, (A.grade 1).smul_mem r hy, by
        rw [map_smul, h, smul_sub]; rfl⟩
  algebraMap := (RingCon.mk' A.boundariesCon).comp (algebraMap R A.cyclesZero)
  commutes' r x := by
    refine Quotient.inductionOn' x fun a => ?_
    change RingCon.mk' A.boundariesCon (algebraMap R A.cyclesZero r * a) =
      RingCon.mk' A.boundariesCon (a * algebraMap R A.cyclesZero r)
    rw [Algebra.commutes]
  smul_def' r x := by
    refine Quotient.inductionOn' x fun a => ?_
    change RingCon.mk' A.boundariesCon (r • a) =
      RingCon.mk' A.boundariesCon (algebraMap R A.cyclesZero r * a)
    rw [Algebra.smul_def]

/-- The canonical surjective `R`-algebra quotient map `Z₀(A) →ₐ[R] H₀(A)`. -/
def mkHZero : A.cyclesZero →ₐ[R] A.HZero where
  toRingHom := RingCon.mk' A.boundariesCon
  commutes' _ := rfl

/-- The homology of `A` is concentrated in degree `0`. -/
def HasHomologyConcentratedInZero : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x ∈ A.grade n, A.d x = 0 → ∃ y ∈ A.grade (n + 1), A.d y = x

/-- The quotient map `Z₀(A) →ₐ[R] H₀(A)` admits a unital `R`-algebra section. -/
def HasAlgebraSection : Prop :=
  ∃ s : A.HZero →ₐ[R] A.cyclesZero, A.mkHZero.comp s = AlgHom.id R A.HZero

end DGAlgebra

/-- An `R`-module `M` has projective dimension at most `1`: it admits a length-one projective
presentation `0 → K → Q → M → 0`. -/
def HasProjDimAtMostOne (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (Q K : Type u) (_ : AddCommGroup Q) (_ : Module R Q)
    (_ : AddCommGroup K) (_ : Module R K)
    (_ : Module.Projective R Q) (_ : Module.Projective R K)
    (j : K →ₗ[R] Q) (π : Q →ₗ[R] M),
    Function.Injective j ∧ Function.Surjective π ∧ LinearMap.range j = LinearMap.ker π

/-- A minimal, projective, bounded derived `A∞`-algebra over `R` supported in vertical degree `0`
and horizontal degrees `{0, 1}`, with every operation `m_{i,j}` for `i + j ≥ 3` vanishing. -/
structure MinimalBoundedDAInftyAlgebra (R : Type u) [CommRing R] where
  carrier : ℤ → ℤ → Type u
  [addCommGroup : ∀ p q, AddCommGroup (carrier p q)]
  [module : ∀ p q, Module R (carrier p q)]
  [projective : ∀ p q, Module.Projective R (carrier p q)]
  horiz_support : ∀ p q, p ≠ 0 → p ≠ 1 → Subsingleton (carrier p q)
  vert_support : ∀ p q, q ≠ 0 → Subsingleton (carrier p q)
  m01 : ∀ p q, carrier p q →ₗ[R] carrier p (q - 1)
  m11 : ∀ p q, carrier p q →ₗ[R] carrier (p - 1) q
  m02 : ∀ p₁ q₁ p₂ q₂, carrier p₁ q₁ →ₗ[R] carrier p₂ q₂ →ₗ[R] carrier (p₁ + p₂) (q₁ + q₂)
  m : ∀ (i j : ℕ), 1 ≤ j → ∀ (p q : Fin j → ℤ),
    MultilinearMap R (fun k => carrier (p k) (q k))
      (carrier (∑ k, p k - i) (∑ k, q k + (i + j : ℤ) - 2))
  one : carrier 0 0
  minimal : ∀ p q, m01 p q = 0
  bounded : ∀ i j (hj : 1 ≤ j), 3 ≤ i + j → ∀ p q, m i j hj p q = 0
  m11_sq : ∀ p q (x : carrier p q), m11 (p - 1) q (m11 p q x) = 0
  m11_leibniz_10 : ∀ (x : carrier 1 0) (y : carrier 0 0),
    m11 1 0 (m02 1 0 0 0 x y) = m02 0 0 0 0 (m11 1 0 x) y
  m11_leibniz_01 : ∀ (x : carrier 0 0) (y : carrier 1 0),
    m11 1 0 (m02 0 0 1 0 x y) = m02 0 0 0 0 x (m11 1 0 y)
  m11_leibniz_11 : ∀ (x : carrier 1 0) (y : carrier 1 0),
    m02 0 0 1 0 (m11 1 0 x) y = m02 1 0 0 0 x (m11 1 0 y)
  m02_assoc_000 : ∀ (x y z : carrier 0 0),
    m02 0 0 0 0 (m02 0 0 0 0 x y) z = m02 0 0 0 0 x (m02 0 0 0 0 y z)
  m02_assoc_100 : ∀ (x : carrier 1 0) (y z : carrier 0 0),
    m02 1 0 0 0 (m02 1 0 0 0 x y) z = m02 1 0 0 0 x (m02 0 0 0 0 y z)
  m02_assoc_010 : ∀ (x : carrier 0 0) (y : carrier 1 0) (z : carrier 0 0),
    m02 1 0 0 0 (m02 0 0 1 0 x y) z = m02 0 0 1 0 x (m02 1 0 0 0 y z)
  m02_assoc_001 : ∀ (x y : carrier 0 0) (z : carrier 1 0),
    m02 0 0 1 0 (m02 0 0 0 0 x y) z = m02 0 0 1 0 x (m02 0 0 1 0 y z)
  m02_one_left_0 : ∀ x : carrier 0 0, m02 0 0 0 0 one x = x
  m02_one_right_0 : ∀ x : carrier 0 0, m02 0 0 0 0 x one = x
  m02_one_left_1 : ∀ x : carrier 1 0, m02 0 0 1 0 one x = x
  m02_one_right_1 : ∀ x : carrier 1 0, m02 1 0 0 0 x one = x

instance {R : Type u} [CommRing R] (M : MinimalBoundedDAInftyAlgebra R) (p q : ℤ) :
    AddCommGroup (M.carrier p q) := M.addCommGroup p q
instance {R : Type u} [CommRing R] (M : MinimalBoundedDAInftyAlgebra R) (p q : ℤ) :
    Module R (M.carrier p q) := M.module p q
instance {R : Type u} [CommRing R] (M : MinimalBoundedDAInftyAlgebra R) (p q : ℤ) :
    Module.Projective R (M.carrier p q) := M.projective p q

/-- A strict derived `A∞`-morphism `f : M → A` (concentrated in bidegree `(0, 0)`) from a
minimal bounded derived `A∞`-algebra `M` to a dg-algebra `A` that induces an isomorphism on
homology in every bidegree `(p, q)`. -/
structure StrictModel {R : Type u} [CommRing R]
    (A : DGAlgebra R) (M : MinimalBoundedDAInftyAlgebra R) where
  f00 : M.carrier 0 0 →ₗ[R] A.carrier
  f00_mem : ∀ x, f00 x ∈ A.grade 0
  f00_one : f00 M.one = 1
  f00_mul : ∀ x y, f00 (M.m02 0 0 0 0 x y) = f00 x * f00 y
  f00_d : ∀ x, A.d (f00 x) = 0
  f00_m11 : ∀ x, f00 (M.m11 1 0 x) = 0
  h10_zero : Function.Injective (M.m11 1 0)
  h00_inj : ∀ x : M.carrier 0 0,
    (∃ y ∈ A.grade 1, A.d y = f00 x) → ∃ z : M.carrier 1 0, M.m11 1 0 z = x
  h00_surj : ∀ x ∈ A.grade 0, A.d x = 0 →
    ∃ w : M.carrier 0 0, ∃ y ∈ A.grade 1, A.d y = x - f00 w
  hq_zero : A.HasHomologyConcentratedInZero

/-- A dg-algebra `A` admits a minimal, projective, bounded derived `A∞`-model concentrated in
vertical degree `0` and horizontal degrees `{0, 1}`. -/
def HasMinimalBoundedDAInftyModel {R : Type u} [CommRing R] (A : DGAlgebra R) : Prop :=
  ∃ M : MinimalBoundedDAInftyAlgebra R, Nonempty (StrictModel A M)

/-- A dg-algebra `A` over a commutative ring `R` admits a minimal, projective, bounded derived
`A∞`-model concentrated in vertical degree `0` and horizontal degrees `{0, 1}` if and only if its
homology is concentrated in degree `0`, `Z₀(A) → H₀(A)` has a unital `R`-algebra section, and
`H₀(A)` has projective dimension at most `1`. -/
theorem main : ∀ {R : Type u} [CommRing R] (A : DGAlgebra R),
    HasMinimalBoundedDAInftyModel A ↔
      A.HasHomologyConcentratedInZero ∧
      A.HasAlgebraSection ∧
      HasProjDimAtMostOne R A.HZero := by
  sorry

end OMA.S_mo_409626
