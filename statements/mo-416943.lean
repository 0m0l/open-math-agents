import Mathlib

/-!
# The components of a rank-two centralizer in adjoint type D₄

Source: https://mathoverflow.net/questions/416943

Use the split special orthogonal group on four hyperbolic planes and pass
to its adjoint quotient by the scalar matrices ±I. The two generators of
the elementary abelian subgroup are represented by diagonal matrices
with signs given by the two independent characters of the plane labels.
Each character takes each sign on two planes, and their product does the
same, so the two images generate a subgroup of order four.

The centralizer lifts are exactly the form-preserving, determinant-one
matrices that commute with each sign matrix up to a scalar sign. Their
signed permutation parts survive passage to the adjoint quotient, since
the scalar matrices belong to the diagonal torus. The nontrivial central
component exchanges both axes on every hyperbolic plane, inducing inversion
in all four coordinates of the torus.
-/

namespace OMA.S_mo_416943

open scoped BigOperators

abbrev Plane := Bool × Bool
abbrev Axis := Plane × Bool

def move (u i : Plane) : Plane := (u.1 ^^ i.1, u.2 ^^ i.2)

def opposite (i : Axis) : Axis := (i.1, !i.2)

def affine (a b c : Bool) (i : Plane) : Bool :=
  c ^^ (a && i.1) ^^ (b && i.2)

def perm (u : Plane) (f : Plane → Bool) : Equiv.Perm Axis where
  toFun i := (move u i.1, f i.1 ^^ i.2)
  invFun i := (move u i.1, f (move u i.1) ^^ i.2)
  left_inv := by
    rintro ⟨⟨i,j⟩,k⟩
    rcases u with ⟨a,b⟩
    cases i <;> cases j <;> cases a <;> cases b <;>
      simp [move]
  right_inv := by
    rintro ⟨⟨i,j⟩,k⟩
    rcases u with ⟨a,b⟩
    cases i <;> cases j <;> cases a <;> cases b <;>
      simp [move]

def component (u : Plane) (a b c : Bool) : Equiv.Perm Axis :=
  perm u (affine a b c)

def centerFlip : Equiv.Perm Axis := component (false, false) false false true

def step (s : Bool) (i : Plane) : Bool := if s then i.2 else i.1

def scalarSign (K : Type*) [Field K] (v : Bool) : K := if v then -1 else 1

def preserves {K : Type*} [Field K] (M : Matrix Axis Axis K) : Prop :=
  ∀ j k, (∑ i : Axis, M i j * M (opposite i) k) = if opposite j = k then 1 else 0

def projectivelyCentralizes {K : Type*} [Field K] (M : Matrix Axis Axis K) : Prop :=
  ∀ s : Bool, ∃ e : Bool, ∀ i j,
    M i j * scalarSign K (step s j.1) =
      scalarSign K e * scalarSign K (step s i.1) * M i j

def scale {K : Type*} [Field K] (t : Plane → K) (i : Axis) : K :=
  if i.2 then (t i.1)⁻¹ else t i.1

def monomial {K : Type*} [Field K] (p : Equiv.Perm Axis) (t : Plane → K) :
    Matrix Axis Axis K :=
  fun i j => if i = p j then scale t j else 0

def torus {K : Type*} [Field K] (t : Plane → K) : Matrix Axis Axis K :=
  Matrix.diagonal (scale t)

def transported {K : Type*} [Field K] (u : Plane) (a b c : Bool)
    (t : Plane → K) (i : Plane) : K :=
  if affine a b c (move u i) then (t (move u i))⁻¹ else t (move u i)

def translation₁ : Equiv.Perm Axis := component (true,false) false false false
def translation₂ : Equiv.Perm Axis := component (false,true) false false false
def reflection₁ : Equiv.Perm Axis := component (false,false) true false false
def reflection₂ : Equiv.Perm Axis := component (false,false) false true false

def choosePerm (p : Equiv.Perm Axis) (b : Bool) : Equiv.Perm Axis :=
  if b then p else 1

def dihedralRelations : Prop :=
  centerFlip ≠ 1 ∧ centerFlip * centerFlip = 1 ∧
  translation₁ * translation₁ = 1 ∧ reflection₁ * reflection₁ = 1 ∧
  translation₂ * translation₂ = 1 ∧ reflection₂ * reflection₂ = 1 ∧
  translation₁ * reflection₁ = centerFlip * (reflection₁ * translation₁) ∧
  translation₂ * reflection₂ = centerFlip * (reflection₂ * translation₂) ∧
  translation₁ * translation₂ = translation₂ * translation₁ ∧
  translation₁ * reflection₂ = reflection₂ * translation₁ ∧
  reflection₁ * translation₂ = translation₂ * reflection₁ ∧
  reflection₁ * reflection₂ = reflection₂ * reflection₁ ∧
  ∀ (u : Plane) (a b c : Bool),
    component u a b c =
      choosePerm translation₁ u.1 * choosePerm translation₂ u.2 *
        choosePerm reflection₁ a * choosePerm reflection₂ b * choosePerm centerFlip c

/-!
In the two tensor blocks the axis `((b,q),r)` is
`(-1)^(q*r) e_r ⊗ e_(r xor q)` in block `b`. In this basis the
product of the standard alternating forms pairs opposite axes with
coefficient one. The first bit of a factor selects the block and the
second selects the first or second tensor factor.
-/

abbrev Factor := Bool × Bool

def tensorBit (second : Bool) (i : Axis) : Bool :=
  if second then i.2 ^^ i.1.2 else i.2

def tensorFactor {K : Type*} [Field K] (f : Factor) (A : Matrix Bool Bool K) :
    Matrix Axis Axis K :=
  fun i j =>
    if i.1.1 = f.1 ∧ j.1.1 = f.1 then
      if tensorBit (!f.2) i = tensorBit (!f.2) j then
        scalarSign K (i.1.2 && i.2) * scalarSign K (j.1.2 && j.2) *
          A (tensorBit f.2 i) (tensorBit f.2 j)
      else 0
    else if i = j then 1 else 0

def slTorus {K : Type*} [Field K] (z : K) : Matrix Bool Bool K :=
  Matrix.diagonal (fun r => if r then z⁻¹ else z)

def quaternionV (K : Type*) [Field K] : Matrix Bool Bool K :=
  fun i j => if i = !j then scalarSign K j else 0

def factorV (K : Type*) [Field K] (f : Factor) : Matrix Axis Axis K :=
  tensorFactor f (quaternionV K)

def signMatrix (K : Type*) [Field K] (s : Plane → Bool) : Matrix Axis Axis K :=
  Matrix.diagonal (fun i => scalarSign K (s i.1))

def originalSign (b : Bool) (p : Plane) : Bool := (p.1 == b) && !p.2

def originalX (K : Type*) [Field K] (b : Bool) : Matrix Axis Axis K :=
  signMatrix K (originalSign b)

def blockMinus (K : Type*) [Field K] (b : Bool) : Matrix Axis Axis K :=
  signMatrix K (fun p => p.1 == b)

def adjointEq {K : Type*} [Field K] (M N : Matrix Axis Axis K) : Prop :=
  M = N ∨ M = -N

def factorCoordinates {K : Type*} [Field K] (a : Factor → K) (p : Plane) : K :=
  a (p.1,false) * (if p.2 then (a (p.1,true))⁻¹ else a (p.1,true))

def factorAction {K : Type*} [Field K] (f : Factor) (t : Plane → K) (p : Plane) : K :=
  if p.1 = f.1 then
    if f.2 then t (p.1,!p.2) else (t (p.1,!p.2))⁻¹
  else t p

def slTorusProduct {K : Type*} [Field K] (a : Factor → K) : Matrix Axis Axis K :=
  tensorFactor (false,false) (slTorus (a (false,false))) *
  tensorFactor (false,true) (slTorus (a (false,true))) *
  tensorFactor (true,false) (slTorus (a (true,false))) *
  tensorFactor (true,true) (slTorus (a (true,true)))

def pairedV (K : Type*) [Field K] (b : Bool) : Matrix Axis Axis K :=
  factorV K (b,false) * factorV K (b,true)

def originalRoot {K : Type*} [Field K] (c : K) : Matrix Axis Axis K :=
  Matrix.transvection ((false,true),false) ((true,true),false) c *
  Matrix.transvection ((true,true),true) ((false,true),true) (-c)

/-- The quaternion construction and its relation to the two centralizers.
The original joint eigenspaces have dimensions four, two and two. The
alternate generators use the block sign and the product of the original
two generators, up to a global scalar. The root subgroup in the
four-dimensional joint eigenspace enlarges the identity component of
the original centralizer beyond the torus. -/
def QuaternionConstruction (K : Type*) [Field K] : Prop :=
  (∀ z : K, z * z = -1 →
    (∀ b : Bool,
      tensorFactor (b,false) (slTorus z) * tensorFactor (b,true) (slTorus z) =
        originalX K b) ∧
    (∀ f : Factor, tensorFactor f (slTorus z) * tensorFactor f (slTorus z) =
      blockMinus K f.1) ∧
    (∀ A : Matrix Bool Bool K, A.det = 1 →
      (A * slTorus z = slTorus z * A ↔ ∃ x : K, x ≠ 0 ∧ A = slTorus x))) ∧
  (∀ a : Factor → K, slTorusProduct a = torus (factorCoordinates a)) ∧
  (∀ t : Plane → K, (∀ p, t p ≠ 0) →
    (∀ x : K, ∃ y : K, y * y = x) →
    ∃ a : Factor → K, (∀ f, a f ≠ 0) ∧ factorCoordinates a = t) ∧
  (∀ f : Factor, (factorV K f).det = 1 ∧ preserves (factorV K f) ∧
    factorV K f * factorV K f = blockMinus K f.1) ∧
  (∀ b : Bool, ¬ adjointEq (blockMinus K b) 1) ∧
  (∀ f : Factor, ∀ b : Bool,
    factorV K f * originalX K b =
      (if f.1 = b then blockMinus K b else 1) * (originalX K b * factorV K f)) ∧
  (∀ f : Factor, ∀ b : Bool,
    adjointEq (factorV K f * originalX K b) (originalX K b * factorV K f) ↔ f.1 ≠ b) ∧
  (∀ f : Factor, ∀ t : Plane → K,
    factorV K f * torus t = torus (factorAction f t) * factorV K f) ∧
  (∀ M : Matrix Axis Axis K, M.det = 1 →
    ((∀ b : Bool, adjointEq (M * originalX K b) (originalX K b * M)) ↔
      ∀ i j : Axis, (∃ b : Bool, originalSign b i.1 ≠ originalSign b j.1) → M i j = 0)) ∧
  (∀ (f : Factor) (a : Factor → K),
    factorAction f (factorCoordinates a) =
      factorCoordinates (fun g => if g = f then (a g)⁻¹ else a g)) ∧
  (∀ c : K, (originalRoot c).det = 1 ∧ preserves (originalRoot c) ∧
    (∀ b : Bool, originalRoot c * originalX K b = originalX K b * originalRoot c) ∧
    (c ≠ 0 → ∀ (p : Equiv.Perm Axis) (t : Plane → K), originalRoot c ≠ monomial p t)) ∧
  (∀ b : Bool,
    pairedV K b = monomial (component (false,false) true false (!b)) (fun _ => 1) ∧
    (∀ d : Bool, pairedV K b * originalX K d = originalX K d * pairedV K b)) ∧
  (pairedV K false * pairedV K true = monomial centerFlip (fun _ => 1)) ∧
  (∀ s : Plane → Bool, signMatrix K s = torus (scalarSign K ∘ s) ∧
    signMatrix K s * signMatrix K s = 1) ∧
  (∀ M : Matrix Axis Axis K, projectivelyCentralizes M ↔
    ∀ b : Bool, adjointEq (M * signMatrix K (step b)) (signMatrix K (step b) * M)) ∧
  (blockMinus K true = signMatrix K (step false) ∧
    originalX K false * originalX K true = -signMatrix K (step true))

/-- The signed permutation of a centralizer element is unique, and the
two pairs of involutions exhibit the component group as a central product
of two dihedral groups of order eight. -/
theorem main : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
    (∀ M : Matrix Axis Axis K,
      (M.det = 1 ∧ preserves M ∧ projectivelyCentralizes M) ↔
      ∃ (u : Plane) (a b c : Bool) (t : Plane → K),
        (∀ i, t i ≠ 0) ∧ M = monomial (component u a b c) t) ∧
    (∀ (u v : Plane) (a b c d e f : Bool) (t t' : Plane → K),
      (∀ i, t i ≠ 0) →
      monomial (component u a b c) t = monomial (component v d e f) t' →
      (u, a, b, c) = (v, d, e, f)) ∧
    (∀ (u v : Plane) (a b c d e f : Bool),
      component u a b c * component v d e f =
        component (move u v) (a ^^ d) (b ^^ e) (c ^^ f ^^ (a && v.1) ^^ (b && v.2))) ∧
    (∀ (u v : Plane) (a b c d e f : Bool),
      component u a b c = component v d e f → (u, a, b, c) = (v, d, e, f)) ∧
    (∀ (u : Plane) (a b c : Bool),
      (∀ (v : Plane) (d e f : Bool),
        component u a b c * component v d e f = component v d e f * component u a b c) ↔
      u = (false, false) ∧ a = false ∧ b = false) ∧
    (∀ (u : Plane) (a b c : Bool) (t x : Plane → K),
      monomial (component u a b c) t * torus x =
        torus (transported u a b c x) * monomial (component u a b c) t) ∧
    (∀ (t x : Plane → K), monomial centerFlip t * torus x =
      torus (fun i => (x i)⁻¹) * monomial centerFlip t) ∧
    dihedralRelations ∧
    (∀ (u v : Plane) (a b c d e f : Bool) (t x : Plane → K),
      monomial (component u a b c) t * monomial (component v d e f) x =
        monomial (component u a b c * component v d e f)
          (fun i => scale t (component v d e f (i,false)) * x i)) ∧
    (∀ (u : Plane) (a b c : Bool) (t : Plane → K),
      -monomial (component u a b c) t =
        monomial (component u a b c) (fun i => -t i)) ∧
    (∀ (t : Plane → K), monomial (component (false,false) false false false) t = torus t) ∧
    QuaternionConstruction K := by
  sorry

end OMA.S_mo_416943
