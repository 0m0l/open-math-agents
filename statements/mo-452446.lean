import Mathlib

/-!
# A complete curve with no extra endomorphisms on its smooth members

Source: https://mathoverflow.net/questions/452446 (Gina)
Credit: @Cameron-Lyons (Codex)

Here is an explicit construction over ℂ in every genus g ≥ 3. We use
branch divisors to present the hyperelliptic part of the coarse stable
moduli space, including the single-collision boundary. Take 2g+1 fixed
independent complex numbers aᵢ and let t run through the projective line.
The member is the double cover branched at
  a₁ + ... + a_{2g+1} + t.
Equivalently y² = (x−t) ∏(x−aᵢ), omitting the first factor at infinity.
View this as a binary form of degree 2g+2. Local choices of a scalar for
the form give the same coarse moduli map. At a collision the curve has
one ordinary node, with smooth normalization of genus g−1, so is stable.

The following explains the classical geometric identifications behind
the explicit tests in the statement.

* For smooth fibers the double cover is intrinsic. In the nodal case
  its normalization is again hyperelliptic of genus at least two, and
  the two points to be identified lie above the double root. Thus an
  isomorphism is precisely a projective change matching the branch
  multisets, with either lift. We prove that only the identity change
  occurs, so the only automorphisms are 1 and the covering involution.
* A tangent in the kernel must come from an infinitesimal change of
  coordinate on the quotient line. Indeed, on a trivial first-order
  deformation the involution is constant, by the absence of vector fields
  on the stable curve. Take the quotient and its discriminant. At a
  simple branch point use its velocity. For a coincident pair use their
  sum, by expanding the two linear factors modulo ε². The velocity from
  a change of coordinate is a quadratic vector field, with value at
  infinity computed in the reciprocal coordinate. This gives Immersed.
  The tangent is invariant under the covering involution and survives in
  the coarse space: invariant linear functions on the deformation base
  lift by averaging. Properness, injectivity and immersion give a closed
  embedding of the line.
* In integral H¹ coordinates an endomorphism acts by an integer matrix
  T. In the basis ωⱼ = xʲ dx/y, 0 ≤ j < g, and the pairing-dual basis in
  H^(0,1), it acts in two blocks A,B. An endomorphism at ANY one complex
  member spreads with the curve over a smooth finitely generated ℚ-algebra
  inside ℂ, by finite presentation, shrinking at its generic point.
  Every field derivation gives a tangent to this spread. By functoriality
  of the Gauss-Manin connection the endomorphism preserves the first-order
  graph of H^(1,0), i.e. period D * A = B * period D.
* To see the period formula directly, for y² = F(x) pair the
  Kodaira-Spencer class with ωᵢ ωⱼ. Moving a finite simple branch point
  b by δ gives the gluing vector δ/(2u) ∂/∂u, up to the common sign,
  in x=b+u². The residue of contraction is 2δ b^(i+j)/F'(b).
  Add the contributions, dropping the common factor. A branch at
  infinity has velocity zero under every field derivation. The entries
  in period are exactly this formula. All motions are used without
  requiring t to be algebraically independent of the fixed points.
* JacobianAction allows ANY invertible complex basis change satisfying
  these tests. Thus it contains all actual integral endomorphisms by
  the preceding argument. We show even this enlarged set consists
  precisely of integer scalars, all realized by multiplication. The
  integral H¹ representation is faithful by complex uniformization.

The formal construction is in these branch and cohomology coordinates.
It includes producing the independent motions by lifting through the
dual numbers, the isomorphism and tangent checks, and the full integral
matrix assertion. No bound on the endomorphism locus or generic
simplicity assertion is used.
-/

namespace OMA.S_mo_452446
noncomputable section
open Module Polynomial
open scoped Classical

/-- Directions of spread over ℚ. These are field derivations, with no
continuity condition. In particular they need not commute with conjugation. -/
structure Motion where
  d : ℂ → ℂ
  add : ∀ x y, d (x+y) = d x + d y
  mul : ∀ x y, d (x*y) = x*d y + d x*y

/-- A finite list of fixed branch points admitting independent velocities. -/
def FreePoints {n : ℕ} (a : Fin n → ℂ) : Prop :=
  AlgebraicIndependent ℚ a ∧
  ∀ i, ∃ D : Motion, ∀ j, D.d (a j) = if j = i then 1 else 0

variable {n g : ℕ}

abbrev P1 := OnePoint ℂ

/-- The roots, with the moving one labelled by none. This includes a double
root when the parameter hits one of the fixed roots. -/
def root (a : Fin n → ℂ) (t : P1) : Option (Fin n) → P1
  | none => t
  | some i => ↑(a i)

/-- A fractional linear change, specified on its entire finite graph. -/
def Fractional (M : P1 ≃ P1) : Prop :=
  ∃ u v w r : ℂ, u*r-v*w ≠ 0 ∧ ∀ x y : ℂ, M ↑x = ↑y ↔ u*x+v = y*(w*x+r)

/-- Isomorphism of the stable branch divisors, with multiplicities. -/
def Matches (a : Fin n → ℂ) (t s : P1) (M : P1 ≃ P1) : Prop :=
  Fractional M ∧ ∃ e : Equiv.Perm (Option (Fin n)), ∀ j, M (root a t j) = root a s (e j)

/-- An infinitesimal change of coordinate on the quotient projective line. -/
def vf (p q r : ℂ) (t : P1) : ℂ :=
  Option.elim (show Option ℂ from t) (-p) (fun z => p*z^2+q*z+r)

/-- No nonzero tangent to the parameter line is a coordinate change,
even at a collision. At a double point use the sum of both velocities. -/
def Immersed (a : Fin n → ℂ) : Prop :=
  ∀ (t : P1) (p q r δ : ℂ),
    (∀ i, t ≠ ↑(a i) → vf p q r ↑(a i) = 0) →
    δ = (if ∃ i, t = ↑(a i) then (2:ℂ) else 1) * vf p q r t →
    δ = 0

abbrev Forms (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev H (g : ℕ) := Fin g ⊕ Fin g

/-- The rank-one symmetric form of evaluation at a branch point in the
basis xʲ dx/y of holomorphic differentials. -/
def atPoint (g : ℕ) (x : ℂ) : Forms g := Matrix.of fun i j => x^i.val*x^j.val

/-- Leading factor of the branch polynomial including the moving point. -/
def factor (t : P1) (x : ℂ) := Option.elim (show Option ℂ from t) 1 (x - ·)

def weight (a : Fin n → ℂ) (t : P1) (i : Fin n) : ℂ :=
  (factor t (a i) * ∏ k ∈ Finset.univ.erase i, (a i - a k))⁻¹

/-- The direction from the last branch point. Infinity is defined over ℚ. -/
def extra (g : ℕ) (a : Fin n → ℂ) (t : P1) : Forms g :=
  Option.elim (show Option ℂ from t) 0 (fun z => (∏ i, (z-a i))⁻¹ • atPoint g z)

def speed (D : Motion) (t : P1) : ℂ := Option.elim (show Option ℂ from t) 0 D.d

/-- Infinitesimal period map, with an irrelevant common factor suppressed. -/
def period (g : ℕ) (a : Fin n → ℂ) (t : P1) (D : Motion) : Forms g :=
  (∑ i, (D.d (a i)*weight a t i) • atPoint g (a i)) + speed D t • extra g a t

/-- Integral Hodge actions in a split complex basis, including preservation
of the first-order graphs under spread. P takes the basis of differentials
and its pairing-dual antiholomorphic basis to integral cohomology coordinates.
The Hodge summands are ordered holomorphic first. -/
def JacobianAction (a : Fin n → ℂ) (t : P1) (T : Matrix (H g) (H g) ℤ) : Prop :=
  ∃ (P : Matrix (H g) (H g) ℂ) (A B : Forms g), IsUnit P ∧
    T.map (Int.castRingHom ℂ) * P = P * Matrix.fromBlocks A 0 0 B ∧
    ∀ D : Motion, period g a t D * A = B * period g a t D

/-- The projective line of branch divisors gives an embedded smooth
complete curve, with scalar integral endomorphisms at every smooth member. -/
def Pencil (g : ℕ) (a : Fin (2*g+1) → ℂ) : Prop :=
  Function.Injective a ∧ IsCompact (Set.univ : Set P1) ∧
  (∀ t s M, Matches a t s M → M = Equiv.refl P1 ∧ t = s) ∧
  Immersed a ∧
  ∀ t : P1, (∀ i, t ≠ ↑(a i)) → ∀ T : Matrix (H g) (H g) ℤ,
    JacobianAction a t T ↔ ∃ m : ℤ, T = Matrix.scalar (H g) m

theorem main :
    ∀ g : ℕ, 3 ≤ g → ∃ a : Fin (2*g+1) → ℂ, FreePoints a ∧ Pencil g a := by
  sorry

end
end OMA.S_mo_452446
