import Mathlib

/-!
# A three-vertex quiver orbit closure without a small flag resolution

Source: https://mathoverflow.net/questions/165736

The question asks for an orbit closure of the complex equioriented three-vertex
quiver for which none of the indicated flag resolutions is small. Use dimension
vector (1, 3, 1). Write the two arrows as a vector a and a row vector b. The
example is the closure of the orbit where both arrows have rank one and their
composition has rank zero.

Here is its coordinate model. The orbit consists of the pairs with a and b both
nonzero and b(a) = 0. A basis with first vector a and first two vectors spanning
ker b exhibits transitivity. The equation b(a) = 0 is closed, and scaling either
arrow to zero gives all remaining points of the zero locus. The locus has
dimension five: on a nonzero coordinate of a one solves for the corresponding
coordinate of b, and the locus a = 0 has dimension three. Consequently the
two single-zero orbits have codimension two and the zero orbit has codimension
five.

The flags at the end vertices of dimension one are determined by the locations
of their sole jumps. A middle flag is given by its cut dimensions D and an
adapted basis. In the incidence fiber, p is the middle dimension when the first
end vertex jumps, and q is the middle dimension just before the last end vertex
jumps. Preservation of the flags is exactly the condition a ∈ F(p) and that b
vanishes on F(q). Every jump sequence in the question has this form. Flags are
recorded by their subspaces, so changing an adapted basis does not multiply
points of a fiber.

Smallness requires the positive-dimensional fiber locus to have codimension
strictly greater than two. Each fiber is a closed subvariety of a flag variety
over ℂ, so positive dimension is equivalent to infinitely many points. The
projection is equivariant and the target has the four orbits described above.
Thus the first smallness inequality requires finite fibers on orbits of
codimension at most two. We prove that even this first inequality fails for
every flag incidence map with the required image, whether birational or not.
-/

namespace OMA.S_mo_165736

abbrev Vec := Fin 3 → ℂ

def pairing (b a : Vec) : ℂ := ∑ i, b i * a i

/-- The coordinate subspace of dimension d, transported by an adapted basis. -/
def cut (g : Vec ≃ₗ[ℂ] Vec) (d : Fin 4) : Set Vec :=
  g '' {v | ∀ i : Fin 3, d.val ≤ i.val → v i = 0}

/-- The points of a fiber of the flag incidence projection. -/
def Fiber (D : Finset (Fin 4)) (p q : D) (a b : Vec) :=
  { F : D → Set Vec //
    (∃ g : Vec ≃ₗ[ℂ] Vec, ∀ k : D, F k = cut g k.val) ∧
    a ∈ F p ∧ ∀ x ∈ F q, pairing b x = 0 }

/-- The image of the projection is the orbit closure b(a) = 0. -/
def MapsOnto (D : Finset (Fin 4)) (p q : D) : Prop :=
  ∀ a b : Vec, Nonempty (Fiber D p q a b) ↔ pairing b a = 0

/-- Codimension of the orbit of (a,b) on b(a) = 0. -/
noncomputable def orbitCodim (a b : Vec) : ℕ := by
  classical
  exact if a = 0 then (if b = 0 then 5 else 2) else (if b = 0 then 2 else 0)

/-- The smallness inequality for fibers of dimension at least one. -/
def SmallAtOne (D : Finset (Fin 4)) (p q : D) : Prop :=
  ∀ a b : Vec, pairing b a = 0 → orbitCodim a b ≤ 2 → Finite (Fiber D p q a b)

theorem main :
    ∀ (D : Finset (Fin 4)), 0 ∈ D → 3 ∈ D → ∀ p q : D,
      MapsOnto D p q → ¬ SmallAtOne D p q := by
  sorry

end OMA.S_mo_165736
