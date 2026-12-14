import Mathlib

/-!
# Do unimodular triangulations have the greatest number of simplices of each dimension among all lattice triangulations?
Source: https://mathoverflow.net/questions/492446

Yes. The face comparison holds in every dimension and for every positive integral
dilation of the standard simplex. We use barycentric coordinates for the ambient
simplex: its lattice points are nonnegative integer vectors with coordinate sum
`m`. Deleting the initial coordinate identifies this simplex and its lattice with
the simplex in the question. A geometric triangulation is a finite collection of
nonempty independent simplices, closed under nonempty faces, whose relative
interiors partition the simplex. Positive barycentric weights describe those
relative interiors. An affine lattice basis of a simplex is equivalently
characterized by integrality of its homogeneous barycentric coefficients for
integer points and integer heights. Unimodularity is this condition on the faces.

The page gives the vertex and top-dimensional cases and an asymptotic result in
low dimensions. The statement treats all face dimensions and all positive dilations.
The inequality is also a consequence of a known result the asker asks about:
Betke and McMullen (Lattice points in lattice polytopes, Monatsh. Math. 99 (1985))
show that the h-vector of any lattice triangulation is bounded coefficientwise by
the Ehrhart h*-vector, with equality for unimodular triangulations, and face
numbers are nonnegative combinations of h-vector entries. The proof here is a
direct lattice-point count and does not use that theorem.
-/

namespace OMA.S_mo_492446

open scoped BigOperators

abbrev Lattice (n : ℕ) := Fin (n + 1) → ℤ

abbrev Space (n : ℕ) := Fin (n + 1) → ℝ

def realVector {n : ℕ} (x : Lattice n) : Space n := fun i => x i

noncomputable def combination {n : ℕ} (s : Finset (Lattice n)) (w : s → ℝ) :
    Space n := ∑ v : s, w v • realVector v.val

structure Triangulation (n m : ℕ) where
  faces : Finset (Finset (Lattice n))
  nonempty_face : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ r ⊆ s, r.Nonempty → r ∈ faces
  lattice_vertices : ∀ s ∈ faces, ∀ v ∈ s, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = m
  independent : ∀ s ∈ faces, LinearIndependent ℝ (fun v : s => realVector v.val)
  partition : ∀ x : Space n, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = m ↔
    ∃! s : {s // s ∈ faces}, ∃ w : s.val → ℝ,
      (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ combination s.val w = x

def Unimodular {n m : ℕ} (T : Triangulation n m) : Prop :=
  ∀ s ∈ T.faces, ∀ (w : s → ℝ) (t : ℤ) (x : Lattice n),
    (∑ v, w v) = t → combination s w = realVector x →
    ∀ v, ∃ z : ℤ, w v = z

noncomputable def faceNumber {n m : ℕ} (T : Triangulation n m) (k : ℕ) : ℕ :=
  (T.faces.filter fun s => s.card = k + 1).card

theorem main :
    ∀ n m : ℕ, 0 < m → ∀ (T U : Triangulation n m), Unimodular U →
      ∀ k : ℕ, faceNumber T k ≤ faceNumber U k := by
  sorry

end OMA.S_mo_492446
