import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Prescribed Galois orbit bijections and inner twisting

Source: https://mathoverflow.net/questions/369019

Take both groups to be the split adjoint group `PGL₄` over the rationals, with
the upper triangular Borel and the diagonal torus modulo scalar matrices.
The identity already gives an inner twisting between these groups. The
coordinate model below is their based root datum.

On the diagonal torus, divide the diagonal entries by the fourth entry.
The first three ratios are character coordinates. Cocharacter coordinates
are the three exponents of the corresponding ratios. Conjugation on the
root subgroup in matrix position `(i,j)` has character `dᵢ/dⱼ`.
The diagonal cocharacter of the two-coordinate `SL₂` on entries `i,j`
has exponents `+1` at `i` and `-1` at `j` before dividing by the
fourth entry. This gives the coroot of the character `dᵢ/dⱼ`.

The Borel selects the roots in the upper triangle, with the three
consecutive pairs giving the simple roots. All these characters are
defined over the ground field, so the Galois star action has three
singleton orbits. The proposed bijection swaps the first two and fixes
the third. An inducing group isomorphism would have to realize this
bijection through an isomorphism of the based root datum.
-/

namespace OMA.S_mo_369019

/-- The coordinates of either lattice of the split diagonal torus modulo scalars. -/
abbrev Lattice := Fin 3 → ℤ

/-- The character and cocharacter pairing in dual coordinates. -/
def pairing (character cocharacter : Lattice) : ℤ :=
  ∑ k, character k * cocharacter k

/-- A root and its coroot have the same ordered pair of distinct diagonal indices. -/
abbrev RootIndex := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- The exponent of the coordinate in position `j` for the unit exponent at `i`. -/
def indicator (i j : Fin 4) : ℤ := if i = j then 1 else 0

/-- The character given by the ratio of the two diagonal entries. -/
def root (r : RootIndex) (k : Fin 3) : ℤ :=
  indicator r.val.1 k.castSucc - indicator r.val.2 k.castSucc

/-- The coroot exponent in each ratio coordinate. -/
def coroot (r : RootIndex) (k : Fin 3) : ℤ :=
  root r k - (indicator r.val.1 3 - indicator r.val.2 3)

/-- The simple roots from the upper triangular Borel. -/
def simple (i : Fin 3) : RootIndex :=
  ⟨(i.castSucc, i.succ), fun h =>
    (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val h)⟩

/-- An automorphism of the based root datum preserves the pairing and sends each
root and its corresponding coroot to the corresponding pair. -/
structure BasedRootDatumAut where
  characterMap : Lattice ≃ₗ[ℤ] Lattice
  cocharacterMap : Lattice ≃ₗ[ℤ] Lattice
  rootMap : RootIndex ≃ RootIndex
  simpleMap : Fin 3 ≃ Fin 3
  map_pairing : ∀ x y, pairing (characterMap x) (cocharacterMap y) = pairing x y
  map_root : ∀ r, characterMap (root r) = root (rootMap r)
  map_coroot : ∀ r, cocharacterMap (coroot r) = coroot (rootMap r)
  map_simple : ∀ i, rootMap (simple i) = simple (simpleMap i)

/-- The star orbit indexed by a simple root of the split group. -/
def starOrbit (i : Fin 3) : Set (Fin 3) := {i}

/-- The specified bijection of orbits, using their unique simple-root labels. -/
def orbitBijection : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

/-- The specified orbit bijection cannot come from an isomorphism of based root
data, so it cannot be realized by an inner twisting even for split adjoint groups. -/
theorem main :
    ¬ ∃ f : BasedRootDatumAut, ∀ i,
      starOrbit (f.simpleMap i) = starOrbit (orbitBijection i) := by sorry

end OMA.S_mo_369019
