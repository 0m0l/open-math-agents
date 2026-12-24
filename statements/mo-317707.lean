import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
MathOverflow 317707. The collapse is of the *core*, not a claim that
elementary collapses preserve homeomorphism type. Use the PL regular
neighbourhood theorem: in a closed PL manifold the derived neighbourhood
of a collapsible full subcomplex is a PL ball. Its frontier is its
boundary. In the combinatorial 4-manifold of the question the full
subcomplex on the five vertices of σ is a 4-simplex. Thus it remains to
give the actual collapses and identify the displayed level set with that
frontier. The latter is essential: a homotopy equivalence would not be
the identification used here.

Use the coordinates of step (3) in the question. Each side has normalized
nonnegative barycentric coordinates, and K tests the joint support.
The original coordinates are r·x and (1-r)·y, recovered continuously in
both directions by summing and dividing by the two positive masses.
In the barycentric subdivision the closed star of the subdivided σ
consists of points at which a largest coordinate is on the σ side:
order the coordinates decreasingly, with ties broken toward that side,
to get the corresponding chain of faces. The opposite closed star is
obtained by breaking ties the other way. Their intersection, the frontier,
therefore has equal maxima on the two sides. We construct an actual
homeomorphism onto this frontier, for every support restriction K, and
exhibit the free-face collapses of the core. The regular neighbourhood
theorem now gives the boundary of a PL 4-ball, hence a 3-sphere.
-/
namespace OMA.S_mo_317707
open Finset

abbrev Face := Finset (Fin 5)

/-- We list nonempty simplices only. A step removes a face with exactly
one strict coface, obtained by adjoining one vertex, and that coface. -/
inductive Collapses : Set Face → Set Face → Prop
  | refl (L : Set Face) : Collapses L L
  | step (L M : Set Face) (a : Face) (v : Fin 5)
      (ha : a ∈ L) (hv : v ∉ a) (hb : insert v a ∈ L)
      (free : ∀ b ∈ L, a ⊆ b → b = a ∨ b = insert v a)
      (rest : Collapses {b ∈ L | b ≠ a ∧ b ≠ insert v a} M) : Collapses L M

abbrev Support := Set (Fin 5) → Set (Fin 4) → Prop

abbrev Directions (K : Support) :=
  {p : (Fin 5 → ℝ) × (Fin 4 → ℝ) //
    (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧
    (∑ i, p.1 i) = 1 ∧ (∑ i, p.2 i) = 1 ∧
    K {i | 0 < p.1 i} {i | 0 < p.2 i}}

noncomputable def peak {n : ℕ} [NeZero n] (x : Fin n → ℝ) :=
  univ.sup' univ_nonempty x

abbrev Level (K : Support) (t : ℝ) :=
  {q : Directions K × ℝ // q.2 = t}

abbrev Frontier (K : Support) :=
  {q : Directions K × ℝ // 0 < q.2 ∧ q.2 < 1 ∧
    q.2 * peak q.1.val.1 = (1 - q.2) * peak q.1.val.2}

theorem main :
    (∀ v : Fin 5, Collapses {a : Face | a.Nonempty} {{v}}) ∧
    (∀ (K : Support) (t : ℝ), 0 < t → t < 1 →
      ∃ h : Level K t ≃ₜ Frontier K, ∀ q, (h q).val.1 = q.val.1) := by
  sorry

end OMA.S_mo_317707
