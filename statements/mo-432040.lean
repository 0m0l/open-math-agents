import Mathlib

/-!
# Generic avoidance of a high-codimension subvariety

Source: https://mathoverflow.net/questions/432040

For a complex projective variety X and a fixed subvariety Y, the question asks
whether the effective irreducible r-cycles of fixed degree d that miss Y are
dense in the Chow variety when r is much smaller than the codimension of Y.
It also asks whether one may require small d or remove cycles contained in Y.

We state the necessary instance r = d = 1 and Y a point. The proposed claim
in this instance is that some codimension threshold suffices, uniformly in X,
for density among lines not contained in Y. The formal bound is codimension
at least B + 1. Thus a disproof rules out every threshold even in this case.

Homogeneous coordinate cones include zero. An irreducible closed cone with
a nonzero vector represents a nonempty irreducible projective variety. Chains
of such cones starting at the cone over Y measure codimension. A chain indexed
by Fin (b + 1) has b strict inclusions. In degree one, the cycles are lines
with multiplicity one, and their Chow forms are given by the two-by-two
minors of a spanning pair. Relative Zariski closed sets are cut out by
homogeneous polynomials in those minors. A line misses a point precisely
when the intersection of the two cones contains only zero.

It suffices to use ambient projective spaces with n² + 1 homogeneous
coordinates, where n varies. We index the coordinates by one extra index
and n² matrix entries.
-/

namespace OMA.S_mo_432040

abbrev Coord (n : ℕ) := Option (Fin n × Fin n)
abbrev Vec (n : ℕ) := Coord n → ℂ

def ProjectiveClosed {n : ℕ} (X : Set (Vec n)) : Prop :=
  ∃ F : Set (MvPolynomial (Coord n) ℂ),
    (∀ f ∈ F, ∃ d : ℕ, f.IsHomogeneous d) ∧
    X = {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}

def ProjectiveVariety {n : ℕ} (X : Set (Vec n)) : Prop :=
  ProjectiveClosed X ∧ (∃ x ∈ X, x ≠ 0) ∧
    ∀ A B, ProjectiveClosed A → ProjectiveClosed B →
      X ⊆ A ∪ B → X ⊆ A ∨ X ⊆ B

def point {n : ℕ} (p : Vec n) : Set (Vec n) :=
  {x | ∃ a : ℂ, x = fun j => a * p j}

def codimAtLeast {n : ℕ} (b : ℕ) (Y X : Set (Vec n)) : Prop :=
  ∃ C : Fin (b + 1) → Set (Vec n),
    StrictMono C ∧ (∀ i, ProjectiveVariety (C i)) ∧ C 0 = Y ∧ C (Fin.last b) = X

noncomputable def minors {n : ℕ} (u v : Vec n) (j : Coord n × Coord n) : ℂ :=
  u j.1 * v j.2 - u j.2 * v j.1

noncomputable def spanPair {n : ℕ} (u v : Vec n) : Set (Vec n) :=
  {x | ∃ a b : ℂ, x = fun j => a * u j + b * v j}

def ChowLine (n : ℕ) :=
  {L : Set (Vec n) // ∃ u v, (∃ j, minors u v j ≠ 0) ∧ L = spanPair u v}

def lineOf {n : ℕ} (u v : Vec n) (h : ∃ j, minors u v j ≠ 0) : ChowLine n :=
  ⟨spanPair u v, u, v, h, rfl⟩

def ChowClosed {n : ℕ} (S : Set (ChowLine n)) : Prop :=
  ∃ F : Set (MvPolynomial (Coord n × Coord n) ℂ),
    (∀ f ∈ F, ∃ d : ℕ, f.IsHomogeneous d) ∧
    ∀ u v (h : ∃ j, minors u v j ≠ 0),
      lineOf u v h ∈ S ↔ ∀ f ∈ F, MvPolynomial.eval (minors u v) f = 0

def cyclesOutside {n : ℕ} (X Y : Set (Vec n)) : Set (ChowLine n) :=
  {L | L.val ⊆ X ∧ ¬ L.val ⊆ Y}

def cyclesMissing {n : ℕ} (X Y : Set (Vec n)) : Set (ChowLine n) :=
  {L ∈ cyclesOutside X Y | L.val ∩ Y ⊆ ({0} : Set (Vec n))}

/-- A set is relatively dense if every ambient closed set containing it
contains the whole subspace. -/
def chowDenseIn {n : ℕ} (S T : Set (ChowLine n)) : Prop :=
  ∀ F, ChowClosed F → S ⊆ F → T ⊆ F

theorem main :
    ∃ B : ℕ, ∀ (n : ℕ) (X : Set (Vec n)) (p : Vec n), p ≠ 0 →
      codimAtLeast (B + 1) (point p) X →
      chowDenseIn (cyclesMissing X (point p)) (cyclesOutside X (point p)) := by
  sorry

end OMA.S_mo_432040
