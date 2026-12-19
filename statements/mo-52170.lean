import Mathlib

/-!
Source: https://mathoverflow.net/questions/52170

Milnor uses the strong topology on the finite join E_n G of n + 1 copies of a
topological group G to make the orbit projection E_n G → B_n G a bundle.
The question asks whether the strong topology is needed in the category of
weak Hausdorff compactly generated spaces.

The claim is that the usual quotient join in that category suffices.
Use the barycentric presentation of the finite join: the weights lie in the
standard simplex, and a label in G is identified away at weight zero.
The quotient of the join by simultaneous right translation is the base.
The product in this category is the compactly generated product. On the open
set where the i-th weight is positive, the projection has a trivialization
with fiber G, equivariant for right translation on that factor.

For an ordinary topological group the weak Hausdorff condition is equivalent
to Hausdorffness: images of points are closed in a weak Hausdorff space,
and a topological group with closed singletons is Hausdorff.
-/

namespace OMA.S_mo_52170

open Set Topology
open scoped BigOperators

universe u

/-- The compactly generated topology on the same underlying set. -/
def Kify (X : Type u) : Type u := X

instance {X : Type u} [TopologicalSpace X] : TopologicalSpace (Kify X) :=
  TopologicalSpace.compactlyGenerated.{u} X

abbrev Weights (n : ℕ) :=
  {t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

abbrev Parameters (G : Type u) (n : ℕ) :=
  Kify (Weights n × (Fin (n + 1) → G))

abbrev weights {G : Type u} {n : ℕ} (x : Parameters G n) : Weights n :=
  (show Weights n × (Fin (n + 1) → G) from x).1

abbrev labels {G : Type u} {n : ℕ} (x : Parameters G n) : Fin (n + 1) → G :=
  (show Weights n × (Fin (n + 1) → G) from x).2

def translate {G : Type u} [Group G] {n : ℕ} (x : Parameters G n) (g : G) :
    Parameters G n :=
  (weights x, fun i => labels x i * g)

def joinRel (G : Type u) (n : ℕ) : Setoid (Parameters G n) where
  r x y := weights x = weights y ∧ ∀ i, 0 < (weights x).val i → labels x i = labels y i
  iseqv := by
    constructor
    · exact fun _ => ⟨rfl, fun _ _ => rfl⟩
    · rintro x y ⟨h, hl⟩
      exact ⟨h.symm, fun i hi => (hl i (h.symm ▸ hi)).symm⟩
    · rintro x y z ⟨h, hxy⟩ ⟨k, hyz⟩
      exact ⟨h.trans k, fun i hi => (hxy i hi).trans (hyz i (h ▸ hi))⟩

def orbitRel (G : Type u) [Group G] (n : ℕ) : Setoid (Parameters G n) where
  r x y := weights x = weights y ∧
    ∃ g : G, ∀ i, 0 < (weights x).val i → labels x i * g = labels y i
  iseqv := by
    constructor
    · intro x
      exact ⟨rfl, 1, fun i _ => mul_one (labels x i)⟩
    · rintro x y ⟨h, g, hg⟩
      refine ⟨h.symm, g⁻¹, fun i hi => ?_⟩
      rw [← hg i (h.symm ▸ hi), mul_inv_cancel_right]
    · rintro x y z ⟨h, g, hg⟩ ⟨k, a, ha⟩
      exact ⟨h.trans k, g * a, fun i hi => by rw [← mul_assoc, hg i hi, ha i (h ▸ hi)]⟩

abbrev Join (G : Type u) (n : ℕ) := Quotient (joinRel G n)
abbrev Base (G : Type u) [Group G] (n : ℕ) := Quotient (orbitRel G n)

def joinMk {G : Type u} {n : ℕ} (x : Parameters G n) : Join G n :=
  Quotient.mk (joinRel G n) x
def baseMk {G : Type u} [Group G] {n : ℕ} (x : Parameters G n) : Base G n :=
  Quotient.mk (orbitRel G n) x

def proj {G : Type u} [Group G] {n : ℕ} : Join G n → Base G n :=
  Quotient.lift baseMk (by
    rintro x y ⟨h, hl⟩
    exact @Quotient.sound _ (orbitRel G n) x y ⟨h, 1, fun i hi => (mul_one _).trans (hl i hi)⟩)

def act {G : Type u} [Group G] {n : ℕ} (x : Join G n) (g : G) : Join G n :=
  Quotient.liftOn x (fun p => joinMk (translate p g)) (by
    rintro p q ⟨h, hl⟩
    exact @Quotient.sound _ (joinRel G n) (translate p g) (translate q g)
      ⟨h, fun i hi => congrArg (· * g) (hl i hi)⟩)

def baseWeights {G : Type u} [Group G] {n : ℕ} : Base G n → Weights n :=
  Quotient.lift weights (fun _ _ h => h.1)

def chart {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 1)) : Set (Base G n) :=
  {b | 0 < (baseWeights b).val i}

def chartTotal {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 1)) : Set (Join G n) :=
  proj ⁻¹' chart i

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactlyGeneratedSpace G] (n : ℕ),
    CompactlyGeneratedSpace (Join G n) ∧ CompactlyGeneratedSpace (Base G n) ∧
    T2Space (Join G n) ∧ T2Space (Base G n) ∧
    IsQuotientMap (proj : Join G n → Base G n) ∧
    Continuous (fun p : Kify (Join G n × G) => act p.1 p.2) ∧
    (∀ b : Base G n, ∃ i : Fin (n + 1), b ∈ chart i) ∧
    ∀ i : Fin (n + 1), IsOpen (chart (G := G) i) ∧ IsOpen (chartTotal (G := G) i) ∧
      ∃ e : (chartTotal (G := G) i) ≃ₜ Kify ((chart (G := G) i) × G),
        (∀ x, (e x).1.val = proj x.val) ∧
        (∀ (x : chartTotal (G := G) i) (g : G),
          ∃ y : chartTotal (G := G) i, y.val = act x.val g ∧
            e y = ((e x).1, (e x).2 * g)) := by
  sorry

end OMA.S_mo_52170
