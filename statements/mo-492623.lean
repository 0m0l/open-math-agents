import Mathlib

/-!
# Reconstructing a manifold from its JSJ pieces

Source: https://mathoverflow.net/questions/492623
Credit: @samuelkahessay

Use the JSJ uniqueness stated in the question. An identification of two
reconstructions can be adjusted to carry the distinguished torus systems
to each other. Cutting it open then gives the compatible homeomorphisms
in the first clause below. This topological input is external. The Lean
argument works for arbitrary cut spaces and proves the remaining
classification, including the descent back to the glued space.

The boundary pairing p acts on the disjoint union of **all** boundary
components, recording both directions. Choose models for the pieces.
As suggested by Ryan Budney in the comments, allow changes extending
over the pieces. The answer is precisely the conjugacy orbit under the
extendible boundary changes, including permutations. In particular the
choices at several tori of one piece must be simultaneously extendible.
Apply the group homomorphism φ to pass to classes, e.g. the mapping
class group. There is uniqueness if all extendible classes commute
with the pairing class, and finiteness iff the centralizer within the
extendible image has finite index.

Even with the same pieces at the same places there can be infinitely
many different gluings up to isotopy. The final clause makes this
explicit for a product block with a circle direction as specified
below. For example, take two copies of pants times a circle, gluing
all three boundary tori across the two blocks by interchanging the
boundary and fiber coordinates. The fiber slopes are transverse, the
usual graph-manifold JSJ example (see Martelli, An Introduction to
Geometric Topology, §11.5). For the pants use a disk with two holes,
one the open unit disk. Radial projection about zero restricts to the
identity on its boundary. Thus TwistData holds. The shears used below
are smooth for these choices. Their gluings are not even homotopic as
boundary maps. In the question the reconstructed manifolds are compared
up to homeomorphism, so the changes of marking are topological.
-/

namespace OMA.S_mo_492623

open Set Topology
open scoped unitInterval
noncomputable section
universe u

variable {B Y M : Type u} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M]

/-- B is the disjoint union of boundary tori, i its inclusion into
the cut space Y. The map to M identifies precisely paired points. -/
def Glues (i : B → Y) (p : B ≃ₜ B) (q : Y → M) : Prop :=
  IsQuotientMap q ∧ Function.Involutive p ∧ (∀ b, p b ≠ b) ∧
  ∀ x y, q x = q y ↔ x = y ∨ ∃ b, x = i b ∧ y = i (p b)

/-- Boundary changes induced by changes of the whole cut space. -/
def Extends (i : B → Y) (a : B ≃ₜ B) : Prop :=
  ∃ e : Y ≃ₜ Y, ∀ b, e (i b) = i (a b)

/-- Pairings which reconstruct M by a different marking of its cut
pieces. No restriction to a fixed permutation of pieces or tori. -/
def Markings (i : B → Y) (q : Y → M) : Set (B ≃ₜ B) :=
  {r | ∃ (e : Y ≃ₜ Y) (a : B ≃ₜ B), (∀ b, e (i b) = i (a b)) ∧
    Glues i r (q ∘ e.symm)}

/-- The image in a group of classes is a finite orbit precisely when
the inverse image of the centralizer has finite index. Use a finite
coset cover to state this without choosing representatives globally. -/
def FiniteCover {Γ : Type*} [Group Γ] (i : B → Y) (p : B ≃ₜ B)
    (φ : (B ≃ₜ B) →* Γ) : Prop :=
  ∃ s : Set (B ≃ₜ B), s.Finite ∧ (∀ a ∈ s, Extends i a) ∧
    ∀ a, Extends i a → ∃ c ∈ s, Commute ((φ c)⁻¹ * φ a) (φ p)

def pairedInclusion {D F W Z : Type u} (j : D → F) (l : W → Z) :
    ((D × Circle) ⊕ W) → ((F × Circle) ⊕ Z) := Sum.map (Prod.map j id) l

/-- The chosen product block is F × S¹. Its boundary is D × S¹.
The other pieces have boundary W. One boundary loop maps with degree
one under u, and the corresponding torus is paired outside the block. -/
def TwistData {D F W : Type u} [TopologicalSpace D] [TopologicalSpace F]
    [TopologicalSpace W] (j : D → F) (p : ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W)) :
    Prop :=
  ∃ (u : C(F, Circle)) (v : C(Circle, D)), (∀ z, u (j (v z)) = z) ∧
    ∀ z, ∃ w, p (.inl (v z, 1)) = .inr w

def Separated (p r : B ≃ₜ B) : Prop :=
  ¬ ∃ H : C(I × B, B), (∀ b, H (0, b) = p b) ∧ ∀ b, H (1, b) = r b

theorem main :
    (∀ (B Y M : Type u) [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M]
        (i : B → Y) (p : B ≃ₜ B) (q : Y → M),
      Function.Injective i → Glues i p q →
      (∀ (N : Type u) [TopologicalSpace N] (r : B ≃ₜ B) (t : Y → N),
        Glues i r t →
        ((∃ (f : M ≃ₜ N) (e : Y ≃ₜ Y) (a : B ≃ₜ B),
          (∀ b, e (i b) = i (a b)) ∧ ∀ y, f (q y) = t (e y)) ↔ r ∈ Markings i q)) ∧
      (∀ r, r ∈ Markings i q ↔ ∃ a : B ≃ₜ B, Extends i a ∧ r = a * p * a⁻¹) ∧
      (∀ (Γ : Type u) [Group Γ] (φ : (B ≃ₜ B) →* Γ),
        (φ '' Markings i q).Finite ↔ FiniteCover i p φ)) ∧
    (∀ (D F W Z M : Type u) [TopologicalSpace D] [TopologicalSpace F]
        [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace M]
        (j : C(D,F)) (l : W → Z)
        (p : ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W))
        (q : ((F × Circle) ⊕ Z) → M),
      Glues (pairedInclusion j l) p q → TwistData j p →
      ∃ r : ℕ → (((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W)),
        (∀ n, r n ∈ Markings (pairedInclusion j l) q) ∧
        ∀ n m, n ≠ m → Separated (r n) (r m)) := by
  sorry

end
end OMA.S_mo_492623

