import Mathlib

/-!
Source: https://mathoverflow.net/questions/337926

For a finite group G, which finite-dimensional complex representations are obtained by
first applying coevaluation and then evaluation for a finite semisimple Vec_G-module
category, with Vec a module via the forgetful tensor functor? Do all representations
arise? What happens when the associator of Vec_G is twisted by a nontrivial class
in H³(G, U(1))?

We use the simple-object skeleton of the module categories in the question. A
finite semisimple complex-linear category with n simples is equivalent to the
category of n-tuples of finite-dimensional vector spaces. The invertible simple
of Vec_G in degree g permutes the n simples. A natural isomorphism between two
such reindexing functors is specified by one nonzero scalar at each simple.
Consequently the action is specified by the permutation homomorphism and the
scalar comparisons from the product action to the composite action. Their unit equations and the
module pentagon are the fields of ModuleData. Conversely, these data define the
action by reindexing and scalar comparisons, extended by linearity and direct
sums from the homogeneous simples.

Coevaluation at ℂ is the sum indexed by the diagonal pairs of a simple and its
dual. Evaluation of each diagonal pair is its scalar line, and evaluation of each
off-diagonal pair is zero. In coordinates the composite is therefore Fin n → ℂ.
Equivalently these coordinates are the components of an endomorphism of the
identity functor. Transport at degree g reindexes them by g⁻¹ and conjugates each
component by the comparison for g followed by g⁻¹. The two scalar factors come
from the forward comparison and its inverse.

The answer in the untwisted case is exactly the representations with a basis
permuted by G. All representations arise precisely for the trivial group.
For a twisted associator, the same source and target Vec would require rank-one
module data. The theorem identifies that condition with the associator being a
coboundary in U(1). It also computes the diagonal action for a twisted module and
its oppositely twisted dual, where the twists cancel. This action is an ordinary
representation on the diagonal lines.
-/

namespace OMA.S_mo_337926

universe u

/-- The normalized unit-circle-valued associator of the homogeneous simples. -/
structure Associator (G : Type u) [Group G] where
  value : G → G → G → Circle
  one_left : ∀ h k, value 1 h k = 1
  one_middle : ∀ g k, value g 1 k = 1
  one_right : ∀ g h, value g h 1 = 1
  pentagon : ∀ g h k l,
    value h k l * value g (h * k) l * value g h k =
      value (g * h) k l * value g h (k * l)

noncomputable def untwisted (G : Type u) [Group G] : Associator G where
  value := fun _ _ _ => 1
  one_left := by simp
  one_middle := by simp
  one_right := by simp
  pentagon := by simp

/-- Skeletal action and module associativity on the simple objects. -/
structure ModuleData (G : Type u) [Group G] (ω : Associator G) (n : ℕ) where
  action : G →* Equiv.Perm (Fin n)
  compare : G → G → Fin n → ℂˣ
  one_left : ∀ h i, compare 1 h i = 1
  one_right : ∀ g i, compare g 1 i = 1
  pentagon : ∀ g h k i,
    compare g h (action k i) * compare (g * h) k i =
      Circle.toUnits (ω.value g h k) * (compare h k i * compare g (h * k) i)

/-- The composite on the diagonal lines, with transport by conjugation. -/
def diagonal {G : Type u} [Group G] {ω : Associator G} {n : ℕ}
    (M : ModuleData G ω n) (g : G) (f : Fin n → ℂ) (i : Fin n) : ℂ :=
  (↑((M.compare g g⁻¹ i)⁻¹) : ℂ) * f (M.action g⁻¹ i) * (M.compare g g⁻¹ i : ℂ)

def Realized {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ω : Associator G) (ρ : Representation ℂ G V) : Prop :=
  ∃ (n : ℕ) (M : ModuleData G ω n) (e : V ≃ₗ[ℂ] (Fin n → ℂ)),
    ∀ g v i, e (ρ g v) i = diagonal M g (e v) i

def PermutedBasis {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ V) (p : G →* Equiv.Perm (Fin n)),
    ∀ g i, ρ g (b i) = b (p g i)

/-- The normalized 2-cochain equation, with the sign convention of ModuleData. -/
def IsCoboundary {G : Type u} [Group G] (ω : Associator G) : Prop :=
  ∃ c : G → G → Circle,
    (∀ h, c 1 h = 1) ∧ (∀ g, c g 1 = 1) ∧
    ∀ g h k, c g h * c (g * h) k = ω.value g h k * (c h k * c g (h * k))

theorem main :
    ∀ (G : Type u) [Group G] [Finite G],
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Realized (untwisted G) ρ ↔ PermutedBasis ρ) ∧
    ((∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Realized (untwisted G) ρ) ↔ Subsingleton G) ∧
    (∀ ω : Associator G,
      (Nonempty (ModuleData G ω 1) ↔ IsCoboundary ω) ∧
      ∀ n (M : ModuleData G ω n) g f i, diagonal M g f i = f (M.action g⁻¹ i)) := by
  sorry

end OMA.S_mo_337926
