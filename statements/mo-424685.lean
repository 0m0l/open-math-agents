import Mathlib
/-! # Faithfulness of parabolic induction
https://mathoverflow.net/questions/424685

We use the more general locally profinite group formulation: open subgroups form a basis at one. P acts through its continuous Levi projection. Smooth induced functions are left P-equivariant and fixed by right translation by some open subgroup.
-/
namespace OMA.S_mo_424685
variable {G L : Type*} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]
variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
def Ind (P : Subgroup G) (q : P →* L) (ρ : Representation R L V) (f : G → V) : Prop :=
  (∀ (p : P) x, f (p.val * x) = ρ (q p) (f x)) ∧ ∃ K : OpenSubgroup G, ∀ x (k : K), f (x * k.val) = f x

theorem main : ∀ {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L],
  (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : OpenSubgroup G, (K : Set G) ⊆ U) →
  ∀ (P : Subgroup G) (q : P →* L), Continuous q → ∀ {R V W : Type*} [Field R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (ρ : Representation R L V) (σ : Representation R L W),
  (∀ v : V, IsOpen {l : L | ρ l v = v}) → (∀ w : W, IsOpen {l : L | σ l w = w}) →
  ∀ a b : V →ₗ[R] W, (∀ l v, a (ρ l v) = σ l (a v)) → (∀ l v, b (ρ l v) = σ l (b v)) →
  (∀ f : G → V, Ind P q ρ f → a ∘ f = b ∘ f) → a = b := by sorry
end OMA.S_mo_424685
