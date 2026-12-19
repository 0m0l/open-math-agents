import Mathlib

/-!
# Involutivity of recoupling with equal outside representation labels
Source: https://mathoverflow.net/questions/499881
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Ian Gershon Teixeira asks whether this recoupling squares to the identity.
Reassociation and the mirror give two maps from the left to the right bracketing.
Comparing them exchanges the outer factors and induces an involution on every
multiplicity space, including all irreducible unitary representations of compact
groups. The second clause asks whether independently normalized numerical
Clebsch–Gordan bases always yield the same conclusion. It exhibits a contrary
multiplicity-one example among the characters of the compact group U(1).
Here F a b denotes fusion of characters a,b into a+b. Since their spaces are
one-dimensional, norm one on the elementary unit tensor is unitarity.
-/

namespace OMA.S_mo_499881

open scoped TensorProduct
section Outer
variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

abbrev LeftSpace (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :=
  (A ⊗[ℂ] B) ⊗[ℂ] A
abbrev RightSpace (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :=
  A ⊗[ℂ] (B ⊗[ℂ] A)

noncomputable def reassoc : LeftSpace A B ≃ₗ[ℂ] RightSpace A B := TensorProduct.assoc ℂ A B A

/-- The symmetry-compatible identification reverses both legs of a fusion tree. -/
noncomputable def mirror : LeftSpace A B ≃ₗ[ℂ] RightSpace A B :=
  (TensorProduct.comm ℂ (A ⊗[ℂ] B) A).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ A) (TensorProduct.comm ℂ A B))

noncomputable def exchange : LeftSpace A B ≃ₗ[ℂ] LeftSpace A B := reassoc.trans mirror.symm

/-- The ordinary left multiplicity space of the indicated group representation. -/
abbrev Multiplicity {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M) :=
  σ.IntertwiningMap ((ρ.tprod τ).tprod ρ)

end Outer

theorem main :
    (∀ (Γ A B M : Type*) [Group Γ] [AddCommGroup A] [Module ℂ A]
      [AddCommGroup B] [Module ℂ B] [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M)
      (h : Multiplicity ρ τ σ), ∃ t : Multiplicity ρ τ σ,
        (∀ m, t m = exchange (h m)) ∧ (∀ m, exchange (t m) = h m)) ∧
    (∃ F : ℕ → ℕ → ((ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ),
      (∀ a b, ‖F a b ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))‖ = 1) ∧
      (∀ a b (z : Circle) (x y : ℂ),
        F a b (((z : ℂ)^a*x) ⊗ₜ[ℂ] ((z : ℂ)^b*y)) =
          (z : ℂ)^(a+b) * F a b (x ⊗ₜ[ℂ] y)) ∧
      (∃ i j : ℕ,
        let one := (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
        let l := F (i+j) i (F i j one ⊗ₜ[ℂ] 1)
        let r := F i (j+i) (1 ⊗ₜ[ℂ] F j i one)
        (l/r)^2 ≠ 1)) := by
  sorry

end OMA.S_mo_499881
