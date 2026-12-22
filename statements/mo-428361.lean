import Mathlib

/-!
# A section topology for the noncommutative Gelfand transform

Source: https://mathoverflow.net/questions/428361 (Antoine Labelle)
Credit: @samuelkahessay

Use X = Â, B x = K(Hₓ) and π x the chosen irreducible representation.
The unital liminal case has compact T₁ dual, surjective evaluations and
the supremum norm. We use these data directly, allowing varying fibres.
Pointwise operations already respect the star algebra maps, so unique
representation of each continuous section gives the isometric isomorphism.

First, there is a canonical test for arbitrary X. Use the finest topology
making the elementary sections and the inclusions of the normed fibres
continuous. It works whenever any compatible topology works.

Second, for distinct maximal kernels we give necessary and sufficient conditions
for a realization with upper semicontinuous norm in which continuous A-valued
functions give continuous sections. They are upper semicontinuity of the
individual norm functions and stability under continuous scalar weights.
Indeed distinct maximal kernels allow an element taking values 0 and 1 at
any prescribed pair. The norm condition then forces X to be Hausdorff.
-/

open Set Topology

namespace OMA.S_mo_428361

variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)] (π : ∀ x, A →⋆ₐ[ℂ] B x)

def graphOf (s : ∀ x, B x) (x : X) : Σ x, B x := ⟨x, s x⟩

abbrev tests (F : Set (X → A)) : TopologicalSpace (Σ x, B x) where
  IsOpen U := (∀ x, IsOpen (Sigma.mk x ⁻¹' U)) ∧
    ∀ f ∈ F, IsOpen (graphOf (fun x => π x (f x)) ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter := by
    rintro U V ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨fun x => (h x).inter (k x), fun f hf => (h' f hf).inter (k' f hf)⟩
  isOpen_sUnion := by
    intro S h
    simp only [preimage_sUnion]
    exact ⟨fun x => isOpen_iUnion fun U => isOpen_iUnion fun hu => (h U hu).1 x,
      fun f hf => isOpen_iUnion fun U => isOpen_iUnion fun hu => (h U hu).2 f hf⟩

def realizes (τ : TopologicalSpace (Σ x, B x)) : Prop :=
  letI := τ
  Continuous (Sigma.fst : (Σ x, B x) → X) ∧ IsOpenMap (Sigma.fst : (Σ x, B x) → X) ∧
  (∀ x, IsInducing (Sigma.mk x : B x → Σ x, B x)) ∧
  ∀ s : ∀ x, B x, Continuous (graphOf s) ↔ ∃! a : A, ∀ x, π x a = s x

theorem main : ∀ {X A : Type*} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [CStarAlgebra A] {B : X → Type*} [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x), (∀ x, Function.Surjective (π x)) →
    (∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r)) →
    ((∃ τ, realizes π τ) ↔ realizes π (tests π (Set.range fun a : A => fun _ : X => a))) ∧
    ((∀ x, Nontrivial (B x)) →
      (∀ x y : X, x ≠ y → ∃ a : A, π x a = 0 ∧ π y a = 1) →
      ((∃ τ, realizes π τ ∧
        (∀ f : C(X, A), @Continuous X _ _ τ (graphOf (fun x => π x (f x)))) ∧
        ∀ r : ℝ, IsOpen[τ] {z : Σ x, B x | ‖z.2‖ < r}) ↔
       (∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) ∧
       ∀ (c : C(X, ℝ)) (a : A), ∃ b : A, ∀ x, π x b = c x • π x a)) := by
  sorry

end OMA.S_mo_428361
