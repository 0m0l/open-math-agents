import Mathlib

/-!
# Computing characters of α-projective representations

Source: https://mathoverflow.net/questions/238715
Credit: @Paul

The question asks how to obtain the irreducible characters with a specified factor set α,
using ordinary characters of a central extension. For a finite group G and a cocycle
α with values in a finite cyclic subgroup A of the complex units, the ordinary character
table of the cocycle extension suffices. Retain exactly the rows on which every
central a ∈ A has character value a times the character degree. The entries of those
rows on the section of G are exactly the desired projective characters.

Formalization notes:
* The cocycle law uses the trivial action of G on A, as required by the scalar
  projective multiplication rule. The extension has elements (a,g) and product
  (a,g)(b,h) = (abα(g,h),gh). This works even for an unnormalized cocycle, with
  identity (α(1,1)⁻¹,1), central embedding a ↦ (aα(1,1)⁻¹,1), and section g ↦ (1,g).
* The general linear group is expressed as the units of the endomorphism ring.
  A nonzero finite-dimensional complex space V is fixed on both sides. Irreducibility
  means that the only common invariant subspaces are zero and V.
* The character is the trace function. The right side uses just the ordinary
  character values at the central subgroup, the identity and the section.
  The equivalence supplies the mathematical extraction step for the proposed
  character table computation.
-/

namespace OMA.S_mo_238715

variable {G : Type*} [Group G] {A : Subgroup ℂˣ}

/-- The multiplicative cocycle law for a central extension. -/
def IsCocycle (α : G → G → A) : Prop :=
  ∀ g h k, α g h * α (g * h) k = α h k * α g (h * k)

/-- The underlying pairs of the extension, indexed by the cocycle. -/
structure Extension (α : G → G → A) where
  coefficient : A
  base : G

/-- The cocycle extension on A × G. -/
instance extensionGroup (α : G → G → A) [Fact (IsCocycle α)] : Group (Extension α) := by
  letI : Mul (Extension α) :=
    ⟨fun x y => ⟨x.coefficient * y.coefficient * α x.base y.base, x.base * y.base⟩⟩
  letI : One (Extension α) := ⟨⟨(α 1 1)⁻¹, 1⟩⟩
  letI : Inv (Extension α) :=
    ⟨fun x => ⟨(α 1 1)⁻¹ * (x.coefficient * α x.base⁻¹ x.base)⁻¹, x.base⁻¹⟩⟩
  have hα : IsCocycle α := Fact.out
  have hleft (g : G) : α 1 g = α 1 1 := by
    have h := hα 1 1 g
    simp only [one_mul] at h
    exact (mul_right_cancel h).symm
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · rintro ⟨a, g⟩ ⟨b, h⟩ ⟨c, k⟩
    change (⟨a * b * α g h * c * α (g * h) k, (g * h) * k⟩ : Extension α) =
      ⟨a * (b * c * α h k) * α g (h * k), g * (h * k)⟩
    refine congrArg₂ (Extension.mk (α := α)) ?_ (mul_assoc g h k)
    calc
      _ = (a * b * c) * (α g h * α (g * h) k) := by ac_rfl
      _ = (a * b * c) * (α h k * α g (h * k)) := by rw [hα]
      _ = _ := by ac_rfl
  · rintro ⟨a, g⟩
    change (⟨(α 1 1)⁻¹ * a * α 1 g, 1 * g⟩ : Extension α) = ⟨a, g⟩
    rw [hleft g, one_mul, mul_comm (α 1 1)⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨a, g⟩
    change (⟨(α 1 1)⁻¹ * (a * α g⁻¹ g)⁻¹ * a * α g⁻¹ g, g⁻¹ * g⟩ : Extension α) =
      ⟨(α 1 1)⁻¹, 1⟩
    rw [inv_mul_cancel g, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

/-- The copy of A in the kernel of the projection to G. -/
def central (α : G → G → A) (a : A) : Extension α :=
  ⟨a * (α 1 1)⁻¹, 1⟩

/-- The section recording the chosen factor set. -/
def representative (α : G → G → A) (g : G) : Extension α :=
  ⟨1, g⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The scalar linear automorphism associated with a complex unit. -/
def scalar (a : A) : (Module.End ℂ V)ˣ :=
  Units.map ((algebraMap ℂ (Module.End ℂ V)).toMonoidHom) a.val

/-- All common invariant subspaces of the given linear automorphisms are trivial. -/
def IsIrreducibleRepresentation {X : Type*} (ρ : X → (Module.End ℂ V)ˣ) : Prop :=
  ∀ W : Submodule ℂ V, (∀ x v, v ∈ W → (ρ x).val v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (A : Subgroup ℂˣ) [Finite A] [IsCyclic A]
      (α : G → G → A) (hα : IsCocycle α)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (χ : G → ℂ),
    letI : Fact (IsCocycle α) := ⟨hα⟩
    (∃ ρ : G → (Module.End ℂ V)ˣ,
      (∀ g h, ρ g * ρ h = scalar (α g h) * ρ (g * h)) ∧
      IsIrreducibleRepresentation ρ ∧
      ∀ g, LinearMap.trace ℂ V (ρ g).val = χ g) ↔
    (∃ R : Extension α →* (Module.End ℂ V)ˣ,
      IsIrreducibleRepresentation R ∧
      (∀ a : A, LinearMap.trace ℂ V (R (central α a)).val =
        (a.val : ℂ) * LinearMap.trace ℂ V (R 1).val) ∧
      ∀ g, LinearMap.trace ℂ V (R (representative α g)).val = χ g) := by
  sorry

end OMA.S_mo_238715
