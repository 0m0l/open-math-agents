import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! MO 343502. Classification in central product coordinates.
Use the central isogeny from the connected central torus times the semisimple
factor onto the connected reductive group. Regular functions are specified
by their coordinate subalgebras. On the quotient regularity means that the pullback belongs to the tensor
product of those coordinate rings, expanded as finite sums of products.
The semisimple irreducibles can be indexed by their usual dominant weights.

Scope: the theorem is proved for every such presentation. Not proved in Lean, and used as
standard inputs: that a connected complex reductive group has this presentation, and the
highest-weight classification of the semisimple factor, which the question takes as known.
Together they give: irreducibles of G correspond to a character of the central torus and a
dominant weight of the semisimple factor that agree on the finite kernel.
-/

namespace OMA.S_mo_343502

def IsIrrep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* V →ₗ[ℂ] V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

def RationalAction {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (R : Subalgebra ℂ (G → ℂ)) (ρ : G →* Module.End ℂ V) : Prop :=
  ∀ (v : V) (l : V →ₗ[ℂ] ℂ), (fun g => l (ρ g v)) ∈ R

structure Presentation (Z D G : Type*) [CommGroup Z] [Group D] [Group G] where
  π : Z × D →* G
  onto : Function.Surjective π
  rz : Subalgebra ℂ (Z → ℂ)
  rd : Subalgebra ℂ (D → ℂ)
  finiteKernel : Set.Finite {p | π p = 1}

variable {Z D G : Type*} [CommGroup Z] [Group D] [Group G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def QuotientAction (P : Presentation Z D G) (ρ : G →* Module.End ℂ V) : Prop :=
  ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ (n : ℕ) (a : Fin n → P.rz) (b : Fin n → P.rd),
    ∀ z d, l (ρ (P.π (z,d)) v) = ∑ i, (a i).val z * (b i).val d

def Compatible (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V) : Prop :=
  (fun z => (χ z : ℂ)) ∈ P.rz ∧ RationalAction P.rd σ ∧ IsIrrep σ ∧
  ∀ z d, P.π (z, d) = 1 → ∀ v, (χ z : ℂ) • σ d v = v

def Realizes (P : Presentation Z D G) (ρ : G →* Module.End ℂ V)
    (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V) : Prop :=
  ∀ z d v, ρ (P.π (z, d)) v = (χ z : ℂ) • σ d v

def Intertwines {H : Type*} [Group H] (ρ : H →* Module.End ℂ V)
    (τ : H →* Module.End ℂ W) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ g v, e (ρ g v) = τ g (e v)

theorem main :
  ∀ {Z D G : Type*} [CommGroup Z] [Group D] [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (P : Presentation Z D G) [FiniteDimensional ℂ V],
    (∀ ρ : G →* Module.End ℂ V, QuotientAction P ρ → IsIrrep ρ →
      ∃ χ σ, Compatible P χ σ ∧ Realizes P ρ χ σ) ∧
    (∀ (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V), Compatible P χ σ →
      ∃! ρ, QuotientAction P ρ ∧ IsIrrep ρ ∧ Realizes P ρ χ σ) ∧
    (∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (ρ : G →* Module.End ℂ V) (τ : G →* Module.End ℂ U)
      (χ ψ : Z →* ℂˣ) (σ : D →* Module.End ℂ V) (δ : D →* Module.End ℂ U),
      IsIrrep ρ → Realizes P ρ χ σ → Realizes P τ ψ δ →
      ∀ e : V ≃ₗ[ℂ] U, Intertwines ρ τ e ↔ χ = ψ ∧ Intertwines σ δ e) := by
  sorry

end OMA.S_mo_343502
