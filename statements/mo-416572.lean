import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Periodicity of graded Clifford restriction cokernels over finite fields

Source: https://mathoverflow.net/questions/416572
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The negative Clifford generators square to minus the identity and anticommute.
An idempotent projects onto the even part of a graded module, and each
generator switches the two parts. The presentation uses short exact
sequence relations, so the Grothendieck group is free on graded simple
modules even in characteristic two. Restriction drops the final generator.
The sequence starts with the cokernel for one Clifford generator.
-/

namespace OMA.S_mo_416572

/-- A finite-dimensional graded representation of the indicated Clifford algebra. -/
structure GradedModule (F : Type) [Field F] (n : ℕ) where
  dim : ℕ
  even : Module.End F (Fin dim → F)
  generator : Fin n → Module.End F (Fin dim → F)
  projection : even * even = even
  switches : ∀ i, even * generator i + generator i * even = generator i
  squares : ∀ i, generator i * generator i = -1
  anticommutes : ∀ i j, i ≠ j → generator i * generator j + generator j * generator i = 0

/-- Intertwining both the Clifford generators and the grading. -/
def Intertwines {F : Type} [Field F] {n : ℕ} (X Y : GradedModule F n)
    (f : (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F)) : Prop :=
  f.comp X.even = Y.even.comp f ∧
  ∀ i, f.comp (X.generator i) = (Y.generator i).comp f

/-- Restriction along the standard inclusion of the first n generators. -/
def restrict {F : Type} [Field F] {n : ℕ} (X : GradedModule F (n + 1)) :
    GradedModule F n where
  dim := X.dim
  even := X.even
  generator := X.generator ∘ Fin.castSucc
  projection := X.projection
  switches i := X.switches i.castSucc
  squares i := X.squares i.castSucc
  anticommutes i j h := X.anticommutes i.castSucc j.castSucc
    (fun h' => h (Fin.castSucc_injective _ h'))

/-- The restriction cokernel via an additive presentation on finite-dimensional modules. -/
noncomputable def restrictionCokernel (F : Type) [Field F] (n : ℕ) : Type :=
  let basis : GradedModule F n → (GradedModule F n →₀ ℤ) := fun X => Finsupp.single X 1
  (GradedModule F n →₀ ℤ) ⧸ Submodule.span ℤ
    ({r | ∃ (X Y Z : GradedModule F n)
        (f : (Fin X.dim → F) →ₗ[F] (Fin Y.dim → F))
        (g : (Fin Y.dim → F) →ₗ[F] (Fin Z.dim → F)),
        Intertwines X Y f ∧ Intertwines Y Z g ∧
          Function.Injective f ∧ Function.Surjective g ∧
          LinearMap.range f = LinearMap.ker g ∧ r = basis Y - basis X - basis Z} ∪
      Set.range (fun X : GradedModule F (n + 1) => basis (restrict X)))

noncomputable instance (F : Type) [Field F] (n : ℕ) :
    AddCommGroup (restrictionCokernel F n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _ : Type))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], ∃ period : ℕ, 0 < period ∧
      ∀ n : ℕ, 1 ≤ n → Nonempty
        (restrictionCokernel (ZMod p) (n + period) ≃+ restrictionCokernel (ZMod p) n) := by
  sorry

end OMA.S_mo_416572
