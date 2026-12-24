import Mathlib

/-!
# Algebras with symmetric Cartan matrix and finite global dimension

Source: https://mathoverflow.net/questions/366759

**Question.** Let `A` be a finite dimensional algebra whose Cartan matrix `C_A` is symmetric.
Question 2 of the post asks whether the dominant dimension and the Gorenstein dimension of `A` are
even whenever they are finite, and in particular: is this true when `A` additionally has finite
global dimension? (Question 1, whether symmetry of the Cartan matrix is a derived invariant, was
settled in the comments; Question 2 has no answer.)

For an algebra of finite global dimension the Gorenstein dimension equals the global dimension.
`main` states the positive answer to the finite global dimension case: if `A` has a symmetric
Cartan matrix and finite global dimension, then its global dimension is even and its dominant
dimension is not an odd natural number. A disproof is such an algebra with odd global dimension
or with odd finite dominant dimension.

Formalization.
* `A` is a finite dimensional algebra over a field `K`; modules are left modules.
* A primitive idempotent is a nonzero idempotent that is not a sum of two nonzero orthogonal
  idempotents; the indecomposable projective modules are the `A e` with `e` primitive.
  `cornerDim K e f` is the `K`-dimension of `e A f`, the image of `a ↦ e * (a * f)`, so
  `cornerDim K f e = dim Hom_A(A f, A e)`. `radCornerDim K e` is the dimension of `e J e` for the
  Jacobson radical `J`, so `cornerDim K e e - radCornerDim K e` is the dimension of the
  endomorphism ring of the simple top `S_e` of `A e`.
* `cartan K e f = dim (f A e) / dim End(S_f)` is the composition multiplicity `[A e : S_f]`, the
  Cartan matrix entry. The Cartan matrix is symmetric when `cartan K e f = cartan K f e` for all
  primitive idempotents `e` and `f`.
* Projective dimension is Mathlib's `HasProjectiveDimensionLE` in `ModuleCat A`. `GlDimLE A d`
  says that every finitely generated module has projective dimension at most `d`; the global
  dimension is even when `GlDimLE A (2n+1)` implies `GlDimLE A (2n)` for every `n`.
* `DomDimGE A n M` says that there is an exact sequence `0 → M → Q₀ → ⋯ → Q_{n-1}` with every
  `Qᵢ` projective and injective, built from cokernels one step at a time. Since the minimal
  injective coresolution is a direct summand of any injective coresolution, this holds for
  `M = A` exactly when the dominant dimension of `A` is at least `n`. The dominant dimension is
  not odd when `DomDimGE A (2n+1) A` implies `DomDimGE A (2n+2) A` for every `n`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_366759

open CategoryTheory

/-- A primitive idempotent: a nonzero idempotent that is not a sum of two nonzero orthogonal
idempotents. -/
def IsPrimitiveIdem {A : Type} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : A, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 → f + g = e →
      f = 0 ∨ g = 0

/-- The `K`-dimension of `e A f`. -/
noncomputable def cornerDim (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (e f : A) : ℕ :=
  Module.finrank K (LinearMap.range ((LinearMap.mulLeft K e).comp (LinearMap.mulRight K f)))

/-- The `K`-dimension of `e J e`, for `J` the Jacobson radical of `A`. -/
noncomputable def radCornerDim (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (e : A) : ℕ :=
  Module.finrank K (Submodule.map ((LinearMap.mulLeft K e).comp (LinearMap.mulRight K e))
    ((Ring.jacobson A).restrictScalars K))

/-- The Cartan matrix entry `[A e : S_f] = dim (f A e) / dim End(S_f)`. -/
noncomputable def cartan (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (e f : A) : ℚ :=
  (cornerDim K f e : ℚ) / ((cornerDim K f f : ℚ) - radCornerDim K f)

/-- The Cartan matrix of `A` is symmetric. -/
def CartanSymm (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∀ e f : A, IsPrimitiveIdem e → IsPrimitiveIdem f → cartan K e f = cartan K f e

/-- Every finitely generated left `A`-module has projective dimension at most `d`. -/
def GlDimLE (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
    HasProjectiveDimensionLE (ModuleCat.of A M) d

/-- There is an exact sequence `0 → M → Q₀ → ⋯ → Q_{n-1}` with all `Qᵢ` projective and
injective. -/
def DomDimGE (A : Type) [Ring A] : ℕ → ModuleCat.{0} A → Prop
  | 0, _ => True
  | n + 1, M => ∃ (Q : ModuleCat.{0} A) (f : M ⟶ Q), Module.Projective A Q ∧ Module.Injective A Q ∧
      Function.Injective f.hom ∧ DomDimGE A n (ModuleCat.of A (Q ⧸ LinearMap.range f.hom))

/-- A finite dimensional algebra with symmetric Cartan matrix and finite global dimension has even
global dimension and does not have odd dominant dimension. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      CartanSymm K A → (∃ d : ℕ, GlDimLE A d) →
        (∀ n : ℕ, GlDimLE A (2 * n + 1) → GlDimLE A (2 * n)) ∧
          ∀ n : ℕ, DomDimGE A (2 * n + 1) (ModuleCat.of A A) →
            DomDimGE A (2 * n + 2) (ModuleCat.of A A) := by
  sorry

end OMA.S_mo_366759
