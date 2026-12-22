import Mathlib

/-!
# A reflexive Jacobson radical and finitistic dimension at most one

Source: https://mathoverflow.net/questions/347062

**Question.** Let `A` be an Artin algebra with Jacobson radical `J`. A module `M` is reflexive
when the evaluation map `M → M**`, `m ↦ (h ↦ h(m))`, is an isomorphism, where
`M* = Hom_A(M, A)` and `M** = Hom_A(M*, A)`. The algebra `A` has global dimension at most one
if and only if `J` is projective, and for Nakayama algebras `J` is reflexive if and only if the
finitistic dimension of `A` is at most one. Does `J` reflexive imply that the finitistic
dimension of `A` is at most one?

The only answer notes that the converse fails (for `K[x,y]/(x², y², xy)` the finitistic dimension
is `0` while `J` is not reflexive) and that no example with `J` reflexive and finitistic dimension
larger than one is known. `main` states that the implication holds; a disproof is an Artin
algebra whose radical is reflexive and which has a finitely generated module of finite projective
dimension at least two.

Formalization.
* An Artin algebra is an `R`-algebra `A`, finitely generated as an `R`-module, over a commutative
  artinian ring `R`.
* Modules are left modules. `J = Ring.jacobson A`, the intersection of the maximal left ideals, is
  the two-sided Jacobson radical, viewed as a left `A`-module. The dual `M →ₗ[A] A` of a left
  module is a right `A`-module, that is a left `Aᵐᵒᵖ`-module, and its dual
  `(M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ` is `M**`. `evalDual A M m` is `h ↦ h(m)`, and `M` is reflexive when
  `evalDual A M` is bijective (it is additive and `A`-linear, so this means it is an isomorphism).
  The right-module version of the question is the left-module version for `Aᵐᵒᵖ`, which is again
  an Artin algebra, so quantifying over all Artin algebras makes the side irrelevant.
* Projective dimension is Mathlib's `HasProjectiveDimensionLE` in `ModuleCat A` (vanishing of
  `Ext` in high degrees). The finitistic dimension is at most `d` when every finitely generated
  module of finite projective dimension has projective dimension at most `d`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_347062

open CategoryTheory

/-- The evaluation map `M → M**`, sending `m` to `h ↦ h(m)`, where `M* = Hom_A(M, A)` is a right
`A`-module (a left `Aᵐᵒᵖ`-module) and `M** = Hom_{Aᵐᵒᵖ}(M*, Aᵐᵒᵖ)`. -/
def evalDual (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] (m : M) :
    (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun h := MulOpposite.op (h m)
  map_add' f g := by simp
  map_smul' a f := by
    simp [MulOpposite.op_mul]

/-- A left `A`-module is reflexive when the evaluation map `M → M**` is bijective. -/
def IsReflexive (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Function.Bijective (evalDual A M)

/-- The finitistic dimension of `A` is at most `d`: every finitely generated left `A`-module of
finite projective dimension has projective dimension at most `d`. -/
def FinDimLE (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
    (∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of A M) n) →
      HasProjectiveDimensionLE (ModuleCat.of A M) d

/-- If the Jacobson radical of an Artin algebra is reflexive, then its finitistic dimension is
at most one. -/
theorem main :
    ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
      IsReflexive A (Ring.jacobson A) → FinDimLE A 1 := by
  sorry

end OMA.S_mo_347062
