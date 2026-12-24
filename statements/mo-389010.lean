import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.Basic

/-!
Source: https://mathoverflow.net/questions/389010
Credit: @Kay0k1

The one-orbit projective example X = point and U = Ga in characteristic
zero, in the nilpotent endomorphism model of rational representations.
The trivial object generates by extensions: the kernel filtration starts
at zero, exhausts V and has trivial successive actions. Maps from the
trivial line are parametrized by ker N via evaluation at one.

Extensions of the trivial line by V in a vector-space splitting have
operator (v,a) ↦ (N v + a w,0). We prove nilpotence and classify these
extensions under all linear intertwiners fixing the subobject and
quotient: the parameter is precisely w modulo the image of N. In
particular this computes degree-one maps from the generator, not just
the degree-zero centralizer. The equivalence with algebraic group
representations, higher Ext and nontrivial flag varieties are not asserted.
-/

namespace OMA.S_mo_389010

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def block (N : Module.End K V) (w : V) : Module.End K (V × K) :=
  ((N.comp (LinearMap.fst K V K)) +
    ((LinearMap.id : K →ₗ[K] K).smulRight w).comp (LinearMap.snd K V K)).prod 0

def Equivalent (N : Module.End K V) (w u : V) : Prop :=
  ∃ T : Module.End K (V × K),
    (∀ v, T (v,0) = (v,0)) ∧ (∀ x, (T x).2 = x.2) ∧
    ∀ x, T (block N w x) = block N u (T x)

theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (N : Module.End K V) (n : ℕ), N ^ n = 0 →
      (LinearMap.ker (N ^ 0) = ⊥ ∧ LinearMap.ker (N ^ n) = ⊤ ∧
        ∀ i : ℕ, LinearMap.ker (N ^ i) ≤ LinearMap.ker (N ^ (i+1)) ∧
          ∀ v ∈ LinearMap.ker (N ^ (i+1)), N v ∈ LinearMap.ker (N ^ i)) ∧
      Function.Bijective (fun f : {f : K →ₗ[K] V // ∀ a, N (f a) = 0} =>
        (⟨f.val 1, f.property 1⟩ : LinearMap.ker N)) ∧
      (∀ w, block N w ^ (n+1) = 0) ∧
      ∀ w u, Equivalent N w u ↔ w - u ∈ LinearMap.range N := by
  sorry

end OMA.S_mo_389010
