import Mathlib
/-!
# Extension of morphism in local fields of positive characterisic
Source: https://mathoverflow.net/questions/403451
Credit: @Aryan-Poonacha
The question asks: can θ be extended continuously to Ω_P, the topological
closure of an algebraic closure of K_P, such that θ is a morphism of fields
in the algebraic closure and θ(x) = x^q for every x in it?
There are no further asks. When read on 2026-11-29 UTC the question had
no accepted answer. The answer and proof here are this submission's own.

Here q is the cardinality of k. The norm on the dense rational function field induces its P-adic topology:
P has norm strictly below one and every polynomial prime to P has norm one.
The source identifies the given extension of substitution Q(T) ↦ Q(T^q)
on K with the q-th power map.
The algebraic closure L carries the extended norm, and Ω_P is its completion.
-/
namespace OMA.S_mo_403451

theorem main : ∀
    (k : Type*) [Field k] [Fintype k]
    (P : Polynomial k) (hP : Irreducible P)
    (K : Type*) [NormedField K] [CompleteSpace K]
    (j : RatFunc k →+* K) (hdense : DenseRange (fun x : RatFunc k => j x))
    (hsmall : ‖j (algebraMap (Polynomial k) (RatFunc k) P)‖ < 1)
    (hunit : ∀ a : Polynomial k, (¬ P ∣ a) →
      ‖j (algebraMap (Polynomial k) (RatFunc k) a)‖ = 1)
    (L : Type*) [NormedField L] [Algebra K L] [IsAlgClosure K L]
    (hext : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖)
    (θ : K →+* K) (hθ : ∀ x : K, θ x = x ^ Fintype.card k),
    let ι : L → UniformSpace.Completion L := fun z => (z : UniformSpace.Completion L)
    ∃ g : UniformSpace.Completion L → UniformSpace.Completion L,
      Continuous g ∧
      (∀ x : K, g (ι (algebraMap K L x)) = ι (algebraMap K L (θ x))) ∧
      ∃ s : L →+* L, (∀ z : L, s z = z ^ Fintype.card k) ∧
        ∀ z : L, g (ι z) = ι (s z) := by
  sorry

end OMA.S_mo_403451
