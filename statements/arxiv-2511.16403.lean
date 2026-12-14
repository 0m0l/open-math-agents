import Mathlib

/-!
# A Frobenius group with elementary abelian kernel and complement of prime order

Source: https://arxiv.org/abs/2511.16403, Lemma 1.1.5 (Lucas Alland, Andrei Fridman and
Thomas Michael Keller, "Realizing Gruenberg-Kegel graphs of T-solvable groups with structurally
simplified extensions of T")

For distinct primes p and q there are an elementary abelian q-group Q and an action of the
cyclic group C_p on Q by automorphisms such that the semidirect product of Q by C_p is a
Frobenius group.

Modelling notes. The cyclic group C_p is `Multiplicative (ZMod p)`, and an action by
automorphisms is a homomorphism `φ` from it to `MulAut Q`. Elementary abelian q-group means a
finite commutative group in which every element satisfies x ^ q = 1. Frobenius is meant as in
the paper, with kernel Q and complement C_p: the copy `H` of C_p inside the semidirect product
`Q ⋊[φ] C_p` is a Frobenius complement, that is, a nontrivial proper subgroup that meets each of
its conjugates by an element outside `H` trivially. (So Q is nontrivial, and Q is then the
Frobenius kernel, as it has index p and meets every conjugate of `H` trivially.) This is the
auxiliary lemma itself, a proved result of the paper; the main theorems of the paper on prime
graphs of T-solvable groups are not what is stated here.
-/

namespace OMA.S_arxiv_2511_16403

/-- `H` is a Frobenius complement in `G`: a nontrivial proper subgroup such that for every `g`
outside `H` the intersection of `H` with its conjugate by `g` is trivial. A group having such a
subgroup is a Frobenius group. -/
def IsFrobeniusComplement {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ g : G, g ∉ H → ∀ h ∈ H, g * h * g⁻¹ ∈ H → h = 1

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∃ (Q : Type) (_ : CommGroup Q) (_ : Finite Q) (φ : Multiplicative (ZMod p) →* MulAut Q),
      (∀ x : Q, x ^ q = 1) ∧
      IsFrobeniusComplement
        (SemidirectProduct.inr :
          Multiplicative (ZMod p) →* Q ⋊[φ] Multiplicative (ZMod p)).range := by
  sorry

end OMA.S_arxiv_2511_16403
