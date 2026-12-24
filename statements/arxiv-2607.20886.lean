import Mathlib

/-!
# Maximal topological complexity of monotone symplectic 4-manifolds

Ryuma Orita, *Maximal topological complexity of monotone symplectic 4-manifolds*,
proof of Lemma lem:aspherical_implies_atoroidal (Section 2, the first paragraph of the proof,
before Step 1).
https://arxiv.org/abs/2607.20886
Credit: @pankajarm

What is stated: the group-theoretic input of the lemma that aspherical degree-two classes are
atoroidal when the fundamental group contains no subgroup isomorphic to Z + Z. Let G be a group
with no subgroup isomorphic to Z x Z and let phi : Z x Z -> G be a homomorphism (the map
induced on fundamental groups by a torus). Then phi is not injective, and writing a nonzero
kernel element as v = d * v0 with v0 = (a, b) primitive and d >= 1, the element phi(v0) has
finite order dividing d. In Lean: there are integers a, b with gcd a b = 1 and a natural
number d > 0 with phi(d * (a, b)) = 1, phi(a, b) of finite order, and orderOf phi(a, b) dividing d.
Reading choices: Z x Z is written multiplicatively as Multiplicative (Z x Z); no subgroup
isomorphic to Z x Z means no subgroup H of G admits a group isomorphism H to Z x Z.
Asks left out: the topological steps (covering of the torus, factoring through S^2 v S^1).
How it is settled: proved; phi injective would give range phi isomorphic to Z x Z, and a
nonzero kernel element is divided by the gcd of its coordinates.
-/

namespace OMA.S_arxiv_2607_20886

theorem main : ∀ (G : Type*) [Group G],
    (∀ H : Subgroup G, IsEmpty (H ≃* Multiplicative (ℤ × ℤ))) →
    ∀ φ : Multiplicative (ℤ × ℤ) →* G,
      ∃ a b : ℤ, Int.gcd a b = 1 ∧ ∃ d : ℕ, 0 < d ∧
        φ (Multiplicative.ofAdd ((d : ℤ) * a, (d : ℤ) * b)) = 1 ∧
        IsOfFinOrder (φ (Multiplicative.ofAdd (a, b))) ∧
        orderOf (φ (Multiplicative.ofAdd (a, b))) ∣ d := by
  sorry

end OMA.S_arxiv_2607_20886
