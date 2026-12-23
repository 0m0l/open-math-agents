import Mathlib

/-!
# A finitely presented L(G) does not force G to be finitely presented
Source: https://mathoverflow.net/questions/165280

The asker takes a finitely generated group `G` and the graded Lie algebra
`L(G) = ⊕_{n ≥ 1} (γ_n G / γ_{n+1} G) ⊗ ℚ` of its lower central series, and asks when finite
presentability of `L(G)` implies that `G` is finitely presented.

Claim proved here: the implication fails in general, already for 2-generated metabelian
groups. There is a finitely generated group `G` with abelian commutator subgroup such that
every quotient `γ_n G / γ_{n+1} G` with `n ≥ 2` is a torsion group, but `G` is not finitely
presented. For such a `G` the rational Lie algebra `L(G)` is `(G / [G, G]) ⊗ ℚ` placed in
degree one with zero bracket: a finite-dimensional abelian Lie algebra, which is finitely
presented. So no hypothesis on `L(G)` alone can give finite presentability of `G`; a useful
criterion has to involve more of the structure of `G`.

The witness is the lamplighter group `ℤ/2 ≀ ℤ = ⟨a, t | a², [a, tᵏ a t⁻ᵏ] (k ≥ 1)⟩`, which is
not finitely presented by a classical theorem of G. Baumslag (1961).

Indexing: in Mathlib `(⊤ : Subgroup G).lowerCentralSeries n` is `γ_{n+1} G`, so the last
clause says that `γ_{n+1} G / γ_{n+2} G` is a torsion group for every `n ≥ 1`.
-/

namespace OMA.S_mo_165280

theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ ¬ Group.IsFinitelyPresented G ∧
    (∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries n,
      ∃ k : ℕ, 0 < k ∧ g ^ k ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  sorry

end OMA.S_mo_165280
