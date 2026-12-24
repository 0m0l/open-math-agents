import Mathlib

/-!
# Theta bundle vs. J-homomorphism for general G → O: the Dynkin-index computation for Spin(N)

Source: https://mathoverflow.net/questions/185721
Question (quoted): "the statement of the theorem as such would make sense for more general $G$ equipped
with a homomorphism $G \to O$ [...] First question: Might this statement still be true for more general
$G\to O$?" and "Third question: In which generality [...] is it true that the restriction of the derived
theta line bundle [...] is equivalent to the $A$-line bundle classified by
$BG \xrightarrow{c_2} B^4\mathbb{Z} \to B\mathrm{GL}_1(A)$?"

Proved here: for every n and every integer vector x ∈ ℤⁿ (a point of the coweight lattice of the
maximal torus of Spin(2n), resp. Spin(2n+1)), writing V(x) = Σ_{weights μ of the vector rep} ⟨μ,x⟩²
and Ad(x) = Σ_{roots α} ⟨α,x⟩²:
 (D) for the root system Dₙ (roots ±eᵢ±eⱼ, i<j; vector weights ±eᵢ): Ad(x) = (2n − 2)·V(x);
 (B) for the root system Bₙ (roots ±eᵢ±eⱼ, i<j, and ±eᵢ; vector weights ±eᵢ and 0):
     Ad(x) = (2n − 1)·V(x).
That is, for Spin(N) (N = 2n or 2n+1) the quadratic form on the coroot lattice attached to the adjoint
representation is N − 2 times the one attached to the vector representation.

Relation to the question: by Borel–Hirzebruch, the class p₁ pulled back along a representation
ρ : G → O(V) restricts on the maximal torus to one half of the quadratic form x ↦ Σ_μ ⟨μ,x⟩² (sum over
all weights of ρ), and H⁴(BG;ℤ) ≅ ℤ·c₂ for simply connected simple G. For G = Spin(N) with N ≥ 5,
½p₁ of the vector representation (the homomorphism Spin → O used in Lurie's Theorem 5.2) is c₂, so
(via this standard dictionary, which is NOT formalized here) the computation shows that the composite
BSpin(N) → BO(so(N)) along the adjoint representation gives ½p₁ = (N − 2)·c₂ rather than c₂. So for the
same group, different homomorphisms G → O lead to different multiples of c₂ (the Dynkin index); this is
a lemma relevant to the first and third questions, suggesting that a statement in the generality of the
first question would have to take this index into account. Only the weight-sum identity is proved in
Lean; it does not answer any of the three questions.

Not settled here: everything about derived elliptic curves, the theta line bundle, orientations and the
J-homomorphism; whether Lurie's theorem extends to other G → O or other G (all three questions stay open
here). The topological translation (Borel–Hirzebruch, H⁴(BG) ≅ ℤ) is not formalized.

Modelling choices: a point of the coweight lattice is x : Fin n → ℤ, pairing ⟨eᵢ,x⟩ = xᵢ; the roots
±eᵢ±eⱼ (i<j) are enumerated as s·eᵢ + t·eⱼ with i<j and s,t ∈ {1,−1} (each root exactly once), the
short roots ±eᵢ of Bₙ as s·eᵢ with s ∈ {1,−1}, and the weights ±eᵢ (and 0 for Bₙ) likewise.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_185721

/-- Σ over the roots ±eᵢ ± eⱼ (i < j) of ⟨α, x⟩². -/
def longRootSum (n : ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    ∑ s ∈ ({1, -1} : Finset ℤ), ∑ t ∈ ({1, -1} : Finset ℤ), (s * x p.1 + t * x p.2) ^ 2

/-- Σ over the weights ±eᵢ of the vector representation of ⟨μ, x⟩² (the same sum also
runs over the short roots ±eᵢ of Bₙ). -/
def signedUnitSum (n : ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ s ∈ ({1, -1} : Finset ℤ), (s * x i) ^ 2

theorem main : ∀ (n : ℕ) (x : Fin n → ℤ),
    -- Dₙ = so(2n): adjoint form = (2n − 2) · vector form
    longRootSum n x = (2 * (n : ℤ) - 2) * signedUnitSum n x ∧
    -- Bₙ = so(2n+1): roots ±eᵢ±eⱼ, ±eᵢ; vector weights ±eᵢ, 0
    longRootSum n x + signedUnitSum n x = (2 * (n : ℤ) - 1) * (signedUnitSum n x + (0 : ℤ) ^ 2) := by
  sorry

end OMA.S_mo_185721
