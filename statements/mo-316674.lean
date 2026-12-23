import Mathlib

/-!
# A one-parameter family of pairwise non-isomorphic 2-dimensional uniserial modules for C_p^2

Source: https://mathoverflow.net/questions/316674 (uniserial modules for group algebras),
comment (score 3) on the question: "any finite group with quotient C_p^2 has infinitely many
non-isomorphic 2-dimensional uniserial kG-modules (for k infinite of characteristic p). Indeed
one can assume G = C_p^2 ...".

Stated here is the case G = C_p^2, written additively as `ZMod p × ZMod p`, with an explicit
family: for a field k of characteristic p and λ ∈ k, ρ_λ(a, b) is the matrix
[[1, a + λ b], [0, 1]] (a, b mapped to k by `ZMod.castHom`). The statement says
1. each ρ_λ is a representation: ρ_λ(g + h) = ρ_λ(g) ρ_λ(h) and ρ_λ(0) = 1;
2. the module k^2 given by ρ_λ is uniserial: every line ⟨w⟩ (w ≠ 0) invariant under all ρ_λ(g)
   is the line of the first basis vector (w 1 = 0), so 0 ⊂ ⟨e_0⟩ ⊂ k^2 is the only composition
   series;
3. for λ ≠ μ the modules are not isomorphic: an invertible P with P ρ_λ(g) = ρ_μ(g) P for all g
   forces λ = μ.
For infinite k this gives infinitely many pairwise non-isomorphic such modules (one for each λ).

Credit: @yhay81

Not stated: groups with a quotient C_p^2 in general, and the question itself.
-/

namespace OMA.S_mo_316674

/-- ρ_λ(a, b) = [[1, a + λ b], [0, 1]]. -/
noncomputable def rho (p : ℕ) (k : Type) [Field k] [CharP k p] (l : k) (g : ZMod p × ZMod p) :
    Matrix (Fin 2) (Fin 2) k :=
  !![1, ZMod.castHom (dvd_refl p) k g.1 + l * ZMod.castHom (dvd_refl p) k g.2; 0, 1]

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      (∀ (l : k) (g h : ZMod p × ZMod p), rho p k l (g + h) = rho p k l g * rho p k l h) ∧
      (∀ l : k, rho p k l 0 = 1) ∧
      (∀ (l : k) (w : Fin 2 → k), w ≠ 0 →
        (∀ g, ∃ c : k, (rho p k l g).mulVec w = c • w) → w 1 = 0) ∧
      (∀ (l m : k) (P : Matrix (Fin 2) (Fin 2) k), IsUnit P.det →
        (∀ g, P * rho p k l g = rho p k m g * P) → l = m) := by
  sorry

end OMA.S_mo_316674
