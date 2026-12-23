import Mathlib

/-!
# MathOverflow 362291: Can the cohomology group $H^1(H, E[p])$ be trivial for all subgroups $H$ of $Gal(K(E[p])/K) \simeq GL_2(\mathbb Z/p)$?

Source: https://mathoverflow.net/questions/362291
Credit: @YevhenDiachenko0

For an odd prime `p`, a number field `K` and an elliptic curve `E/K` with
`G = Gal(K(E[p])/K) = GL_2(Z/p)`, the question asks whether `H^1(H, E[p])` can be trivial for all
subgroups `H` of `G`. Conventions:
* When `G` is all of `GL_2(Z/p)`, a choice of basis identifies the `G`-module `E[p]` with the
  natural module `(Z/p)^2` of column vectors (`g` acts by `Matrix.mulVec`), so the question only
  depends on `p`; the statement asks for an odd prime `p` for which the vanishing holds.
* `H^1(H, M) = 0` is stated in the classical way: every crossed homomorphism (1-cocycle)
  `f : H → M`, `f (g h) = f g + g • f h`, is principal, i.e. of the form `g ↦ g • v - v`.
-/

namespace OMA.S_mo_362291

theorem main : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    ∀ H : Subgroup (GL (Fin 2) (ZMod p)),
      ∀ f : H → (Fin 2 → ZMod p),
        (∀ g h : H, f (g * h) =
          f g + Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) (f h)) →
        ∃ v : Fin 2 → ZMod p, ∀ g : H,
          f g = Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) v - v := by
  sorry

end OMA.S_mo_362291
