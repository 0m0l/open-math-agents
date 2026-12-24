import Mathlib

/-!
# sequences in non-abelian group cohomology

Source: https://mathoverflow.net/questions/317033
Credit: @pankajarm

What is stated: for `k = F_3`, `k_E = F_3((X))` and `G = Gal(k_E^sep / k_E)` (the case `n = 2`, `q = 3`
that the question names), there is a continuous homomorphism `φ : G → PGL_2(F_3)` that has no continuous
homomorphic lift `ψ : G → GL_2(F_3)`. Since `G` acts trivially on the three groups, 1-cocycles are exactly
continuous homomorphisms, and by the exactness of the sequence quoted in the question a class in
`H^1(G, PGL_2(k))` is sent to the neutral element by `Δ` exactly when it comes from `H^1(G, GL_2(k))`,
that is, when the homomorphism lifts. So the class of `φ` has `Δ(φ) ≠ 0` in `H^2(G, k^×) ≅ Z/2`, and
`Δ` is surjective for `n = 2`, `q = 3`: the answer to the last sentence of the question is yes in the
example it names.
Reading choices: `k_E` is `LaurentSeries (ZMod 3)`; `G` is the automorphism group of Mathlib's
`SeparableClosure` over `k_E` with its Krull topology; `PGL_2(F_3)` is Mathlib's quotient of `GL_2` by
its centre, and `mk` is the quotient map. The target groups are finite and discrete, so continuity of a
homomorphism is stated as: its kernel is an open subgroup. `H^2` and `Δ` themselves are not formalised;
the statement is the equivalent lifting form described above.
Asks left out: the image of `Δ` for general `n` and `q`, and surjectivity for other pairs with `n = q - 1`.
-/

namespace OMA.S_mo_317033

/-- The local field `k_E = F_3((X))`. -/
abbrev kE : Type := LaurentSeries (ZMod 3)

/-- The absolute Galois group `Gal(k_E^sep / k_E)`; it carries the Krull topology. -/
abbrev G : Type := SeparableClosure kE ≃ₐ[kE] SeparableClosure kE

theorem main : ∃ φ : G →* Matrix.ProjGenLinGroup (Fin 2) (ZMod 3),
    IsOpen (φ.ker : Set G) ∧
    ¬ ∃ ψ : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        IsOpen (ψ.ker : Set G) ∧ ∀ g : G, Matrix.ProjGenLinGroup.mk (ψ g) = φ g := by sorry

end OMA.S_mo_317033
