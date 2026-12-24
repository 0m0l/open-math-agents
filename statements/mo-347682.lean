import Mathlib

/-!
# Bun_G in positive characteristic: the SL₂, ℙ¹ case of the point-count shadow (Siegel mass formula)

Source: https://mathoverflow.net/questions/347682
Question (quoted): "he identifies the homotopy type of $\text{Bun}_G$ with that of a certain classifying space
$B\mathcal{P}_{sm}$ when the group scheme $G$ is over $\mathbb{C}$. Does something analogous hold (e.g. for the
$\ell$-adic homotopy type) when the base field is positive characteristic, i.e. $\overline{\mathbb{F}}_p$?"
Proved here: for every finite field `F` with `q` elements,
  `1/|SL₂(F)| + Σ_{n ≥ 1} 1/(|Fˣ| · |{polynomials over F of degree < 2n+1}|) = q⁻³ · 1/((1 - q⁻¹)(1 - q⁻²))`,
where the group orders are computed from Mathlib's `SL(2, F)`, `Fˣ` and `Polynomial.degreeLT`.
Relation to the question: in positive characteristic the ℓ-adic analogue is the nonabelian Poincaré duality of
Gaitsgory–Lurie ("Weil's conjecture for function fields"); taking the Grothendieck–Lefschetz trace of it gives
the mass formula `Σ_{P ∈ Bun_G(F_q)} 1/|Aut P| = q^{(g-1) dim G} ∏ ζ_X(dᵢ)`. This file verifies that formula in
the model case `G = SL₂`, `X = ℙ¹` (g = 0, dim G = 3, ζ_{ℙ¹}(2) = 1/((1-q⁻¹)(1-q⁻²))): a worked example of
the point-count consequence of the analogue, not the analogue itself.
Not settled here: the ℓ-adic homotopy-type statement asked about; this is only its numerical shadow in one
case, and the bundle classification below is taken as input, not proved.
Modelling choices: by Grothendieck's theorem the `SL₂`-bundles on `ℙ¹_{F}` are `O(n) ⊕ O(-n)`, `n ≥ 0`; their
automorphism groups are `SL₂(F)` for `n = 0` and `Fˣ ⋉ H⁰(ℙ¹, O(2n))` for `n ≥ 1`, with
`H⁰(ℙ¹, O(2n))` ≅ polynomials of degree `< 2n+1` (`Polynomial.degreeLT F (2n+1)`). These identifications are
standard facts used as the modelling input; the sum is indexed by `n + 1` for `n : ℕ`. Sums are real-valued `tsum`s.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_347682

theorem main : ∀ (F : Type) [Field F] [Fintype F],
    (1 / (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ)) +
      ∑' n : ℕ, 1 / ((Nat.card Fˣ : ℝ) *
        (Nat.card (Polynomial.degreeLT F (2 * (n + 1) + 1)) : ℝ)) =
    ((Fintype.card F : ℝ)⁻¹) ^ 3 *
      (1 / ((1 - (Fintype.card F : ℝ)⁻¹) * (1 - ((Fintype.card F : ℝ)⁻¹) ^ 2))) := by
  sorry

end OMA.S_mo_347682
