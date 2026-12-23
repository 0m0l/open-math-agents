import Mathlib

/-!
# Local Artin L-factor and its dual under arithmetic vs geometric Frobenius (MathOverflow 356525, comment)

Source: https://mathoverflow.net/questions/356525 (question body, two displayed local
Artin L-function definitions, and the comment on the question:
"$L(s,\rho) = \operatorname{det}(I_n - \rho(\operatorname{Frob}_{K/F})q^{-s})^{-1}$ ...
$L(s,\rho) = \operatorname{det}(I_n - \rho(\operatorname{Frob}_{K/F})^{-1}q^{-s})^{-1}$. ...
The second display is also legitimate, of course: it is the dual of the Artin $L$-function.").

Conventions mapped to Mathlib:
- `G : Type` is a finite group (`[Group G] [Fintype G]`), modeling `Gal(K/F)` for an unramified
  finite extension `K/F` of `p`-adic fields.
- `ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ` is an `n`-dimensional complex representation.
- `g : G` plays the role of arithmetic Frobenius `Frob_{K/F}` (so `g⁻¹` is geometric Frobenius).
- `q : ℝ` with `1 < q` is the residue-field cardinality, and `s : ℂ` has `0 < s.re`.
- The contragredient (dual) representation acts on `Module.Dual ℂ (Fin n → ℂ)` via
  `g ↦ (Matrix.toLin' (ρ g⁻¹).val).dualMap`.
- We assert:
  1. Both `det(I_n - q^{-s} ρ(g))` and `det(I_n - q^{-s} ρ(g)⁻¹)` are nonzero (so the local
     L-factors are well-defined and finite for `Re(s) > 0`).
  2. The dual local Artin L-factor equals the geometric-Frobenius factor:
     `det(id - q^{-s} ρ*(g))⁻¹ = det(I_n - q^{-s} ρ(g)⁻¹)⁻¹`.
  3. Moreover, the geometric-Frobenius factor satisfies the conjugate-dual identity
     `det(I_n - q^{-s} ρ(g)⁻¹)⁻¹ = star (det(I_n - q^{-star s} ρ(g))⁻¹)` (in particular, for
     real `s > 0`, it is the complex conjugate of `L(s, ρ)`).

What is not formalized: the historical question of which sign/Frobenius convention Langlands
uses in his paper, or the local class field theory reciprocity map `σ ↦ ω` for one-dimensional
representations.

Credit: @yhay81
-/

namespace OMA.S_mo_356525

theorem main :
    ∀ (n : ℕ) (G : Type) [Group G] [Fintype G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G) (q : ℝ), 1 < q →
    ∀ (s : ℂ), 0 < s.re →
      let t : ℂ := (q : ℂ) ^ (-s)
      (1 - t • (ρ g).val).det ≠ 0 ∧
      (1 - t • ((ρ g)⁻¹).val).det ≠ 0 ∧
      (LinearMap.det (LinearMap.id - t • (Matrix.toLin' ((ρ g⁻¹).val)).dualMap))⁻¹ =
        ((1 - t • ((ρ g)⁻¹).val).det)⁻¹ ∧
      ((1 - t • ((ρ g)⁻¹).val).det)⁻¹ =
        star (((1 - ((q : ℂ) ^ (-star s)) • (ρ g).val).det)⁻¹) := by
  sorry

end OMA.S_mo_356525
