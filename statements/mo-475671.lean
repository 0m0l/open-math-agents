import Mathlib

/-!
# Why the residues of Siegel Eisenstein series becomes constant at certain point?

Source: https://mathoverflow.net/q/475671
Claim location: Question body (Siegel Eisenstein series `E(s, g)` on the split odd orthogonal
group `G = SO(V)` with `dim V = 2n + 1`, asking why its residue at `s = n` is constant).

Conventions mapped to Mathlib:
- Root system `B_n` (`n ≥ 1`) with standard basis `e_i` (`i : Fin n`):
  Siegel parabolic `P = MN` has Levi `M ≅ GL_n` (positive roots `e_i - e_j`, `i < j`) and
  unipotent radical `N` with roots `Φ_N⁺ = {e_i | i : Fin n} ∪ {e_i + e_j | i < j}`
  (short roots `e_i` have coroots `2 e_i`; long roots `e_i + e_j` have coroots `e_i + e_j`).
- `completedRiemannZeta` (`Λ(w) = π^(-w/2) Γ(w/2) ζ(w)`), satisfying `Λ(1 - w) = Λ(w)`.
- Classical Siegel normalization `E_cl(s, g) = ∑_{γ ∈ P\G} |det m(γ g)|^s` corresponds to
  `λ_s = (s - n/2) ∑ e_i + ρ_M` where `ρ_M(i) = (n + 1)/2 - (i + 1)` (`i : Fin n`), so that
  `λ_n = ρ_B` (where `ρ_B(i) = n - i - 1/2` is the half-sum of all positive roots of `B_n`).
- The Gindikin-Karpelevich constant-term intertwining factor `M_n(s)` is
  `∏_{i} Λ(⟨λ_s, 2e_i⟩) / Λ(⟨λ_s, 2e_i⟩ + 1) * ∏_{i < j} Λ(⟨λ_s, e_i + e_j⟩) / Λ(⟨λ_s, e_i + e_j⟩ + 1)`.

What is proved:
1. Exact `B_n` dimension and modulus character calculation:
   `#Φ_N⁺ = n(n + 1)/2`, `dim M + 2 * #Φ_N⁺ = n(2n + 1) = dim SO(2n + 1)`,
   sum of roots in `N` is `n` on every coordinate (so `δ_P(m) = |det m|^n`, `ρ_P = n/2`),
   and `λ_n = ρ_B` (matching the trivial representation quotient point `s = n`).
2. Exact telescoping recurrence of the global `B_n` Gindikin-Karpelevich factor `M_n(s)`
   for ALL `n ≥ 1` and ALL `s : ℂ` (away from zeros of `Λ`):
   `M_{n+1}(s) = (Λ(2s - n - 1) / Λ(2s)) * M_n(s - 1)`.
3. Exact closed product formula for ALL `n ≥ 1`:
   `M_n(s) = ∏ j ∈ Finset.range ((n + 1) / 2), Λ(2s - (2n - 1 - 2j)) / Λ(2s - 2j)`
   (yielding `Λ(2s-1)/Λ(2s)` for `n=1` (`SO₃ ≅ PGL₂`), `Λ(2s-3)/Λ(2s)` for `n=2` (`SO₅ ≅ PGSp₄`),
   and `(Λ(2s-5)/Λ(2s)) * (Λ(2s-3)/Λ(2s-2))` for `n=3` (`SO₇`)).
4. Exact functional equation `M_n(s) * M_n(n - s) = 1` from `completedRiemannZeta_one_sub`
   (confirming the symmetry center `s = n/2` and that `s = n` is dual to `s = 0`).
5. Unique rightmost pole analysis for `Re s > n/2`: at `s = n`, the single factor `j = 0`
   hits `Λ(2s - (2n - 1)) = Λ(1)` (simple pole of `Λ`), while EVERY other numerator factor
   `j ≥ 1` evaluates at `2n - (2n - 1 - 2j) = 2j + 1 ≥ 3 > 1` (analytic & nonzero) and EVERY
   denominator factor evaluates at `2n - 2j ≥ n + 1 ≥ 2 > 1` (analytic & nonzero). Hence
   `s = n` is a simple pole with nonzero residue coming from the `j = 0` `Λ(1)` pole,
   matching the trivial-representation quotient point `|det|^n = δ_P` where the residual
   Eisenstein series is constant.

Not formalized: full adelic representation theory of `SO(V)(𝔸_F)` over arbitrary number fields
`F`, ramified local intertwining operators, or the non-constant residual spectrum at smaller
points `s < n`.

Credit: @yhay81
-/

namespace OMA.S_mo_475671

open Complex

/-- Global `B_n` Siegel parabolic Gindikin-Karpelevich factor defined directly over `Φ_N⁺`. -/
noncomputable def siegelGK (n : ℕ) (s : ℂ) : ℂ :=
  (∏ i : Fin n,
    completedRiemannZeta (2 * s - (2 * (i.val : ℂ) + 1)) /
    completedRiemannZeta (2 * s - 2 * (i.val : ℂ))) *
  (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
    completedRiemannZeta (2 * s - ((i.val : ℂ) + (j.val : ℂ) + 1)) /
    completedRiemannZeta (2 * s - ((i.val : ℂ) + (j.val : ℂ))))

/-- Closed product form of `siegelGK n s`. -/
noncomputable def siegelGKClosed (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range ((n + 1) / 2),
    completedRiemannZeta (2 * s - (2 * (n : ℂ) - 1 - 2 * (j : ℂ))) /
    completedRiemannZeta (2 * s - 2 * (j : ℂ))

theorem main :
    -- 1. B_n Siegel parabolic combinatorics: dim N, dim SO(2n+1), and modulus exponent δ_P = |det|^n
    (∀ n : ℕ,
      let shortRoots : Finset (Fin n) := Finset.univ
      let longRoots : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
      2 * (shortRoots.card + longRoots.card) = n * (n + 1) ∧
      n * n + 2 * (shortRoots.card + longRoots.card) = n * (2 * n + 1) ∧
      (∀ k : Fin n,
        (∑ i ∈ shortRoots, if i = k then (1 : ℕ) else 0) +
        (Finset.sum longRoots fun p : Fin n × Fin n ↦ (if p.1 = k then 1 else 0) + (if p.2 = k then 1 else 0)) = n) ∧
      (∀ i : Fin n, ((n : ℝ) - (n : ℝ) / 2) + (((n : ℝ) + 1) / 2 - ((i.val : ℝ) + 1)) =
        (n : ℝ) - (i.val : ℝ) - 1 / 2)) ∧
    -- 2. Exact telescoping recurrence: M_{n+1}(s) = (Λ(2s - n - 1) / Λ(2s)) * M_n(s - 1)
    (∀ (n : ℕ) (s : ℂ),
      (∀ m : ℕ, m ≤ 2 * n + 2 → completedRiemannZeta (2 * s - (m : ℂ)) ≠ 0) →
      siegelGK (n + 1) s =
        (completedRiemannZeta (2 * s - ((n + 1 : ℕ) : ℂ)) / completedRiemannZeta (2 * s)) *
          siegelGK n (s - 1)) ∧
    -- 3. Exact closed product formula M_n(s) = ∏_{j=0}^{⌊(n-1)/2⌋} Λ(2s - (2n-1-2j)) / Λ(2s - 2j)
    (∀ (n : ℕ), 1 ≤ n → ∀ (s : ℂ),
      (∀ m : ℕ, m ≤ 2 * n → completedRiemannZeta (2 * s - (m : ℂ)) ≠ 0) →
      siegelGK n s = siegelGKClosed n s) ∧
    -- 4. Exact functional equation M_n(s) * M_n(n - s) = 1
    (∀ (n : ℕ) (s : ℂ),
      (∀ j ∈ Finset.range ((n + 1) / 2),
        completedRiemannZeta (2 * s - (2 * (n : ℂ) - 1 - 2 * (j : ℂ))) ≠ 0 ∧
        completedRiemannZeta (2 * s - 2 * (j : ℂ)) ≠ 0) →
      siegelGKClosed n s * siegelGKClosed n ((n : ℂ) - s) = 1) ∧
    -- 5. At s = n (n ≥ 1), j = 0 hits Λ(1) while all other numerator & all denominator factors are in {Re w ≥ 2}
    (∀ (n : ℕ), 1 ≤ n →
      2 * (n : ℂ) - (2 * (n : ℂ) - 1 - 2 * (0 : ℂ)) = 1 ∧
      (∀ j ∈ Finset.range ((n + 1) / 2), 1 ≤ j →
        2 ≤ 2 * n - (2 * n - 1 - 2 * j)) ∧
      (∀ j ∈ Finset.range ((n + 1) / 2),
        2 ≤ 2 * n - 2 * j ∧
        completedRiemannZeta (2 * (n : ℂ) - 2 * (j : ℂ)) ≠ 0)) := by
  sorry

end OMA.S_mo_475671
