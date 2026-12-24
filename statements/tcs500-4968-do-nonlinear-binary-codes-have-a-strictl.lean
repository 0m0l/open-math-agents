import Mathlib

/-!
# Do nonlinear binary codes have a strictly better asymptotic rate?

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Reference: TCS500 (TCS-4968),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupD/Codes.lean#L21
Credit: @sbkoth

For `0 ≤ d ≤ n`, let `A₂(n, d)` be the largest size of a nonempty binary code
`C ⊆ 𝔽₂ⁿ` whose distinct codewords have Hamming distance at least `d`, and let
`A₂^{lin}(n, d)` be the corresponding maximum over linear subspaces of `𝔽₂ⁿ`.
For `δ ∈ (0, 1/2)`, define the asymptotic rates
`R₂(δ) = limsup_{n → ∞} (1/n) log₂ A₂(n, ⌊δn⌋)` and
`R₂^{lin}(δ) = limsup_{n → ∞} (1/n) log₂ A₂^{lin}(n, ⌊δn⌋)`.

Open problem: does there exist `δ ∈ (0, 1/2)` such that `R₂(δ) > R₂^{lin}(δ)`?
(A proof of either `main` or its negation resolves the problem.)

Note: the sequences inside `Filter.limsup` lie in `[0, 1]` for all `n ≥ 1`, because
`{0}` and `⊥` give `1 ≤ A₂Lin n d ≤ A₂ n d ≤ 2ⁿ`, so `Filter.limsup` in `ℝ` coincides
with the standard extended-real `limsup`.
-/

namespace OMA.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl

/-- `A₂(n, d)`: maximum cardinality of a nonempty binary code in `𝔽₂ⁿ` with minimum Hamming
distance at least `d`. -/
noncomputable def A2 (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Fin n → ZMod 2),
    C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ C.card = k}

/-- `A₂^{lin}(n, d)`: maximum cardinality of a linear subspace of `𝔽₂ⁿ` with minimum Hamming
distance at least `d`. -/
noncomputable def A2Lin (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → d ≤ hammingDist x y) ∧ Nat.card L = k}

/-- Asymptotic rate of general binary codes at relative distance `δ`. -/
noncomputable def R2 (δ : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ => Real.logb 2 (A2 n ⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop

/-- Asymptotic rate of linear binary codes at relative distance `δ`. -/
noncomputable def R2Lin (δ : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ => Real.logb 2 (A2Lin n ⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop

/-- Does there exist a fixed relative distance `δ ∈ (0, 1/2)` such that nonlinear binary codes
achieve a strictly larger asymptotic rate than linear binary codes? (A proof of either this
statement or its negation resolves the problem.) -/
theorem main :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ R2Lin δ < R2 δ := by
  sorry

end OMA.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl
