import Mathlib

/-!
# The relativistic p-adic sunscreen conjecture

Source: https://arxiv.org/abs/2604.01245 (Sean Howe, 2026), Section 1.2,
"Conjecture (The relativistic p-adic sunscreen conjecture for BC(1/2))":

  Let `F(x,y) ∈ ℂ_p[[x,y]]` be a power series with constant term `0` and non-vanishing gradient
  (i.e. `F(x,y) = 0 + a x + b y + …` with `(a,b) ≠ (0,0)`). Then, in any disk
  `D = {(x,y) ∈ ℂ_p², |x| ≤ δ, |y| ≤ δ}` where `F` converges, the set
  `{(x,y) ∈ BC(1/2) ∩ D | F(x,y) = 0}` is a profinite set of cardinality `2^ℕ`.

Credit: @SirMacke

## Formalization notes

* `ℂ_p` is Mathlib's `ℂ_[p]`.
* `BC(1/2) ⊆ ℂ_p²`. The source gives it as `{(θ(b), θ(φ(b))) : b ∈ B_crys^{+, φ² = p}}`. Mathlib has
  no `B_crys^+`, so we use the standard explicit description of this Banach–Colmez space (the
  period map of the universal cover of the height-2 Lubin–Tate formal group with logarithm
  `∑ X^{p^{2n}}/p^n`, which is the quasi-logarithm description recalled in the source):
  every `b ∈ B_crys^{+, φ² = p}` is uniquely `b = ∑_{k ∈ ℤ} p^{-k} [x^{p^{2k}}]` with `x` in the
  maximal ideal `𝔪_{ℂ_p^♭}` of the tilt. (Indeed `φ²(b) = p b`.)
  Then `θ(b) = ∑_{k ∈ ℤ} p^{-k} (x^{p^{2k}})^♯` and `θ(φ(b)) = ∑_{k ∈ ℤ} p^{-k} (x^{p^{2k+1}})^♯`.
* `𝔪_{ℂ_p^♭}` is modelled multiplicatively as `lim_{t ↦ t^p} 𝔪_{ℂ_p}`, i.e. sequences
  `(x_j)_{j ≥ 0}` in `ℂ_p` with `x_{j+1}^p = x_j` and `|x_0| < 1`. Here `x_j = (x^{p^{-j}})^♯` and
  `(x^{p^m})^♯ = x_0^{p^m}`. Splitting the sums over `k ∈ ℤ` into `k ≥ 0` and `k < 0` gives
  `θ(b) = ∑_{k≥0} p^{-k} x_0^{p^{2k}} + ∑_{k≥1} p^k x_{2k}` and
  `θ(φ b) = ∑_{k≥0} p^{-k} x_0^{p^{2k+1}} + ∑_{k≥1} p^k x_{2k-1}`. All four series converge.
* "`F` converges on `D`" is read as: the series of `F` converges (is summable) at every point
  of `D`. `F(x,y)` is the sum of that series. We take `δ > 0` (`D` is a disk).
* "profinite set of cardinality `2^ℕ`": the set, with the subspace topology of `ℂ_p²`, is
  compact and totally disconnected (it is Hausdorff automatically) and has cardinality
  `𝔠 = 2^ℵ₀`.
-/

namespace OMA.S_arxiv_2604_01245

/-- The maximal ideal of the tilt `ℂ_p^♭`, as compatible systems of `p`-power roots
`(x_j)_{j ≥ 0}` in `ℂ_p` (`x_{j+1}^p = x_j`) with `|x_0| < 1`. -/
def tiltMaxIdeal (p : ℕ) [Fact p.Prime] : Set (ℕ → ℂ_[p]) :=
  {x | (∀ j, x (j + 1) ^ p = x j) ∧ ‖x 0‖ < 1}

/-- `θ(b)` for `b = ∑_{k ∈ ℤ} p^{-k} [x^{p^{2k}}] ∈ B_crys^{+, φ² = p}`. -/
noncomputable def thetaB (p : ℕ) [Fact p.Prime] (x : ℕ → ℂ_[p]) : ℂ_[p] :=
  (∑' k : ℕ, ((p : ℂ_[p])⁻¹) ^ k * x 0 ^ (p ^ (2 * k))) +
    ∑' k : ℕ, (p : ℂ_[p]) ^ (k + 1) * x (2 * (k + 1))

/-- `θ(φ(b))` for `b = ∑_{k ∈ ℤ} p^{-k} [x^{p^{2k}}] ∈ B_crys^{+, φ² = p}`. -/
noncomputable def thetaPhiB (p : ℕ) [Fact p.Prime] (x : ℕ → ℂ_[p]) : ℂ_[p] :=
  (∑' k : ℕ, ((p : ℂ_[p])⁻¹) ^ k * x 0 ^ (p ^ (2 * k + 1))) +
    ∑' k : ℕ, (p : ℂ_[p]) ^ (k + 1) * x (2 * k + 1)

/-- The Banach–Colmez space `BC(1/2)`, embedded in `ℂ_p²` by `b ↦ (θ(b), θ(φ(b)))`. -/
def BCHalf (p : ℕ) [Fact p.Prime] : Set (ℂ_[p] × ℂ_[p]) :=
  (fun x => (thetaB p x, thetaPhiB p x)) '' tiltMaxIdeal p

/-- The terms of the power series `F` at the point `z = (x, y)`. -/
noncomputable def terms (p : ℕ) [Fact p.Prime] (F : MvPowerSeries (Fin 2) ℂ_[p])
    (z : ℂ_[p] × ℂ_[p]) : (Fin 2 →₀ ℕ) → ℂ_[p] :=
  fun m => MvPowerSeries.coeff m F * z.1 ^ m 0 * z.2 ^ m 1

/-- The value `F(x, y)` of a power series at a point where it converges. -/
noncomputable def evalAt (p : ℕ) [Fact p.Prime] (F : MvPowerSeries (Fin 2) ℂ_[p])
    (z : ℂ_[p] × ℂ_[p]) : ℂ_[p] :=
  ∑' m, terms p F z m

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : MvPowerSeries (Fin 2) ℂ_[p]) (δ : ℝ),
      MvPowerSeries.constantCoeff F = 0 →
      (MvPowerSeries.coeff (Finsupp.single 0 1) F ≠ 0 ∨
        MvPowerSeries.coeff (Finsupp.single 1 1) F ≠ 0) →
      0 < δ →
      (∀ z : ℂ_[p] × ℂ_[p], ‖z.1‖ ≤ δ → ‖z.2‖ ≤ δ → Summable (terms p F z)) →
      let S : Set (ℂ_[p] × ℂ_[p]) :=
        {z | z ∈ BCHalf p ∧ ‖z.1‖ ≤ δ ∧ ‖z.2‖ ≤ δ ∧ evalAt p F z = 0}
      IsCompact S ∧ IsTotallyDisconnected S ∧ Cardinal.mk S = Cardinal.continuum := by
  sorry

end OMA.S_arxiv_2604_01245
