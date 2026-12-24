import Mathlib

/-!
# SO(3) Quantum Integers, Admissible Colorings, and Barrett's Fourier Transform for the Yokota Invariant

Source: https://arxiv.org/abs/2002.01904 (Giulio Belletti, "An upper bound conjecture for the
Yokota invariant", Section 2.1 definitions of quantum integers, `I_r`, `r`-admissible triples and
`6`-tuples, `Θ(a, b, c)`, `6j`-symbol summation indices; and Section 4 Hopf-link matrix `H(i, j)`,
total quantum dimension `N`, Barrett's Fourier transform `ℱ_r`, and the dual upper bound mechanism
of Propositions `prop:fourier` and `prop:dual`).

Conventions and faithful note:
- Throughout, `r ≥ 3` is an odd natural number, `q = exp(2πi/r)`, and `I_r = {0, 2, ..., r - 3}`
  is the set of even natural numbers less than `r - 1` (equivalently at most `r - 2`).
- Note on a sign typo in Section 2.1 of the source: the paper prints `Δ_n = (-1)^{n+1} [n+1]`,
  whereas Section 4 gives `H(i, j) = (-1)^{i+j} [(i+1)(j+1)]`, so `H(n, 0) = (-1)^n [n+1]` (in
  particular `Δ_0 = 1` for the empty/0-colored loop rather than `-1`). We use the consistent
  standard sign `Δ_n = (-1)^n [n+1] = H(n, 0)` (note `Δ_n² = [n+1]²` is unchanged).
- The statement formalizes the full analytic and algebraic core:
  1. Quantum integers `[n] = (q^n - q^{-n}) / (q - q^{-1}) = sin(2πn/r) / sin(2π/r)`,
     periodicity/antisymmetry `[r - n] = -[n]`, `[r] = 0`, `[1] = 1`, and nonvanishing on
     `1 ≤ n ≤ r - 1`.
  2. Total quantum dimension identity `∑_{i ∈ I_r} Δ_i² = N := r / (4 sin²(2π/r)) > 0`.
  3. Symmetry, normalization, and orthogonality of the Hopf-link matrix:
     `H(i, j) = H(j, i)`, `H(i, 0) = Δ_i`, and `∑_{k ∈ I_r} H(i, k) H(k, j) = N δ_{i,j}`
     for all `i, j ∈ I_r`.
  4. Multi-edge Barrett Fourier transform `ℱ_r` on any finite edge set `Fin m`:
     involution `ℱ_r(ℱ_r f)(c) = N^m f(c)` for `c ∈ I_r^m`, Plancherel identity
     `∑_{c ∈ I_r^m} (ℱ_r f(c))² = N^m ∑_{c ∈ I_r^m} (f(c))²`, and the exact `L²`/`L∞`
     dual upper bound: if `g = N^{-g₀} ℱ_r f` and `|g(c')| ≤ M` on `I_r^m`, then
     `(f(c))² ≤ N^{2g₀ - m} |I_r|^m M²` for every `c ∈ I_r^m`.
  5. Well-definedness of `Θ(a, b, c)` and the `6j`-symbol summation range for every
     `r`-admissible triple and `6`-tuple: nonvanishing of all quantum factorial denominators
     and of `Θ(a, b, c)`, nonemptiness `max T_i ≤ min Q_j`, and `0 ≤ z - T_i, Q_j - z ≤ r - 2`
     throughout `max T_i ≤ z ≤ min Q_j`.

Not stated:
- Diagrammatic topological invariance of the Kauffman bracket and Yokota invariant under
  isotopy, Whitehead moves, and handleslides, as well as hyperbolic volume estimates.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2002_01904

/-- The `SO(3)` color set `I_r` of even natural numbers at most `r - 2`. -/
def colorSet (r : ℕ) : Finset ℕ :=
  (Finset.range (r - 1)).filter Even

/-- The primitive `r`-th root of unity `q = exp(2πi/r)`. -/
noncomputable def qRoot (r : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ))

/-- The complex quantum integer `[n]_q = (q^n - q^{-n}) / (q - q^{-1})`. -/
noncomputable def qIntC (r n : ℕ) : ℂ :=
  let q := qRoot r
  (q ^ n - q ^ (-(n : ℤ))) / (q - q⁻¹)

/-- The real quantum integer `[n] = sin(2πn/r) / sin(2π/r)`. -/
noncomputable def qInt (r n : ℕ) : ℝ :=
  Real.sin (2 * Real.pi * (n : ℝ) / (r : ℝ)) / Real.sin (2 * Real.pi / (r : ℝ))

/-- The quantum factorial `[n]! = ∏_{i=1}^n [i]`. -/
noncomputable def qFact (r n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, qInt r i

/-- The quantum weight `Δ_n = (-1)^n [n+1] = H(n, 0)`. -/
noncomputable def qDelta (r n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * qInt r (n + 1)

/-- The Hopf-link Kauffman bracket entry `H(i, j) = (-1)^{i+j} [(i+1)(j+1)]`. -/
noncomputable def hopfMat (r i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + j) * qInt r ((i + 1) * (j + 1))

/-- The total quantum dimension `N = r / (4 sin²(2π/r))`. -/
noncomputable def totalDim (r : ℕ) : ℝ :=
  (r : ℝ) / (4 * Real.sin (2 * Real.pi / (r : ℝ)) ^ 2)

/-- The `r`-admissibility condition for a triple `(a, b, c)`. -/
def isAdmissibleTriple (r a b c : ℕ) : Prop :=
  a ∈ colorSet r ∧ b ∈ colorSet r ∧ c ∈ colorSet r ∧
  Even (a + b + c) ∧ a + b + c ≤ 2 * r - 4 ∧
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-- The `r`-admissibility condition for a tetrahedral `6`-tuple `(n₁, …, n₆)`. -/
def isAdmissibleSix (r n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) : Prop :=
  isAdmissibleTriple r n₁ n₂ n₃ ∧
  isAdmissibleTriple r n₁ n₅ n₆ ∧
  isAdmissibleTriple r n₂ n₄ n₆ ∧
  isAdmissibleTriple r n₃ n₄ n₅

/-- The theta graph invariant `Θ(a, b, c)`. -/
noncomputable def qTheta (r a b c : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((a + b + c) / 2) * qFact r ((a + b + c) / 2 + 1) /
    (qFact r ((a + b - c) / 2) * qFact r ((a - b + c) / 2) * qFact r ((b + c - a) / 2))

/-- The finite colorings `I_r^m` of `m` edges. -/
def colorings (r m : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m => colorSet r

/-- Barrett's multi-edge Fourier transform `ℱ_r`. -/
noncomputable def barrettFourier (r m : ℕ) (f : (Fin m → ℕ) → ℝ) (c' : Fin m → ℕ) : ℝ :=
  ∑ c ∈ colorings r m, f c * ∏ e : Fin m, hopfMat r (c e) (c' e)

/-- Quantum integer identities, Hopf-link orthogonality, Barrett Fourier inversion/Plancherel/bound,
    and admissibility well-definedness for the `SO(3)` Yokota invariant at odd `r ≥ 3`. -/
theorem main :
    ∀ r : ℕ, Odd r → 3 ≤ r →
      -- (1) Root of unity, quantum integer identities, and positivity of N
      qRoot r ≠ 1 ∧
      qRoot r ^ r = 1 ∧
      Real.sin (2 * Real.pi / (r : ℝ)) ≠ 0 ∧
      0 < totalDim r ∧
      (∀ n : ℕ, qIntC r n = (qInt r n : ℂ)) ∧
      qInt r 1 = 1 ∧
      qInt r r = 0 ∧
      (∀ n : ℕ, n ≤ r → qInt r (r - n) = -qInt r n) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ r - 1 → qInt r n ≠ 0) ∧
      -- (2) Total quantum dimension N = ∑_{i ∈ I_r} Δ_i²
      (∑ i ∈ colorSet r, qDelta r i ^ 2 = totalDim r) ∧
      -- (3) Hopf-link matrix symmetry, normalization, and orthogonality H² = N · I
      (∀ i j : ℕ, hopfMat r i j = hopfMat r j i) ∧
      (∀ i : ℕ, hopfMat r i 0 = qDelta r i) ∧
      (∀ i ∈ colorSet r, ∀ j ∈ colorSet r,
        ∑ k ∈ colorSet r, hopfMat r i k * hopfMat r k j =
          if i = j then totalDim r else 0) ∧
      -- (4) Multi-edge Barrett Fourier transform: involution, Plancherel, and dual upper bound
      (∀ (m : ℕ) (f : (Fin m → ℕ) → ℝ),
        (∀ c ∈ colorings r m,
          barrettFourier r m (barrettFourier r m f) c = totalDim r ^ m * f c) ∧
        (∑ c ∈ colorings r m, barrettFourier r m f c ^ 2 =
          totalDim r ^ m * ∑ c ∈ colorings r m, f c ^ 2) ∧
        (∀ (g₀ : ℤ) (M : ℝ), 0 ≤ M →
          (∀ c' ∈ colorings r m,
            |totalDim r ^ (-g₀) * barrettFourier r m f c'| ≤ M) →
          ∀ c ∈ colorings r m,
            f c ^ 2 ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) * ((colorSet r).card : ℝ) ^ m * M ^ 2)) ∧
      -- (5) Well-definedness of Θ(a, b, c) and 6j-symbol summation bounds
      (∀ a b c : ℕ, isAdmissibleTriple r a b c →
        qFact r ((a + b - c) / 2) ≠ 0 ∧
        qFact r ((a - b + c) / 2) ≠ 0 ∧
        qFact r ((b + c - a) / 2) ≠ 0 ∧
        qTheta r a b c ≠ 0) ∧
      (∀ n₁ n₂ n₃ n₄ n₅ n₆ : ℕ, isAdmissibleSix r n₁ n₂ n₃ n₄ n₅ n₆ →
        let T₁ := (n₁ + n₂ + n₃) / 2
        let T₂ := (n₁ + n₅ + n₆) / 2
        let T₃ := (n₂ + n₄ + n₆) / 2
        let T₄ := (n₃ + n₄ + n₅) / 2
        let Q₁ := (n₁ + n₂ + n₄ + n₅) / 2
        let Q₂ := (n₁ + n₃ + n₄ + n₆) / 2
        let Q₃ := (n₂ + n₃ + n₅ + n₆) / 2
        let Tmax := max (max T₁ T₂) (max T₃ T₄)
        let Qmin := min (min Q₁ Q₂) Q₃
        Tmax ≤ Qmin ∧
        (∀ z : ℕ, Tmax ≤ z → z ≤ Qmin →
          qFact r (z - T₁) ≠ 0 ∧ qFact r (z - T₂) ≠ 0 ∧
          qFact r (z - T₃) ≠ 0 ∧ qFact r (z - T₄) ≠ 0 ∧
          qFact r (Q₁ - z) ≠ 0 ∧ qFact r (Q₂ - z) ≠ 0 ∧ qFact r (Q₃ - z) ≠ 0)) := by
  sorry

end OMA.S_arxiv_2002_01904
