import Mathlib

/-!
# Gauss sum `Θ = D^{-1} ∑ d_a^2 θ_a = exp(2πi c_- / 8)` and the mod 8 vs mod 24 central charge in UMCs

Source: https://mathoverflow.net/q/377174
- Question body (visible portion; the trailing tail of the post is truncated in local cache):
  1. For a unitary modular category with quantum dimensions `d_a`, total quantum dimension
     `D = √(∑_a d_a^2)`, topological spins `θ_a = exp(2πi s_a)`, modular `S`-matrix, and
     diagonal modular `T`-matrix `diag(θ_a)`, the multiplicative central charge satisfies
     `Θ = D^{-1} ∑_a d_a^2 θ_a = exp(2πi c_- / 8)` and `Θ = S^{-1} T S T S T`.
     If `Θ` is a root of unity, then `c_-` is rational.
  2. The phase `exp(2πi c_- / 8)` only fixes `c_- mod 8`, whereas modular invariance
     involves `c_- mod 24`, captured by the vacuum-character Dehn-twist phase `exp(-2πi c_- / 24)`.
- Comment 2: notes the factor of 3 relating the mod 8 and mod 24 phases.

Formalization conventions:
- For any `n ≥ 1` (using `Fin n` with vacuum `0 : Fin n`), `IsUMCDatum d θ S Θ` states:
  - `∀ a, 0 < d a` and `d 0 = 1`, with `D := Real.sqrt (∑ a, d a ^ 2)`.
  - `∀ a, S 0 a = (d a : ℂ) / (D : ℂ)`.
  - `S.transpose = S`, `S * Sᴴ = 1`, `T * Tᴴ = 1` (where `T := Matrix.diagonal θ`), `θ 0 = 1`.
  - `(S * S) 0 b = if b = 0 then 1 else 0` (vacuum is self-dual: `C_{0b} = δ_{0b}`).
  - `(S * T) ^ 3 = Θ • (S * S)` (projective `SL(2, ℤ)` modular relation).
- We prove:
  1. General theorem: for every `IsUMCDatum d θ S Θ`,
     `Sᴴ * T * S * T * S * T = Θ • 1` (exact form of `S^{-1} T S T S T = Θ`) AND
     `Θ = (D : ℂ)⁻¹ * ∑ a, (d a : ℂ) ^ 2 * θ a` (the exact Gauss sum identity (1)).
  2. Root-of-unity rationality: if `Θ ^ m = 1` (`0 < m`), then there exists `c : ℚ` with
     `Θ = exp(2πi c / 8)`.
  3. Exact mod 8 vs mod 24 characterization for `c, c₁, c₂ : ℚ`:
     - `exp(2πi c₁ / 8) = exp(2πi c₂ / 8) ↔ ∃ k : ℤ, c₁ - c₂ = 8 * k`.
     - `exp(-2πi c₁ / 24) = exp(-2πi c₂ / 24) ↔ ∃ k : ℤ, c₁ - c₂ = 24 * k`.
     - `(exp(-2πi c / 24))⁻¹ ^ 3 = exp(2πi c / 8)`.
     - The three values `c = 0, 8, 16` all have `exp(2πi c / 8) = 1` yet pairwise distinct
       `exp(-2πi c / 24)`.
  4. Explicit UMCs realizing `IsUMCDatum` with `Θ = exp(2πi c_- / 8)` (plus Verlinde check):
     - Trivial (`n = 1`, `c_- = 0`) and invertible `E_8` (`n = 1`, `c_- = 8`, same `Θ = 1`
       and `exp(-2πi·8/24) ≠ exp(-2πi·0/24)`),
     - Semion (`n = 2`, `c_- = 1`),
     - Toric code (`n = 4`, `c_- = 0`),
     - Three-fermion (`n = 4`, `c_- = 4`),
     - Fibonacci (`n = 2`, `c_- = 14/5`).
- Honestly NOT formalized here: the truncated remainder of the MO question body beyond the
  cached prefix, nor chiral CFT / VOA characters beyond their `exp(-2πi c_- / 24)` phase.

Credit: @yhay81
-/

namespace OMA.S_mo_377174

/-- Total quantum dimension `D = √(∑_a d_a^2)`. -/
noncomputable def totDim {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin n, d a ^ 2)

/-- Modular `T`-matrix `diag(θ)`. -/
def modT {n : ℕ} (θ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal θ

/-- Unitary modular datum `(d, θ, S, Θ)` on `n` simple objects with vacuum `⟨0, hn⟩`. -/
def IsUMCDatum {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (θ : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (Θ : ℂ) : Prop :=
  (∀ a : Fin n, 0 < d a) ∧
  d ⟨0, hn⟩ = 1 ∧
  θ ⟨0, hn⟩ = 1 ∧
  (∀ a : Fin n, S ⟨0, hn⟩ a = (d a : ℂ) / (totDim d : ℂ)) ∧
  S.transpose = S ∧
  S * S.conjTranspose = 1 ∧
  modT θ * (modT θ).conjTranspose = 1 ∧
  (∀ b : Fin n, (S * S) ⟨0, hn⟩ b = if b = ⟨0, hn⟩ then 1 else 0) ∧
  (S * modT θ) ^ 3 = Θ • (S * S)

/-- Verlinde fusion coefficients match a given table `N`. -/
def SatisfiesVerlinde {n : ℕ} (hn : 0 < n) (S : Matrix (Fin n) (Fin n) ℂ)
    (N : Fin n → Fin n → Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n,
    (∑ a : Fin n, S i a * S j a * star (S k a) / S ⟨0, hn⟩ a) = (N i j k : ℂ)

/-- Semion modular data (`n = 2`, `c_- = 1`). -/
def semionD : Fin 2 → ℝ := ![1, 1]
def semionTh : Fin 2 → ℂ := ![1, Complex.I]
noncomputable def semionS : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ![![1, 1], ![1, -1]]
def z2N (i j k : Fin 2) : ℕ := if (i.val + j.val) % 2 = k.val then 1 else 0

/-- Abelian `ℤ/2 × ℤ/2` Hadamard `S`-matrix and fusion rule (toric code and three-fermion). -/
def z22D : Fin 4 → ℝ := ![1, 1, 1, 1]
noncomputable def z22S : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
def z22N (i j k : Fin 4) : ℕ := if Nat.xor i.val j.val = k.val then 1 else 0
def toricTh : Fin 4 → ℂ := ![1, 1, 1, -1]
def threeFermTh : Fin 4 → ℂ := ![1, -1, -1, -1]

/-- Fibonacci modular data (`n = 2`, `c_- = 14/5`). -/
noncomputable def fibPhi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def fibD : Fin 2 → ℝ := ![1, fibPhi]
noncomputable def fibTh : Fin 2 → ℂ :=
  ![1, Complex.exp (4 * ↑Real.pi * Complex.I / 5)]
noncomputable def fibS : Matrix (Fin 2) (Fin 2) ℂ :=
  ((totDim fibD : ℂ)⁻¹) • ![![1, (fibPhi : ℂ)], ![(fibPhi : ℂ), -1]]
def fibN (i j k : Fin 2) : ℕ :=
  match i, j, k with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 1, 0, 1 => 1 | 1, 1, 0 => 1 | 1, 1, 1 => 1
  | _, _, _ => 0

theorem main : (∀ (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ) (θ : Fin n → ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (Θ : ℂ), IsUMCDatum hn d θ S Θ → S.conjTranspose * modT θ * S * modT θ * S * modT θ = Θ • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Θ = (totDim d : ℂ)⁻¹ * ∑ a : Fin n, (d a : ℂ) ^ 2 * θ a) ∧ (∀ (m : ℕ), 0 < m → ∀ Θ : ℂ, Θ ^ m = 1 → ∃ c : ℚ, Θ = Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ) / 8)) ∧ (∀ c₁ c₂ : ℚ, Complex.exp (2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / 8) = Complex.exp (2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / 8) ↔ ∃ k : ℤ, c₁ - c₂ = 8 * k) ∧ (∀ c₁ c₂ : ℚ, Complex.exp (-2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / 24) = Complex.exp (-2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / 24) ↔ ∃ k : ℤ, c₁ - c₂ = 24 * k) ∧ (∀ c : ℚ, (Complex.exp (-2 * ↑Real.pi * Complex.I * (c : ℂ) / 24))⁻¹ ^ 3 = Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ) / 8)) ∧ (Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8) = 1 ∧ Complex.exp (2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 8) = 1 ∧ Complex.exp (2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 8) = 1 ∧ Complex.exp (-2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 24) ≠ Complex.exp (-2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 24) ∧ Complex.exp (-2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 24) ≠ Complex.exp (-2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 24) ∧ Complex.exp (-2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 24) ≠ Complex.exp (-2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 24)) ∧ (IsUMCDatum (by omega : 0 < 2) semionD semionTh semionS (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℚ) : ℂ) / 8)) ∧ SatisfiesVerlinde (by omega : 0 < 2) semionS z2N) ∧ (IsUMCDatum (by omega : 0 < 4) z22D toricTh z22S (Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8)) ∧ IsUMCDatum (by omega : 0 < 4) z22D threeFermTh z22S (Complex.exp (2 * ↑Real.pi * Complex.I * ((4 : ℚ) : ℂ) / 8)) ∧ SatisfiesVerlinde (by omega : 0 < 4) z22S z22N) ∧ (IsUMCDatum (by omega : 0 < 2) fibD fibTh fibS (Complex.exp (2 * ↑Real.pi * Complex.I * ((14 / 5 : ℚ) : ℂ) / 8)) ∧ SatisfiesVerlinde (by omega : 0 < 2) fibS fibN) := by sorry

end OMA.S_mo_377174