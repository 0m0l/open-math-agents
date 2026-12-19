import Mathlib

/-!
# Two spectral gaps for a rectangular Bernoulli row Gram matrix

Source: https://mathoverflow.net/questions/389682.
Formalization: accorneroluca, with Codex (gpt-6).

For fixed `0 < p < 1` and row-to-column ratio tending to a positive constant,
this states a Gaussian fluctuation law for the top-two gap and a limit in
probability for the gap from zero (the smallest eigenvalue). The row Gram
matrix is uncentered. Each Boolean matrix has the product probability of its
entries. Eigenvalues are in decreasing order, with multiplicity.
-/

open Filter

namespace OMA.S_mo_389682

abbrev Sample (m n : ℕ) := Matrix (Fin m) (Fin n) Bool

def asReal {m n : ℕ} (a : Sample m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if a i j then 1 else 0

noncomputable def eigenvalue {m n : ℕ} (a : Sample m n) (i : Fin m) : ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self (asReal a)).eigenvalues₀
    (Fin.cast (Fintype.card_fin m).symm i)

noncomputable def topGap {m n : ℕ} (hm : 2 ≤ m) (a : Sample m n) : ℝ :=
  eigenvalue a ⟨0, by omega⟩ - eigenvalue a ⟨1, by omega⟩

noncomputable def smallest {m n : ℕ} (hm : 2 ≤ m) (a : Sample m n) : ℝ :=
  eigenvalue a ⟨m - 1, by omega⟩

noncomputable def eventProb {m n : ℕ} (p : ℝ) (P : Sample m n → Prop) : ℝ := by
  classical
  exact ∑ a : Sample m n, if P a then
    ∏ i : Fin m, ∏ j : Fin n, (if a i j then p else 1 - p) else 0

noncomputable def standardized {m n : ℕ} (p : ℝ) (hm : 2 ≤ m)
    (a : Sample m n) : ℝ :=
  let v := p * (1 - p)
  let scale := Real.sqrt ((m : ℝ) * n)
  (topGap hm a - p^2 * m * n + 2 * v * scale) / (2 * p * Real.sqrt v * scale)

noncomputable def lowerEdge (p γ : ℝ) : ℝ :=
  if γ ≤ 1 then p * (1 - p) * (1 - Real.sqrt γ)^2 else 0

theorem main : ∀ (p γ : ℝ) (m n : ℕ → ℕ),
    0 < p → p < 1 → 0 < γ → ∀ (hm : ∀ k, 2 ≤ m k),
    (∀ k, 0 < n k) → Tendsto n atTop atTop →
    Tendsto (fun k => (m k : ℝ) / n k) atTop (nhds γ) →
    (∀ t : ℝ, Tendsto
      (fun k => eventProb p (fun a : Sample (m k) (n k) => standardized p (hm k) a ≤ t))
      atTop (nhds (((ProbabilityTheory.gaussianReal 0 1) (Set.Iic t)).toReal))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => eventProb p (fun a : Sample (m k) (n k) =>
        ε < |smallest (hm k) a / (n k : ℝ) - lowerEdge p γ|))
      atTop (nhds 0)) := by
  sorry

end OMA.S_mo_389682
