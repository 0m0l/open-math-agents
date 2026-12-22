import Mathlib

/-!
The subcritical assertion of the sharp-threshold conjecture in Remark 1 and
equation (8) of https://arxiv.org/abs/2609.15793. Exact recovery means recovering
the labels up to a permutation from the observed graph alone. An entry at a
diagonal unordered pair stores the number of loops, so the corresponding
adjacency matrix entry is twice that count.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

namespace OMA.S_arxiv_2609_15793

abbrev Labels (n k : ℕ) := Fin n → Fin k
abbrev Graph (n : ℕ) := Sym2 (Fin n) → ℕ
abbrev Weights (k : ℕ) := ∀ n, Labels n k → Fin n → ℝ≥0

noncomputable def blockVolume {k : ℕ} (π : Fin k → ℝ≥0) (S : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k) : ℝ :=
  ∑ a, (π a : ℝ) * S b a

noncomputable def hellinger (p q t : ℝ) : ℝ :=
  (1 - t) * p + t * q - p ^ (1 - t) * q ^ t

noncomputable def poissonKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + q - p

noncomputable def threshold {k : ℕ} (π : Fin k → ℝ≥0) (S : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ⨅ b : {p : Fin k × Fin k // p.1 ≠ p.2},
    ⨆ t : Set.Icc (0 : ℝ) 1,
      (∑ a, (π a : ℝ) * hellinger (S a b.1.1) (S a b.1.2) t) -
        (t : ℝ) * poissonKL (blockVolume π S b.1.2) (blockVolume π S b.1.1)

noncomputable def rate {n k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.IsSymm)
    (θ : Weights k) (z : Labels n k) : Sym2 (Fin n) → ℝ≥0 :=
  Sym2.lift ⟨fun i j => Real.toNNReal ((Real.log n / n) *
    (θ n z i : ℝ) * (θ n z j : ℝ) * S (z i) (z j) / (if i = j then 2 else 1)),
    fun i j => by
      apply congrArg Real.toNNReal
      rw [show S (z i) (z j) = S (z j) (z i) from hS.apply _ _]
      by_cases e : i = j <;> simp [e, eq_comm, mul_comm, mul_left_comm]⟩

noncomputable def graphLaw {n k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.IsSymm)
    (θ : Weights k) (z : Labels n k) : Measure (Graph n) :=
  Measure.pi fun e => poissonMeasure (rate S hS θ z e)

noncomputable def success {k : ℕ} (π : Fin k → ℝ≥0) (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.IsSymm) (θ : Weights k) (est : ∀ n, Graph n → Labels n k) (n : ℕ) : ℝ :=
  ∑ z : Labels n k, (∏ i, (π (z i) : ℝ)) *
    (graphLaw S hS θ z).real {g | ∃ σ : Equiv.Perm (Fin k), ∀ i, est n g i = σ (z i)}

theorem main : ∀ (k : ℕ), 2 ≤ k → ∀ (π : Fin k → ℝ≥0),
    (∀ b, 0 < π b) → (∑ b, π b) = 1 →
    ∀ (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.IsSymm),
    S.det ≠ 0 → (∀ a b, 0 < S a b) →
    ∀ (θ : Weights k), (∀ n z i, 0 < θ n z i) →
    (∀ n (z : Labels n k) b, (∑ i with z i = b, θ n z i) =
      ((Finset.univ.filter (fun i => z i = b)).card : ℝ≥0)) →
    threshold π S < 1 →
    ∀ est : ∀ n, Graph n → Labels n k,
      ¬ Tendsto (success π S hS θ est) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2609_15793
