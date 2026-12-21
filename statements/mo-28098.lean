import Mathlib

/-! Source: https://mathoverflow.net/questions/28098 -/

namespace OMA.S_mo_28098

open scoped BigOperators
open Filter

noncomputable def planeWave (a t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))

noncomputable def amplitude {m : ℕ} (q : Fin m → Polynomial ℂ) (a : Fin m → ℝ)
    (t : ℝ) : ℂ :=
  ∑ k, (q k).eval (t : ℂ) * planeWave (a k) t

/-- Polynomial amplitudes are uniform limits on bounded intervals of pure exponential sums with the requisite number of terms. -/
theorem main : ∀ {m : ℕ} (q : Fin m → Polynomial ℂ) (a : Fin m → ℝ) (l u : ℝ),
    (∃ c : ℕ → (k : Fin m) → Fin ((q k).natDegree + 1) → ℂ,
      TendstoUniformlyOn
        (fun n t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
          c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t)
        (amplitude q a) atTop (Set.Icc l u)) ∧
    ∀ (E : Set ℝ), E ⊆ Set.Icc l u → ∀ A : ℝ, 0 ≤ A →
      let D := (∑ k, ((q k).natDegree + 1)) - 1
      (∀ (c : ((k : Fin m) × Fin ((q k).natDegree + 1)) → ℂ)
          (b : ((k : Fin m) × Fin ((q k).natDegree + 1)) → ℝ) (B : ℝ), 0 ≤ B →
          (∀ t ∈ E, ‖∑ i, c i * planeWave (b i) t‖ ≤ B) →
          ∀ t ∈ Set.Icc l u, ‖∑ i, c i * planeWave (b i) t‖ ≤ A ^ D * B) →
      ∀ B : ℝ, 0 ≤ B → (∀ t ∈ E, ‖amplitude q a t‖ ≤ B) →
        ∀ t ∈ Set.Icc l u, ‖amplitude q a t‖ ≤ A ^ D * B := by sorry

end OMA.S_mo_28098
