import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Nondivisibility of the class number of ℚ(√(-p)) by p

Source: https://mathoverflow.net/questions/479462
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source asks for an algebraic proof of this nondivisibility. A degree-two
number field containing a square root of `-p` is a model of `ℚ(√(-p))`.
The class number is the cardinality of the ideal class group of the ring of
integers. The statement includes the prime `p = 3`.
-/

namespace OMA.S_mo_479462

/-- An odd prime congruent to `3` modulo `4` does not divide this class number. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → (∃ x : K, x ^ 2 = -(p : K)) →
      ¬ p ∣ NumberField.classNumber K := by
  sorry

end OMA.S_mo_479462
