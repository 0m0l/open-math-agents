import OMAStatements.S_oeis_a237687
import Mathlib

-- Reduction oeis-a237687.R1 of A237687: Primes p with pi(p), pi(pi(p)) and pi(p^2) all prime, where pi(.) is given by A000720.
-- Credit: @para1lel
/-! Count each attained square-count value once, so repeated values in prime gaps do
not affect the series. The exponent 2/5 lies between the cubic and quadratic thresholds. -/

namespace OMA.R_oeis_a237687_R1

/-- Analytic step. Detect nonsquare prime powers in the image of the candidate sequence. -/
def H1 : Prop :=
  let values := (fun p : ℕ => Nat.primeCounting (p ^ 2)) ''
    {p : ℕ | p.Prime ∧ (Nat.primeCounting p).Prime ∧
      (Nat.primeCounting (Nat.primeCounting p)).Prime}
  ¬ Summable ({v : ℕ | v ∈ values ∧ IsPrimePow v ∧ ¬ IsSquare v}.indicator
    (fun v => (v : ℝ) ^ (-(2 / 5 : ℝ))))

/-- The nonsquare composite prime powers have convergence exponent at most one third. -/
def H2 : Prop :=
  ∀ σ : ℝ, 1 / 3 < σ → Summable
    ({v : ℕ | IsPrimePow v ∧ ¬ IsSquare v ∧ ¬ v.Prime}.indicator
      (fun v => (v : ℝ) ^ (-σ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237687.main := by
  classical
  intro diverges powers
  by_contra h
  let f := fun p : ℕ => Nat.primeCounting (p ^ 2)
  let A := {p : ℕ | p.Prime ∧ (Nat.primeCounting p).Prime ∧
    (Nat.primeCounting (Nat.primeCounting p)).Prime}
  let B := {p : ℕ | p ∈ A ∧ (f p).Prime}
  have hb : B.Finite := by
    by_contra hB
    exact h (by simpa only [B, A, f, Set.mem_ofPred_eq, and_assoc] using (show B.Infinite from hB))
  let w := fun v : ℕ => (v : ℝ) ^ (-(2 / 5 : ℝ))
  let C := {v : ℕ | IsPrimePow v ∧ ¬ IsSquare v ∧ ¬ v.Prime}
  have hc : Summable (C.indicator w) := powers _ (by norm_num)
  have hd : Summable ((f '' B).indicator w) := by
    apply summable_of_ne_finset_zero (s := (hb.image f).toFinset)
    intro v hv
    exact Set.indicator_of_notMem (by simpa using hv) _
  apply diverges
  change Summable ({v : ℕ | v ∈ f '' A ∧ IsPrimePow v ∧ ¬ IsSquare v}.indicator w)
  apply Summable.of_nonneg_of_le _ _ (hc.add hd)
  · intro v
    exact Set.indicator_nonneg (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) v
  intro v
  have hC := Set.indicator_nonneg (s := C) (f := w) (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) v
  have hD := Set.indicator_nonneg (s := f '' B) (f := w) (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) v
  by_cases hv : v ∈ f '' A ∧ IsPrimePow v ∧ ¬ IsSquare v
  · rw [Set.indicator_of_mem (show v ∈ {v : ℕ | v ∈ f '' A ∧ IsPrimePow v ∧ ¬ IsSquare v} from hv)]
    by_cases hp : v.Prime
    · obtain ⟨p, hA, rfl⟩ := hv.1
      rw [Set.indicator_of_mem (show f p ∈ f '' B from ⟨p, ⟨hA, hp⟩, rfl⟩)]
      linarith
    · rw [Set.indicator_of_mem (show v ∈ C from ⟨hv.2.1, hv.2.2, hp⟩)]
      linarith
  · rw [Set.indicator_of_notMem (show v ∉ {v : ℕ | v ∈ f '' A ∧ IsPrimePow v ∧ ¬ IsSquare v} from hv)]
    exact add_nonneg hC hD

end OMA.R_oeis_a237687_R1
