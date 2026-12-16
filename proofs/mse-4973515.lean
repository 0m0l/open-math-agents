import OMAStatements.S_mse_4973515

namespace OMA.P_mse_4973515

open OMA.S_mse_4973515

/-- Transfer the same machine and runs to a new clock by enlarging the bound. -/
lemma transfer {α : Type} {encode : α → List Bool} {f : α → Bool}
    {rate target : ℝ} (hrate : 0 < rate) (h : ClockPolytime encode rate f) :
    ClockPolytime encode target f := by
  obtain ⟨machine, bound, hfinite, hruns⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_ge (target / rate)
  have hfactor : target ≤ (k : ℝ) * rate := (div_le_iff₀ hrate).mp hk
  refine ⟨machine, Polynomial.C k * bound, hfinite, ?_⟩
  intro a
  obtain ⟨run, hrun⟩ := hruns a
  refine ⟨run, ?_⟩
  calc
    target * (run.steps : ℝ) ≤ ((k : ℝ) * rate) * (run.steps : ℝ) :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ = (k : ℝ) * (rate * (run.steps : ℝ)) := mul_assoc _ _ _
    _ ≤ (k : ℝ) * ((bound.eval (encode a).length : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hrun (Nat.cast_nonneg _)
    _ = (((Polynomial.C k * bound).eval (encode a).length : ℕ) : ℝ) := by
      simp

lemma clock_iff {α : Type} {encode : α → List Bool} {f : α → Bool}
    {rate : ℝ} (hrate : 0 < rate) :
    ClockPolytime encode rate f ↔ ClockPolytime encode 1 f :=
  ⟨transfer hrate, transfer zero_lt_one⟩

end OMA.P_mse_4973515

open OMA.S_mse_4973515 OMA.P_mse_4973515

theorem OMA.solution : type_of% @OMA.S_mse_4973515.main := by
  intro rate hrate
  constructor
  · ext L
    simp only [P, Set.mem_setOf_eq, clock_iff hrate]
  · ext L
    simp only [NP, Set.mem_setOf_eq, clock_iff hrate]
