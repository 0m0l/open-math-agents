import OMAStatements.S_mo_457918

/- Reduction by @bigdegenenergy. -/

namespace OMA.R_mo_457918_R1

/-- The elementary parity case, with constant one. -/
def H1 : Prop :=
  ∀ (x : ℝ), (2 : ℝ) ≤ Real.sqrt x →
    ‖∑ a : (ZMod 2)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod 2) *
        OMA.S_mo_457918.innerSum x (a : ZMod 2)‖ ≤ x

/-- A single uniform bound for all the remaining admissible moduli. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q], 3 ≤ q → (q : ℝ) ≤ Real.sqrt x →
    ‖∑ a : (ZMod q)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod q) *
        OMA.S_mo_457918.innerSum x (a : ZMod q)‖ ≤ C * x

theorem main : H1 → H2 → type_of% @OMA.S_mo_457918.main := by
  intro h₁ h₂
  obtain ⟨C, hC, hbound⟩ := h₂
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x q inst hq hx
  have hx0 : 0 ≤ x := by
    by_contra h
    have hs : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    exact (not_le_of_gt hqpos) (hs ▸ hx)
  by_cases heq : q = 2
  · subst q
    calc
      _ ≤ x := h₁ x (by simpa using hx)
      _ = 1 * x := (one_mul x).symm
      _ ≤ max 1 C * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
  · exact (hbound x q (by omega) hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)

end OMA.R_mo_457918_R1
