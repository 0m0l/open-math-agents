import OMAStatements.S_mo_401719

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_401719_R2

open OMA.S_mo_401719 (L)

private theorem harmonic_real_succ (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹ := by
  rw [harmonic_succ]
  push_cast
  rfl

private theorem harmonic_real_strictMono : StrictMono (fun n : ℕ => (harmonic n : ℝ)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (harmonic n : ℝ) < (harmonic (n + 1) : ℝ)
  rw [harmonic_real_succ]
  exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity))

private theorem harmonic_real_le (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, div_le_iff₀ hp, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [harmonic_real_succ, Nat.cast_succ]
    exact add_le_add ih hinv

private theorem le_sigma_one (n : ℕ) (hn : n ≠ 0) : n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self n hn)

/-- When the divisor sum does not rise, the Lagarias ratio strictly falls. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 n ≤ ArithmeticFunction.sigma 1 m → L n < L m

/-- The open remainder: rule out ties when the divisor sum rises. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n

/-- Proof of the special case; no assumption about ties with rising divisor sums is used. -/
theorem nonincreasing_sigma_case : H1 := by
  intro m n hm hmn hs
  have hh : (harmonic m : ℝ) < (harmonic n : ℝ) := harmonic_real_strictMono hmn
  have htwo : (1 : ℝ) < harmonic 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, harmonic_real_succ, harmonic_real_succ 0]
    norm_num [harmonic_zero]
  have hm₁ : (1 : ℝ) < harmonic m :=
    htwo.trans_le (harmonic_real_strictMono.monotone hm)
  have hlog : 0 < Real.log (harmonic m : ℝ) := Real.log_pos hm₁
  have hlog_lt : Real.log (harmonic m : ℝ) < Real.log (harmonic n : ℝ) :=
    Real.log_lt_log (zero_lt_one.trans hm₁) hh
  have hden_pos : 0 < Real.exp (harmonic m : ℝ) * Real.log (harmonic m : ℝ) :=
    mul_pos (Real.exp_pos _) hlog
  have hden_lt : Real.exp (harmonic m : ℝ) * Real.log (harmonic m : ℝ) <
      Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
    calc
      _ ≤ Real.exp (harmonic n : ℝ) * Real.log (harmonic m : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh.le) hlog.le
      _ < _ := mul_lt_mul_of_pos_left hlog_lt (Real.exp_pos _)
  have hnum_nonneg : 0 ≤ (ArithmeticFunction.sigma 1 m : ℝ) - (harmonic m : ℝ) :=
    sub_nonneg.mpr ((harmonic_real_le m).trans (by exact_mod_cast le_sigma_one m (by omega)))
  have hs' : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (ArithmeticFunction.sigma 1 m : ℝ) := by
    exact_mod_cast hs
  have hnum_lt : (ArithmeticFunction.sigma 1 n : ℝ) - (harmonic n : ℝ) <
      (ArithmeticFunction.sigma 1 m : ℝ) - (harmonic m : ℝ) := by
    linarith only [hs', hh]
  unfold L
  calc
    _ < ((ArithmeticFunction.sigma 1 m : ℝ) - (harmonic m : ℝ)) /
          (Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)) :=
      div_lt_div_of_pos_right hnum_lt (hden_pos.trans hden_lt)
    _ ≤ _ := div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_lt.le

theorem main : H1 → H2 → type_of% @OMA.S_mo_401719.main := by
  intro h₁ h₂ m n hm hn heq
  have no_tie (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) : L a ≠ L b := by
    rcases le_or_gt (ArithmeticFunction.sigma 1 b) (ArithmeticFunction.sigma 1 a) with h | h
    · exact (h₁ a b ha hab h).ne.symm
    · exact h₂ a b ha hab h
  rcases lt_trichotomy m n with h | h | h
  · exact (no_tie m n hm h heq).elim
  · exact h
  · exact (no_tie n m hn h heq.symm).elim

end OMA.R_mo_401719_R2
