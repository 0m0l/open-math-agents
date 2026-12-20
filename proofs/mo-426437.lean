import OMAStatements.S_mo_426437

namespace OMA.P_mo_426437

open OMA.S_mo_426437

/-- A rational function with zero finite divisor has real absolute value one. -/
lemma abs_eq_one_of_finitePrincipal_eq_zero (f : ℚˣ) (h : finitePrincipal f = 0) :
    |(f.val : ℝ)| = 1 := by
  let q : ℚ := f
  have hnum : q.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr f.ne_zero)
  have heq : q.num.natAbs = q.den := by
    apply Nat.eq_of_factorization_eq hnum q.den_ne_zero
    intro p
    by_cases hp : Nat.Prime p
    · have hc := congrArg (fun D : FiniteDivisor => D ⟨p, hp⟩) h
      change (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ) = 0 at hc
      exact_mod_cast sub_eq_zero.mp hc
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  change |(q : ℝ)| = 1
  rw [Rat.cast_def, abs_div, ← Int.cast_abs, ← Nat.cast_natAbs, heq,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_self (Nat.cast_ne_zero.mpr q.den_ne_zero)

end OMA.P_mo_426437

theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  open OMA.S_mo_426437 in
  refine ⟨0, 1, 0, one_ne_zero, ?_⟩
  rintro ⟨f, h⟩
  have hfinite : finitePrincipal f = 0 := by
    simpa [principal] using (congrArg Prod.fst h).symm
  have habs := OMA.P_mo_426437.abs_eq_one_of_finitePrincipal_eq_zero f hfinite
  have hgreen := congrArg Prod.snd h
  norm_num [principal, habs] at hgreen
