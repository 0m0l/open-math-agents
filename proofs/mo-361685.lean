import OMAStatements.S_mo_361685
import Mathlib

namespace OMA_H_S

theorem gauss (k : ℕ) : ∑ m ∈ Finset.Ioc 0 k, m = k * (k + 1) / 2 := by
  have h : ∀ k : ℕ, (∑ m ∈ Finset.Ioc 0 k, m) * 2 = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), add_mul, ih]
      ring
  have := h k
  omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_361685.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d q _ χ u v a
    have hm : OMA.S_mo_361685.quadNorm d (OMA.S_mo_361685.quadMul d u v) =
        OMA.S_mo_361685.quadNorm d u * OMA.S_mo_361685.quadNorm d v := by
      simp only [OMA.S_mo_361685.quadNorm, OMA.S_mo_361685.quadMul]; ring
    refine ⟨hm, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_361685.normChar, hm, Int.cast_mul, map_mul]
    · simp [OMA.S_mo_361685.normChar, OMA.S_mo_361685.quadNorm]
    · simp [OMA.S_mo_361685.normChar, OMA.S_mo_361685.quadNorm, map_pow]
  · intro α β c X χF h
    rcases h with h | h | h <;> subst h <;> simp [OMA.S_mo_361685.localGL2] <;> ring
  · intro D D₁ D₂ p h
    rw [← h, jacobiSym.mul_left]
  · intro D hD
    apply Set.Finite.subset ((Set.finite_Icc (-|D|) |D|).prod (Set.finite_Icc (-|D|) |D|))
    rintro ⟨a, b⟩ h
    simp only [Set.mem_setOf_eq] at h
    have ha : a ∣ D := ⟨b, h.symm⟩
    have hb : b ∣ D := ⟨a, by rw [← h, mul_comm]⟩
    have key : ∀ x : ℤ, x ∣ D → -|D| ≤ x ∧ x ≤ |D| := by
      intro x hx
      have : |x| ≤ |D| := Int.le_of_dvd (abs_pos.mpr hD) ((abs_dvd_abs _ _).mpr hx)
      exact abs_le.mp this
    exact ⟨key a ha, key b hb⟩
  · intro Q hQ
    have : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
    rw [Real.log_pow, Real.log_pow]
    push_cast
    field_simp
    ring
  · intro Q
    have hI : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
      ext x; simp; omega
    rw [hI]
    constructor
    · have key : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius x.1 : ℤ) : ℤ) * (x.2 : ℤ) = (Nat.totient n : ℤ) := by
        have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
          (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp (by
            intro n _
            exact_mod_cast Nat.sum_totient n)
        simpa using this
      have h2 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ArithmeticFunction.moebius
        ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) Q
      convert h2 using 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [ArithmeticFunction.mul_apply, ← key n (Finset.mem_Ioc.mp hn).1]
        simp
      · apply Finset.sum_congr rfl
        intro n _
        rw [← OMA_H_S.gauss]
        simp
    · rw [← OMA_H_S.gauss]
      exact Finset.sum_le_sum fun i _ => Nat.totient_le i
