import OMAStatements.S_oeis_a255807

-- Source: https://oeis.org/A255807
/- The r-th part of exp(F) is F^r/r!. We track n! times its n-th
coefficient using only natural numbers. Formal differentiation recovers
the recurrence. At n=k all parts except r=k are multiples of k, and a
falling-factorial congruence propagates that first equality. -/
open PowerSeries Finset
namespace PeriodA255807

noncomputable section
private def F (d : ℕ) : ℕ⟦X⟧ := X * PowerSeries.mk (fun j => (j+1)^d)
private def term (d n r : ℕ) := n.descFactorial (n-r) * coeff n (F d ^ r)

private lemma diag (d n : ℕ) : term d n n = 1 := by
  simp [term, F, mul_pow, coeff_X_pow_mul', coeff_zero_eq_constantCoeff]

private lemma truncate (d n r : ℕ) (h : n < r) : coeff n (F d ^ r) = 0 := by
  rw [F,mul_pow,coeff_X_pow_mul', if_neg (by omega)]

private lemma scale (d n r : ℕ) :
    r.factorial * term d n r = n.factorial * coeff n (F d ^ r) := by
  unfold term
  rcases le_or_gt r n with h|h
  · rw [← mul_assoc]
    have e := Nat.factorial_mul_descFactorial (show n-r ≤ n by omega)
    rw [Nat.sub_sub_self h] at e
    rw [e]
  · simp [truncate d n r h]

private lemma deriv (d n r : ℕ) :
    coeff (n+1) (F d ^ (r+1)) * (n+1) =
      (r+1) * ∑ j ∈ range (n+1), ((j+1)^d*(j+1)) * coeff (n-j) (F d ^ r) := by
  have h := congrArg (coeff n) (derivative_pow (F d) (r+1))
  rw [coeff_derivative, Nat.cast_id, Nat.add_sub_cancel, mul_assoc,
      ← map_natCast (C : ℕ →+* ℕ⟦X⟧), coeff_C_mul, mul_comm (F d ^ r), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_derivative,Nat.cast_id] at h
  have cf (i : ℕ) : coeff (i+1) (F d) = (i+1)^d := by
    unfold F
    simp
  simpa only [cf] using h

private lemma step (d n r : ℕ) :
    term d (n+1) (r+1) = ∑ j ∈ range (n+1),
      n.choose j * (j+1).factorial * (j+1)^d * term d (n-j) r := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (r+1))
  rw [scale, Nat.factorial_succ, mul_comm (n+1), mul_assoc, mul_comm (n+1),
    deriv, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have e := Nat.choose_mul_factorial_mul_factorial (show j ≤ n from Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Nat.factorial_succ, Nat.factorial_succ, ← e]
  have h := scale d (n-j) r
  calc
    _ = n.choose j * j.factorial * (r+1) * (j+1)^d * (j+1) *
         ((n-j).factorial * coeff (n-j) (F d ^ r)) := by ring
    _ = _ := by rw [← h]; ring

variable {d : ℕ} {a : ℕ → ℕ}
  (zero : a 0 = 1)
  (recA : ∀ n, a (n+1) = ∑ j ∈ range (n+1),
    n.choose j * (j+1).factorial * (j+1)^d * a (n-j))

include zero recA

private theorem expansion (n : ℕ) : a n = ∑ r ∈ range (n+1), term d n r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [zero,diag]
    | succ n =>
      rw [recA, sum_range_succ' (term d (n+1)) (n+1)]
      have z : term d (n+1) 0 = 0 := by simp [term,coeff_one]
      simp only [z, add_zero,step]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [ih (n-j) (by omega), ←mul_sum]
      congr 1
      apply sum_subset (range_mono (by omega))
      intro r _ h
      simp only [mem_range] at h
      simp [term,truncate d (n-j) r (by omega)]

private theorem at_modulus (k : ℕ) : a k ≡ 1 [MOD k] := by
  rw [expansion zero recA, sum_range_succ, diag]
  suffices k ∣ ∑ r ∈ range k, term d k r by
    simpa using (Nat.modEq_zero_iff_dvd.mpr this).add_right 1
  apply dvd_sum
  intro r hr
  have lt := mem_range.mp hr
  cases k with
  | zero => omega
  | succ k =>
    rw [term,show k+1-r=k-r+1 by omega,Nat.succ_descFactorial_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem shift (k n : ℕ) : a (n+k) ≡ a n [MOD k] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [zero] using at_modulus zero recA k
    | succ n =>
      rw [Nat.succ_add, recA, recA, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [sum_subset (range_mono (by omega : n+1 ≤ n+k+1)) fun j _ h => by
        simp [Nat.choose_eq_zero_of_lt (by simpa using h : n < j)]]
      refine sum_congr rfl fun j _ => ?_
      have swap (m : ℕ) : (m.choose j * (j+1).factorial : ZMod k) =
          m.descFactorial j * ((j:ZMod k)+1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
        push_cast
        ring
      rw [swap,swap,←descPochhammer_eval_eq_descFactorial,
          ←descPochhammer_eval_eq_descFactorial,Nat.cast_add,ZMod.natCast_self,add_zero,
          descPochhammer_eval_eq_descFactorial]
      rcases lt_or_ge n j with h|h
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      rw [show n+k-j=n-j+k by omega,(ZMod.natCast_eq_natCast_iff ..).mpr (ih (n-j) (by omega))]

theorem periods :
    (∀ n, a (n+5) % 10 = a n % 10) ∧ (∀ k, 2 ≤ k → ∀ n, a (n+k) ≡ a n [MOD k]) := by
  have odd (n : ℕ) : a n ≡ 1 [MOD 2] := by
    induction n using Nat.twoStepInduction with
    | zero => rw [zero]
    | one => simp [recA,zero,Nat.ModEq]
    | more n h _ => exact (shift zero recA 2 n).trans h
  exact ⟨fun n => (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)).mp
    ⟨(odd (n+5)).trans (odd n).symm, shift zero recA 5 n⟩, fun k _ => shift zero recA k⟩

end
end PeriodA255807

open OMA.S_oeis_a255807 in
theorem OMA.solution : type_of% @OMA.S_oeis_a255807.main := by
  exact PeriodA255807.periods (a:=a) (d:=2) (by rw [a]) (fun n => by rw [a])
