import OMAStatements.S_oeis_a217280
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

open OMA.S_oeis_a217280 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a217280.main := fun n => by
  let w (n k : ℕ) : ZMod 5 := (n.choose k : ZMod 5) ^ 3 * 2 ^ k * 3 ^ (n - k)
  have pd m b (h : m + 1 ≤ b) : ∑ k ∈ range b, w m k = (a m : ZMod 5) := by
    simp only [a, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change ∑ k ∈ range b, w m k = ∑ k ∈ range (m + 1), w m k
    exact (sum_subset (range_mono h) fun k _ hk => by simp [w, Nat.choose_eq_zero_of_lt (by simpa using hk : m < k)]).symm
  have bl q (f : ℕ → ZMod 5) : ∑ k ∈ range (5 * q), f k = ∑ i ∈ range q, ∑ j ∈ range 5, f (5 * i + j) := by
    induction q with | zero => simp | succ q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun i => ∑ j ∈ range 5, f (5 * i + j)) q]
  have ws q d i j (hd : d < 5) (hj : j < 5) : w (5 * q + d) (5 * i + j) = w q i * w d j := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := 5 * q + d) (k := 5 * i + j))
    rw [show (5 * q + d) % 5 = d by omega, show (5 * i + j) % 5 = j by omega, show (5 * q + d) / 5 = q by omega, show (5 * i + j) / 5 = i by omega] at h
    push_cast at h; dsimp [w]; rw [h]
    by_cases hjd : j ≤ d
    · by_cases hiq : i ≤ q
      · rw [show 5 * q + d - (5 * i + j) = 5 * (q - i) + (d - j) by omega]
        simp only [pow_add, pow_mul, show (2 : ZMod 5) ^ 5 = 2 by decide, show (3 : ZMod 5) ^ 5 = 3 by decide]; ring
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hiq)]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hjd)]
  have cl m : (a m : ZMod 5) = if allowed m then 1 else 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m = 0
      · subst m; decide
      · have hd := Nat.mod_lt m (by decide : 0 < 5)
        have hs : (a m : ZMod 5) = (a (m / 5) : ZMod 5) * a (m % 5) := by
          conv_lhs => rw [← show 5 * (m / 5) + m % 5 = m by omega, ← pd _ (5 * (m / 5 + 1)) (by omega), bl]
          calc _ = ∑ i ∈ range (m / 5 + 1), ∑ j ∈ range 5, w (m / 5) i * w (m % 5) j :=
                sum_congr rfl fun i _ => sum_congr rfl fun j hj => ws _ _ i j hd (mem_range.mp hj)
            _ = _ := by simp_rw [← mul_sum]; rw [← sum_mul, pd _ _ le_rfl, pd _ 5 (by omega)]
        have dv : (a (m % 5) : ZMod 5) = if m % 5 == 0 || m % 5 == 2 then 1 else 0 := by interval_cases (m % 5) <;> decide
        rw [hs, ih (m / 5) (by omega), dv, show allowed m = ((m % 5 == 0 || m % 5 == 2) && allowed (m / 5)) by
          rw [allowed, Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hm, List.all_cons]; rfl]
        cases allowed (m / 5) <;> cases (m % 5 == 0 || m % 5 == 2) <;> decide
  have h := congrArg ZMod.val (cl n)
  cases hg : allowed n <;> simpa [hg, ZMod.val_natCast, show (1 : ZMod 5).val = 1 by decide] using h
