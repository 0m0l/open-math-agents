import OMAReductions.R_oeis_a278834_R1

/-! Step oeis-a278834.R1.H1: `A004090(n) - n ≤ 92` for `n ≤ 25`. A digit sum with explicit
fuel agrees with the sum of `Nat.digits 10` below `10 ^ fuel`; the 26 cases are one kernel
computation. -/

namespace A278834Small

/-- Decimal digit sum with fuel. -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + ds f (n / 10)

theorem ds_eq : ∀ f n : ℕ, n < 10 ^ f → ds f n = (Nat.digits 10 n).sum := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [ds]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [ds]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hn
      rw [ds, if_neg h0, ih _ hlt, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        List.sum_cons]

theorem check : ∀ n < 26, Nat.fib n < 10 ^ 10 ∧ ds 10 (Nat.fib n) ≤ 92 + n := by
  decide +kernel

end A278834Small

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  have h := A278834Small.check n (by omega)
  unfold OMA.S_oeis_a278834.v
  rw [← A278834Small.ds_eq 10 _ h.1]
  have h2 := h.2
  omega
