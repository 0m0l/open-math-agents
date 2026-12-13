import OMAReductions.R_oeis_a348319_R1

/-! Step oeis-a348319.R1.H1: no `n ^ k` with `1 < n ≤ 10`, `5 ≤ k ≤ 6` is a decimal
palindrome. Digits with explicit fuel agree with `Nat.digits 10` below `10 ^ fuel`; the box is
one kernel computation. -/

namespace A348319Box

/-- Decimal digits (least significant first) with explicit fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n : ℕ, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hn
      rw [dg, if_neg h0, ih _ hlt, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]

/-- The property checked at each pair of the box. -/
def good (n k : ℕ) : Prop := n ^ k < 10 ^ 10 ∧ dg 10 (n ^ k) ≠ (dg 10 (n ^ k)).reverse

instance (n k : ℕ) : Decidable (good n k) := by unfold good; infer_instance

theorem check : ∀ n < 11, 2 ≤ n → ∀ k < 7, 5 ≤ k → good n k := by
  decide +kernel

end A348319Box

theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  intro n k hn hk hn' hk'
  have h : A348319Box.good n k := A348319Box.check n (by omega) hn k (by omega) hk
  unfold OMA.S_oeis_a348319.IsDecimalPalindrome
  rw [← A348319Box.dg_eq 10 _ h.1]
  exact h.2
