import OMAStatements.S_oeis_a233330
import Mathlib

theorem OMA.four_sum {ι : Type} [Fintype ι] (u v : ι → ι → ℤ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (1 - u d a - v a b - u b c - v c d + u d a * u b c + v a b * v c d)
      = (Fintype.card ι : ℤ) ^ 4 - 2 * (Fintype.card ι : ℤ) ^ 2 * (∑ x : ι, ∑ y : ι, u x y)
        - 2 * (Fintype.card ι : ℤ) ^ 2 * (∑ x : ι, ∑ y : ι, v x y)
        + (∑ x : ι, ∑ y : ι, u x y) ^ 2 + (∑ x : ι, ∑ y : ι, v x y) ^ 2 := by
  have hc : ∑ a : ι, ∑ d : ι, u d a = ∑ x : ι, ∑ y : ι, u x y := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [hc]
  ring

theorem OMA.pt (N k L : ℕ) (h : N ≤ k + L + 2) (a b c d : Fin N) :
    (if a.val ≤ d.val + k ∧ b.val ≤ a.val + L ∧ c.val ≤ b.val + k ∧ d.val ≤ c.val + L
      then (1 : ℤ) else 0)
    = 1 - (if d.val + k < a.val then (1 : ℤ) else 0) - (if a.val + L < b.val then (1 : ℤ) else 0)
        - (if b.val + k < c.val then (1 : ℤ) else 0) - (if c.val + L < d.val then (1 : ℤ) else 0)
        + (if d.val + k < a.val then (1 : ℤ) else 0) * (if b.val + k < c.val then (1 : ℤ) else 0)
        + (if a.val + L < b.val then (1 : ℤ) else 0) * (if c.val + L < d.val then (1 : ℤ) else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  split_ifs <;> omega

def OMA.R (N j : ℕ) : ℤ :=
  ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, if x + j < y then (1 : ℤ) else 0

theorem OMA.U_range (N j : ℕ) :
    (∑ x : Fin N, ∑ y : Fin N, if x.val + j < y.val then (1 : ℤ) else 0) = OMA.R N j := by
  simp only [OMA.R, Finset.sum_range]

theorem OMA.key (N k L : ℕ) (h : N ≤ k + L + 2) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      (if a.val ≤ d.val + k ∧ b.val ≤ a.val + L ∧ c.val ≤ b.val + k ∧ d.val ≤ c.val + L
        then (1 : ℤ) else 0))
    = (N : ℤ) ^ 4 - 2 * (N : ℤ) ^ 2 * OMA.R N k - 2 * (N : ℤ) ^ 2 * OMA.R N L
        + (OMA.R N k) ^ 2 + (OMA.R N L) ^ 2 := by
  have h4 := OMA.four_sum (fun x y : Fin N => if x.val + k < y.val then (1 : ℤ) else 0)
    (fun x y : Fin N => if x.val + L < y.val then (1 : ℤ) else 0)
  simp only [Fintype.card_fin, OMA.U_range] at h4
  rw [← h4]
  simp only [OMA.pt N k L h]

theorem OMA.U_closed (j m : ℕ) : 2 * OMA.R (j + m) j = (m : ℤ) * (m - 1) := by
  induction m with
  | zero =>
    rw [show OMA.R (j + 0) j = 0 from
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => if_neg (by simp at hy; omega)]
    simp
  | succ m ih =>
    have hs : OMA.R (j + (m + 1)) j = OMA.R (j + m) j + m := by
      unfold OMA.R
      rw [← add_assoc]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      have c2 : (∑ y ∈ Finset.range (j + m), if j + m + j < y then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => if_neg (by simp at hy; omega)
      have c3 : (if j + m + j < j + m then (1 : ℤ) else 0) = 0 := if_neg (by omega)
      rw [c2, c3, Finset.sum_boole, show Finset.filter (fun x => x + j < j + m) (Finset.range (j + m)) =
        Finset.range m by ext; simp; omega, Finset.card_range]
      ring
    rw [hs]
    push_cast
    linarith

theorem OMA.T_closed (m k : ℕ) (hk : 1 ≤ k) :
    (4 * (OMA.S_oeis_a233330.T (k + m + 1) k : ℤ)) =
      4 * ((k : ℤ) + m) ^ 4 - 4 * ((k : ℤ) + m) ^ 2 * ((m : ℤ) * (m - 1) + ((k : ℤ) - 1) * (k - 2))
        + ((m : ℤ) * (m - 1)) ^ 2 + (((k : ℤ) - 1) * (k - 2)) ^ 2 := by
  unfold OMA.S_oeis_a233330.T
  push_cast
  rw [OMA.key _ _ _ (by omega), show k + m + 1 - 1 = k + m by omega,
    show k + m + 1 - k = m + 1 by omega]
  have hU := OMA.U_closed k m
  have hV := OMA.U_closed (m + 1) (k - 1)
  rw [show m + 1 + (k - 1) = k + m by omega, show ((k - 1 : ℕ) : ℤ) = k - 1 by omega] at hV
  push_cast
  linear_combination (-4 * ((k : ℤ) + m) ^ 2 + (2 * OMA.R (k + m) k + (m : ℤ) * (m - 1))) * hU
    + (-4 * ((k : ℤ) + m) ^ 2 + (2 * OMA.R (k + m) (m + 1) + ((k : ℤ) - 1) * (k - 1 - 1))) * hV

theorem OMA.solution : type_of% @OMA.S_oeis_a233330.main := by
  intro n k hk hn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.reduceSubDiff]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m + 1 := ⟨n - k - 1, by omega⟩
  have := OMA.T_closed m k hk
  have := OMA.T_closed (m + 1) k hk
  have := OMA.T_closed (m + 2) k hk
  have := OMA.T_closed (m + 3) k hk
  have := OMA.T_closed (m + 4) k hk
  have := OMA.T_closed (m + 5) k hk
  simp only [add_assoc, Nat.reduceAdd] at *
  push_cast at *
  linarith
