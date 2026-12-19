import OMAStatements.S_arxiv_2208_05630
import Mathlib

open OMA.S_arxiv_2208_05630

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro step _
  set k := step.val + 1
  have h := (AddSubgroup.zmultiples ((k : ℕ) : ZMod n)).index_mul_card
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega), Nat.card_zmod] at h
  have hg : 0 < n / n.gcd k := Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
  have h2 : Nat.gcd k n * (n / n.gcd k) = n := by
    rw [Nat.gcd_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  exact Nat.eq_of_mul_eq_mul_right hg (h.trans h2.symm)
