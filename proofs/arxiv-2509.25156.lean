import OMAStatements.S_arxiv_2509_25156
import Mathlib

-- Lemma lem:descent of arXiv:2509.25156. By induction on m, the one-line notation of
-- w_0^P s_1 ... s_m (0-indexed) is n, n - 1, ..., n - m + 1, 0, n - m, ..., 1: each right factor
-- s_{m+1} exchanges the entries at positions m and m + 1. Every adjacent pair descends except
-- the pair at positions m, m + 1 (0 followed by n - m), i.e. except s_{m+1} = s_k.

namespace OMA.Proof_arxiv_2509_25156

open Equiv OMA.S_arxiv_2509_25156

lemma val_ofNat_of_le {n a : ℕ} (h : a ≤ n) : (Fin.ofNat (n + 1) a : ℕ) = a := by
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

lemma w0P_val (n : ℕ) (i : Fin (n + 1)) :
    ((w0P n i : Fin (n + 1)) : ℕ) = if (i : ℕ) = 0 then 0 else n + 1 - i := by
  unfold w0P
  rw [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, finRotate_symm_apply, Fin.coe_sub_one]
  have hi := i.isLt
  by_cases h : (i : ℕ) = 0
  · have h0 : i = 0 := Fin.ext h
    simp [h0]
  · have h0 : i ≠ 0 := fun e => h (by simp [e])
    simp only [h0, if_false, h]
    omega

lemma P_val (n m : ℕ) (hm : m ≤ n) (i : Fin (n + 1)) :
    ((w0P n * ((List.range m).map (fun i => s n (i + 1))).prod) i : ℕ) =
      if (i : ℕ) < m then n - i else if (i : ℕ) = m then 0 else n + 1 - i := by
  induction m generalizing i with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil, mul_one]
    rw [w0P_val]
    have hi := i.isLt
    split_ifs <;> omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← mul_assoc, Perm.mul_apply, ih (by omega)]
    have h1 : (Fin.ofNat (n + 1) m : ℕ) = m := val_ofNat_of_le (by omega)
    have h2 : (Fin.ofNat (n + 1) (m + 1) : ℕ) = m + 1 := val_ofNat_of_le hm
    have hs : s n (m + 1) = swap (Fin.ofNat (n + 1) m) (Fin.ofNat (n + 1) (m + 1)) := by
      simp [s]
    rw [hs, swap_apply_def]
    have hi := i.isLt
    by_cases ha : (i : ℕ) = m
    · have ha' : i = Fin.ofNat (n + 1) m := Fin.ext (by rw [h1, ha])
      rw [if_pos ha', h2]
      split_ifs <;> omega
    · have ha' : i ≠ Fin.ofNat (n + 1) m := fun e => ha (by rw [e, h1])
      rw [if_neg ha']
      by_cases hb : (i : ℕ) = m + 1
      · have hb' : i = Fin.ofNat (n + 1) (m + 1) := Fin.ext (by rw [h2, hb])
        rw [if_pos hb', h1]
        split_ifs <;> omega
      · have hb' : i ≠ Fin.ofNat (n + 1) (m + 1) := fun e => hb (by rw [e, h2])
        rw [if_neg hb']
        split_ifs <;> omega

theorem main_proof : ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    ∀ j : ℕ, 1 ≤ j → j ≤ n → j ≠ k → IsRightDescent n (w n k) j := by
  intro n k hk hkn j hj1 hjn hjk
  unfold IsRightDescent w
  rw [Fin.lt_def, P_val n (k - 1) (by omega), P_val n (k - 1) (by omega),
    val_ofNat_of_le hjn, val_ofNat_of_le (by omega : j - 1 ≤ n)]
  split_ifs <;> omega

end OMA.Proof_arxiv_2509_25156

open OMA.Proof_arxiv_2509_25156 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25156.main := main_proof
