import OMAReductions.R_oeis_a338472_R1_H2_R2
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The necessary direction of Giuga's criterion. Modulo a prime divisor q of n,
the sum consists of n/q complete residue blocks. Its value can be -1 only if
each block contributes -1 and the number of blocks is 1 modulo q.
-/

namespace GiugaBlocks

open Finset

variable {q : ℕ} [Fact q.Prime]

private lemma add_zero_term (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∑ i ∈ range n, (i : ZMod q)^k) = ∑ i ∈ Ioo 0 n, (i : ZMod q)^k := by
  have h : range n = insert 0 (Ioo 0 n) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [h, sum_insert (by simp), Nat.cast_zero, zero_pow hk.ne', zero_add]

private lemma one_block (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range q, (i : ZMod q)^k) = if q - 1 ∣ k then -1 else 0 := by
  rw [add_zero_term q k (Fact.out : q.Prime).pos hk]
  have h : (∑ u : (ZMod q)ˣ, (u : ZMod q)^k) = ∑ i ∈ Ioo 0 q, (i : ZMod q)^k := by
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_Ioo.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero),
        ZMod.val_lt _⟩
    · intro u _ v _ huv
      exact Units.ext (by simpa using congrArg (fun i : ℕ => (i : ZMod q)) huv)
    · intro i hi
      obtain ⟨hi₀, hiq⟩ := mem_Ioo.mp hi
      have hne : (i : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hi₀ hiq
      exact ⟨Units.mk0 (i : ZMod q) hne, mem_univ _, ZMod.val_cast_of_lt hiq⟩
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [← h, FiniteField.sum_pow_units, ZMod.card]

private lemma blocks (m k : ℕ) :
    (∑ i ∈ range (q*m), (i : ZMod q)^k) =
      (m : ZMod q) * ∑ i ∈ range q, (i : ZMod q)^k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp

end GiugaBlocks

open GiugaBlocks

theorem OMA.solution : OMA.R_oeis_a338472_R1_H2_R2.H1 := by
  intro n hn h q hq hqn
  let _ : Fact q.Prime := ⟨hq⟩
  have hk : 0 < n - 1 := by omega
  have hm : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos
  have hs : 1 + (∑ i ∈ Finset.range n, (i : ZMod q)^(n-1)) = 0 := by
    rw [add_zero_term n _ (by omega) hk]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ q).mpr (dvd_trans hqn h)
  have hb := blocks (q := q) (n / q) (n - 1)
  rw [Nat.mul_div_cancel' hqn, one_block _ hk] at hb
  rw [hb] at hs
  split_ifs at hs with hd
  · refine ⟨?_, ?_⟩
    · have he : n / q - 1 = n - 1 - (q - 1) * (n / q) := by
        rw [Nat.sub_mul, one_mul, Nat.mul_div_cancel' hqn]
        have hle : n / q ≤ n := Nat.div_le_self _ _
        omega
      rw [he]
      exact Nat.dvd_sub hd (dvd_mul_right _ _)
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm, Nat.cast_one]
      simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hs
  · simp at hs
