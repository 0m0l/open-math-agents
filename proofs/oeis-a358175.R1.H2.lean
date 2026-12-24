import OMAReductions.R_oeis_a358175_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H2 := by
  have total (k : ℕ) : 1 < ((terms k).map aliquot).sum := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [terms, List.map_cons, List.sum_cons]
      exact ih.trans_le (Nat.le_add_left _ _)
  have push (k : ℕ) : ∃ y, terms (k+1) = y :: terms k ∧ 0 < y ∧ y ∉ terms k := by
    let l := terms k
    let j := (l.map aliquot).sum
    have hj : 1 < j := total k
    have big : l.sum < (l.sum + 1) * j :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
    have h : {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x j}.Nonempty := by
      refine ⟨(l.sum + 1) * j, by omega, fun hm => big.not_ge (List.le_sum_of_mem hm), ?_⟩
      rwa [Nat.gcd_eq_right (Nat.dvd_mul_left _ _)]
    exact ⟨_, rfl, (Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩
  have len (n : ℕ) : (terms n).reverse.length = n + 3 := by
    rw [List.length_reverse]
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨y, hy, _⟩ := push k
      rw [hy, List.length_cons, ih, Nat.add_right_comm]
  have nd (n : ℕ) : (terms n).Nodup := by
    induction n with
    | zero =>
      change ([(3:ℕ),(2:ℕ),(1:ℕ)]).Nodup
      decide
    | succ k ih =>
      obtain ⟨y, hy, _, hf⟩ := push k
      rw [hy]
      exact List.nodup_cons.mpr ⟨hf, ih⟩
  have read (n k : ℕ) (hn : 1 ≤ n) (hk : (n-1) ≤ k) :
      a n = (terms k).reverse[n - 1]'(by rw [len]; omega) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [a, List.getD_eq_getElem _ _ (by rw [len]; omega)]
    | succ k h ih =>
      have hpre : (terms k).reverse <+: (terms (k + 1)).reverse := by
        obtain ⟨y, hy, _⟩ := push k
        rw [hy, List.reverse_cons]
        exact List.prefix_append _ _
      exact ih.trans (hpre.getElem (i := n - 1) (by rw [len]; omega))
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [read i (i+j) hi (by omega), read j (i+j) hj (by omega)] at he
  have hnd : (terms (i+j)).reverse.Nodup := List.nodup_reverse.mpr (nd _)
  have := hnd.getElem_inj_iff.mp he
  omega
