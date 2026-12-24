import OMAReductions.R_oeis_a365642_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a365642

theorem OMA.solution : OMA.R_oeis_a365642_R1.H2 := by
  have can (x y : ℕ) (t : List ℕ) (hp : 0 < x) (hq : 0 < y) :
      ∃ z, step (x::y::t) = z :: x :: y :: t ∧ 0 < z ∧ z ∉ x::y::t := by
    let l := x :: y :: t
    have big : l.sum < (x+y)^(l.sum+1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ x+y) _)))
    have h : {b : ℕ | 0 < b ∧ b.primeFactors ⊆ (x+y).primeFactors ∧ b ∉ l}.Nonempty := by
      refine ⟨(x+y)^(l.sum+1), by omega, ?_, fun hm => big.not_ge (List.le_sum_of_mem hm)⟩
      rw [Nat.primeFactors_pow _ (by omega)]
    exact ⟨_, rfl, (Nat.sInf_mem h).1, (Nat.sInf_mem h).2.2⟩
  have shape (k : ℕ) : ∃ x y t, lst k = x :: y :: t ∧ 0 < x ∧ 0 < y := by
    induction k with
    | zero => exact ⟨2,1,[],rfl,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨x,y,t,h,hp,hq⟩ := ih
      obtain ⟨z,hz,hh,_⟩ := can x y t hp hq
      rw [lst, h]
      exact ⟨z,x,y::t,hz,hh,hp⟩
  have push (k : ℕ) : ∃ y, lst (k+1) = y :: lst k ∧ 0 < y ∧ y ∉ lst k := by
    obtain ⟨x,y,t,h,hp,hq⟩ := shape k
    rw [lst, h]
    exact can x y t hp hq
  have len (n : ℕ) : (lst n).reverse.length = n + 2 := by
    rw [List.length_reverse]
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨y, hy, _⟩ := push k
      rw [hy, List.length_cons, ih, Nat.add_right_comm]
  have nd (n : ℕ) : (lst n).Nodup := by
    induction n with
    | zero =>
      change ([(2:ℕ),(1:ℕ)]).Nodup
      decide
    | succ k ih =>
      obtain ⟨y, hy, _, hf⟩ := push k
      rw [hy]
      exact List.nodup_cons.mpr ⟨hf, ih⟩
  have read (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
      a n = (lst k).reverse[n - 1]'(by rw [len]; omega) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [a, List.getD_eq_getElem _ _ (by rw [len]; omega)]
    | succ k h ih =>
      have hpre : (lst k).reverse <+: (lst (k + 1)).reverse := by
        obtain ⟨y, hy, _⟩ := push k
        rw [hy, List.reverse_cons]
        exact List.prefix_append _ _
      exact ih.trans (hpre.getElem (i := n - 1) (by rw [len]; omega))
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [read i (i+j) hi (by omega), read j (i+j) hj (by omega)] at he
  have hnd : (lst (i+j)).reverse.Nodup := List.nodup_reverse.mpr (nd _)
  have := hnd.getElem_inj_iff.mp he
  omega
