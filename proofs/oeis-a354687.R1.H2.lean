
import OMAReductions.R_oeis_a354687_R1
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a354687

private theorem next_spec (l : List ℕ) (h : 2 ≤ l.getD 0 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 0 0) ∧
      Int.natAbs ((next l : ℤ) - l.getD 0 0) ∉ diffs l := by
  let v := l.getD 0 0
  let k := v * (l.sum + (diffs l).sum + 2)
  have hv : 2 ≤ v := h
  have hk : 2 * (l.sum + (diffs l).sum + 2) ≤ k := Nat.mul_le_mul_right _ hv
  have hk' : l.sum < k := by omega
  have hvk : v ≤ k := by
    have := Nat.le_mul_of_pos_right v (by omega : 0 < l.sum + (diffs l).sum + 2)
    exact this
  have hdiff : Int.natAbs ((k : ℤ) - v) = k - v := by
    exact Int.natAbs_natCast_sub_natCast_of_ge hvk
  have hv' : v ≤ l.sum := by
    have hv'' : v ∈ l := by
      dsimp [v]
      cases l with
      | nil => simp at h
      | cons a l => simp
    exact List.le_sum_of_mem hv''
  have hd' : Int.natAbs ((k : ℤ) - v) ∉ diffs l := by
    rw [hdiff]
    intro hh
    have := List.le_sum_of_mem hh
    omega
  have hnot : k ∉ l := by
    intro hh
    have := List.le_sum_of_mem hh
    omega
  have hg : 1 < Nat.gcd k v := by
    have hvd : v ∣ k := dvd_mul_right _ _
    rw [Nat.gcd_eq_right hvd]
    omega
  have hn : {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
      Int.natAbs ((k : ℤ) - l.getD 0 0) ∉ diffs l}.Nonempty :=
    ⟨k, by omega, hnot, hg, hd'⟩
  exact Nat.sInf_mem hn

private theorem inv (k : ℕ) :
    (∀ x ∈ terms k, 1 ≤ x) ∧ 2 ≤ (terms k).getD 0 0 ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨ha, hd, hu⟩ := ih
    obtain ⟨hp, hn, hg, _⟩ := next_spec (terms k) hd
    have hx : 2 ≤ next (terms k) := by
      have := Nat.le_of_dvd hp (Nat.gcd_dvd_left (next (terms k)) ((terms k).getD 0 0))
      omega
    simp only [terms, List.mem_cons, List.getD_cons_zero, List.nodup_cons]
    exact ⟨fun x h => h.elim (fun e => e ▸ (by omega : 1 ≤ next (terms k))) (ha x), hx, hn, hu⟩

private theorem len (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem stable (n k : ℕ) (hn : 1 ≤ n) (h : n ≤ k) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : n = k+1
    · subst n; rfl
    · have hnk : n ≤ k := by omega
      rw [terms, List.reverse_cons, List.getD_append]
      · exact ih hnk
      · simp only [List.length_reverse, len]; omega

theorem OMA.solution : OMA.R_oeis_a354687_R1.H2 := by
  intro n hn m hm eq
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  let k := max n m
  have hn' : n ≤ k := le_max_left _ _
  have hm' : m ≤ k := le_max_right _ _
  have hnk : n-1 < (terms k).reverse.length := by rw [List.length_reverse, len]; omega
  have hmk : m-1 < (terms k).reverse.length := by rw [List.length_reverse, len]; omega
  rw [stable n k hn hn', stable m k hm hm', List.getD_eq_getElem _ _ hnk,
    List.getD_eq_getElem _ _ hmk] at eq
  have hu : (terms k).reverse.Nodup := List.nodup_reverse.mpr (inv k).2.2
  have hidx : n - 1 = m - 1 := hu.getElem_inj_iff.mp eq
  omega
