
import OMAReductions.R_oeis_a352943_R1
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a352943

private theorem top2_ge (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ top2 l := by
  let s := l.insertionSort (· ≥ ·)
  have hs : x ∈ s := (List.mem_insertionSort (· ≥ ·)).mpr hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
  have h0 : 0 < s.length := by omega
  have hle : s[i] ≤ s[0] :=
    (List.sortedGE_insertionSort (l := l)).getElem_ge_getElem_of_le (hi := hi) (hj := h0) (Nat.zero_le i)
  rw [he] at hle
  change x ≤ s.getD 0 0 + s.getD 1 0
  rw [List.getD_eq_getElem _ _ h0]
  omega

private theorem next_spec (l : List ℕ) (h : 2 ≤ top2 l) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (top2 l) := by
  let v := top2 l
  let k := v * (l.sum + 1)
  have hk : l.sum < k := by
    have hh := Nat.le_mul_of_pos_left (l.sum + 1) (by omega : 0 < v)
    omega
  have hn : k ∉ l := by
    intro hh
    have := List.le_sum_of_mem hh
    omega
  have hg : 1 < Nat.gcd k v := by
    have hv : v ∣ k := dvd_mul_right _ _
    rw [Nat.gcd_eq_right hv]
    omega
  have hs : {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (top2 l)}.Nonempty :=
    ⟨k, by omega, hn, hg⟩
  exact Nat.sInf_mem hs

private theorem inv (k : ℕ) : (∀ x ∈ terms k, 1 ≤ x) ∧ 2 ∈ terms k ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨ha, ht, hu⟩ := ih
    obtain ⟨hp, hn, hg⟩ := next_spec (terms k) (top2_ge _ ht)
    exact ⟨by simpa only [terms, List.mem_cons, forall_eq_or_imp] using
      (show 1 ≤ next (terms k) ∧ ∀ x ∈ terms k, 1 ≤ x from ⟨hp, ha⟩),
      by simp [terms, ht], by simpa only [terms, List.nodup_cons] using ⟨hn, hu⟩⟩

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
    · subst n; simp [a]
    · have hnk : n ≤ k := by omega
      rw [terms, List.reverse_cons, List.getD_append]
      · exact ih hnk
      · simp only [List.length_reverse, len]; omega

theorem OMA.solution : OMA.R_oeis_a352943_R1.H2 := by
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
