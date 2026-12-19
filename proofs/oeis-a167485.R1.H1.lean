import OMAReductions.R_oeis_a167485_R1
import Mathlib

private lemma a167485_prefix_closed {l : List ℕ} (hs : l.Pairwise (· < ·)) (j x y : ℕ)
    (hx : x ∈ l.take j) (hy : y ∈ l) (hyx : y < x) : y ∈ l.take j := by
  have hp := (List.pairwise_append.mp ((List.take_append_drop j l) ▸ hs)).2.2
  have hy' : y ∈ l.take j ∨ y ∈ l.drop j := by
    rw [← List.mem_append, List.take_append_drop]; exact hy
  rcases hy' with hy' | hy'
  · exact hy'
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt hyx)) (hp x hx y hy'))

private lemma a167485_small_sum (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hpos : ∀ x ∈ l, 0 < x)
    (hc : ∀ x ∈ l, ∀ y, 0 < y → y ∣ x → y ∈ l) : l.sum ≠ 2 ∧ l.sum ≠ 5 := by
  have aux : l.sum = 2 ∨ l.sum = 5 → False := by
    intro hsum
    cases l with
    | nil => simp at hsum
    | cons x xs =>
      have h1 : 1 ∈ x :: xs := hc x (by simp) 1 (by decide) (one_dvd x)
      have hxpos := hpos x (by simp)
      have hxs := (List.pairwise_cons.mp hs).1
      have hx : x = 1 := by
        rcases List.mem_cons.mp h1 with he | he
        · exact he.symm
        · have := hxs 1 he; omega
      subst x
      cases xs with
      | nil => simp at hsum
      | cons y ys =>
        have hy : 1 < y := hxs y (by simp)
        cases ys with
        | nil =>
          have hy4 : y = 4 := by simp at hsum; omega
          subst y
          have h2 : 2 ∈ [1, 4] := hc 4 (by simp) 2 (by decide) (by decide)
          simp at h2
        | cons z zs =>
          have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 z (by simp)
          simp only [List.sum_cons] at hsum
          omega
  exact ⟨fun h => aux (Or.inl h), fun h => aux (Or.inr h)⟩

private lemma a167485_divisor_prefix (m j : ℕ) (hm : 0 < m) :
    (((Nat.divisors m).sort (· ≤ ·)).take j).sum ≠ 2 ∧
    (((Nat.divisors m).sort (· ≤ ·)).take j).sum ≠ 5 := by
  let l := (Nat.divisors m).sort (· ≤ ·)
  have hl : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  apply a167485_small_sum (l.take j) (hl.take)
  · intro x hx
    have hx' : x ∣ m ∧ m ≠ 0 := Nat.mem_divisors.mp ((Finset.mem_sort _).mp (List.mem_of_mem_take hx))
    exact Nat.pos_of_dvd_of_pos hx'.1 hm
  · intro x hx y hy hyx
    have hx' : x ∣ m := (Nat.mem_divisors.mp ((Finset.mem_sort _).mp (List.mem_of_mem_take hx))).1
    have hy' : y ∈ l := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨hyx.trans hx', by omega⟩)
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hx' hm
    rcases (Nat.le_of_dvd hxpos hyx).eq_or_lt with he | hlt
    · simpa [he] using hx
    · exact a167485_prefix_closed hl j x y hx hy' hlt

/-!
Agent: codex
Model: gpt-6.2-astra
Credit: divisor prefix closure and small sums
-/

theorem OMA.solution : OMA.R_oeis_a167485_R1.H1 :=
  fun m hm j => a167485_divisor_prefix m j hm
