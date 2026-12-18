import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
import Mathlib

/-! Double counting: the incidences between `A` and `B'` number `4 |A|`, so some point of `B'`
lies in at least `4 |A| / |B'|` of the sets `W u`; combined with `|B'|^2 ≤ C n` and
`12 n ≤ c |A|` this gives the bound. -/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB hA
  classical
  have hsum : ∑ a ∈ B', (A.filter (fun u => a ∈ W u)).card = 4 * A.card := by
    have h1 : ∀ a ∈ B', (A.filter (fun u => a ∈ W u)).card = ∑ u ∈ A, if a ∈ W u then 1 else 0 := by
      intro a _; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ A, (∑ a ∈ B', if a ∈ W u then 1 else 0) = 4 := by
      intro u hu
      rw [← Finset.card_filter]
      have : B'.filter (fun a => a ∈ W u) = W u := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(hW u hu).1 h, h⟩⟩
      rw [this, (hW u hu).2]
    rw [Finset.sum_congr rfl h2]; simp [mul_comm]
  have hApos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h] at hA; omega
    · exact h
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hApos
  have hBne : B'.Nonempty := by
    have : (W u0).card = 4 := (hW u0 hu0).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (W u0).card)
    exact ⟨x, (hW u0 hu0).1 hx⟩
  have hex : ∃ a ∈ B', 4 * A.card ≤ (A.filter (fun u => a ∈ W u)).card * B'.card := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty hBne hcon
    rw [← Finset.sum_mul, hsum] at this
    simp at this
    nlinarith [this]
  obtain ⟨a, haB, hale⟩ := hex
  refine ⟨a, haB, ?_⟩
  set s := (A.filter (fun u => a ∈ W u)).card
  set b := B'.card
  set m := A.card
  have h1 : 16 * m ^ 2 ≤ s ^ 2 * b ^ 2 := by
    have := Nat.mul_le_mul hale hale
    nlinarith
  have h2 : (c * m) ^ 2 ≤ (c * m) ^ 2 := le_rfl
  have h3 : 12 * n * (12 * n) ≤ (c * m) * (c * m) := Nat.mul_le_mul hA hA
  have h4 : n * (2304 * n) ≤ n * (c ^ 2 * C * s ^ 2) := by
    have e1 : c ^ 2 * s ^ 2 * b ^ 2 ≤ c ^ 2 * s ^ 2 * (C * n) :=
      Nat.mul_le_mul_left _ hB
    have e2 : c ^ 2 * (16 * m ^ 2) ≤ c ^ 2 * (s ^ 2 * b ^ 2) := Nat.mul_le_mul_left _ h1
    calc n * (2304 * n) = 16 * (12 * n * (12 * n)) := by ring
      _ ≤ 16 * ((c * m) * (c * m)) := Nat.mul_le_mul_left _ h3
      _ = c ^ 2 * (16 * m ^ 2) := by ring
      _ ≤ c ^ 2 * (s ^ 2 * b ^ 2) := e2
      _ = c ^ 2 * s ^ 2 * b ^ 2 := by ring
      _ ≤ c ^ 2 * s ^ 2 * (C * n) := e1
      _ = n * (c ^ 2 * C * s ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hn
