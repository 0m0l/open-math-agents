import OMAStatements.S_oeis_a352446
import Mathlib

open Finset OMA.S_oeis_a352446

lemma cs_formula (m L : ℕ) : consecSum m L * 2 + L = L * (2 * m + L) := by
  induction L with
  | zero => simp [consecSum]
  | succ L ih =>
    unfold consecSum at *
    rw [sum_range_succ]
    nlinarith [ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a352446.main := by
  intro n hn
  have hL : a n = ∑ p ∈ ((Icc 1 n) ×ˢ (Icc 1 n)).filter
      (fun p : ℕ × ℕ => Even p.2 ∧ consecSum p.1 p.2 = n), p.2 := by
    rw [a, sum_filter, sum_product]
    simp only [sum_filter]
  have hR : (∑ k ∈ Icc 1 n, ∑ j ∈ range (n + 1),
      if k * (2 * k + 1) + 2 * k * j = n then 2 * k else 0) =
      ∑ p ∈ ((Icc 1 n) ×ˢ (range (n + 1))).filter
      (fun p : ℕ × ℕ => p.1 * (2 * p.1 + 1) + 2 * p.1 * p.2 = n), 2 * p.1 := by
    rw [sum_filter, sum_product]
  rw [hL, hR]
  apply sum_nbij' (fun p => (p.2 / 2, p.1 - 1)) (fun q => (q.2 + 1, 2 * q.1))
  all_goals rintro ⟨m, L⟩ hp; simp only [mem_filter, mem_product, mem_Icc, mem_range, Prod.mk.injEq] at hp ⊢
  · obtain ⟨⟨⟨hm1, hmn⟩, hL1, hLn⟩, ⟨k, rfl⟩, hcs⟩ := hp
    have hf := cs_formula m (k + k)
    rw [hcs] at hf
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rw [show (k + k) / 2 = k by omega, show m' + 1 - 1 = m' by omega]
    nlinarith [hf]
  · obtain ⟨⟨⟨hk1, hkn⟩, hjn⟩, he⟩ := hp
    have hf := cs_formula (L + 1) (2 * m)
    refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, ⟨m, by ring⟩, by nlinarith [hf, he]⟩ <;> nlinarith [he]
  all_goals try obtain ⟨_, ⟨k, rfl⟩, _⟩ := hp
  all_goals omega
