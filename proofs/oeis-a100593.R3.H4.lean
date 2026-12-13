import OMAReductions.R_oeis_a100593_R3

open OMA.S_oeis_a100593
open scoped Classical

theorem OMA.solution :
    OMA.R_oeis_a100593_R3.H4 := by
  have hsemi_iff : ∀ n : ℕ, Semiprime n ↔
      ∃ p ∈ Finset.range (n + 1), ∃ q ∈ Finset.range (n + 1), p.Prime ∧ q.Prime ∧ n = p * q := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, rfl⟩
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hq1 : 1 ≤ q := hq.one_lt.le
      refine ⟨p, Finset.mem_range.mpr ?_, q, Finset.mem_range.mpr ?_, hp, hq, rfl⟩
      · nlinarith
      · nlinarith
    · rintro ⟨p, _, q, _, hp, hq, heq⟩
      exact ⟨p, q, hp, hq, heq⟩
  unfold OMA.R_oeis_a100593_R3.H4 ways
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs
  simp only [Finset.mem_range] at hs
  rintro ⟨h1, h2⟩
  rw [hsemi_iff] at h1 h2
  have hdec : ∀ s : ℕ, s < 17 →
      ¬ ((∃ p ∈ Finset.range (s + 1), ∃ q ∈ Finset.range (s + 1), p.Prime ∧ q.Prime ∧ s = p * q) ∧
         (∃ p ∈ Finset.range (33 - s + 1), ∃ q ∈ Finset.range (33 - s + 1), p.Prime ∧ q.Prime ∧ 33 - s = p * q)) := by
    decide
  exact hdec s hs ⟨h1, h2⟩
