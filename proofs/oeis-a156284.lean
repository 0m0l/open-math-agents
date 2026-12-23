import OMAStatements.S_oeis_a156284
import Mathlib
open OMA.S_oeis_a156284 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hP hQ h
  wlog hle : p ≤ q generalizing p q
  · exact this q p hQ hP (by omega) (by omega)
  obtain ⟨hp, hpo, hps⟩ := hP
  obtain ⟨hq, hqo, hqs⟩ := hQ
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rw [Nat.odd_iff] at hpo hqo
  rcases eq_or_lt_of_le hle with heq | hlt
  · subst heq
    cases k with
    | zero => simp at h; omega
    | succ k =>
      rw [pow_succ] at h
      cases k with
      | zero => simp at h; omega
      | succ k => rw [pow_succ] at h; omega
  · have hk : 3 ≤ k := by
      by_contra hk
      interval_cases k <;> simp at h <;> omega
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [Survives] at hqs
    apply hqs k hk (by omega) (by omega)
    rw [show 2 ^ k - q = p by omega]
    exact ⟨hp, hps⟩
