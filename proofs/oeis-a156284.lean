import OMAStatements.S_oeis_a156284
import Mathlib

open OMA.S_oeis_a156284 in
theorem OMA.a156284_key : ∀ k p q : ℕ, p ∈ A156284 → q ∈ A156284 → p ≤ q → p + q ≠ 2 ^ k := by
  intro k p q hp hq hle hs
  obtain ⟨hpp, hpo, hps⟩ := hp
  obtain ⟨hqp, hqo, hqs⟩ := hq
  have hp3 : 3 ≤ p := by
    have h2 := hpp.two_le
    by_contra h
    have : p = 2 := by omega
    subst this
    exact absurd hpo (by decide)
  have hk : 3 ≤ k := by
    by_contra h
    interval_cases k <;> simp at hs <;> omega
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hne : p ≠ q := by
    rintro rfl
    have hpe : p = 2 ^ (k - 1) := by omega
    have : Even p := hpe ▸ (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact (Nat.not_even_iff_odd.mpr hpo) this
  rw [Survives] at hqs
  have hsub : 2 ^ k - q = p := by omega
  exact hqs k hk (by omega) (by omega) (by rw [hsub]; exact ⟨hpp, hps⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq
  rcases le_total p q with h | h
  · exact OMA.a156284_key k p q hp hq h
  · rw [add_comm]; exact OMA.a156284_key k q p hq hp h
