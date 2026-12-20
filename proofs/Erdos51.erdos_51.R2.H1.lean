import OMAReductions.R_Erdos51_erdos_51_R2
import Mathlib
open Filter
private theorem bridge {A : Set ℕ} (hA : A.Infinite) (n : A → ℕ)
    (hn : ∀ K : ℕ, ∃ N : ℕ, ∀ a : A, N ≤ (a : ℕ) → K * (a : ℕ) ≤ n a) :
    Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := hn K
  obtain ⟨x, hx, hxN⟩ := hA.exists_gt N
  let a₀ : A := ⟨x, hx⟩
  filter_upwards [eventually_ge_atTop a₀] with a ha
  have haN : N ≤ (a : ℕ) := by
    have : x ≤ (a : ℕ) := ha
    omega
  have hapos : (0 : ℝ) < (a : ℕ) := by
    have : x ≤ (a : ℕ) := ha
    exact_mod_cast (show 0 < (a : ℕ) by omega)
  apply hK.trans
  apply (le_div_iff₀ hapos).2
  exact_mod_cast hN a haN

/-! Agent: codex
Model: gpt-6.2-astra
-/
theorem OMA.solution : OMA.R_Erdos51_erdos_51_R2.H1 := by
  intro h
  obtain ⟨A, n, hA, hn, hb⟩ := h
  exact ⟨A, n, hA, hn, bridge hA n hb⟩
