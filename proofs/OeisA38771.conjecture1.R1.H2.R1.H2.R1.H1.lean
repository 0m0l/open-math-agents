import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA38771.conjecture1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA38771.conjecture1.R1.H2.R1.H2.R1

/-!
Bridge. Given `ε > 0`, take `m = ⌈1 / ε⌉ + 1`, so `1 / m < ε`; then `m q r ≤ (2 m + 1) p ^ 2`
gives `q r ≤ (2 + 1 / m) p ^ 2 ≤ (2 + ε) p ^ 2`.
-/

namespace OMAA38771H1

lemma key (X P m : ℕ) (ε : ℝ) (hε : 0 < ε) (hm : 1 / ε < (m : ℝ)) (h : m * X ≤ (2 * m + 1) * P) :
    (X : ℝ) ≤ (2 + ε) * (P : ℝ) := by
  have h' : (m : ℝ) * X ≤ (2 * m + 1) * P := by exact_mod_cast h
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hε] at hm
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith

end OMAA38771H1

open OMAA38771H1 in
theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1.H1
  intro h ε hε
  have hm : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  obtain ⟨N, hN⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, r, hqr, hb⟩ := hN n hn
  refine ⟨q, r, hqr, ?_⟩
  have := key (q * r) (Nat.nth Nat.Prime n ^ 2) _ ε hε hm hb
  push_cast at this
  exact this
