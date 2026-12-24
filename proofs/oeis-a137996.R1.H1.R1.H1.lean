import OMAReductions.R_oeis_a137996_R1_H1_R1
import Mathlib

private def rt (m : ℕ) : ℕ :=
  [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0

private def pr (m : ℕ) : Bool :=
  2 < m && m % 2 != 0 && m < (rt m + 1) * (rt m + 1) &&
    (List.range (rt m / 2)).all fun i => m % (2 * i + 3) != 0

private lemma ps {m : ℕ} (h : pr m = true) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨h2, ho⟩, hm⟩, h⟩ := h
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have z := Nat.mod_eq_zero_of_dvd hdvd
  by_cases e : d % 2 = 0
  · have := Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero e)
    omega
  · have l : d < rt m + 1 := by nlinarith
    have := h ((d - 3) / 2) (by omega)
    rw [show 2 * ((d - 3) / 2) + 3 = d by omega] at this
    exact this z

private abbrev A (j : ℕ) : Prop :=
  ∃ k < 125, k * (k + 1) / 2 = 2 * j + 218 ∨
    2 * j + 218 - k * (k + 1) / 2 + k * (k + 1) / 2 = 2 * j + 218 ∧
      pr (2 * j + 218 - k * (k + 1) / 2) = true

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a137996_R1_H1_R1.H1 := by
  have : ∀ a < 39, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn e
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 218 := ⟨(n - 218) / 2, by obtain ⟨k, rfl⟩ := e; omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  unfold OMA.S_oeis_a137996.IsPrimeOrZeroPlusTriangular
  obtain ⟨k, -, h | ⟨h, p⟩⟩ := h
  · exact ⟨0, k, Or.inl rfl, (zero_add _).trans h⟩
  · exact ⟨_, k, Or.inr (ps p), h⟩
