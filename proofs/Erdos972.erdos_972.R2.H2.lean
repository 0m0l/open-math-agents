import OMAReductions.R_Erdos972_erdos_972_R2
import Mathlib

/-! `q ≤ α p < q + 1` means `q = ⌊α p⌋₊`; keep the same infinite set of pairs. -/

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H2 := by
  intro h α hα hirr
  obtain ⟨S, hS, hpq⟩ := h α hα hirr
  refine ⟨S, hS, fun pq hmem => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hpq pq hmem
  have hfl : ⌊α * pq.1⌋₊ = pq.2 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨h3, h4⟩
  exact ⟨⟨h1, by rw [hfl]; exact h2⟩, hfl.symm⟩
