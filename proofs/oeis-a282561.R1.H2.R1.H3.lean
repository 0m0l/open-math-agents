import OMAReductions.R_oeis_a282561_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_oeis_a282561

theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H3 := by
  intro n x y v hv hs hn h
  subst n
  let S := {t : ℕ × ℕ × ℕ × ℕ | P (x^2 + y^2 + v^2) t.1 t.2.1 t.2.2.1 t.2.2.2}
  change S.ncard = 1 at h
  obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp h
  have h₁ : (x, y, v, 0) ∈ S := by
    change P _ x y v 0
    exact ⟨by ring, hs, 2 * v, by ring⟩
  have h₂ : (x, y, 0, v) ∈ S := by
    change P _ x y 0 v
    exact ⟨by ring, hs, v, by ring⟩
  rw [ht, Set.mem_singleton_iff] at h₁ h₂
  exact hv.ne' (congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1) (h₁.trans h₂.symm))
