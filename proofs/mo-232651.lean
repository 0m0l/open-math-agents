import OMAStatements.S_mo_232651
import Mathlib

open OMA.S_mo_232651 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232651.main) := by
  intro h
  let G : Two ℚ ℚ := ⟨LinearMap.id, 0, LinearMap.mul ℚ ℚ, by simp, by simp,
    by intros; simp; ring, by intros; simp; ring⟩
  let H : Two PUnit PUnit := ⟨0, 0, 0, by simp, by simp, by simp, by simp⟩
  let F : Strict G H := ⟨0, 0, by intros; rfl, by intros; rfl, by intros; rfl⟩
  have hq : QI G.d H.d F.f F.g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx _
      simpa [G] using hx
    · intro z _
      exact ⟨0, by simp, rfl⟩
    · intro u _
      exact ⟨u, rfl⟩
    · intro v
      exact ⟨0, 0, rfl⟩
  have := (h ℚ ℚ PUnit PUnit G H F 1 hq).1 1 (by simp [tw, G]) rfl
  norm_num at this
