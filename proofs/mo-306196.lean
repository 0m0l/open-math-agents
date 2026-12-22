import OMAStatements.S_mo_306196
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Function.Iterate

open OMA.S_mo_306196

private def mkCocycle {G : Type} [Group G] (φ : G →* G) (A : G) : ℕ → G
  | 0 => 1
  | n + 1 => mkCocycle φ A n * φ^[n] A

theorem OMA.solution : type_of% @OMA.S_mo_306196.main := by
  intro G _ φ
  have hcob : ∀ B : G, IsOneCocycle φ (fun n => B⁻¹ * φ^[n] B) := by
    intro B m n
    rw [iterate_map_mul, iterate_map_inv, ← mul_assoc, mul_assoc B⁻¹, mul_inv_cancel, mul_one,
      ← Function.iterate_add_apply, Nat.add_comm]
  have huniq : ∀ α β : ℕ → G, IsOneCocycle φ α → IsOneCocycle φ β → α 1 = β 1 → α = β := by
    intro α β hα hβ h1
    have hα0 : α 0 = 1 := by
      have h : α 0 * 1 = α 0 * α 0 := by
        rw [mul_one]
        simpa using hα 0 0
      exact (mul_left_cancel h).symm
    have hβ0 : β 0 = 1 := by
      have h : β 0 * 1 = β 0 * β 0 := by
        rw [mul_one]
        simpa using hβ 0 0
      exact (mul_left_cancel h).symm
    funext n
    induction n with
    | zero => rw [hα0, hβ0]
    | succ n ih =>
      rw [hα n 1, hβ n 1, ih, h1]
  have hmk : ∀ A : G, IsOneCocycle φ (mkCocycle φ A) := by
    intro A m n
    induction n with
    | zero =>
      simp [mkCocycle, iterate_map_one]
    | succ n ih =>
      rw [← Nat.add_assoc, mkCocycle, ih, mkCocycle, iterate_map_mul, mul_assoc,
        ← Function.iterate_add_apply]
  refine ⟨hcob, ?_, ?_⟩
  · intro A
    refine ⟨mkCocycle φ A, ⟨hmk A, by simp [mkCocycle]⟩, ?_⟩
    rintro β ⟨hβ, hβ1⟩
    exact huniq β (mkCocycle φ A) hβ (hmk A) (by simp [mkCocycle, hβ1])
  · intro α hα
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨B, by simpa using hB 1⟩
    · rintro ⟨B, hB⟩
      refine ⟨B, fun n => ?_⟩
      have heq : α = (fun k => B⁻¹ * φ^[k] B) :=
        huniq α (fun k => B⁻¹ * φ^[k] B) hα (hcob B) (by simpa using hB)
      exact congrFun heq n
