import OMAStatements.S_mo_364934
import Mathlib

open Filter OMA.S_mo_364934
open scoped Topology

private lemma ptEq (u : Ultrafilter ℕ) (x y : ℕ → ℕ) :
    point u x = point u y ↔ x =ᶠ[(u : Filter ℕ)] y := Quotient.eq

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  classical
  intro u hu
  refine ⟨?_, ?_, point u id, ?_⟩
  · intro x y
    apply Tendsto.congr' _ tendsto_const_nhds
    by_cases h : point u x = point u y
    · filter_upwards [(ptEq u x y).mp h] with n hn
      simp [discreteDist, h, hn]
    · have hn : ¬ ∀ᶠ n in (u : Filter ℕ), x n = y n := fun e => h ((ptEq u x y).mpr e)
      have he : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n := by
        exact (Ultrafilter.eventually_not).mpr hn
      filter_upwards [he] with n hn'
      simp [discreteDist, h, hn']
  · intro a b
    have h : point u (fun _ => a) = point u (fun _ => b) ↔ a = b := by
      rw [ptEq]
      exact eventually_const
    simp [discreteDist, h]
  · intro a
    have hn : ∀ᶠ n in (u : Filter ℕ), n ≠ a := hu (by simpa using (Set.finite_singleton a).compl_mem_cofinite)
    have h : point u id ≠ point u (fun _ => a) := by
      intro e
      obtain ⟨n, h₁, h₂⟩ := (hn.and ((ptEq _ _ _).mp e)).exists
      exact h₁ h₂
    simp [discreteDist, h]
