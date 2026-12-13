import OMAStatements.S_mo_364934
import Mathlib

open OMA.S_mo_364934 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : point u x = point u y
    · have hev : ∀ᶠ n in (u : Filter ℕ), x n = y n := Quotient.exact hxy
      have hdist : ∀ᶠ n in (u : Filter ℕ), discreteDist (x n) (y n) = 0 := by
        filter_upwards [hev] with n hn
        simp [discreteDist, hn]
      have hval : discreteDist (point u x) (point u y) = 0 := by simp [discreteDist, hxy]
      rw [hval]
      exact tendsto_const_nhds.congr' (hdist.mono fun n hn => hn.symm)
    · have hnot : ¬ (∀ᶠ n in (u : Filter ℕ), x n = y n) := fun h => hxy (Quotient.sound h)
      have hev : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n :=
        Ultrafilter.eventually_not.mpr hnot
      have hdist : ∀ᶠ n in (u : Filter ℕ), discreteDist (x n) (y n) = 1 := by
        filter_upwards [hev] with n hn
        simp [discreteDist, hn]
      have hval : discreteDist (point u x) (point u y) = 1 := by simp [discreteDist, hxy]
      rw [hval]
      exact tendsto_const_nhds.congr' (hdist.mono fun n hn => hn.symm)
  · intro a b
    by_cases hab : a = b
    · subst hab
      simp [discreteDist]
    · have hne : point u (fun _ => a) ≠ point u (fun _ => b) := by
        intro h
        have hev : ∀ᶠ _n in (u : Filter ℕ), a = b := Quotient.exact h
        obtain ⟨_, hcontra⟩ := hev.exists
        exact hab hcontra
      simp [discreteDist, hab, hne]
  · refine ⟨point u id, fun a => ?_⟩
    have hne : point u id ≠ point u (fun _ => a) := by
      intro h
      have hev : ∀ᶠ n in (u : Filter ℕ), n = a := Quotient.exact h
      have hne_ev : ∀ᶠ n in (u : Filter ℕ), n ≠ a := by
        apply hu
        rw [Filter.mem_cofinite]
        exact (Set.finite_singleton a).subset (fun n hn => by simpa using hn)
      obtain ⟨n, hn1, hn2⟩ := (hev.and hne_ev).exists
      exact hn2 hn1
    simp [discreteDist, hne]
