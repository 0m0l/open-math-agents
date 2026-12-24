import OMAStatements.S_mo_479212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479212.main := by
  intro d f _ _
  constructor
  · rintro ⟨v, K, F, hv, h0, h1, hd⟩
    have hgrp : ∀ s t x, F (s + t) x = F s (F t x) := by
      intro s t x
      have := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => Set.univ) (K := K)
        (t₀ := 0) (f := fun s => F (s + t) x) (g := fun s => F s (F t x))
        (fun _ => hv.lipschitzOnWith)
        (fun s => ⟨(hd (s + t) x).comp_add_const s t, trivial⟩)
        (fun s => ⟨hd s (F t x), trivial⟩) (by simp [h0])
      exact congrFun this s
    refine ⟨F, K, h0, h1, hgrp, fun x => (hd 0 x).differentiableAt, ?_⟩
    have e : (fun x => deriv (fun t => F t x) 0) = v := by
      funext x
      rw [(hd 0 x).deriv, h0]
      rfl
    rw [e]
    exact hv
  · rintro ⟨F, K, h0, h1, hgrp, hdiff, hlip⟩
    refine ⟨fun x => deriv (fun t => F t x) 0, K, F, hlip, h0, h1, fun t x => ?_⟩
    have e : (fun s => F s x) = fun s => F (s - t) (F t x) := by
      funext s
      rw [← hgrp, sub_add_cancel]
    rw [e]
    have h2 : HasDerivAt (fun u => F u (F t x)) (deriv (fun u => F u (F t x)) 0) (t - t) := by
      rw [sub_self]; exact (hdiff _).hasDerivAt
    exact h2.comp_sub_const t t
