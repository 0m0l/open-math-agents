import OMAStatements.S_mo_446700
import Mathlib

-- Problem: mo-446700
-- Upstream: https://mathoverflow.net/questions/446700
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff


theorem OMA.aux_ivt (p : unitInterval → ℝ) (hp : Continuous p) (h0 : p 0 < 0) (h1 : 0 < p 1)
    (hne : ∀ t, p t ≠ 0) : False := by
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hp ⟨h0.le, h1.le⟩
  exact hne t ht

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro h
  have hb : IsClosed ((⊥ : Subgroup ℝˣ) : Set ℝˣ) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  obtain ⟨g, hg, f, hf, ⟨F⟩⟩ := h ℝ ℝˣ ⊥ hb (ZerothHomotopy.mk (-1))
  have hγ : Joined g (-1) := Quotient.exact hg
  obtain ⟨γ⟩ := hγ
  have gneg : (g : ℝ) < 0 := by
    by_contra hc
    have hg0 : (0:ℝ) < g := lt_of_le_of_ne (not_lt.mp hc) (fun e => g.ne_zero e.symm)
    exact OMA.aux_ivt (fun t => -((γ t : ℝˣ) : ℝ)) (by fun_prop)
      (by simp [hg0]) (by simp) (fun t => by simp)
  let φ : ℝˣ ⧸ (⊥ : Subgroup ℝˣ) → ℝ :=
    Quotient.lift (s := QuotientGroup.leftRel ⊥) (fun u : ℝˣ => (u : ℝ)) (fun a b hab => by
      have hab' := QuotientGroup.leftRel_apply.mp hab
      rw [Subgroup.mem_bot, inv_mul_eq_one] at hab'
      rw [hab'])
  have hφ : Continuous φ := Continuous.quotient_lift Units.continuous_val _
  have key : ∀ u : ℝˣ, φ (QuotientGroup.mk u) = u := fun u => rfl
  refine OMA.aux_ivt (fun t => φ (F (t, QuotientGroup.mk 1))) (by fun_prop) ?_ ?_ ?_
  · simp only [F.apply_zero]
    show φ (QuotientGroup.mk (g * 1)) < 0
    rw [key]; simpa using gneg
  · simp only [F.apply_one, hf]
    rw [key]; simp
  · intro t
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (F (t, QuotientGroup.mk 1))
    simp only [← hu, key]
    exact u.ne_zero
