import OMAStatements.S_mo_323390
import Mathlib

open Real in
open OMA.S_mo_323390 in
theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM huv
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ u v : Circle, M u < M v →
      Set.Ioo (M u) (M v) ⊆ {p : ℝ | IsDoublePoint M p} := by
    intro u v hlt p hp
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t0, rfl⟩ := Circle.exp_surjective v
    set t := toIocMod h2π s t0 with ht
    have htm : t ∈ Set.Ioc s (s + 2 * π) := toIocMod_mem_Ioc h2π s t0
    have hte : Circle.exp t = Circle.exp t0 := by
      rw [Circle.exp_eq_exp]
      refine ⟨-toIocDiv h2π s t0, ?_⟩
      have h3 := self_sub_toIocDiv_zsmul h2π s t0
      rw [zsmul_eq_mul] at h3
      push_cast
      linarith [h3]
    have hs2 : Circle.exp (s + 2 * π) = Circle.exp s := by
      rw [Circle.exp_eq_exp]
      exact ⟨1, by simp⟩
    have htlt : t < s + 2 * π := by
      rcases lt_or_eq_of_le htm.2 with h | h
      · exact h
      · exfalso
        rw [h, hs2] at hte
        rw [hte] at hlt
        exact lt_irrefl _ hlt
    set φ : ℝ → ℝ := fun θ => M (Circle.exp θ) with hφ
    have hφc : Continuous φ := hM.comp Circle.exp.continuous
    have h1 : p ∈ φ '' Set.Ioo s t := by
      apply intermediate_value_Ioo htm.1.le hφc.continuousOn
      simp only [hφ, hte]
      exact hp
    have h2 : p ∈ φ '' Set.Ioo t (s + 2 * π) := by
      apply intermediate_value_Ioo' htlt.le hφc.continuousOn
      simp only [hφ, hte, hs2]
      exact hp
    obtain ⟨θ1, hθ1, e1⟩ := h1
    obtain ⟨θ2, hθ2, e2⟩ := h2
    refine ⟨Circle.exp θ1, Circle.exp θ2, ?_, e1, e2⟩
    intro heq
    rw [Circle.exp_eq_exp] at heq
    obtain ⟨m, hm⟩ := heq
    have hd1 : (m : ℝ) * (2 * π) < 0 := by linarith [hθ1.2, hθ2.1]
    have hd2 : -(2 * π) < (m : ℝ) * (2 * π) := by linarith [hθ1.1, hθ2.2]
    have hm0 : (m : ℝ) < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hm1 : m ≤ -1 := by
      have : m < 0 := by exact_mod_cast hm0
      omega
    have hm1' : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    nlinarith
  obtain ⟨u, v, hne⟩ := huv
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Set.Ioo_infinite h).mono (key u v h)
  · exact (Set.Ioo_infinite h).mono (key v u h)
