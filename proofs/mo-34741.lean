import OMAStatements.S_mo_34741
import Mathlib

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let a : Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩
  let b : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
  have hab : a ⊓ b = ⊥ := by
    ext x
    change x < 0 ∧ 0 < x ↔ False
    exact ⟨fun ⟨h1, h2⟩ => lt_asymm h1 h2, False.elim⟩
  have hspec := h (Opens ℝ) a b
  rw [hab, compl_bot, top_himp] at hspec
  have h0 : (0 : ℝ) ∈ (aᶜ ⊔ bᶜ : Opens ℝ) := by
    rw [hspec]
    trivial
  rcases h0 with h0 | h0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp aᶜ.isOpen 0 h0
    have hmem1 : -(ε / 2) ∈ a := by
      show -(ε / 2) < 0
      linarith
    have hmem2 : -(ε / 2) ∈ aᶜ := by
      apply hball
      simp [Metric.mem_ball, Real.dist_eq, abs_of_pos hε]
      linarith
    have hbot : -(ε / 2) ∈ (a ⊓ aᶜ : Opens ℝ) := ⟨hmem1, hmem2⟩
    rw [inf_compl_self] at hbot
    exact hbot
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp bᶜ.isOpen 0 h0
    have hmem1 : ε / 2 ∈ b := by
      show (0 : ℝ) < ε / 2
      linarith
    have hmem2 : ε / 2 ∈ bᶜ := by
      apply hball
      simp [Metric.mem_ball, Real.dist_eq, abs_of_pos hε]
      linarith
    have hbot : ε / 2 ∈ (b ⊓ bᶜ : Opens ℝ) := ⟨hmem1, hmem2⟩
    rw [inf_compl_self] at hbot
    exact hbot
