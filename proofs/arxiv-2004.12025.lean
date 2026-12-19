import OMAStatements.S_arxiv_2004_12025
import Mathlib

namespace OMA.P_arxiv_2004_12025

open OMA.S_arxiv_2004_12025

theorem key (χ : ℝ → ℝ) (hodd : Function.Odd χ)
    (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hlo : ∀ s ≤ -1, χ s = -1) (hhi : ∀ s ≥ 1, χ s = 1)
    (hneg : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hpos : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    (0 ≤ a ∧ regularize χ a b = b) ∨ (b ≤ 0 ∧ regularize χ a b = a) ∨
    (a ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ a + b ∧ a + b ≤ regularize χ a b ∧ regularize χ a b ≤ b) ∨
    (a ≤ 0 ∧ 0 ≤ b ∧ a + b ≤ 0 ∧ a ≤ regularize χ a b ∧ regularize χ a b ≤ a + b) := by
  unfold regularize
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    have h0 : χ 0 = 0 := by
      have := hodd 0
      simp only [neg_zero] at this
      linarith
    simp only [sub_self, div_zero, h0, mul_zero, add_zero]
    rcases le_total 0 a with ha | ha
    · left; exact ⟨ha, by ring⟩
    · right; left; exact ⟨ha, by ring⟩
  · have hpos' : 0 < b - a := by linarith
    set t := (b + a) / (b - a) with ht
    have hmul : (b - a) * t = b + a := by rw [ht]; field_simp
    have hr := hrange t
    simp only [Set.mem_Icc] at hr
    rcases le_total 0 a with ha | ha
    · left
      refine ⟨ha, ?_⟩
      have : 1 ≤ t := by rw [ht, le_div_iff₀ hpos']; linarith
      rw [hhi t this]; ring
    rcases le_total b 0 with hb | hb
    · right; left
      refine ⟨hb, ?_⟩
      have : t ≤ -1 := by rw [ht, div_le_iff₀ hpos']; linarith
      rw [hlo t this]; ring
    rcases le_total 0 (a + b) with hs | hs
    · right; right; left
      have t0 : 0 ≤ t := by rw [ht]; apply div_nonneg <;> linarith
      have t1 : t ≤ 1 := by rw [ht, div_le_iff₀ hpos']; linarith
      have hc := hpos t ⟨t0, t1⟩
      refine ⟨ha, hb, hs, ?_, ?_⟩
      · nlinarith
      · nlinarith
    · right; right; right
      have t0 : t ≤ 0 := by rw [ht]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
      have t1 : -1 ≤ t := by rw [ht, le_div_iff₀ hpos']; linarith
      have hc := hneg t ⟨t1, t0⟩
      refine ⟨ha, hb, hs, ?_, ?_⟩
      · nlinarith
      · nlinarith

theorem combine (χ : ℝ → ℝ) (hodd : Function.Odd χ)
    (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hlo : ∀ s ≤ -1, χ s = -1) (hhi : ∀ s ≥ 1, χ s = 1)
    (hneg : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hpos : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (z a b : ℝ) (hab : a ≤ b) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * |z| := by
  have z1 := le_abs_self z
  have z2 := neg_abs_le z
  rcases le_total z a with hza | hza
  · rw [min_eq_left hza, max_eq_right (by linarith)]
    have K1 := key χ hodd hrange hlo hhi hneg hpos a b hab
    have K2 := key χ hodd hrange hlo hhi hneg hpos z b (by linarith)
    rw [abs_le]
    rcases K1 with K1 | K1 | K1 | K1 <;> rcases K2 with K2 | K2 | K2 | K2 <;>
      constructor <;> linarith
  rcases le_total z b with hzb | hzb
  · rw [min_eq_right hza, max_eq_right hzb]
    simp only [sub_self, abs_zero]
    positivity
  · rw [min_eq_right hza, max_eq_left hzb]
    have K1 := key χ hodd hrange hlo hhi hneg hpos a b hab
    have K2 := key χ hodd hrange hlo hhi hneg hpos a z (by linarith)
    rw [abs_le]
    rcases K1 with K1 | K1 | K1 | K1 <;> rcases K2 with K2 | K2 | K2 | K2 <;>
      constructor <;> linarith

theorem solution_main : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ hodd hrange hlo hhi _ hneg hpos z xs
  have h0 : χ 0 = 0 := by
    have := hodd 0
    simp only [neg_zero] at this
    linarith
  cases h1 : xs.min? with
  | none =>
    have hx : xs = [] := List.min?_eq_none_iff.mp h1
    subst hx
    simp only [multiplier, List.min?_singleton, List.max?_singleton, List.min?_nil,
      List.max?_nil, regularize, sub_self, div_zero, h0, mul_zero, add_zero]
    rw [show (z + z) / 2 - 0 = z by ring]
    have := abs_nonneg z
    linarith
  | some a =>
    cases h2 : xs.max? with
    | none =>
      have hx : xs = [] := List.max?_eq_none_iff.mp h2
      subst hx
      simp at h1
    | some b =>
      have ha := (List.min?_eq_some_iff.mp h1)
      have hb := (List.max?_eq_some_iff.mp h2)
      have hab : a ≤ b := hb.2 a ha.1
      have e1 : (z :: xs).min? = some (min z a) := by simp [List.min?_cons, h1]
      have e2 : (z :: xs).max? = some (max z b) := by simp [List.max?_cons, h2]
      simp only [multiplier, e1, e2, h1, h2]
      exact combine χ hodd hrange hlo hhi hneg hpos z a b hab

end OMA.P_arxiv_2004_12025

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main :=
  OMA.P_arxiv_2004_12025.solution_main
