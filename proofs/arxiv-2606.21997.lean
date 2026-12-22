import OMAStatements.S_arxiv_2606_21997
import Mathlib

private lemma gmono (a b : ℝ) (h : a < b) : 2 * a + 4 * a ^ 3 / 3 < 2 * b + 4 * b ^ 3 / 3 := by
  have h1 : 0 ≤ (a + b) ^ 2 + a ^ 2 + b ^ 2 := by positivity
  have e : 2 * b + 4 * b ^ 3 / 3 - (2 * a + 4 * a ^ 3 / 3) =
      (b - a) * (2 + 2 * ((a + b) ^ 2 + a ^ 2 + b ^ 2) / 3) := by ring
  have : 0 < (b - a) * (2 + 2 * ((a + b) ^ 2 + a ^ 2 + b ^ 2) / 3) :=
    mul_pos (by linarith) (by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_21997.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hc : ContinuousOn (fun a : ℝ => 2 * a + 4 * a ^ 3 / 3) (Set.Icc 0 s) := by
      fun_prop
    have hmem : s ∈ Set.Icc ((fun a : ℝ => 2 * a + 4 * a ^ 3 / 3) 0)
        ((fun a : ℝ => 2 * a + 4 * a ^ 3 / 3) s) := by
      constructor
      · simp only; linarith
      · simp only; nlinarith [pow_pos hs 3]
    obtain ⟨a, ha, hga⟩ := intermediate_value_Icc hs.le hc hmem
    simp only at hga
    have ha0 : 0 < a := by
      rcases ha.1.lt_or_eq with h | h
      · exact h
      · subst h; simp at hga; linarith
    refine ⟨a, ⟨ha0, hga⟩, ?_⟩
    rintro b ⟨_, hb⟩
    rcases lt_trichotomy b a with h | h | h
    · have := gmono b a h; linarith
    · exact h
    · have := gmono a b h; linarith
  · intro s a u hs ha hsa hu
    subst hsa
    have e : u * (2 * a + 4 * a ^ 3 / 3 - u - u ^ 3 / 3) -
        a * (2 * a + 4 * a ^ 3 / 3 - a - a ^ 3 / 3) =
        -((u - a) ^ 2 * (1 + ((u + a) ^ 2 + 2 * a ^ 2) / 3)) := by ring
    have hq : 0 < 1 + ((u + a) ^ 2 + 2 * a ^ 2) / 3 := by positivity
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (u - a) ^ 2 * (1 + ((u + a) ^ 2 + 2 * a ^ 2) / 3) := by positivity
      linarith
    · intro heq
      have h0 : (u - a) ^ 2 * (1 + ((u + a) ^ 2 + 2 * a ^ 2) / 3) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        linarith
      · linarith
  · intro M
    set R : ℝ := 2 * |M| + 1 with hR
    refine ⟨2 * R + 4 * R ^ 3 / 3, ?_⟩
    intro s a hS ha hsa
    have hRa : R ≤ a := by
      by_contra hlt
      push_neg at hlt
      have := gmono a R hlt
      linarith
    have hM : M ≤ |M| := le_abs_self M
    have hR1 : 1 ≤ R := by have := abs_nonneg M; linarith
    have ha1 : 1 ≤ a := le_trans hR1 hRa
    have hsq : a ≤ a ^ 2 := by nlinarith
    have hpos : 0 < 1 / (2 * (1 + a ^ 2)) := by positivity
    linarith
