import OMAStatements.S_mo_167365
import Mathlib

namespace OMA_H_S
open OMA.S_mo_167365

lemma span (a b c d x y z w : ℝ) (h : (a-d)^2 + 4*b*c < 0) (hc : Central a b c d x y z w) :
    ∃ r s : ℝ, x = r+s*a ∧ y = s*b ∧ z = s*c ∧ w = r+s*d := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hb : b ≠ 0 := by
    intro hb; subst hb; nlinarith [sq_nonneg (a-d)]
  refine ⟨x - y/b*a, y/b, by ring, by field_simp, ?_, ?_⟩
  · field_simp; linear_combination h1
  · field_simp; linear_combination h2

lemma pos (a b c d r s : ℝ) (h : (a-d)^2 + 4*b*c < 0) (hn : r ≠ 0 ∨ s ≠ 0) :
    0 < (r+s*a)*(r+s*d) - (s*b)*(s*c) := by
  have e : (r+s*a)*(r+s*d) - (s*b)*(s*c) = (r + s*(a+d)/2)^2 + s^2 * (-((a-d)^2+4*b*c))/4 := by ring
  rw [e]
  by_cases hs : s = 0
  · subst hs
    have hr : r ≠ 0 := by simpa using hn
    have : 0 < r^2 := by positivity
    simpa using this
  · have h1 : 0 < s^2 := by positivity
    have h2 : 0 < s^2 * (-((a-d)^2+4*b*c)) := mul_pos h1 (by linarith)
    nlinarith [sq_nonneg (r + s*(a+d)/2)]
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_167365.main := by
  intro a b c d h
  refine ⟨⟨fun hd x y z w hc => OMA_H_S.span a b c d x y z w hd hc, fun H => ?_⟩,
    ⟨fun hd x y z w hc hn => ?_, fun H => ?_⟩⟩
  · rcases h with h | ⟨had, hb, hc, ha⟩
    · exact h
    · exfalso
      subst had hb hc
      obtain ⟨r, s, _, h2, _, _⟩ := H 0 1 0 0 (by unfold OMA.S_mo_167365.Central; refine ⟨?_, ?_, ?_⟩ <;> ring)
      simp at h2
  · obtain ⟨r, s, rfl, rfl, rfl, rfl⟩ := OMA_H_S.span a b c d x y z w hd hc
    apply OMA_H_S.pos a b c d r s hd
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    simp at hn
  · rcases h with h | ⟨had, hb, hc, ha⟩
    · exact h
    · exfalso
      subst had hb hc
      have := H 0 1 0 0 (by unfold OMA.S_mo_167365.Central; refine ⟨?_, ?_, ?_⟩ <;> ring) (by norm_num)
      norm_num at this
