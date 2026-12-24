import OMAReductions.R_oeis_a371904_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)
-- Greedy omissions argument from @TheBeems, R1 and desk notes #671121 and #2392772.

open OMA.S_oeis_a371904

private def admissible (j : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ terms j ∧ IsSubstring ((terms j).getLast?.getD 1) (2 ^ m)}

private lemma extend_terms (j : ℕ) :
    terms (j + 1) = terms j ++ [sInf (admissible j)] := by
  rw [terms]
  rfl

private lemma seen_last {x n : ℕ} (hx : x ∈ terms n) :
    ∃ j ≤ n, (terms j).getLast?.getD 1 = x := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp [terms] at hx
    simp [terms, hx]
  | succ n ih =>
    rw [extend_terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨j, h, e⟩ := ih hx
      exact ⟨j, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by rw [extend_terms, List.getLast?_concat]; rfl⟩

private lemma infix_le {x y : ℕ} (h : IsSubstring x y) : x ≤ y := by
  obtain ⟨l, r, he⟩ := h
  have hval := congrArg (Nat.ofDigits 10) he
  simp only [List.append_assoc, Nat.ofDigits_append, Nat.ofDigits_digits] at hval
  have hpow : 1 ≤ 10 ^ l.length := Nat.one_le_pow _ _ (by decide)
  have hmul := Nat.mul_le_mul_right (x + 10 ^ (Nat.digits 10 x).length * Nat.ofDigits 10 r) hpow
  omega

/-- If m is unused on reaching 2^m, no smaller exponent could contain its full digit string. -/
theorem OMA.solution : OMA.R_oeis_a371904_R1.H1 := by
  intro m n hm h
  obtain ⟨j, _, hj⟩ := seen_last h
  by_cases hv : m ∈ terms j
  · exact ⟨j, hv⟩
  have ha : m ∈ admissible j := by
    refine ⟨hm, hv, ?_⟩
    rw [hj]
    exact ⟨[], [], by simp⟩
  have hb := Nat.sInf_mem (show (admissible j).Nonempty from ⟨m, ha⟩)
  have hi : IsSubstring (2 ^ m) (2 ^ sInf (admissible j)) := hj ▸ hb.2.2
  have he := le_antisymm (Nat.sInf_le ha) ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (infix_le hi))
  exact ⟨j + 1, by rw [extend_terms, he]; simp⟩

