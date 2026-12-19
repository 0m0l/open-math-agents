import OMAReductions.R_oeis_a366021_R1

open OMA.S_oeis_a366021

private abbrev admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
    (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))

private abbrev certified (l : List ℕ) (m : ℕ) : Prop :=
  if l = [] then m = 1 else if l = [1] then m = 2 else
    admissible l m ∧ ∀ j : Fin m, ¬ admissible l j.val

private theorem next_of_certificate {l : List ℕ} {m : ℕ} (h : certified l m) :
    next l = m := by
  by_cases h₀ : l = []
  · have hm : m = 1 := by simpa [certified, h₀] using h
    simp [next, h₀, hm]
  by_cases h₁ : l = [1]
  · have hm : m = 2 := by simpa [certified, h₀, h₁] using h
    simp [next, h₁, hm]
  have hm : admissible l m ∧ ∀ j : Fin m, ¬ admissible l j.val := by
    simpa [certified, h₀, h₁] using h
  rw [next, if_neg h₀, if_neg h₁]
  refine le_antisymm (Nat.sInf_le hm.1) ?_
  have hs := Nat.sInf_mem (show {k : ℕ | admissible l k}.Nonempty from ⟨m, hm.1⟩)
  by_contra! hlt
  exact hm.2 ⟨_, hlt⟩ hs

/-- The initial segment ending at the first occurrence of seven. -/
private def initialTerms : List ℕ :=
  [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25,
    35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54,
    51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63, 7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem initial_certificates : ∀ i : Fin initialTerms.length,
    certified (initialTerms.take i.val) initialTerms[i.val] := by
  decide +kernel

private theorem agrees (n : ℕ) (hn : n ≤ initialTerms.length) :
    pre n = initialTerms.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < initialTerms.length := by omega
    have hp := ih h.le
    have ha : a n = initialTerms[n] := by
      unfold a
      rw [hp]
      exact next_of_certificate (initial_certificates ⟨n, h⟩)
    rw [OMA.R_oeis_a366021_R1.pre_succ, hp, ha, List.take_succ_eq_append_getElem h]

private theorem term_at (n : ℕ) (h : n < initialTerms.length) : a n = initialTerms[n] := by
  unfold a
  rw [agrees n h.le]
  exact next_of_certificate (initial_certificates ⟨n, h⟩)

theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  intro m hm₀ hm₁₀
  interval_cases m
  · exact ⟨0, term_at 0 (by decide)⟩
  · exact ⟨1, term_at 1 (by decide)⟩
  · exact ⟨9, term_at 9 (by decide)⟩
  · exact ⟨2, term_at 2 (by decide)⟩
  · exact ⟨35, term_at 35 (by decide)⟩
  · exact ⟨3, term_at 3 (by decide)⟩
  · exact ⟨52, term_at 52 (by decide)⟩
  · exact ⟨4, term_at 4 (by decide)⟩
  · exact ⟨7, term_at 7 (by decide)⟩
  · exact ⟨5, term_at 5 (by decide)⟩
