import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2_H3_R1

open SimpleGraph

private lemma splitWalk {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : ¬ p.IsPath) :
    ∃ (x : V) (c : G.Walk x x) (q : G.Walk u v),
      0 < c.length ∧ p.length = c.length + q.length := by
  induction p with
  | nil => simp [Walk.isPath_def] at hp
  | @cons a b z e p ih =>
    by_cases h : a ∈ p.support
    · obtain ⟨r, q, rfl⟩ := Walk.mem_support_iff_exists_append.mp h
      exact ⟨a, .cons e r, q, by simp, by simp; omega⟩
    · obtain ⟨x, c, q, hc, he⟩ := ih (by simpa [Walk.isPath_def, h] using hp)
      exact ⟨x, c, .cons e q, hc, by simp [he, Nat.add_assoc]⟩

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R2_H3_R1.H1 := by
  intro V _ G hG
  by_contra hn
  apply hG
  rw [two_colorable_iff_forall_loop_even]
  intro a w
  induction n : w.length using Nat.strong_induction_on generalizing a w with
  | h n ih =>
    cases w with
    | nil => simp at n; simp [← n]
    | @cons _ b _ e p =>
      rw [Walk.length_cons] at n
      by_cases hp : p.IsPath
      · rw [← Nat.not_odd_iff_even]
        intro ho
        apply hn
        refine ⟨b, a, p, hp, ?_⟩
        let s : Set V := {x | x ∈ p.support}
        let w : G.Walk a a := .cons e p
        have hs : ∀ x ∈ w.support, x ∈ s := by
          simp [w, s, p.end_mem_support]
        apply (w.induce s hs).three_le_chromaticNumber_of_odd_loop
        rw [← Walk.length_map (Embedding.induce s).toHom, Walk.map_induce]
        change Odd (p.length + 1)
        rwa [n]
      · obtain ⟨x, c, q, hc, he⟩ := splitWalk p hp
        have h₁ := ih c.length (by omega) x c rfl
        have h₂ := ih (q.length + 1) (by omega) a (.cons e q) rfl
        rw [← n, he, Nat.add_assoc]
        exact h₁.add h₂
