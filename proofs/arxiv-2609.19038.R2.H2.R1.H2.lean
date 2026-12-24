import OMAReductions.R_arxiv_2609_19038_R2_H2_R1

private lemma shortWords (n : ℕ)
    (V : Fin (2*n+1+1) → Fin (n+1) → Fin (2*n+1))
    (uniquePair : ∀ a b, a ≠ b → ∀ r s u v, r < s → u ≤ v →
      V a r = V b u → V a s ≠ V b v) :
    ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False := by
  let f (z : ℕ) : Fin (n+1) := ⟨min z n, by omega⟩
  refine ⟨n+1,fun a r => V a (f r),by omega,?_⟩
  intro a b i j hmatch hmono
  have inj : Function.Injective (fun r : Fin (n+1) => i r.val) := by
    have aux (r s : ℕ) (hrs : r < s) (hs : s < n+1) (he : i r = i s) : False := by
      obtain ⟨hr',hne,hrv⟩ := hmatch r (hrs.trans hs)
      obtain ⟨hs',_,hsv⟩ := hmatch s hs
      have hj := hmono r s hrs hs he
      rw [← he] at hsv
      have h1 : f r < f s := by unfold f; simp only [Fin.mk_lt_mk]; omega
      have h2 : f (j r) ≤ f (j s) := by unfold f; simp only [Fin.mk_le_mk]; omega
      exact uniquePair a (b (i r)) hne _ _ _ _ h1 h2 hrv hsv
    intro x y he
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact (aux _ _ h y.isLt he).elim
    · exact Fin.ext h
    · exact (aux _ _ h x.isLt he.symm).elim
  have ht := Fintype.card_le_of_injective _ inj
  simp at ht

theorem OMA.solution : OMA.R_arxiv_2609_19038_R2_H2_R1.H2 := by
  intro n hn hu
  interval_cases n
  · apply shortWords 1 ![![0,1],![1,0],![0,2],![2,0]]
    decide
  · apply shortWords 2 ![![0,1,2],![0,3,4],![1,3,0],![2,1,4],![4,2,0],![4,3,1]]
    decide
