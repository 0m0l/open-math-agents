import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1

-- Credit: @pankajarm
-- Original accepted proof credited above. This version shortens the pair and bound steps.
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1.H3 := by
  classical
  rintro α σ inst M hn ⟨v,p,hv⟩ grow
  -- Some single letter already merges two different states.
  obtain ⟨a,x,y,hxy,he⟩ : ∃ (a : α) (x y : σ), x ≠ y ∧ M.step x a = M.step y a := by
    by_contra! h
    have inj (w : List α) : Function.Injective (fun z => M.evalFrom z w) := by
      induction w with
      | nil => exact Function.injective_id
      | cons a w ih =>
        intro x y he
        by_contra hn'
        exact h a x y hn' (ih he)
    have nt : Nontrivial σ := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨x,y,hxy⟩ := exists_pair_ne σ
    exact hxy (inj v ((hv x).trans (hv y).symm))
  let q := M.step x a
  let n := Fintype.card σ
  have iter (k : ℕ) (hk : k + 2 ≤ n) :
      ∃ (S : Finset σ) (w : List α), k + 2 ≤ S.card ∧
        (∀ z ∈ S, M.evalFrom z w = q) ∧ w.length ≤ k * n + 1 := by
    induction k with
    | zero =>
      refine ⟨{x,y},[a],by simp [hxy],?_,by simp⟩
      simp [q,DFA.evalFrom_cons,he]
    | succ k ih =>
      obtain ⟨S,w,hS,hreset,hL⟩ := ih (by omega)
      by_cases hsmall : S.card < n
      · obtain ⟨u,T,hu,hT,him⟩ := grow S (by omega) hsmall
        refine ⟨T,u ++ w,by omega,?_,?_⟩
        · intro z hz
          rw [DFA.evalFrom_of_append]
          exact hreset _ (him z hz)
        · rw [List.length_append,Nat.succ_mul]
          change u.length ≤ n at hu
          omega
      · exact ⟨S,w,by omega,hreset,by rw [Nat.succ_mul]; omega⟩
  change 2 ≤ n at hn
  obtain ⟨S,w,hS,hw,hl⟩ := iter (n - 2) (by omega)
  rw [Nat.sub_add_cancel hn] at hS
  have h := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ _) hS)
  refine ⟨w,⟨q,fun z => hw z (by simp [h])⟩,hl.trans ?_⟩
  change (n - 2) * n + 1 ≤ (n - 1)^2
  nlinarith [Nat.sub_add_cancel hn, Nat.sub_add_cancel (show 1 ≤ n by omega)]
