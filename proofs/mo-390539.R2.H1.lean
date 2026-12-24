import OMAReductions.R_mo_390539_R2

-- Credit: @bigdegenenergy
open scoped BigOperators

private lemma splitLastTwo (n : ℕ) (u : Fin (n + 3) → ℕ) :
    (∑ i, u i) = (∑ i : Fin (n + 1), u i.castSucc.castSucc) +
      u (Fin.last (n + 1)).castSucc + u (Fin.last (n + 2)) := by
  rw [Fin.sum_univ_castSucc u, Fin.sum_univ_castSucc (fun i : Fin (n + 2) => u i.castSucc)]

theorem OMA.solution : OMA.R_mo_390539_R2.H1 := by
  intro k f hk hf hc
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨g, hg⟩ := hf
  -- The two tuples have common prefix 0, …, n and end in
  -- (n+1, n+4) and (n+2, n+3), respectively.
  let a : Fin (n + 3) → ℕ := fun i => if i.val = n + 2 then i.val + 2 else i.val
  let b : Fin (n + 3) → ℕ := fun i => if n + 1 ≤ i.val then i.val + 1 else i.val
  have ha : StrictMono a := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hj := j.isLt
    dsimp [a]
    split_ifs <;> omega
  have hb : StrictMono b := by
    intro i j hij
    have hlt : i.val < j.val := hij
    dsimp [b]
    split_ifs <;> omega
  have haN (i : Fin (n + 3)) : a i < 2 * (n + 3) := by
    have hi := i.isLt
    dsimp [a]
    split_ifs <;> omega
  have hbN (i : Fin (n + 3)) : b i < 2 * (n + 3) := by
    have hi := i.isLt
    dsimp [b]
    split_ifs <;> omega
  have hprefix : (∑ i : Fin (n + 1), a i.castSucc.castSucc) =
      (∑ i : Fin (n + 1), b i.castSucc.castSucc) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    change (if i.val = n + 2 then i.val + 2 else i.val) =
      (if n + 1 ≤ i.val then i.val + 1 else i.val)
    rw [if_neg (by omega), if_neg (by omega)]
  have hsum : (∑ i, a i) = (∑ i, b i) := by
    rw [splitLastTwo n a, splitLastTwo n b, hprefix]
    simp only [a, b, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega
  have heq : f a = f b := by rw [hg a ha, hg b hb, hsum]
  rcases hc a b ha hb haN hbN (by rw [heq]) with hab | hd
  · have h := congrFun hab (Fin.last (n + 2))
    simp only [a, b, Fin.val_last] at h
    split_ifs at h <;> omega
  · let i : Fin (n + 3) := ⟨0, by omega⟩
    have ha0 : a i = 0 := by simp [a, i, show 0 ≠ n + 2 by omega]
    have hb0 : b i = 0 := by simp [b, i, show ¬ n + 1 ≤ 0 by omega]
    exact Set.disjoint_left.mp hd ⟨i, ha0⟩ ⟨i, hb0⟩
