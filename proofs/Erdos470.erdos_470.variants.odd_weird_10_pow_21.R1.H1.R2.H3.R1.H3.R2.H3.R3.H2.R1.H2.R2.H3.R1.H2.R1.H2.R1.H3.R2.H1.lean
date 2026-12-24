import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2

/-!
Pure glue proof for `p5 = 1289`, `1291 <= p6 < 1293`: the only odd integer in `[1291, 1293)` is
`1291`, which is directly closed by the first hypothesis; `p6 >= 1293` is closed by the second.
-/

private lemma forall2_append_singleton {α β : Type*} {R : α → β → Prop}
    {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : List.Forall₂ R l1 l2) (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro ⟨h1291, h1293⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ hpw n0 hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp6_ge, hgt2, hp6, hp6_odd, he6_pos, hrest⟩
  by_cases h1293_le : 1293 ≤ y1.1
  · exact h1293 xs [y1, y2, y3] ⟨hxs, ⟨h1293_le, hgt2, hp6, hp6_odd, he6_pos, hrest⟩, rfl⟩ hpw hlt hweird hdef
  · have hy1_1291 : y1.1 = 1291 := by
      rcases hp6_odd with ⟨k, hk⟩
      omega
    have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1291,1,false)] (xs ++ [y1]) :=
      forall2_append_singleton hxs ⟨hp6, hy1_1291.symm, he6_pos, by intro h; cases h⟩
    have hrest' : ([y2, y3].foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1293) := by rw [hy1_1291] at hrest; exact hrest
    have happ : (xs ++ [y1]) ++ [y2, y3] = xs ++ [y1, y2, y3] := by simp
    have hpw' : (∀ x ∈ (xs ++ [y1]) ++ [y2, y3], x.1.Prime) ∧
        ((xs ++ [y1]) ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by rw [happ]; exact hpw
    have hn_eq : (((xs ++ [y1]) ++ [y2, y3]).map fun (p, e) => p ^ e).prod = n0 := by rw [happ]
    exact h1291 (xs ++ [y1]) [y2, y3] ⟨hxs', hrest', rfl⟩ hpw'
      (hn_eq ▸ hlt) (hn_eq ▸ hweird) (hn_eq ▸ hdef)
