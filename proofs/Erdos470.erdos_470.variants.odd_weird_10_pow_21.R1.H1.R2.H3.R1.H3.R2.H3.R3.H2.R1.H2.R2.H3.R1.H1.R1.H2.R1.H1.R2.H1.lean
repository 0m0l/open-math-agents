import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2

/-!
# Proof of Erdos470 reduction glue H1 (1183 <= p_6 < 1189)

Since 1183 = 7 * 169 and 1185 = 3 * 395 are composite and even integers are not odd,
any odd prime y1.1 in [1183, 1189) must equal 1187, reducing directly to the hypotheses.
-/

private lemma forall2_append_singleton {α β : Type*} {R : α → β → Prop}
    {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : List.Forall₂ R l1 l2) (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro ⟨h1187, h1189⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ hpw n hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hge, hgt2, hp1, hodd1, he1, hrest⟩
  by_cases h1189_le : 1189 ≤ y1.1
  · exact h1189 xs [y1, y2, y3] ⟨hxs, ⟨h1189_le, hgt2, hp1, hodd1, he1, hrest⟩, rfl⟩ hpw hlt hweird hdef
  · have hy1_eq : y1.1 = 1187 := by
      rcases hodd1 with ⟨k, hk⟩
      have hcases : y1.1 = 1183 ∨ y1.1 = 1185 ∨ y1.1 = 1187 := by omega
      rcases hcases with h | h | h
      · rw [h] at hp1
        rcases hp1.eq_one_or_self_of_dvd 7 ⟨169, rfl⟩ with h1 | h1 <;> omega
      · rw [h] at hp1
        rcases hp1.eq_one_or_self_of_dvd 3 ⟨395, rfl⟩ with h1 | h1 <;> omega
      · exact h
    have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1187,1,false)] (xs ++ [y1]) := by
      exact forall2_append_singleton hxs ⟨hp1, hy1_eq.symm, he1, by intro h; cases h⟩
    have hrest' : ([y2, y3].foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1189) := by
      rw [hy1_eq] at hrest
      exact hrest
    have happ : (xs ++ [y1]) ++ [y2, y3] = xs ++ [y1, y2, y3] := by simp
    have hpw' : (∀ x ∈ (xs ++ [y1]) ++ [y2, y3], x.1.Prime) ∧
        ((xs ++ [y1]) ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
      rw [happ]; exact hpw
    have hn_eq : (((xs ++ [y1]) ++ [y2, y3]).map fun (p, e) => p ^ e).prod = n := by
      rw [happ]
    exact h1187 (xs ++ [y1]) [y2, y3] ⟨hxs', hrest', rfl⟩ hpw'
      (hn_eq ▸ hlt) (hn_eq ▸ hweird) (hn_eq ▸ hdef)
