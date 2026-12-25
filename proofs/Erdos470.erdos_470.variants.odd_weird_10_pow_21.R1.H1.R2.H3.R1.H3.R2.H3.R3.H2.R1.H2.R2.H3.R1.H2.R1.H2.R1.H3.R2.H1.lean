import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3.R2
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1291,1,false)] 1293 2 (10^21) ∧     closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1293 3 (10^21)) →   closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1291 3 (10^21)

private lemma extend_prefix {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {a : α} {b : β} (h : List.Forall₂ R xs ys) (hab : R a b) :
    List.Forall₂ R (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

private lemma head_split (p : ℕ) (h : 1291 ≤ p) (ho : Odd p) : p = 1291 ∨ 1293 ≤ p := by
  obtain ⟨k, hk⟩ := ho
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2.H1
  dsimp only
  rintro ⟨take, skip⟩ xs (_ | ⟨⟨p, e⟩, ys⟩) ⟨hx, hy, hlen⟩
  · simp at hlen
  rcases hy with ⟨hlo, htwo, hp, hodd, he, htail⟩
  rcases head_split p hlo hodd with rfl | hlarge
  · -- Move the head into the known prefix without changing the combined list.
    have h := take (xs ++ [(1291, e)]) ys
      ⟨extend_prefix (a := (1291, 1, false)) hx ⟨hp, rfl, he, by simp⟩, htail, by simpa using hlen⟩
    simpa only [List.append_assoc, List.singleton_append] using h
  · exact skip xs ((p, e) :: ys) ⟨hx, ⟨hlarge, htwo, hp, hodd, he, htail⟩, hlen⟩

