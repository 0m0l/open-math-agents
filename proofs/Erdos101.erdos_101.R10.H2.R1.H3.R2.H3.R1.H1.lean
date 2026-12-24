import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1

/-! Each transversal gives four abscissas, and any two of them determine the line. -/

-- Credit: @longvvy
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1.H1 := by
  classical
  intro S T B inj sub ordered hits
  let X := S.image Prod.fst
  have heights : ∀ x ∈ X, ∃ z : ℝ, (x, z) ∈ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.2, hp⟩
  choose! y graph using heights
  choose! p hp onLine using hits
  let supp := fun l : ℝ × ℝ => Finset.univ.image fun i : Fin 4 => (p l i).1
  have four (l) (hl : l ∈ T) : (supp l).card = 4 := by
    have mono : StrictMono (fun i => (p l i).1) :=
      fun i j hij => ordered i j hij _ (hp l hl i) _ (hp l hl j)
    unfold supp
    rw [Finset.card_image_of_injective _ mono.injective]
    exact Finset.card_fin 4
  have point (l) (hl : l ∈ T) (x) (hx : x ∈ supp l) :
      x ∈ X ∧ y x = l.1 * x + l.2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hs := sub i (hp l hl i)
    have hX : (p l i).1 ∈ X := Finset.mem_image_of_mem _ hs
    exact ⟨hX, (congrArg Prod.snd (inj (graph _ hX) hs rfl)).trans (onLine l hl i)⟩
  have overlap (l) (hl : l ∈ T) (m) (hm : m ∈ T) (hne : l ≠ m) :
      (supp l ∩ supp m).card ≤ 1 := by
    have agree (x) (hx : x ∈ supp l ∩ supp m) : l.1 * x + l.2 = m.1 * x + m.2 :=
      (point l hl x (Finset.mem_inter.mp hx).1).2.symm.trans
        (point m hm x (Finset.mem_inter.mp hx).2).2
    apply Finset.card_le_one.mpr
    intro x hx z hz
    by_contra h
    have prod : (l.1 - m.1) * (x - z) = 0 := by
      linear_combination agree x hx - agree z hz
    have slope := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr h))
    apply hne
    have eq := agree x hx
    rw [slope] at eq
    exact Prod.ext slope (add_left_cancel eq)
  refine ⟨X, y, T.image supp, Finset.card_image_iff.mpr inj, Finset.card_image_iff.mpr ?_,
    graph, ?_, ?_, ?_⟩
  · intro l hl m hm he
    by_contra hne
    have small := overlap l hl m hm hne
    rw [he, Finset.inter_self, four m hm] at small
    exact absurd small (by decide)
  · intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact ⟨fun x hx => (point l hl x hx).1, four l hl⟩
  · intro e he f hf hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hf
    exact overlap l hl m hm (fun h => hne (congrArg supp h))
  · intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact ⟨l.1, l.2, fun x hx => (point l hl x hx).2⟩
