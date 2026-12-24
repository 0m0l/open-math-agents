import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1

-- Credit: @NathanNT
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H3 := by
  intro α β V A r F four unique good
  let I := (univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
    (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
  have size : I.card = 24 := by decide
  have fourth : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ l : Fin 4, ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l := by decide
  -- In each order of the three positions, store the first two
  -- vertices and the unconstrained vertex. Only the third is lost.
  have per : ∀ p ∈ I, ∃ S : Finset (Fin 4 → α), S.card ≤ V.card^3 * 4 ∧
      ∀ f ∈ F, ∀ b ∈ A, r (f p.1) b → r (f p.2.1) b → r (f p.2.2) b → f ∈ S := by
    rintro ⟨i, j, k⟩ h
    obtain ⟨ij, ik, jk⟩ := (mem_filter.mp h).2
    obtain ⟨l, cover⟩ := fourth i j k ij ik jk
    let grid := V ×ˢ V ×ˢ V
    let cell := fun z : α × α × α => F.filter (fun f =>
      f i = z.1 ∧ f j = z.2.1 ∧ f l = z.2.2 ∧
      ∃ b ∈ A, r (f i) b ∧ r (f j) b ∧ r (f k) b)
    have cap : ∀ z ∈ grid, (cell z).card ≤ 4 := by
      intro z _
      rcases (cell z).eq_empty_or_nonempty with emp | ⟨g, hg⟩
      · simp [emp]
      obtain ⟨gf, gi, gj, _, b, hb, bi, bj, _⟩ := mem_filter.mp hg
      refine le_trans ?_ (four b hb).le
      apply card_le_card_of_injOn (fun f => f k)
      · intro f hf
        obtain ⟨ff, fi, fj, _, c, hc, ci, cj, ck⟩ := mem_filter.mp hf
        have eq : c = b := by
          apply unique c hc b hb (f i) ((good f ff).2 i) (f j) ((good f ff).2 j)
            (fun he => ij ((good f ff).1 he)) ci cj
          · rwa [fi, ← gi]
          · rwa [fj, ← gj]
        subst c
        exact mem_filter.mpr ⟨(good f ff).2 k, ck⟩
      · intro x hx y hy eq
        obtain ⟨_, xi, xj, xl, _⟩ := mem_filter.mp hx
        obtain ⟨_, yi, yj, yl, _⟩ := mem_filter.mp hy
        funext t
        rcases cover t with rfl | rfl | rfl | rfl
        · exact xi.trans yi.symm
        · exact xj.trans yj.symm
        · exact eq
        · exact xl.trans yl.symm
    refine ⟨grid.biUnion cell, ?_, ?_⟩
    · calc
        _ ≤ ∑ z ∈ grid, (cell z).card := card_biUnion_le
        _ ≤ ∑ _z ∈ grid, 4 := sum_le_sum cap
        _ = _ := by simp [grid]; ring
    · intro f hf b hb h₁ h₂ h₃
      have hv := (good f hf).2
      refine mem_biUnion.mpr ⟨(f i, f j, f l), mem_product.mpr ⟨hv i, mem_product.mpr ⟨hv j, hv l⟩⟩, ?_⟩
      exact mem_filter.mpr ⟨hf, rfl, rfl, rfl, b, hb, h₁, h₂, h₃⟩
  choose! S card contains using per
  apply le_trans (b := (I.biUnion S).card)
  · apply card_le_card
    intro f hf
    obtain ⟨ff, b, hb, i, j, k, ij, ik, jk, bi, bj, bk⟩ := mem_filter.mp hf
    have mem : (i, j, k) ∈ I := mem_filter.mpr ⟨mem_univ _, ij, ik, jk⟩
    exact mem_biUnion.mpr ⟨_, mem, contains _ mem f ff b hb bi bj bk⟩
  · calc
      _ ≤ ∑ p ∈ I, (S p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ I, V.card^3 * 4 := sum_le_sum card
      _ = _ := by simp [size]; ring
