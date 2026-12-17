import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1

-- Credit: @longvvy

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro V s t u hst htu A hA
  dsimp only
  set B := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧ line[ℝ, e.1, e.2] ∈ A)
  set tips := fun e : ℝ² × ℝ² => V.filter (fun b => s < b 0 ∧ b 0 < t ∧
    line[ℝ, e.1, b] ∈ A ∧ line[ℝ, b, e.2] ∈ A)
  set T := (A ×ˢ (A ×ˢ A)).filter (fun p =>
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
    (∃ a ∈ V, a 0 < s ∧ a ∈ p.1 ∧ a ∈ p.2.1) ∧
    (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ p.2.1 ∧ b ∈ p.2.2) ∧
    (∃ d ∈ V, u < d 0 ∧ d ∈ p.2.2 ∧ d ∈ p.1))
  have line_eq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ A →
      ∀ {p q : ℝ²}, p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨x, y, he⟩ := hA L hL
    rw [he]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (by rw [← he]; exact hp) (by rw [← he]; exact hq) hpq
  let φ : (Σ _ : ℝ² × ℝ², ℝ²) →
      AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun x => (line[ℝ, x.1.1, x.1.2], line[ℝ, x.1.1, x.2], line[ℝ, x.2, x.1.2])
  have hcard : T.card ≤ ∑ e ∈ B, (tips e).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_surjOn φ ?_
    intro p hp
    obtain ⟨hmem, _, _, _, ⟨a, haV, has, ha1, ha2⟩, ⟨b, hbV, hsb, hbt, hb2, hb3⟩,
      ⟨d, hdV, hud, hd3, hd1⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hL1A, hL23⟩ := Finset.mem_product.mp hmem
    obtain ⟨hL2A, hL3A⟩ := Finset.mem_product.mp hL23
    have hab : a ≠ b := fun h => by subst h; linarith
    have hbd : b ≠ d := fun h => by subst h; linarith
    have had : a ≠ d := fun h => by subst h; linarith
    have hL1 : line[ℝ, a, d] = p.1 := line_eq hL1A ha1 hd1 had
    have hL2 : line[ℝ, a, b] = p.2.1 := line_eq hL2A ha2 hb2 hab
    have hL3 : line[ℝ, b, d] = p.2.2 := line_eq hL3A hb3 hd3 hbd
    refine ⟨⟨(a, d), b⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haV, hdV⟩, has, hud, hL1.symm ▸ hL1A⟩
    · exact Finset.mem_filter.mpr ⟨hbV, hsb, hbt, hL2.symm ▸ hL2A, hL3.symm ▸ hL3A⟩
    · exact Prod.ext hL1 (Prod.ext hL2 hL3)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr hcard
