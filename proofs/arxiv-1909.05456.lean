import OMAStatements.S_arxiv_1909_05456

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ hpre P hP g
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have : Fintype.card Ω = 0 := Fintype.card_eq_zero
    rw [this, Nat.cast_zero, div_zero]
    positivity
  obtain ⟨x0⟩ := hΩ
  have hsize : ∀ B ∈ P.parts, ∀ C ∈ P.parts, C.card = B.card := by
    intro B hB C hC
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hC
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x y
    have hmem : y ∈ B.image (fun z => h • z) := Finset.mem_image.2 ⟨x, hx, hh⟩
    have := P.eq_of_mem_parts (hP h B hB) hC hmem hy
    rw [← this, Finset.card_image_of_injective _ (MulAction.injective h)]
  set B0 := P.part x0
  have hB0 : B0 ∈ P.parts := P.part_mem.2 (Finset.mem_univ x0)
  set b := B0.card
  have hb : 0 < b := Finset.card_pos.2 (P.nonempty_of_mem_parts hB0)
  have htot : Fintype.card Ω = P.parts.card * b := by
    rw [← Finset.card_univ, ← P.sum_card_parts, Finset.sum_const_nat (fun C hC => hsize B0 hB0 C hC)]
  set F := P.parts.filter (fun B => B.image (fun x => g • x) = B)
  have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)) ⊆ F.biUnion id := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    have hpx : P.part x ∈ P.parts := P.part_mem.2 (Finset.mem_univ x)
    have hxp : x ∈ P.part x := P.mem_part_self.2 (Finset.mem_univ x)
    refine ⟨P.part x, Finset.mem_filter.2 ⟨hpx, ?_⟩, hxp⟩
    exact P.eq_of_mem_parts (hP g _ hpx) hpx (Finset.mem_image.2 ⟨x, hxp, hx.2⟩) hxp
  have hcard : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤ F.card * b := by
    refine (Finset.card_le_card hfix).trans ((Finset.card_biUnion_le).trans ?_)
    simp only [id]
    rw [Finset.sum_const_nat (fun C hC => hsize B0 hB0 C (Finset.mem_filter.1 hC).1)]
  rw [htot]
  have hp : 0 < P.parts.card := Finset.card_pos.2 ⟨B0, hB0⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤ F.card * b := by
    exact_mod_cast hcard
  push_cast
  nlinarith [this, (Nat.cast_nonneg (α := ℚ) P.parts.card)]
