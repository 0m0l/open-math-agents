import OMAStatements.S_arxiv_1811_12857

-- Reduction R1 of arxiv-1811.12857: MacMahon factorization for coloured plane partitions.
-- Unconditionally proves coordinate permutation symmetry, resolves trivial groups
-- (order 1), and eliminates groups of order 2 into the cyclic orbifold family.
-- Splits into H1 (the A_{n-1} cyclic orbifold family with one zero weight) and
-- H2 (the genuinely 3D case with three nonzero weights and |H| >= 3).
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_1811_12857_R1

open OMA.S_arxiv_1811_12857

/-- Mapping a finite set of boxes by an order isomorphism preserves plane partitions. -/
theorem isPlanePartition_map_orderIso (e : Box ≃o Box) (P : Finset Box) :
    IsPlanePartition (P.map e.toEmbedding) ↔ IsPlanePartition P := by
  constructor
  · intro hP y x hxy hy
    have hy' : e y ∈ (P.map e.toEmbedding : Set Box) := by
      simp [Finset.mem_coe.mp hy]
    have hx' : e x ∈ (P.map e.toEmbedding : Set Box) := hP (e.monotone hxy) hy'
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx'
    rcases hx' with ⟨z, hz, hzx⟩
    have : z = x := e.injective hzx
    exact this ▸ hz
  · intro hP y x hxy hy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hy ⊢
    rcases hy with ⟨z, hz, rfl⟩
    refine ⟨e.symm x, hP ?_ hz, e.apply_symm_apply x⟩
    simpa [e.symm_apply_apply] using e.symm.monotone hxy

/-- Any order isomorphism of boxes intertwining two weight triples preserves `colouredSeries`. -/
theorem colouredSeries_eq_of_orderIso {H : Type} [AddCommGroup H]
    (a b c a' b' c' : H) (e : Box ≃o Box)
    (he : ∀ p : Box, boxColour a' b' c' (e p) = boxColour a b c p) :
    colouredSeries a b c = colouredSeries a' b' c' := by
  classical
  ext d
  rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  unfold colouredSeries
  refine Set.ncard_congr (fun P _ => P.map e.toEmbedding) ?_ ?_ ?_
  · rintro P ⟨hP, hcol⟩
    refine ⟨(isPlanePartition_map_orderIso e P).mpr hP, fun h => ?_⟩
    have hfilt :
        (P.map e.toEmbedding).filter (fun q => boxColour a' b' c' q = h) =
          (P.filter (fun p => boxColour a b c p = h)).map e.toEmbedding := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨p, ⟨hp, (he p).symm.trans hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (he p).trans hq⟩
    rw [hfilt, Finset.card_map]
    exact hcol h
  · intro P₁ P₂ _ _ hmap
    ext p
    have := Finset.ext_iff.mp hmap (e p)
    simpa using this
  · rintro Q ⟨hQ, hcol⟩
    refine ⟨Q.map e.symm.toEmbedding, ⟨?_, ?_⟩, ?_⟩
    · exact (isPlanePartition_map_orderIso e.symm Q).mpr hQ
    · intro h
      have hfilt :
          (Q.map e.symm.toEmbedding).filter (fun p => boxColour a b c p = h) =
            (Q.filter (fun q => boxColour a' b' c' q = h)).map e.symm.toEmbedding := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hp⟩
          refine ⟨q, ⟨hq, ?_⟩, rfl⟩
          have h1 := he (e.symm q)
          rw [e.apply_symm_apply] at h1
          exact h1.trans hp
        · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
          refine ⟨⟨q, hq, rfl⟩, ?_⟩
          have h1 := he (e.symm q)
          rw [e.apply_symm_apply] at h1
          exact h1.symm.trans hp
      rw [hfilt, Finset.card_map]
      exact hcol h
    · ext q
      simp

/-- Swapping the first two weights preserves `colouredSeries`. -/
theorem colouredSeries_swap_12 {H : Type} [AddCommGroup H] (a b c : H) :
    colouredSeries a b c = colouredSeries b a c := by
  let e : Box ≃o Box :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_rel_iff' := by
        rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩
        simp only [Equiv.coe_fn_mk, Prod.mk_le_mk]
        tauto }
  refine colouredSeries_eq_of_orderIso a b c b a c e ?_
  intro ⟨i, j, k⟩
  change j • b + i • a + k • c = i • a + j • b + k • c
  abel

/-- Swapping the last two weights preserves `colouredSeries`. -/
theorem colouredSeries_swap_23 {H : Type} [AddCommGroup H] (a b c : H) :
    colouredSeries a b c = colouredSeries a c b := by
  let e : Box ≃o Box :=
    { toFun := fun p => (p.1, p.2.2, p.2.1)
      invFun := fun p => (p.1, p.2.2, p.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_rel_iff' := by
        rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩
        simp only [Equiv.coe_fn_mk, Prod.mk_le_mk]
        tauto }
  refine colouredSeries_eq_of_orderIso a b c a c b e ?_
  intro ⟨i, j, k⟩
  change i • a + k • c + j • b = i • a + j • b + k • c
  abel

/-- Swapping the first and third weights preserves `colouredSeries`. -/
theorem colouredSeries_swap_13 {H : Type} [AddCommGroup H] (a b c : H) :
    colouredSeries a b c = colouredSeries c b a := by
  rw [colouredSeries_swap_12 a b c, colouredSeries_swap_23 b a c, colouredSeries_swap_12 b c a]

/-- Unconditional resolution of the trivial group (`|H| = 1`): `colouredSeries` equals
`macMahonAtProduct H ^ 1 * 1`. -/
theorem colouredSeries_subsingleton {H : Type} [AddCommGroup H] [Fintype H] [Subsingleton H]
    (a b c : H) :
    colouredSeries a b c = macMahonAtProduct H ^ Fintype.card H * 1 := by
  classical
  have hcard : Fintype.card H = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
  rw [hcard, pow_one, mul_one]
  ext d
  rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  unfold colouredSeries macMahonAtProduct
  have hd : ∀ h : H, d h = d 0 := fun h => by rw [Subsingleton.elim h 0]
  rw [if_pos hd]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · intro hcol
    rw [← hcol 0]
    congr 1
    ext p
    simp [Subsingleton.elim (boxColour a b c p) 0]
  · intro hP h
    rw [hd h, ← hP]
    congr 1
    ext p
    simp [Subsingleton.elim (boxColour a b c p) h]

/-- In a finite abelian group of order 2, any zero-sum triple contains `0`. -/
theorem card_eq_two_forces_zero {H : Type} [AddCommGroup H] [Fintype H]
    (hcard : Fintype.card H = 2) {a b c : H} (hsum : a + b + c = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  classical
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha, hb, hc⟩
  have huniv : ({0, a} : Finset H) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair ha.symm, hcard]
  have hmem : ∀ x : H, x = 0 ∨ x = a := by
    intro x
    have hx : x ∈ ({0, a} : Finset H) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  have hba : b = a := (hmem b).resolve_left hb
  have hca : c = a := (hmem c).resolve_left hc
  have haa : a + a = 0 := by
    rcases hmem (a + a) with h0 | h1
    · exact h0
    · exfalso
      have : a = 0 := by
        have h2 : a + a = a + 0 := by simpa using h1
        exact add_left_cancel h2
      exact ha this
  rw [hba, hca, haa, zero_add] at hsum
  exact ha hsum

/-- If `a + b = 0` and `{a, b, 0}` generates `H`, then `a` alone generates `H`. -/
theorem closure_singleton_of_pair_zero {H : Type} [AddCommGroup H] {a b : H}
    (hab : a + b = 0) (hgen : AddSubgroup.closure ({a, b, 0} : Set H) = ⊤) :
    AddSubgroup.closure ({a} : Set H) = ⊤ := by
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact AddSubgroup.subset_closure rfl
  · rw [hb]
    exact neg_mem (AddSubgroup.subset_closure rfl)
  · exact zero_mem _

/-- Complete `A_{n-1}` cyclic orbifold family: one coordinate weight is `0` and the remaining
two are opposite generators `a` and `-a` of `H`. -/
def H1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (a : H),
    AddSubgroup.closure ({a} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      OMA.S_arxiv_1811_12857.colouredSeries a (-a) 0 =
        OMA.S_arxiv_1811_12857.macMahonAtProduct H ^ Fintype.card H * reduced

/-- Remaining genuinely 3D case: all three weights are nonzero and `|H| >= 3`. -/
def H2 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (a b c : H),
    3 ≤ Fintype.card H →
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
    ∃ reduced : MvPowerSeries H ℕ,
      OMA.S_arxiv_1811_12857.colouredSeries a b c =
        OMA.S_arxiv_1811_12857.macMahonAtProduct H ^ Fintype.card H * reduced

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1811_12857.main := by
  intro h1 h2 H _ _ a b c hsum hgen
  by_cases hcard1 : Fintype.card H ≤ 1
  · have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hcard1
    exact ⟨1, colouredSeries_subsingleton a b c⟩
  · have hge2 : 2 ≤ Fintype.card H := by omega
    by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0
    · rcases hzero with rfl | rfl | rfl
      · rw [colouredSeries_swap_13]
        have hbc : c + b = 0 := by
          rw [zero_add] at hsum
          rwa [add_comm]
        have hb : b = -c := eq_neg_of_add_eq_zero_right hbc
        have hgen' : AddSubgroup.closure ({c, b, 0} : Set H) = ⊤ := by
          have hset : ({c, b, 0} : Set H) = ({0, b, c} : Set H) := by
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rwa [hset]
        rw [hb]
        exact h1 H c (closure_singleton_of_pair_zero hbc hgen')
      · rw [colouredSeries_swap_23]
        have hac : a + c = 0 := by simpa using hsum
        have hc : c = -a := eq_neg_of_add_eq_zero_right hac
        have hgen' : AddSubgroup.closure ({a, c, 0} : Set H) = ⊤ := by
          have hset : ({a, c, 0} : Set H) = ({a, 0, c} : Set H) := by
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rwa [hset]
        rw [hc]
        exact h1 H a (closure_singleton_of_pair_zero hac hgen')
      · have hab : a + b = 0 := by simpa using hsum
        have hb : b = -a := eq_neg_of_add_eq_zero_right hab
        rw [hb]
        exact h1 H a (closure_singleton_of_pair_zero hab hgen)
    · push Not at hzero
      rcases hzero with ⟨ha, hb, hc⟩
      have hge3 : 3 ≤ Fintype.card H := by
        by_contra hlt
        have hcard2 : Fintype.card H = 2 := by omega
        rcases card_eq_two_forces_zero hcard2 hsum with h0 | h0 | h0
        · exact ha h0
        · exact hb h0
        · exact hc h0
      exact h2 H a b c hge3 ha hb hc hsum hgen

end OMA.R_arxiv_1811_12857_R1
