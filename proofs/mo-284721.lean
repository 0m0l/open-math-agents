import OMAStatements.S_mo_284721

private lemma rank_eq_iff_linearIndependent {F : Type} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    Matrix.rank A = m ↔ LinearIndependent F A.row := by
  rw [← Matrix.rank_transpose]
  change Module.finrank F (LinearMap.range A.transpose.mulVecLin) = m ↔ LinearIndependent F A.row
  rw [Matrix.range_mulVecLin, Matrix.col_transpose]
  constructor
  · intro h
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank, h, Fintype.card_fin])
  · intro h
    rw [finrank_span_eq_card h, Fintype.card_fin]

private lemma linearIndependent_snoc_iff {F : Type} [Field F] {m n : ℕ}
    (v : Fin (m + 1) → Fin n → F) :
    LinearIndependent F v ↔
      LinearIndependent F (v ∘ Fin.castSucc) ∧
        v (Fin.last m) ∉ Submodule.span F (Set.range (v ∘ Fin.castSucc)) := by
  constructor
  · intro hv
    refine ⟨hv.comp Fin.castSucc (Fin.castSucc_injective m), ?_⟩
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let g : Fin (m + 1) → F := Fin.snoc c (-1)
    have hsum : ∑ i : Fin (m + 1), g i • v i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
      exact add_neg_eq_zero.mpr hc
    have hzero := (Fintype.linearIndependent_iff.mp hv) g hsum (Fin.last m)
    simp [g] at hzero
  · rintro ⟨hw, hnot⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g (Fin.last m) = 0 := by
      by_contra hne
      have hsum : g (Fin.last m) • v (Fin.last m) =
          -(∑ i : Fin m, g (Fin.castSucc i) • v (Fin.castSucc i)) := by
        rw [Fin.sum_univ_castSucc] at hg
        exact eq_neg_of_add_eq_zero_right hg
      have hmem : v (Fin.last m) ∈ Submodule.span F (Set.range (v ∘ Fin.castSucc)) := by
        have h1 : (g (Fin.last m))⁻¹ • (g (Fin.last m) • v (Fin.last m)) ∈
            Submodule.span F (Set.range (v ∘ Fin.castSucc)) := by
          rw [hsum]
          refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_))
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        simpa [inv_smul_smul₀ hne] using h1
      exact hnot hmem
    intro i
    refine Fin.lastCases hg0 (fun j => ?_) i
    rw [Fin.sum_univ_castSucc, hg0, zero_smul, add_zero] at hg
    exact (Fintype.linearIndependent_iff.mp hw) (g ∘ Fin.castSucc) hg j

private lemma card_linearIndependent_fin {F : Type} [Field F] [Fintype F] (m n : ℕ) :
    Nat.card { v : Fin m → Fin n → F // LinearIndependent F v } =
      ∏ i : Fin m, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  classical
  induction m with
  | zero =>
    rw [Nat.card_eq_fintype_card]
    simp
  | succ m ih =>
    let e : { v : Fin (m + 1) → Fin n → F // LinearIndependent F v } ≃
        (w : { w : Fin m → Fin n → F // LinearIndependent F w }) ×
          { x : Fin n → F // x ∉ Submodule.span F (Set.range w.1) } :=
      { toFun := fun v =>
          ⟨⟨v.1 ∘ Fin.castSucc, (linearIndependent_snoc_iff v.1).mp v.2 |>.1⟩,
           ⟨v.1 (Fin.last m), (linearIndependent_snoc_iff v.1).mp v.2 |>.2⟩⟩
        invFun := fun p =>
          ⟨Fin.snoc p.1.1 p.2.1, (linearIndependent_snoc_iff _).mpr (by
            have hcomp : Fin.snoc p.1.1 p.2.1 ∘ Fin.castSucc = p.1.1 := by
              ext i j; simp [Fin.snoc_castSucc]
            rw [hcomp, Fin.snoc_last]
            exact ⟨p.1.2, p.2.2⟩)⟩
        left_inv := fun v => by
          ext i j
          refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
        right_inv := fun p => by
          ext
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ w : { w : Fin m → Fin n → F // LinearIndependent F w },
        Fintype.card { x : Fin n → F // x ∉ Submodule.span F (Set.range w.1) } =
          Fintype.card F ^ n - Fintype.card F ^ m := by
      intro w
      have hcompl := Fintype.card_subtype_compl (fun x : Fin n → F => x ∈ Submodule.span F (Set.range w.1))
      rw [hcompl, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hcard := Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range w.1))
      rw [finrank_span_eq_card w.2, Fintype.card_fin] at hcard
      exact hcard
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fin.prod_univ_castSucc]
    rw [← Nat.card_eq_fintype_card, ih]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_284721.main := by
  intro F _ _ m n
  classical
  have e : { A : Matrix (Fin m) (Fin n) F // Matrix.rank A = m } ≃
      { v : Fin m → Fin n → F // LinearIndependent F v } :=
    { toFun := fun A => ⟨A.1.row, (rank_eq_iff_linearIndependent A.1).mp A.2⟩
      invFun := fun v => ⟨Matrix.of v.1, (rank_eq_iff_linearIndependent (Matrix.of v.1)).mpr v.2⟩
      left_inv := fun A => by ext i j; rfl
      right_inv := fun v => by ext i j; rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact card_linearIndependent_fin m n
