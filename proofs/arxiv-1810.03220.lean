import OMAStatements.S_arxiv_1810_03220
import Mathlib

open scoped Matrix
open OMA.S_arxiv_1810_03220

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03220.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V K _ pt P1 Bl Exc PB codim Db hPB hBl hP B mkV Lm mkQ
    have hB : B ≤ (FreeAbelianGroup.lift Db).ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro x ⟨X, Y, h, rfl⟩
      obtain ⟨h1, h2⟩ := hBl X Y h
      obtain ⟨c, hc⟩ : ∃ c, codim X Y = c + 1 := ⟨codim X Y - 1, by omega⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, h1, h2, hc, Nat.add_sub_cancel, succ_nsmul]
      abel
    let g : FreeAbelianGroup V ⧸ B →+ K := QuotientAddGroup.lift B (FreeAbelianGroup.lift Db) hB
    have hg : ∀ X, g (mkV X) = Db X := fun X => by
      change FreeAbelianGroup.lift Db (FreeAbelianGroup.of X) = Db X
      simp
    have hL : AddSubgroup.zmultiples Lm ≤ g.ker := by
      rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
      simp only [Lm, map_sub, map_nsmul, hg, hP, sub_self]
    let μ := QuotientAddGroup.lift (AddSubgroup.zmultiples Lm) g hL
    have hμ : ∀ X, μ (mkQ (mkV X)) = Db X := fun X => hg X
    refine ⟨⟨μ, hμ, ?_⟩, ?_, ?_⟩
    · intro ν hν
      apply QuotientAddGroup.addMonoidHom_ext
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      intro X
      exact (hν X).trans (hμ X).symm
    · intro h
      refine ⟨μ, ?_, hμ⟩
      rw [← AddMonoidHom.range_eq_top, eq_top_iff, ← h, AddSubgroup.closure_le]
      rintro _ ⟨X, rfl⟩
      exact ⟨_, hμ X⟩
    · intro K0 K1 _ _ Lk ρv μk hρ ρ
      have h0 : ρ Lm = 0 := by
        change μk (QuotientAddGroup.mk' _ (ρv Lm)) = 0
        have : QuotientAddGroup.mk' (AddSubgroup.zmultiples Lk) (ρv Lm) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 hρ
        rw [this, map_zero]
      have hz : ∀ a b, a - b ∈ AddSubgroup.zmultiples Lm → ρ a = ρ b := by
        intro a b h
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
        have := congrArg ρ hk
        rw [map_zsmul, h0, smul_zero, map_sub] at this
        exact sub_eq_zero.1 this.symm
      have hbl : ∀ X Y, 2 ≤ codim X Y →
          ρ (mkV (Bl X Y)) = ρ (mkV X) - ρ (mkV Y) + ρ (mkV (Exc X Y)) := by
        intro X Y h
        have : mkV X - mkV Y = mkV (Bl X Y) - mkV (Exc X Y) := by
          have hm : (FreeAbelianGroup.of X - FreeAbelianGroup.of Y) -
              (FreeAbelianGroup.of (Bl X Y) - FreeAbelianGroup.of (Exc X Y)) ∈ B :=
            AddSubgroup.subset_closure ⟨X, Y, h, rfl⟩
          have := (QuotientAddGroup.eq_zero_iff _).2 hm
          exact sub_eq_zero.1 this
        have := congrArg ρ this
        rw [map_sub, map_sub] at this
        rw [this]
        abel
      refine ⟨hbl, ?_, ?_⟩
      · intro X r h
        rw [hz _ _ h, map_nsmul]
      · intro X Y X' Y' l h h' _ _ e1 e2 e3 e4
        have a := hbl X Y h
        have b := hbl X' Y' h'
        rw [e1, b, hz _ _ e3, hz _ _ e4, e2] at a
        exact (sub_left_inj.1 (add_right_cancel a)).symm
  · intro R I _ _ _ L d
    rw [← Ideal.Quotient.eq]
    have hL : Ideal.Quotient.mk (Ideal.span ({L - 1} : Set R)) L = 1 := by
      rw [← map_one (Ideal.Quotient.mk (Ideal.span ({L - 1} : Set R))), Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, hL, sub_self]
    have hs : Finset.univ.image (fun i : I => ({i} : Finset I)) ⊆
        Finset.univ.filter (fun J : Finset I => J.Nonempty) := by
      intro J hJ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hJ
      simp
    rw [← Finset.sum_subset hs]
    · rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp
    · intro J hJ hn
      have h1 : J.card ≠ 1 := by
        intro h
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
        exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      have h2 : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.mem_filter.1 hJ).2
      rw [zero_pow (by omega), zero_mul]
  · intro R _ n M N
    have key : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R,
        sympDual M = (-sympJ R n) * Mᵀ * sympJ R n := by
      intro M
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
      simp [sympDual, sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_multiply]
    have j1 : sympJ R n * (-sympJ R n) = 1 := by
      simp [sympJ, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have j2 : (-sympJ R n) * sympJ R n = 1 := by
      simpa [Matrix.neg_mul, Matrix.mul_neg] using j1
    have one : sympDual (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
      rw [key, Matrix.transpose_one, Matrix.mul_one, j2]
    have mul : ∀ M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R,
        sympDual (M * N) = sympDual N * sympDual M := by
      intro M N
      simp only [key, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sympJ R n) (-sympJ R n), j1, Matrix.one_mul]
    have inv : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R, sympDual (sympDual M) = M := by
      intro M
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
      simp [sympDual, Matrix.fromBlocks_transpose]
    refine ⟨one, mul M N, inv M, key M, ?_, ?_, ?_, ?_⟩
    · rw [key]
      constructor
      · intro h
        have := congrArg (sympJ R n * ·) h
        simp only [Matrix.mul_assoc, Matrix.mul_one] at this
        rw [← Matrix.mul_assoc (sympJ R n) (-sympJ R n), j1, Matrix.one_mul] at this
        rwa [Matrix.mul_assoc]
      · intro h
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h, j2]
    · exact ⟨by rw [one, Matrix.one_mul], by rw [one, Matrix.one_mul]⟩
    · intro hM hN
      constructor
      · rw [mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sympDual M), hM.1, Matrix.one_mul, hN.1]
      · rw [mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN.2, Matrix.one_mul, hM.2]
    · intro hM
      exact ⟨by rw [inv]; exact hM.2, by rw [inv]; exact hM.1⟩
