import OMAStatements.S_arxiv_1810_03220
import Mathlib

open OMA.S_arxiv_1810_03220
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03220.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V K0sGT _ pt P1 Bl Exc PB codim Db _ hbl hP1
    intro B mkV Lminus1 mkQ
    let f0 : FreeAbelianGroup V →+ K0sGT := FreeAbelianGroup.lift Db
    have hf0_B : B ≤ f0.ker := by
      intro x hx
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨X, Y, hc, rfl⟩
        obtain ⟨hB, hE⟩ := hbl X Y hc
        change f0 ((FreeAbelianGroup.of X - FreeAbelianGroup.of Y) -
            (FreeAbelianGroup.of (Bl X Y) - FreeAbelianGroup.of (Exc X Y))) = 0
        simp only [f0, map_sub, FreeAbelianGroup.lift_apply_of]
        rw [hB, hE]
        have hsub : (codim X Y - 1) • Db Y + Db X - codim X Y • Db Y = Db X - Db Y := by
          have hc1 : codim X Y = (codim X Y - 1) + 1 := by omega
          conv_rhs => rw [sub_eq_add_neg]
          have : codim X Y • Db Y = (codim X Y - 1) • Db Y + Db Y := by
            conv_lhs => rw [hc1, add_nsmul, one_nsmul]
          rw [this]; abel
        rw [hsub, sub_self]
      · exact map_zero f0
      · intro a b _ _ ha hb; change f0 (a + b) = 0; rw [map_add, ha, hb, add_zero]
      · intro a _ ha; change f0 (-a) = 0; rw [map_neg, ha, neg_zero]
    let f1 : FreeAbelianGroup V ⧸ B →+ K0sGT := QuotientAddGroup.lift B f0 hf0_B
    have hf1_L : AddSubgroup.zmultiples Lminus1 ≤ f1.ker := by
      intro x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      change f1 (k • Lminus1) = 0
      have hL0 : f1 Lminus1 = 0 := by
        change f1 (mkV P1 - (2 : ℕ) • mkV pt) = 0
        simp only [map_sub, map_nsmul]
        change f0 (FreeAbelianGroup.of P1) - (2 : ℕ) • f0 (FreeAbelianGroup.of pt) = 0
        simp only [f0, FreeAbelianGroup.lift_apply_of, hP1, sub_self]
      rw [map_zsmul, hL0, smul_zero]
    let μ : (FreeAbelianGroup V ⧸ B) ⧸ AddSubgroup.zmultiples Lminus1 →+ K0sGT :=
      QuotientAddGroup.lift (AddSubgroup.zmultiples Lminus1) f1 hf1_L
    have hμ_val : ∀ X : V, μ (mkQ (mkV X)) = Db X := fun X => by
      change f0 (FreeAbelianGroup.of X) = Db X
      exact FreeAbelianGroup.lift_apply_of _ X
    have huniq : ∀ μ' : (FreeAbelianGroup V ⧸ B) ⧸ AddSubgroup.zmultiples Lminus1 →+ K0sGT,
        (∀ X : V, μ' (mkQ (mkV X)) = Db X) → μ' = μ := by
      intro μ' hμ'
      apply AddMonoidHom.ext
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          induction y using FreeAbelianGroup.induction_on with
          | zero =>
            change μ' 0 = μ 0
            rw [map_zero, map_zero]
          | of X =>
            change μ' (mkQ (mkV X)) = μ (mkQ (mkV X))
            rw [hμ' X, hμ_val X]
          | neg X ih =>
            change μ' (mkQ (QuotientAddGroup.mk (-FreeAbelianGroup.of X))) =
              μ (mkQ (QuotientAddGroup.mk (-FreeAbelianGroup.of X)))
            simp only [QuotientAddGroup.mk_neg, map_neg]
            exact congrArg Neg.neg ih
          | add a b iha ihb =>
            change μ' (mkQ (QuotientAddGroup.mk (a + b))) =
              μ (mkQ (QuotientAddGroup.mk (a + b)))
            simp only [QuotientAddGroup.mk_add, map_add]
            exact congrArg₂ (· + ·) iha ihb
    refine ⟨⟨μ, hμ_val, huniq⟩, ?_, ?_⟩
    · intro hcl
      refine ⟨μ, ?_, hμ_val⟩
      intro g
      have hg : g ∈ AddSubgroup.closure (Set.range Db) := hcl.symm ▸ AddSubgroup.mem_top g
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨X, rfl⟩; exact ⟨mkQ (mkV X), hμ_val X⟩
      · exact ⟨0, map_zero μ⟩
      · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by rw [map_add, ha, hb]⟩
      · rintro _ _ ⟨a, ha⟩; exact ⟨-a, by rw [map_neg, ha]⟩
    · intro K0Var_k K0sGT_k _ _ Lminus1_k ρvar μk hρL
      intro ρ
      have hρ_kill : ∀ z ∈ AddSubgroup.zmultiples Lminus1, ρ z = 0 := by
        intro z hz
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
        rw [map_zsmul]
        have h0 : ρ Lminus1 = 0 := by
          change μk (QuotientAddGroup.mk (ρvar Lminus1)) = 0
          rw [(QuotientAddGroup.eq_zero_iff (ρvar Lminus1)).mpr hρL, map_zero]
        rw [h0, smul_zero]
      have hbl_ρ : ∀ X Y, 2 ≤ codim X Y →
          ρ (mkV (Bl X Y)) = ρ (mkV X) - ρ (mkV Y) + ρ (mkV (Exc X Y)) := by
        intro X Y hc
        have hmem : (FreeAbelianGroup.of X - FreeAbelianGroup.of Y) -
            (FreeAbelianGroup.of (Bl X Y) - FreeAbelianGroup.of (Exc X Y)) ∈ B :=
          AddSubgroup.subset_closure ⟨X, Y, hc, rfl⟩
        have heq : (mkV X - mkV Y) - (mkV (Bl X Y) - mkV (Exc X Y)) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hmem
        have hrel : mkV (Bl X Y) = mkV X - mkV Y + mkV (Exc X Y) := by
          calc mkV (Bl X Y)
              = (mkV X - mkV Y + mkV (Exc X Y)) -
                  ((mkV X - mkV Y) - (mkV (Bl X Y) - mkV (Exc X Y))) := by abel
            _ = mkV X - mkV Y + mkV (Exc X Y) := by rw [heq, sub_zero]
        rw [hrel, map_add, map_sub]
      have hpb_ρ : ∀ X r, mkV (PB X r) - r • mkV X ∈ AddSubgroup.zmultiples Lminus1 →
          ρ (mkV (PB X r)) = r • ρ (mkV X) := by
        intro X r hmem
        have h0 := hρ_kill _ hmem
        rw [map_sub, map_nsmul] at h0
        exact sub_eq_zero.mp h0
      refine ⟨hbl_ρ, hpb_ρ, ?_⟩
      intro X Y X' Y' l hc hc' hcl hcl' hbl_eq hY_eq hE hE'
      have h1 := hbl_ρ X Y hc
      have h2 := hbl_ρ X' Y' hc'
      have he1 : ρ (mkV (Exc X Y)) = (l + 1) • ρ (mkV Y) := by
        have h0 := hρ_kill _ hE
        rw [map_sub, map_nsmul] at h0
        exact sub_eq_zero.mp h0
      have he2 : ρ (mkV (Exc X' Y')) = (l + 1) • ρ (mkV Y') := by
        have h0 := hρ_kill _ hE'
        rw [map_sub, map_nsmul] at h0
        exact sub_eq_zero.mp h0
      rw [he1] at h1
      rw [he2] at h2
      rw [hbl_eq, hY_eq] at h1
      have hsum : ρ (mkV X) - ρ (mkV Y') + (l + 1) • ρ (mkV Y') =
          ρ (mkV X') - ρ (mkV Y') + (l + 1) • ρ (mkV Y') := h1.symm.trans h2
      have hsub_eq := add_right_cancel hsum
      rw [sub_eq_add_neg, sub_eq_add_neg] at hsub_eq
      exact add_right_cancel hsub_eq
  · intro R I _ _ _ L d
    let S : Finset (Finset I) := Finset.univ.filter (fun J : Finset I => J.Nonempty)
    let S1 : Finset (Finset I) := S.filter (fun J => J.card = 1)
    let S2 : Finset (Finset I) := S.filter (fun J => J.card ≠ 1)
    have hsplit : ∑ J ∈ S, (1 - L) ^ (J.card - 1) * d J =
        ∑ J ∈ S1, (1 - L) ^ (J.card - 1) * d J + ∑ J ∈ S2, (1 - L) ^ (J.card - 1) * d J :=
      (Finset.sum_filter_add_sum_filter_not S (fun J => J.card = 1) _).symm
    have hS1 : ∑ J ∈ S1, (1 - L) ^ (J.card - 1) * d J = ∑ i : I, d {i} := by
      refine Finset.sum_bij (fun (J : Finset I) (hJ : J ∈ S1) =>
        Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hJ).2)) ?_ ?_ ?_ ?_
      · intro J _; exact Finset.mem_univ _
      · intro J₁ h₁ J₂ h₂ heq
        have hc1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp h₁).2)
        have hc2 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp h₂).2)
        rw [hc1, hc2, heq]
      · intro i _
        refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i⟩,
          Finset.card_singleton i⟩, ?_⟩
        have hc := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton i))
        exact Finset.singleton_injective hc.symm
      · intro J hJ
        have hcard : J.card = 1 := (Finset.mem_filter.mp hJ).2
        have hc := Classical.choose_spec (Finset.card_eq_one.mp hcard)
        simp only [hcard, Nat.sub_self, pow_zero, one_mul]
        exact congrArg d hc
    change ∑ J ∈ S, (1 - L) ^ (J.card - 1) * d J - ∑ i : I, d {i} ∈ Ideal.span ({L - 1} : Set R)
    rw [hsplit, hS1, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun J hJ => ?_
    have hne : J.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
    have hne1 : J.card ≠ 1 := (Finset.mem_filter.mp hJ).2
    have hge1 : 1 ≤ J.card - 1 := by
      have := hne.card_pos; omega
    have hpow : (1 - L) ^ (J.card - 1) = (1 - L) * (1 - L) ^ (J.card - 2) := by
      rw [← pow_succ', show J.card - 2 + 1 = J.card - 1 by omega]
    rw [hpow, mul_assoc]
    have hgen : 1 - L ∈ Ideal.span ({L - 1} : Set R) := by
      have : 1 - L = -(L - 1) := by ring
      rw [this]
      exact Submodule.neg_mem _ (Ideal.subset_span rfl)
    exact Ideal.mul_mem_right _ _ hgen
  · intro R _ n M N
    have hJsq : sympJ R n * sympJ R n = -1 := by
      simp only [sympJ, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.mul_neg, Matrix.mul_one, add_zero, zero_add]
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    have hdual_eq : ∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R,
        sympDual A = (-sympJ R n) * Aᵀ * sympJ R n := by
      intro A
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks A]
      simp only [sympJ, sympDual, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, neg_zero, neg_neg]
    have hdual1 : sympDual (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
      rw [hdual_eq, Matrix.transpose_one, Matrix.mul_one, Matrix.neg_mul, hJsq, neg_neg]
    have hdual_mul : ∀ A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R,
        sympDual (A * B) = sympDual B * sympDual A := by
      intro A B
      rw [hdual_eq (A * B), hdual_eq B, hdual_eq A, Matrix.transpose_mul]
      calc (-sympJ R n) * (Bᵀ * Aᵀ) * sympJ R n
          = (-sympJ R n) * Bᵀ * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * Aᵀ * sympJ R n := by
            simp [Matrix.mul_assoc]
        _ = (-sympJ R n) * Bᵀ * (sympJ R n * (-sympJ R n)) * Aᵀ * sympJ R n := by
            congr 3; rw [Matrix.mul_neg, hJsq, neg_neg]
        _ = (-sympJ R n) * Bᵀ * sympJ R n * ((-sympJ R n) * Aᵀ * sympJ R n) := by
            simp [Matrix.mul_assoc]
    have hdual_inv : ∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R,
        sympDual (sympDual A) = A := by
      intro A
      have hJT : (sympJ R n)ᵀ = -sympJ R n := by
        simp [sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
      rw [hdual_eq, hdual_eq, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_neg, hJT, neg_neg]
      calc (-sympJ R n) * (-sympJ R n * (A * sympJ R n)) * sympJ R n
          = (sympJ R n * sympJ R n) * A * (sympJ R n * sympJ R n) := by
            simp [Matrix.mul_assoc]
        _ = (-1) * A * (-1) := by rw [hJsq]
        _ = A := by simp
    have hiff : sympDual M * M = 1 ↔ Mᵀ * sympJ R n * M = sympJ R n := by
      rw [hdual_eq M]
      constructor
      · intro h
        have := congrArg (fun X => sympJ R n * X) h
        simp only [Matrix.mul_one] at this
        have hl : sympJ R n * ((-sympJ R n) * Mᵀ * sympJ R n * M) = Mᵀ * sympJ R n * M := by
          calc sympJ R n * ((-sympJ R n) * Mᵀ * sympJ R n * M)
              = (sympJ R n * (-sympJ R n)) * (Mᵀ * sympJ R n * M) := by simp [Matrix.mul_assoc]
            _ = 1 * (Mᵀ * sympJ R n * M) := by rw [Matrix.mul_neg, hJsq, neg_neg]
            _ = Mᵀ * sympJ R n * M := Matrix.one_mul _
        exact hl.symm.trans this
      · intro h
        calc (-sympJ R n) * Mᵀ * sympJ R n * M
            = (-sympJ R n) * (Mᵀ * sympJ R n * M) := by simp [Matrix.mul_assoc]
          _ = (-sympJ R n) * sympJ R n := by rw [h]
          _ = 1 := by rw [Matrix.neg_mul, hJsq, neg_neg]
    refine ⟨hdual1, hdual_mul M N, hdual_inv M, hdual_eq M, hiff, ?_, ?_, ?_⟩
    · exact ⟨by rw [hdual1, Matrix.mul_one], by rw [hdual1, Matrix.mul_one]⟩
    · rintro ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
      refine ⟨?_, ?_⟩
      · rw [hdual_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sympDual M) M N, hM1,
          Matrix.one_mul, hN1]
      · rw [hdual_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N (sympDual N) _, hN2,
          Matrix.one_mul, hM2]
    · rintro ⟨hM1, hM2⟩
      exact ⟨by rwa [hdual_inv], by rwa [hdual_inv]⟩
