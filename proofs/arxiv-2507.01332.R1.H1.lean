import OMAReductions.R_arxiv_2507_01332_R1

-- Proof of arxiv-2507.01332.R1.H1: existence of the inverse Kazhdan-Lusztig family (Gao-Xie)
-- Credit: @pankajarm (maha1)

namespace Arxiv250701332R1H1Proof

open Finset Polynomial OMA.S_arxiv_2507_01332

/-! ### Part 1: Polynomial Reversal Properties -/

private lemma coeff_reverseAt (r j : ℕ) (p : Polynomial ℤ) :
    (reverseAt r p).coeff j = if j ≤ r then p.coeff (r - j) else 0 := by
  unfold reverseAt
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (r - j)]
    · rw [if_pos (by omega), mul_one]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), mul_zero]

private lemma reverseAt_add (r : ℕ) (p q : Polynomial ℤ) :
    reverseAt r (p + q) = reverseAt r p + reverseAt r q := by
  ext j; simp only [coeff_add, coeff_reverseAt]; split_ifs <;> ring

private lemma reverseAt_neg (r : ℕ) (p : Polynomial ℤ) :
    reverseAt r (-p) = -reverseAt r p := by
  ext j; simp only [coeff_neg, coeff_reverseAt]; split_ifs <;> ring

private lemma reverseAt_zero (r : ℕ) : reverseAt r 0 = 0 := by
  ext j; simp [coeff_reverseAt]

private lemma reverseAt_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    reverseAt r (∑ i ∈ s, f i) = ∑ i ∈ s, reverseAt r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reverseAt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, reverseAt_add, ih, Finset.sum_insert ha]

private lemma reverseAt_C_mul (r : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    reverseAt r (C c * p) = C c * reverseAt r p := by
  ext j; simp only [coeff_C_mul, coeff_reverseAt]; split_ifs <;> ring

private lemma reverseAt_neg_one_pow_mul (r k : ℕ) (p : Polynomial ℤ) :
    reverseAt r ((-1 : Polynomial ℤ) ^ k * p) = (-1 : Polynomial ℤ) ^ k * reverseAt r p := by
  have h : (-1 : Polynomial ℤ) ^ k = C ((-1 : ℤ) ^ k) := by simp
  rw [h, reverseAt_C_mul]

private lemma reverseAt_X_pow (r k : ℕ) (hk : k ≤ r) :
    reverseAt r (X ^ k) = X ^ (r - k) := by
  ext j
  rw [coeff_reverseAt, coeff_X_pow, coeff_X_pow]
  split_ifs <;> omega

private lemma coeff_reverseAt_eq_zero_of_gt (r : ℕ) (p : Polynomial ℤ) {j : ℕ} (hj : r < j) :
    (reverseAt r p).coeff j = 0 := by
  rw [coeff_reverseAt, if_neg (by omega)]

private lemma reverseAt_reverseAt (r : ℕ) (p : Polynomial ℤ)
    (hp : ∀ j, r < j → p.coeff j = 0) :
    reverseAt r (reverseAt r p) = p := by
  ext j
  rw [coeff_reverseAt]
  by_cases hj : j ≤ r
  · rw [if_pos hj, coeff_reverseAt, if_pos (by omega), Nat.sub_sub_self hj]
  · rw [if_neg hj, hp j (by omega)]

private lemma coeff_mul_eq_zero_of_gt {a b : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ j, a < j → p.coeff j = 0) (hq : ∀ j, b < j → q.coeff j = 0)
    {k : ℕ} (hk : a + b < k) : (p * q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : a < x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private lemma reverseAt_mul (a b : ℕ) (p q : Polynomial ℤ)
    (hp : ∀ j, a < j → p.coeff j = 0) (hq : ∀ j, b < j → q.coeff j = 0) :
    reverseAt (a + b) (p * q) = reverseAt a p * reverseAt b q := by
  ext k
  rw [coeff_reverseAt, Polynomial.coeff_mul]
  by_cases hk : k ≤ a + b
  · rw [if_pos hk, Polynomial.coeff_mul]
    have h1 :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b - k), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b - k)).filter
            (fun x : ℕ × ℕ => x.1 ≤ a ∧ x.2 ≤ b),
          p.coeff x.1 * q.coeff x.2 := by
      rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 ≤ a ∧ x.2 ≤ b)]
      intro x _ hne
      constructor
      · by_contra hlt; exact hne (by rw [hp x.1 (by omega), zero_mul])
      · by_contra hlt; exact hne (by rw [hq x.2 (by omega), mul_zero])
    have h2 :
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k,
          (reverseAt a p).coeff y.1 * (reverseAt b q).coeff y.2 =
        ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
            (fun y : ℕ × ℕ => y.1 ≤ a ∧ y.2 ≤ b),
          p.coeff (a - y.1) * q.coeff (b - y.2) := by
      rw [← Finset.sum_filter_of_ne (p := fun y : ℕ × ℕ => y.1 ≤ a ∧ y.2 ≤ b)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp only [Finset.mem_filter] at hy
        rw [coeff_reverseAt, coeff_reverseAt, if_pos hy.2.1, if_pos hy.2.2]
      · intro y _ hne
        constructor
        · by_contra hlt; exact hne (by rw [coeff_reverseAt, if_neg hlt, zero_mul])
        · by_contra hlt; exact hne (by rw [coeff_reverseAt b y.2 q, if_neg hlt, mul_zero])
    rw [h1, h2]
    refine Finset.sum_nbij' (fun x => (a - x.1, b - x.2)) (fun y => (a - y.1, b - y.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
      omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro y hy
      simp only [Finset.mem_filter] at hy
      ext <;> dsimp <;> omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      dsimp
      rw [Nat.sub_sub_self hx.2.1, Nat.sub_sub_self hx.2.2]
  · rw [if_neg hk]
    symm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    by_cases h1 : a < y.1
    · rw [coeff_reverseAt_eq_zero_of_gt a p h1, zero_mul]
    · rw [coeff_reverseAt_eq_zero_of_gt b q (by omega), mul_zero]

/-! ### Part 2: Matroid Flat, Closure, and Rank Lemmas -/

variable {n : ℕ}

private lemma set_union_sdiff_of_disjoint {α : Type*} {A B : Set α} (h : Disjoint A B) :
    (A ∪ B) \ B = A := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨hA | hB, hnB⟩
    · exact hA
    · exact absurd hB hnB
  · intro hA
    exact ⟨Or.inl hA, fun hB => Set.disjoint_left.mp h hA hB⟩

private lemma mem_flats_iff {M : FiniteMatroid n} {F : Finset (Fin n)} :
    F ∈ flats M ↔ M.IsFlat (F : Set (Fin n)) := by
  classical
  simp [flats]

private lemma eRank_lt_top (M : FiniteMatroid n) : M.eRank < ⊤ := by
  calc M.eRank ≤ M.E.encard := M.eRank_le_encard_ground
    _ ≤ (Set.univ : Set (Fin n)).encard := Set.encard_le_encard (Set.subset_univ _)
    _ < ⊤ := Set.encard_lt_top_iff.mpr Set.finite_univ

private lemma eRk_lt_top (M : FiniteMatroid n) (X : Set (Fin n)) : M.eRk X < ⊤ :=
  (M.eRk_le_eRank X).trans_lt (eRank_lt_top M)

private lemma eRk_toNat_le_rankNat (M : FiniteMatroid n) (X : Set (Fin n)) :
    (M.eRk X).toNat ≤ rankNat M :=
  ENat.toNat_le_toNat (M.eRk_le_eRank X) (eRank_lt_top M).ne

private lemma rankNat_restrict_eq (M : FiniteMatroid n) (X : Set (Fin n)) :
    rankNat (M.restrict X) = (M.eRk X).toNat := by
  simp [rankNat, Matroid.eRank_restrict]

private lemma contract_eRk_add_eRk (M : FiniteMatroid n) {C X : Set (Fin n)}
    (hC : C ⊆ M.E) (hX : X ⊆ M.E \ C) :
    ((M.contract C).eRk X).toNat + (M.eRk C).toNat = (M.eRk (X ∪ C)).toNat := by
  obtain ⟨J, hJ⟩ := M.exists_isBasis C hC
  have hXC : X ∪ C ⊆ M.E := Set.union_subset (hX.trans Set.sdiff_subset) hC
  obtain ⟨B, hB, hJB⟩ := hJ.indep.subset_isBasis_of_subset (hJ.subset.trans Set.subset_union_right) hXC
  have hdj : Disjoint X C := Set.disjoint_left.mpr fun _ hx hc => (hX hx).2 hc
  have hBC_basis : (M.contract C).IsBasis (B \ C) X := by
    have h1 := hB.contract_isBasis hJ (hB.indep.subset (Set.union_subset Set.sdiff_subset hJB))
    rwa [set_union_sdiff_of_disjoint hdj] at h1
  have hBinter : B ∩ C = J :=
    (hJ.eq_of_subset_indep (hB.indep.subset Set.inter_subset_left)
      (Set.subset_inter hJB hJ.subset) Set.inter_subset_right).symm
  have hBunion : B \ C ∪ J = B := by
    rw [← hBinter, Set.sdiff_union_inter]
  have hdjBJ : Disjoint (B \ C) J :=
    Set.disjoint_left.mpr fun _ hx hj => hx.2 (hJ.subset hj)
  have heRk_eq : (M.contract C).eRk X + M.eRk C = M.eRk (X ∪ C) := by
    rw [← hBC_basis.encard_eq_eRk, ← hJ.encard_eq_eRk, ← hB.encard_eq_eRk,
      ← Set.encard_union_eq hdjBJ, hBunion]
  have h1 : (M.contract C).eRk X ≠ ⊤ := (eRk_lt_top _ _).ne
  have h2 : M.eRk C ≠ ⊤ := (eRk_lt_top _ _).ne
  rw [← ENat.toNat_add h1 h2, heRk_eq]

private lemma rankNat_contract_add_restrict (M : FiniteMatroid n) {C : Set (Fin n)}
    (hC : C ⊆ M.E) :
    rankNat (M.contract C) + rankNat (M.restrict C) = rankNat M := by
  have h := contract_eRk_add_eRk M hC (X := M.E \ C) Set.Subset.rfl
  rw [Set.sdiff_union_of_subset hC] at h
  rw [rankNat, rankNat, rankNat, Matroid.eRank_def (M.contract C), Matroid.contract_ground,
    Matroid.eRank_restrict, Matroid.eRank_def M]
  exact h

private lemma contract_loopless_of_isFlat (M : FiniteMatroid n) {F : Set (Fin n)}
    (hF : M.IsFlat F) : (M.contract F).Loopless :=
  ⟨by rw [Matroid.contract_loops_eq, hF.closure, Set.sdiff_self]⟩

private lemma empty_isFlat_of_loopless (M : FiniteMatroid n) (hM : M.Loopless) :
    M.IsFlat ∅ := by
  have := hM
  rw [Matroid.isFlat_iff_closure_eq, Matroid.closure_empty, M.loops_eq_empty]

private lemma isFlat_restrict_iff (M : FiniteMatroid n) {F G : Set (Fin n)}
    (hF : M.IsFlat F) : (M.restrict F).IsFlat G ↔ G ⊆ F ∧ M.IsFlat G := by
  constructor
  · intro hG
    have hGF : G ⊆ F := hG.subset_ground
    refine ⟨hGF, ?_⟩
    rw [Matroid.isFlat_iff_closure_eq] at hG ⊢
    rw [Matroid.restrict_closure_eq M hGF hF.subset_ground] at hG
    have hsub : M.closure G ⊆ F := by
      calc M.closure G ⊆ M.closure F := M.closure_subset_closure hGF
        _ = F := hF.closure
    rwa [Set.inter_eq_left.mpr hsub] at hG
  · rintro ⟨hGF, hG⟩
    rw [Matroid.isFlat_iff_closure_eq, Matroid.restrict_closure_eq M hGF hF.subset_ground,
      hG.closure, Set.inter_eq_left.mpr hGF]

private lemma isFlat_contract_iff (M : FiniteMatroid n) {F H : Set (Fin n)}
    (hF : M.IsFlat F) : (M.contract F).IsFlat H ↔ Disjoint H F ∧ M.IsFlat (H ∪ F) := by
  constructor
  · intro hH
    have hHsub : H ⊆ M.E \ F := hH.subset_ground
    have hdj : Disjoint H F := Set.disjoint_left.mpr fun _ hx hf => (hHsub hx).2 hf
    refine ⟨hdj, ?_⟩
    rw [Matroid.isFlat_iff_closure_eq] at hH ⊢
    rw [Matroid.contract_closure_eq] at hH
    have hHF : H ∪ F ⊆ M.E := Set.union_subset (hHsub.trans Set.sdiff_subset) hF.subset_ground
    have hFsub : F ⊆ M.closure (H ∪ F) :=
      Set.subset_union_right.trans (M.subset_closure (H ∪ F) hHF)
    rw [← Set.sdiff_union_of_subset hFsub, hH]
  · rintro ⟨hdj, hHF⟩
    rw [Matroid.isFlat_iff_closure_eq, Matroid.contract_closure_eq, hHF.closure,
      set_union_sdiff_of_disjoint hdj]

private lemma coeff_characteristic_eq_zero_of_gt (M : FiniteMatroid n) {j : ℕ}
    (hj : rankNat M < j) : (characteristic M).coeff j = 0 := by
  classical
  unfold characteristic
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun A _ => ?_
  have h : (-1 : Polynomial ℤ) ^ A.card = C ((-1 : ℤ) ^ A.card) := by simp
  rw [h, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private lemma rankNat_pos_of_nonempty_loopless (M : FiniteMatroid n) (hM : M.Loopless)
    (hE : M.E.Nonempty) : 0 < rankNat M := by
  obtain ⟨e, he⟩ := hE
  have hnl : M.IsNonloop e := Matroid.loopless_iff_forall_isNonloop.mp hM e he
  have h1 : 1 ≤ M.eRk {e} := by rw [hnl.indep.eRk_eq_encard, Set.encard_singleton]
  have h2 : 1 ≤ M.eRank := h1.trans (M.eRk_le_eRank {e})
  have h3 := ENat.toNat_le_toNat h2 (eRank_lt_top M).ne
  have h4 : 1 ≤ rankNat M := by simpa [rankNat] using h3
  omega

/-! ### Part 3: Mobius Inversion on the Flat Lattice and Characteristic Convolution -/

private lemma sum_powerset_neg_one_pow (s : Finset (Fin n)) :
    ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card = if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [h1, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

private noncomputable def muMat (N : FiniteMatroid n) (F K : ↥(flats N)) : ℤ := by
  classical
  exact if F.1 ⊆ K.1 then
    ∑ B ∈ (K.1 \ F.1).powerset.filter (fun B : Finset (Fin n) =>
      N.closure ((F.1 : Set (Fin n)) ∪ (B : Set (Fin n))) = (K.1 : Set (Fin n))),
      (-1 : ℤ) ^ B.card
  else 0

private def zetaMat (N : FiniteMatroid n) (F K : ↥(flats N)) : ℤ := by
  classical
  exact if F.1 ⊆ K.1 then 1 else 0

private lemma muMat_mul_zetaMat (N : FiniteMatroid n) :
    Matrix.of (muMat N) * Matrix.of (zetaMat N) = 1 := by
  classical
  ext F L
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, zetaMat]
  by_cases hFL : F.1 ⊆ L.1
  · have hsum :
        ∑ K : ↥(flats N), muMat N F K * (if K.1 ⊆ L.1 then 1 else 0) =
        ∑ B ∈ (L.1 \ F.1).powerset, (-1 : ℤ) ^ B.card := by
      have h1 :
          ∑ K : ↥(flats N), muMat N F K * (if K.1 ⊆ L.1 then 1 else 0) =
          ∑ K ∈ (Finset.univ : Finset ↥(flats N)).filter (fun K => F.1 ⊆ K.1 ∧ K.1 ⊆ L.1),
            ∑ B ∈ (L.1 \ F.1).powerset.filter (fun B : Finset (Fin n) =>
              N.closure ((F.1 : Set (Fin n)) ∪ (B : Set (Fin n))) = (K.1 : Set (Fin n))),
              (-1 : ℤ) ^ B.card := by
        rw [← Finset.sum_filter_of_ne (p := fun K : ↥(flats N) => F.1 ⊆ K.1 ∧ K.1 ⊆ L.1)]
        · refine Finset.sum_congr rfl fun K hK => ?_
          simp only [Finset.mem_filter] at hK
          rw [if_pos hK.2.2, mul_one]
          unfold muMat
          rw [if_pos hK.2.1]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
          constructor
          · rintro ⟨⟨hBK, hBF⟩, hcl⟩
            exact ⟨⟨hBK.trans hK.2.2, hBF⟩, hcl⟩
          · rintro ⟨⟨hBL, hBF⟩, hcl⟩
            refine ⟨⟨?_, hBF⟩, hcl⟩
            have hLflat : N.IsFlat (L.1 : Set (Fin n)) := mem_flats_iff.mp L.2
            have hFB : (F.1 : Set (Fin n)) ∪ (B : Set (Fin n)) ⊆ N.E :=
              Set.union_subset (mem_flats_iff.mp F.2).subset_ground
                ((Finset.coe_subset.mpr hBL).trans hLflat.subset_ground)
            have hBsub : (B : Set (Fin n)) ⊆ (K.1 : Set (Fin n)) := by
              rw [← hcl]
              exact Set.subset_union_right.trans (N.subset_closure _ hFB)
            exact Finset.coe_subset.mp hBsub
        · intro K _ hne
          constructor
          · by_contra hnot; apply hne; simp [muMat, hnot]
          · by_contra hnot; apply hne; simp [hnot]
      rw [h1]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext B
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powerset]
        constructor
        · rintro ⟨_, _, hB, _⟩; exact hB
        · intro hB
          have hLflat : N.IsFlat (L.1 : Set (Fin n)) := mem_flats_iff.mp L.2
          let Kset : Finset (Fin n) :=
            (N.closure ((F.1 : Set (Fin n)) ∪ (B : Set (Fin n)))).toFinite.toFinset
          have hKcoe : (Kset : Set (Fin n)) = N.closure ((F.1 : Set (Fin n)) ∪ (B : Set (Fin n))) :=
            Set.Finite.coe_toFinset _
          have hKflat : Kset ∈ flats N := by
            rw [mem_flats_iff, hKcoe]
            exact N.isFlat_closure _
          have hBL : (B : Set (Fin n)) ⊆ (L.1 : Set (Fin n)) :=
            Finset.coe_subset.mpr ((Finset.subset_sdiff.mp hB).1)
          have hFB_L : (F.1 : Set (Fin n)) ∪ (B : Set (Fin n)) ⊆ (L.1 : Set (Fin n)) :=
            Set.union_subset (Finset.coe_subset.mpr hFL) hBL
          have hFK : F.1 ⊆ Kset := by
            rw [← Finset.coe_subset, hKcoe]
            exact Set.subset_union_left.trans
              (N.subset_closure _ (hFB_L.trans hLflat.subset_ground))
          have hKL : Kset ⊆ L.1 := by
            rw [← Finset.coe_subset, hKcoe, ← hLflat.closure]
            exact N.closure_subset_closure hFB_L
          exact ⟨⟨Kset, hKflat⟩, ⟨hFK, hKL⟩, hB, hKcoe.symm⟩
      · intro K₁ _ K₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro B hB1 hB2
        simp only [Finset.mem_filter] at hB1 hB2
        apply hne
        apply Subtype.ext
        apply Finset.coe_injective
        rw [← hB1.2, hB2.2]
    rw [hsum, sum_powerset_neg_one_pow]
    by_cases heq : F = L
    · rw [if_pos heq, if_pos (by subst heq; simp)]
    · rw [if_neg heq, if_neg]
      intro hemp
      apply heq
      apply Subtype.ext
      exact Finset.Subset.antisymm hFL (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  · have hne : F ≠ L := fun h => hFL (by subst h; exact Finset.Subset.rfl)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases hFK : F.1 ⊆ K.1
    · have hKL : ¬ (K.1 ⊆ L.1) := fun h => hFL (hFK.trans h)
      rw [if_neg hKL, mul_zero]
    · simp [muMat, hFK]

private lemma zetaMat_mul_muMat (N : FiniteMatroid n) :
    Matrix.of (zetaMat N) * Matrix.of (muMat N) = 1 :=
  mul_eq_one_comm.mp (muMat_mul_zetaMat N)

private lemma characteristic_contract_eq_sum_mu (N : FiniteMatroid n) (H : ↥(flats N)) :
    characteristic (N.contract (H.1 : Set (Fin n))) =
      ∑ K : ↥(flats N), C (muMat N H K) *
        X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat) := by
  classical
  have hHflat : N.IsFlat (H.1 : Set (Fin n)) := mem_flats_iff.mp H.2
  have hchar :
      characteristic (N.contract (H.1 : Set (Fin n))) =
      ∑ B ∈ (N.E.toFinite.toFinset \ H.1).powerset,
        (-1 : Polynomial ℤ) ^ B.card *
          X ^ (rankNat N - (N.eRk ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n)))).toNat) := by
    unfold characteristic
    have hfilt :
        (Finset.univ : Finset (Fin n)).powerset.filter
          (fun B : Finset (Fin n) => (B : Set (Fin n)) ⊆ (N.contract (H.1 : Set (Fin n))).E) =
        (N.E.toFinite.toFinset \ H.1).powerset := by
      ext B
      simp [Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, Matroid.contract_ground]
    rw [hfilt]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBsub : (B : Set (Fin n)) ⊆ N.E \ (H.1 : Set (Fin n)) := by
      simpa [← Finset.coe_subset] using Finset.mem_powerset.mp hB
    have hrk1 := rankNat_contract_add_restrict N hHflat.subset_ground
    have hrk2 := contract_eRk_add_eRk N hHflat.subset_ground hBsub
    rw [rankNat_restrict_eq] at hrk1
    have hsub : rankNat (N.contract (H.1 : Set (Fin n))) -
        ((N.contract (H.1 : Set (Fin n))).eRk (B : Set (Fin n))).toNat =
        rankNat N - (N.eRk ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n)))).toNat := by
      rw [Set.union_comm (H.1 : Set (Fin n)) (B : Set (Fin n))]
      omega
    rw [hsub]
  rw [hchar]
  have hpart :
      ∑ B ∈ (N.E.toFinite.toFinset \ H.1).powerset,
        (-1 : Polynomial ℤ) ^ B.card *
          X ^ (rankNat N - (N.eRk ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n)))).toNat) =
      ∑ K ∈ (Finset.univ : Finset ↥(flats N)).filter (fun K => H.1 ⊆ K.1),
        ∑ B ∈ (K.1 \ H.1).powerset.filter (fun B : Finset (Fin n) =>
          N.closure ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n))) = (K.1 : Set (Fin n))),
          (-1 : Polynomial ℤ) ^ B.card *
            X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat) := by
    have hunion :
        ((Finset.univ : Finset ↥(flats N)).filter (fun K => H.1 ⊆ K.1)).biUnion
          (fun K => (K.1 \ H.1).powerset.filter (fun B : Finset (Fin n) =>
            N.closure ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n))) = (K.1 : Set (Fin n)))) =
        (N.E.toFinite.toFinset \ H.1).powerset := by
      ext B
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      constructor
      · rintro ⟨K, _, hBK, _⟩
        have hKE : K.1 ⊆ N.E.toFinite.toFinset := by
          rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
          exact (mem_flats_iff.mp K.2).subset_ground
        exact hBK.trans (Finset.sdiff_subset_sdiff hKE Finset.Subset.rfl)
      · intro hB
        let Kset : Finset (Fin n) :=
          (N.closure ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n)))).toFinite.toFinset
        have hKcoe : (Kset : Set (Fin n)) = N.closure ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n))) :=
          Set.Finite.coe_toFinset _
        have hKflat : Kset ∈ flats N := by
          rw [mem_flats_iff, hKcoe]; exact N.isFlat_closure _
        have hBsub : (B : Set (Fin n)) ⊆ N.E \ (H.1 : Set (Fin n)) := by
          simpa [← Finset.coe_subset] using hB
        have hHB : (H.1 : Set (Fin n)) ∪ (B : Set (Fin n)) ⊆ N.E :=
          Set.union_subset hHflat.subset_ground (hBsub.trans Set.sdiff_subset)
        have hHK : H.1 ⊆ Kset := by
          rw [← Finset.coe_subset, hKcoe]
          exact Set.subset_union_left.trans (N.subset_closure _ hHB)
        have hBK : B ⊆ Kset \ H.1 := by
          rw [Finset.subset_sdiff]
          refine ⟨?_, (Finset.subset_sdiff.mp hB).2⟩
          rw [← Finset.coe_subset, hKcoe]
          exact Set.subset_union_right.trans (N.subset_closure _ hHB)
        exact ⟨⟨Kset, hKflat⟩, hHK, hBK, hKcoe.symm⟩
    rw [← hunion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun B hB => ?_
      simp only [Finset.mem_filter] at hB
      rw [← N.eRk_closure_eq ((H.1 : Set (Fin n)) ∪ (B : Set (Fin n))), hB.2]
    · intro K₁ _ K₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro B hB1 hB2
      simp only [Finset.mem_filter] at hB1 hB2
      apply hne; apply Subtype.ext; apply Finset.coe_injective
      rw [← hB1.2, hB2.2]
  rw [hpart]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun K : ↥(flats N) => H.1 ⊆ K.1)]
  · refine Finset.sum_congr rfl fun K hK => ?_
    simp only [Finset.mem_filter] at hK
    unfold muMat
    rw [if_pos hK.2, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp
  · intro K _ hne
    by_contra hnot
    exact hne (by simp [muMat, hnot])

private lemma reverseAt_characteristic_restrict_eq_sum_mu (N : FiniteMatroid n) (hN : N.Loopless)
    (H : ↥(flats N)) :
    let bot : ↥(flats N) := ⟨∅, mem_flats_iff.mpr (by simpa using empty_isFlat_of_loopless N hN)⟩
    reverseAt (rankNat (N.restrict (H.1 : Set (Fin n))))
      (characteristic (N.restrict (H.1 : Set (Fin n)))) =
      ∑ F : ↥(flats N), C (if F.1 ⊆ H.1 then muMat N bot F else 0) *
        X ^ (N.eRk (F.1 : Set (Fin n))).toNat := by
  classical
  intro bot
  have hHflat : N.IsFlat (H.1 : Set (Fin n)) := mem_flats_iff.mp H.2
  have hchar :
      reverseAt (rankNat (N.restrict (H.1 : Set (Fin n))))
        (characteristic (N.restrict (H.1 : Set (Fin n)))) =
      ∑ A ∈ H.1.powerset, (-1 : Polynomial ℤ) ^ A.card *
        X ^ (N.eRk (A : Set (Fin n))).toNat := by
    unfold characteristic
    have hfilt :
        (Finset.univ : Finset (Fin n)).powerset.filter
          (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ (N.restrict (H.1 : Set (Fin n))).E) =
        H.1.powerset := by
      ext A
      simp [Finset.mem_filter, Finset.mem_powerset, Matroid.restrict_ground_eq]
    rw [hfilt, reverseAt_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAH : (A : Set (Fin n)) ⊆ (H.1 : Set (Fin n)) :=
      Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
    have hle : ((N.restrict (H.1 : Set (Fin n))).eRk (A : Set (Fin n))).toNat ≤
        rankNat (N.restrict (H.1 : Set (Fin n))) := eRk_toNat_le_rankNat _ _
    rw [reverseAt_neg_one_pow_mul, reverseAt_X_pow _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self hle, Matroid.restrict_eRk_eq N hAH]
  rw [hchar]
  have hpart :
      ∑ A ∈ H.1.powerset, (-1 : Polynomial ℤ) ^ A.card * X ^ (N.eRk (A : Set (Fin n))).toNat =
      ∑ F ∈ (Finset.univ : Finset ↥(flats N)).filter (fun F => F.1 ⊆ H.1),
        ∑ A ∈ F.1.powerset.filter (fun A : Finset (Fin n) =>
          N.closure (A : Set (Fin n)) = (F.1 : Set (Fin n))),
          (-1 : Polynomial ℤ) ^ A.card * X ^ (N.eRk (F.1 : Set (Fin n))).toNat := by
    have hunion :
        ((Finset.univ : Finset ↥(flats N)).filter (fun F => F.1 ⊆ H.1)).biUnion
          (fun F => F.1.powerset.filter (fun A : Finset (Fin n) =>
            N.closure (A : Set (Fin n)) = (F.1 : Set (Fin n)))) =
        H.1.powerset := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      constructor
      · rintro ⟨F, hFH, hAF, _⟩; exact hAF.trans hFH
      · intro hAH
        let Fset : Finset (Fin n) := (N.closure (A : Set (Fin n))).toFinite.toFinset
        have hFcoe : (Fset : Set (Fin n)) = N.closure (A : Set (Fin n)) := Set.Finite.coe_toFinset _
        have hFflat : Fset ∈ flats N := by rw [mem_flats_iff, hFcoe]; exact N.isFlat_closure _
        have hFH : Fset ⊆ H.1 := by
          rw [← Finset.coe_subset, hFcoe, ← hHflat.closure]
          exact N.closure_subset_closure (Finset.coe_subset.mpr hAH)
        have hAF : A ⊆ Fset := by
          rw [← Finset.coe_subset, hFcoe]
          exact N.subset_closure _ ((Finset.coe_subset.mpr hAH).trans hHflat.subset_ground)
        exact ⟨⟨Fset, hFflat⟩, hFH, hAF, hFcoe.symm⟩
    rw [← hunion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun A hA => ?_
      simp only [Finset.mem_filter] at hA
      rw [← N.eRk_closure_eq (A : Set (Fin n)), hA.2]
    · intro F₁ _ F₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      simp only [Finset.mem_filter] at hA1 hA2
      apply hne; apply Subtype.ext; apply Finset.coe_injective
      rw [← hA1.2, hA2.2]
  rw [hpart]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun F : ↥(flats N) => F.1 ⊆ H.1)]
  · refine Finset.sum_congr rfl fun F hF => ?_
    simp only [Finset.mem_filter] at hF
    rw [if_pos hF.2]
    unfold muMat
    simp only [bot, Finset.empty_subset, if_true, Finset.sdiff_empty, Finset.coe_empty,
      Set.empty_union, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp
  · intro F _ hne
    by_contra hnot
    exact hne (by simp [hnot])

private lemma chi_convolution (N : FiniteMatroid n) (hN : N.Loopless) (hr : 0 < rankNat N) :
    ∑ H ∈ flats N,
      reverseAt (rankNat (N.restrict (H : Set (Fin n))))
        (characteristic (N.restrict (H : Set (Fin n)))) *
      characteristic (N.contract (H : Set (Fin n))) = 0 := by
  classical
  let bot : ↥(flats N) := ⟨∅, mem_flats_iff.mpr (by simpa using empty_isFlat_of_loopless N hN)⟩
  let top : ↥(flats N) := ⟨N.E.toFinite.toFinset, mem_flats_iff.mpr (by
    rw [Set.Finite.coe_toFinset]; exact N.ground_isFlat)⟩
  have h1 :
      ∑ H ∈ flats N,
        reverseAt (rankNat (N.restrict (H : Set (Fin n))))
          (characteristic (N.restrict (H : Set (Fin n)))) *
        characteristic (N.contract (H : Set (Fin n))) =
      ∑ H : ↥(flats N),
        (∑ F : ↥(flats N), C (muMat N bot F * zetaMat N F H) *
          X ^ (N.eRk (F.1 : Set (Fin n))).toNat) *
        (∑ K : ↥(flats N), C (muMat N H K) *
          X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat)) := by
    rw [← Finset.sum_coe_sort (flats N)]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [reverseAt_characteristic_restrict_eq_sum_mu N hN H,
      characteristic_contract_eq_sum_mu N H]
    congr 1
    refine Finset.sum_congr rfl fun F _ => ?_
    unfold zetaMat
    by_cases hFH : F.1 ⊆ H.1
    · rw [if_pos hFH, if_pos hFH, mul_one]
    · rw [if_neg hFH, if_neg hFH, mul_zero]
  rw [h1]
  have h2 :
      ∑ H : ↥(flats N),
        (∑ F : ↥(flats N), C (muMat N bot F * zetaMat N F H) *
          X ^ (N.eRk (F.1 : Set (Fin n))).toNat) *
        (∑ K : ↥(flats N), C (muMat N H K) *
          X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat)) =
      ∑ F : ↥(flats N), ∑ K : ↥(flats N),
        C (muMat N bot F * (∑ H : ↥(flats N), zetaMat N F H * muMat N H K)) *
          (X ^ (N.eRk (F.1 : Set (Fin n))).toNat *
            X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [map_mul]
    ring
  rw [h2]
  have hzm : ∀ F K : ↥(flats N),
      ∑ H : ↥(flats N), zetaMat N F H * muMat N H K = if F = K then 1 else 0 := by
    intro F K
    have := congrArg (fun M : Matrix ↥(flats N) ↥(flats N) ℤ => M F K) (zetaMat_mul_muMat N)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [hzm]
  have h3 :
      ∑ F : ↥(flats N), ∑ K : ↥(flats N),
        C (muMat N bot F * (if F = K then 1 else 0)) *
          (X ^ (N.eRk (F.1 : Set (Fin n))).toNat *
            X ^ (rankNat N - (N.eRk (K.1 : Set (Fin n))).toNat)) =
      C (∑ F : ↥(flats N), muMat N bot F * zetaMat N F top) * X ^ rankNat N := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_eq_single F]
    · rw [if_pos rfl, mul_one, ← pow_add, Nat.add_sub_of_le (eRk_toNat_le_rankNat N _)]
      have hFtop : F.1 ⊆ top.1 := by
        rw [← Finset.coe_subset]
        simp only [top, Set.Finite.coe_toFinset]
        exact (mem_flats_iff.mp F.2).subset_ground
      simp [zetaMat, hFtop]
    · intro K _ hne
      rw [if_neg (Ne.symm hne), mul_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ F) h
  rw [h3]
  have hmz : ∑ F : ↥(flats N), muMat N bot F * zetaMat N F top = if bot = top then 1 else 0 := by
    have := congrArg (fun M : Matrix ↥(flats N) ↥(flats N) ℤ => M bot top) (muMat_mul_zetaMat N)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [hmz]
  have hne : bot ≠ top := by
    intro h
    have hE : N.E = ∅ := by
      have := congrArg (fun X : ↥(flats N) => (X.1 : Set (Fin n))) h
      simpa [bot, top] using this.symm
    have hr0 : rankNat N = 0 := by
      simp [rankNat, Matroid.eRank_def, hE]
    omega
  rw [if_neg hne, map_zero, zero_mul]

/-! ### Part 4: Strong Recursive Construction of Q and Existence Theorem -/

private noncomputable def properSum {n : ℕ} (Q : FiniteMatroid n → Polynomial ℤ)
    (M : FiniteMatroid n) : Polynomial ℤ := by
  classical
  exact (-1 : Polynomial ℤ) ^ rankNat M *
    ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
      (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
      Q (M.restrict (F : Set (Fin n))) *
      reverseAt (rankNat (M.contract (F : Set (Fin n))))
        (characteristic (M.contract (F : Set (Fin n))))

private noncomputable def truncHalf (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  - ∑ j ∈ Finset.range ((r + 1) / 2), C (p.coeff j) * X ^ j

private lemma coeff_truncHalf (r j : ℕ) (p : Polynomial ℤ) :
    (truncHalf r p).coeff j = if 2 * j < r then - p.coeff j else 0 := by
  unfold truncHalf
  rw [coeff_neg, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : 2 * j < r
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; rw [if_neg (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hj, Finset.sum_eq_zero, neg_zero]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [if_neg (by omega), mul_zero]

private lemma natDegree_truncHalf_lt {r : ℕ} (hr : 0 < r) (p : Polynomial ℤ) :
    2 * (truncHalf r p).natDegree < r := by
  by_cases h0 : truncHalf r p = 0
  · rw [h0, natDegree_zero]; omega
  · have hlt : (truncHalf r p).natDegree < (r + 1) / 2 := by
      by_contra hge
      have hge' : (r + 1) / 2 ≤ (truncHalf r p).natDegree := Nat.le_of_not_lt hge
      have hlc : (truncHalf r p).coeff (truncHalf r p).natDegree = 0 := by
        rw [coeff_truncHalf, if_neg (by omega)]
      exact (leadingCoeff_ne_zero.mpr h0) hlc
    omega

private lemma reverseAt_sub_truncHalf {r : ℕ} (hr : 0 < r) (S : Polynomial ℤ)
    (hdeg : ∀ j, r < j → S.coeff j = 0)
    (hanti : reverseAt r S = - S) :
    reverseAt r (truncHalf r S) - truncHalf r S = S := by
  ext j
  rw [coeff_sub, coeff_reverseAt]
  by_cases hjr : j ≤ r
  · rw [if_pos hjr, coeff_truncHalf, coeff_truncHalf]
    have hsym : S.coeff (r - j) = - S.coeff j := by
      have := congrArg (fun f : Polynomial ℤ => f.coeff j) hanti
      simpa [coeff_reverseAt, hjr, coeff_neg] using this
    by_cases h1 : 2 * j < r
    · rw [if_neg (by omega), if_pos h1]; ring
    · by_cases h2 : 2 * j = r
      · rw [if_neg (by omega), if_neg h1, sub_self]
        have heq : r - j = j := by omega
        rw [heq] at hsym
        omega
      · rw [if_pos (by omega), if_neg h1, sub_zero, hsym, neg_neg]
  · rw [if_neg hjr, coeff_truncHalf, if_neg (by omega), sub_self, hdeg j (by omega)]

private lemma characteristic_emptyOn_eq : characteristic (Matroid.emptyOn (Fin n)) = 1 := by
  classical
  unfold characteristic
  have hfil : (Finset.univ : Finset (Fin n)).powerset.filter
      (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ (Matroid.emptyOn (Fin n)).E) = {∅} := by
    ext A; simp [Finset.coe_eq_empty]
  rw [hfil]; simp [rankNat, Matroid.eRank_emptyOn]

private lemma properSum_antipalindromic {Q₀ : FiniteMatroid n → Polynomial ℤ}
    {M : FiniteMatroid n}
    (hQ₀_deg : ∀ F ∈ (flats M).erase M.E.toFinite.toFinset,
      ∀ j, rankNat (M.restrict (F : Set (Fin n))) < j →
        (Q₀ (M.restrict (F : Set (Fin n)))).coeff j = 0)
    (hQ₀_rec : ∀ F ∈ (flats M).erase M.E.toFinite.toFinset,
      (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
        reverseAt (rankNat (M.restrict (F : Set (Fin n)))) (Q₀ (M.restrict (F : Set (Fin n)))) =
      ∑ G ∈ flats (M.restrict (F : Set (Fin n))),
        (-1 : Polynomial ℤ) ^ rankNat ((M.restrict (F : Set (Fin n))).restrict (G : Set (Fin n))) *
        Q₀ ((M.restrict (F : Set (Fin n))).restrict (G : Set (Fin n))) *
        reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
          (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))) :
    reverseAt (rankNat M) (properSum Q₀ M) = - properSum Q₀ M := by
  classical
  have hrev1 :
      reverseAt (rankNat M) (properSum Q₀ M) =
      (-1 : Polynomial ℤ) ^ rankNat M *
        ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
          reverseAt (rankNat (M.restrict (F : Set (Fin n)))) (Q₀ (M.restrict (F : Set (Fin n)))) *
          characteristic (M.contract (F : Set (Fin n))) := by
    unfold properSum
    rw [reverseAt_neg_one_pow_mul, reverseAt_sum]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFsub : (F : Set (Fin n)) ⊆ M.E :=
      (mem_flats_iff.mp (Finset.mem_of_mem_erase hF)).subset_ground
    have hrk : rankNat (M.restrict (F : Set (Fin n))) +
        rankNat (M.contract (F : Set (Fin n))) = rankNat M := by
      have := rankNat_contract_add_restrict M hFsub; omega
    rw [mul_assoc, reverseAt_neg_one_pow_mul, ← hrk,
      reverseAt_mul _ _ _ _ (hQ₀_deg F hF)
        (fun i hi => coeff_reverseAt_eq_zero_of_gt _ _ hi),
      reverseAt_reverseAt _ _ (fun i hi => coeff_characteristic_eq_zero_of_gt _ hi)]
    ring
  rw [hrev1]
  have hexp :
      ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
        (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
        reverseAt (rankNat (M.restrict (F : Set (Fin n)))) (Q₀ (M.restrict (F : Set (Fin n)))) *
        characteristic (M.contract (F : Set (Fin n))) =
      ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
        ∑ G ∈ (flats M).filter (fun G => G ⊆ F),
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
          Q₀ (M.restrict (G : Set (Fin n))) *
          (reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
            (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
           characteristic (M.contract (F : Set (Fin n)))) := by
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFflat : M.IsFlat (F : Set (Fin n)) := mem_flats_iff.mp (Finset.mem_of_mem_erase hF)
    rw [hQ₀_rec F hF, Finset.sum_mul]
    have hfl_res : flats (M.restrict (F : Set (Fin n))) = (flats M).filter (fun G => G ⊆ F) := by
      ext G
      simp only [mem_flats_iff, Finset.mem_filter, isFlat_restrict_iff M hFflat,
        Finset.coe_subset, and_comm]
    rw [hfl_res]
    refine Finset.sum_congr rfl fun G hG => ?_
    simp only [Finset.mem_filter] at hG
    have hGF : (G : Set (Fin n)) ⊆ (F : Set (Fin n)) := Finset.coe_subset.mpr hG.2
    rw [Matroid.restrict_restrict_eq M hGF]
    ring
  rw [hexp]
  have hswap :
      ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
        ∑ G ∈ (flats M).filter (fun G => G ⊆ F),
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
          Q₀ (M.restrict (G : Set (Fin n))) *
          (reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
            (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
           characteristic (M.contract (F : Set (Fin n)))) =
      ∑ G ∈ (flats M).erase M.E.toFinite.toFinset,
        (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
        Q₀ (M.restrict (G : Set (Fin n))) *
        ∑ F ∈ ((flats M).erase M.E.toFinite.toFinset).filter (fun F => G ⊆ F),
          reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
            (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
          characteristic (M.contract (F : Set (Fin n))) := by
    have h1 :
        ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
          ∑ G ∈ (flats M).filter (fun G => G ⊆ F),
            (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
            Q₀ (M.restrict (G : Set (Fin n))) *
            (reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
              (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
             characteristic (M.contract (F : Set (Fin n)))) =
        ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
          ∑ G ∈ (flats M).erase M.E.toFinite.toFinset,
            if G ⊆ F then
              (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
              Q₀ (M.restrict (G : Set (Fin n))) *
              (reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
                (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
               characteristic (M.contract (F : Set (Fin n))))
            else 0 := by
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext G
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hGfl, hGF⟩
        refine ⟨⟨?_, hGfl⟩, hGF⟩
        intro heq
        have hFne := (Finset.mem_erase.mp hF).1
        have hFsub : F ⊆ M.E.toFinite.toFinset := by
          rw [← Finset.coe_subset, Set.Finite.coe_toFinset]
          exact (mem_flats_iff.mp (Finset.mem_of_mem_erase hF)).subset_ground
        exact hFne (Finset.Subset.antisymm hFsub (heq ▸ hGF))
      · rintro ⟨⟨_, hGfl⟩, hGF⟩; exact ⟨hGfl, hGF⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ G ∈ (flats M).erase M.E.toFinite.toFinset,
      ∑ F ∈ ((flats M).erase M.E.toFinite.toFinset).filter (fun F => G ⊆ F),
        reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
          (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
        characteristic (M.contract (F : Set (Fin n))) =
      - reverseAt (rankNat (M.contract (G : Set (Fin n))))
          (characteristic (M.contract (G : Set (Fin n)))) := by
    intro G hG
    obtain ⟨hGne, hGmem⟩ := Finset.mem_erase.mp hG
    have hGflat : M.IsFlat (G : Set (Fin n)) := mem_flats_iff.mp hGmem
    let N := M.contract (G : Set (Fin n))
    have hNL : N.Loopless := contract_loopless_of_isFlat M hGflat
    have hN_rk_pos : 0 < rankNat N := by
      have hNE : N.E.Nonempty := by
        have hss : (G : Set (Fin n)) ⊂ M.E := by
          refine hGflat.subset_ground.ssubset_of_ne fun h => hGne ?_
          apply Finset.coe_injective; rw [Set.Finite.coe_toFinset]; exact h
        obtain ⟨e, heM, heG⟩ := Set.exists_of_ssubset hss
        exact ⟨e, heM, heG⟩
      exact rankNat_pos_of_nonempty_loopless N hNL hNE
    have hconv := chi_convolution N hNL hN_rk_pos
    have hNE_mem : N.E.toFinite.toFinset ∈ flats N := by
      rw [mem_flats_iff, Set.Finite.coe_toFinset]; exact N.ground_isFlat
    rw [← Finset.add_sum_erase _ _ hNE_mem] at hconv
    have htop_term :
        reverseAt (rankNat (N.restrict (N.E.toFinite.toFinset : Set (Fin n))))
          (characteristic (N.restrict (N.E.toFinite.toFinset : Set (Fin n)))) *
        characteristic (N.contract (N.E.toFinite.toFinset : Set (Fin n))) =
        reverseAt (rankNat N) (characteristic N) := by
      have hcg : N.contract N.E = Matroid.emptyOn (Fin n) :=
        Matroid.ground_eq_empty_iff.mp (by simp)
      rw [Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, hcg,
        characteristic_emptyOn_eq, mul_one]
    rw [htop_term] at hconv
    have hsum_eq :
        ∑ F ∈ ((flats M).erase M.E.toFinite.toFinset).filter (fun F => G ⊆ F),
          reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
            (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
          characteristic (M.contract (F : Set (Fin n))) =
        ∑ H ∈ (flats N).erase N.E.toFinite.toFinset,
          reverseAt (rankNat (N.restrict (H : Set (Fin n))))
            (characteristic (N.restrict (H : Set (Fin n)))) *
          characteristic (N.contract (H : Set (Fin n))) := by
      refine Finset.sum_nbij' (fun F => F \ G) (fun H => H ∪ G) ?_ ?_ ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_erase, mem_flats_iff] at hF ⊢
        rcases hF with ⟨⟨hFne, hFfl⟩, hGF⟩
        refine ⟨?_, ?_⟩
        · intro heq
          apply hFne
          apply Finset.coe_injective
          have h1 : ((F \ G : Finset (Fin n)) : Set (Fin n)) = M.E \ (G : Set (Fin n)) := by
            rw [heq, Set.Finite.coe_toFinset]; rfl
          rw [Finset.coe_sdiff] at h1
          rw [Set.Finite.coe_toFinset, ← Set.sdiff_union_of_subset (Finset.coe_subset.mpr hGF),
            h1, Set.sdiff_union_of_subset hGflat.subset_ground]
        · rw [isFlat_contract_iff M hGflat]
          refine ⟨?_, ?_⟩
          · rw [Finset.coe_sdiff]; exact Set.disjoint_left.mpr fun _ hx hg => hx.2 hg
          · rw [Finset.coe_sdiff, Set.sdiff_union_of_subset (Finset.coe_subset.mpr hGF)]
            exact hFfl
      · intro H hH
        simp only [Finset.mem_filter, Finset.mem_erase, mem_flats_iff] at hH ⊢
        rcases hH with ⟨hHne, hHfl⟩
        rw [isFlat_contract_iff M hGflat] at hHfl
        refine ⟨⟨?_, ?_⟩, Finset.subset_union_right⟩
        · intro heq
          apply hHne
          apply Finset.coe_injective
          have h1 : (H : Set (Fin n)) ∪ (G : Set (Fin n)) = M.E := by
            rw [← Finset.coe_union, heq, Set.Finite.coe_toFinset]
          rw [Set.Finite.coe_toFinset, Matroid.contract_ground, ← h1,
            set_union_sdiff_of_disjoint hHfl.1]
        · rw [Finset.coe_union]; exact hHfl.2
      · intro F hF
        simp only [Finset.mem_filter] at hF
        exact Finset.sdiff_union_of_subset hF.2
      · intro H hH
        simp only [Finset.mem_erase, mem_flats_iff] at hH
        have hdj := (isFlat_contract_iff M hGflat).mp hH.2 |>.1
        apply Finset.coe_injective
        rw [Finset.coe_sdiff, Finset.coe_union, set_union_sdiff_of_disjoint hdj]
      · intro F hF
        simp only [Finset.mem_filter] at hF
        have hGF : (G : Set (Fin n)) ⊆ (F : Set (Fin n)) := Finset.coe_subset.mpr hF.2
        have hrc : (M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)) =
            N.restrict ((F \ G : Finset (Fin n)) : Set (Fin n)) := by
          rw [Finset.coe_sdiff]
          exact Matroid.restrict_contract_eq_contract_restrict M hGF
        have hcc : M.contract (F : Set (Fin n)) =
            N.contract ((F \ G : Finset (Fin n)) : Set (Fin n)) := by
          simp only [N, Finset.coe_sdiff, Matroid.contract_contract,
            Set.union_sdiff_cancel hGF]
        rw [hrc, hcc]
    rw [hsum_eq]
    exact eq_neg_of_add_eq_zero_right hconv
  have hsub :
      ∑ G ∈ (flats M).erase M.E.toFinite.toFinset,
        (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
        Q₀ (M.restrict (G : Set (Fin n))) *
        ∑ F ∈ ((flats M).erase M.E.toFinite.toFinset).filter (fun F => G ⊆ F),
          reverseAt (rankNat ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n))))
            (characteristic ((M.restrict (F : Set (Fin n))).contract (G : Set (Fin n)))) *
          characteristic (M.contract (F : Set (Fin n))) =
      - ∑ G ∈ (flats M).erase M.E.toFinite.toFinset,
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict (G : Set (Fin n))) *
          Q₀ (M.restrict (G : Set (Fin n))) *
          reverseAt (rankNat (M.contract (G : Set (Fin n))))
            (characteristic (M.contract (G : Set (Fin n)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [hinner G hG, mul_neg]
  rw [hsub, mul_neg]
  rfl

private lemma exists_inverseKL_upto (n : ℕ) :
    ∀ k : ℕ, ∃ Q : FiniteMatroid n → Polynomial ℤ,
      ∀ M : FiniteMatroid n, M.E.ncard ≤ k → M.Loopless →
        (rankNat M = 0 → Q M = 1) ∧
        (0 < rankNat M → 2 * (Q M).natDegree < rankNat M) ∧
        (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) (Q M) =
          ∑ F ∈ flats M,
            (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
            Q (M.restrict (F : Set (Fin n))) *
            reverseAt (rankNat (M.contract (F : Set (Fin n))))
              (characteristic (M.contract (F : Set (Fin n)))) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun M hM0 _ => ?_⟩
    have hE : M.E = ∅ := (Set.ncard_eq_zero (Set.toFinite M.E)).mp (Nat.le_zero.mp hM0)
    have hMempty : M = Matroid.emptyOn (Fin n) := Matroid.ground_eq_empty_iff.mp hE
    subst hMempty
    have hr0 : rankNat (Matroid.emptyOn (Fin n)) = 0 := by simp [rankNat, Matroid.eRank_emptyOn]
    have hfl : flats (Matroid.emptyOn (Fin n)) = {∅} := by
      ext F
      rw [mem_flats_iff, Finset.mem_singleton]
      constructor
      · intro h
        have := h.subset_ground
        rw [Matroid.emptyOn_ground, Set.subset_empty_iff, Finset.coe_eq_empty] at this
        exact this
      · rintro rfl; rw [Finset.coe_empty]; exact (Matroid.emptyOn (Fin n)).ground_isFlat
    refine ⟨fun _ => rfl, fun h => by omega, ?_⟩
    have hre : (Matroid.emptyOn (Fin n)).restrict (∅ : Set (Fin n)) = Matroid.emptyOn (Fin n) :=
      Matroid.ground_eq_empty_iff.mp rfl
    have hco : (Matroid.emptyOn (Fin n)).contract (∅ : Set (Fin n)) = Matroid.emptyOn (Fin n) :=
      Matroid.ground_eq_empty_iff.mp (by simp)
    simp [hfl, hre, hco, hr0, characteristic_emptyOn_eq, reverseAt]
  | succ k ih =>
    obtain ⟨Q₀, hQ₀⟩ := ih
    let Q : FiniteMatroid n → Polynomial ℤ := fun M =>
      if M.E.ncard ≤ k then Q₀ M
      else if rankNat M = 0 then 1
      else truncHalf (rankNat M) (properSum Q₀ M)
    refine ⟨Q, fun M hMle hML => ?_⟩
    have hQ_agree : ∀ M' : FiniteMatroid n, M'.E.ncard ≤ k → Q M' = Q₀ M' := by
      intro M' h'; simp [Q, h']
    by_cases hle : M.E.ncard ≤ k
    · have hspec := hQ₀ M hle hML
      rw [hQ_agree M hle]
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      rw [hspec.2.2]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hFsub : (F : Set (Fin n)) ⊆ M.E := (mem_flats_iff.mp hF).subset_ground
      have hle' : (M.restrict (F : Set (Fin n))).E.ncard ≤ k :=
        (Set.ncard_le_ncard hFsub (Set.toFinite _)).trans hle
      rw [hQ_agree _ hle']
    · have hcard : M.E.ncard = k + 1 := by omega
      have hQ_proper : ∀ F ∈ (flats M).erase M.E.toFinite.toFinset,
          (M.restrict (F : Set (Fin n))).E.ncard ≤ k ∧ (M.restrict (F : Set (Fin n))).Loopless := by
        intro F hF
        obtain ⟨hne, hFmem⟩ := Finset.mem_erase.mp hF
        have hFsub : (F : Set (Fin n)) ⊆ M.E := (mem_flats_iff.mp hFmem).subset_ground
        have hFss : (F : Set (Fin n)) ⊂ M.E := by
          refine hFsub.ssubset_of_ne fun h => hne ?_
          apply Finset.coe_injective; rw [Set.Finite.coe_toFinset]; exact h
        have hlt : (M.restrict (F : Set (Fin n))).E.ncard < M.E.ncard :=
          Set.ncard_lt_ncard hFss (Set.toFinite _)
        have := hML
        exact ⟨by omega, (M.restrict_isRestriction _ hFsub).loopless⟩
      have hrpos : 0 < rankNat M :=
        rankNat_pos_of_nonempty_loopless M hML (Set.nonempty_of_ncard_ne_zero (by omega))
      have hQM : Q M = truncHalf (rankNat M) (properSum Q₀ M) := by
        simp [Q, hle, hrpos.ne']
      refine ⟨fun h => by omega, fun _ => hQM ▸ natDegree_truncHalf_lt hrpos _, ?_⟩
      have hQ₀_deg : ∀ F ∈ (flats M).erase M.E.toFinite.toFinset,
          ∀ j, rankNat (M.restrict (F : Set (Fin n))) < j →
            (Q₀ (M.restrict (F : Set (Fin n)))).coeff j = 0 := by
        intro F hF j hj
        obtain ⟨hleF, hLF⟩ := hQ_proper F hF
        have hsp := hQ₀ _ hleF hLF
        rcases Nat.eq_zero_or_pos (rankNat (M.restrict (F : Set (Fin n)))) with hrF | hrF
        · rw [hsp.1 hrF, coeff_one, if_neg (by omega)]
        · exact coeff_eq_zero_of_natDegree_lt (by have := hsp.2.1 hrF; omega)
      have hS_deg : ∀ j, rankNat M < j → (properSum Q₀ M).coeff j = 0 := by
        intro j hj
        unfold properSum
        have hneg : (-1 : Polynomial ℤ) ^ rankNat M = C ((-1 : ℤ) ^ rankNat M) := by simp
        rw [hneg, coeff_C_mul, finsetSum_coeff]
        rw [Finset.sum_eq_zero]
        · simp
        · intro F hF
          have hFsub : (F : Set (Fin n)) ⊆ M.E :=
            (mem_flats_iff.mp (Finset.mem_of_mem_erase hF)).subset_ground
          have hrk := rankNat_contract_add_restrict M hFsub
          have hnegF : (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) =
              C ((-1 : ℤ) ^ rankNat (M.restrict (F : Set (Fin n)))) := by simp
          rw [mul_assoc, hnegF, coeff_C_mul]
          rw [coeff_mul_eq_zero_of_gt (hQ₀_deg F hF)
            (fun i hi => coeff_reverseAt_eq_zero_of_gt _ _ hi) (by omega), mul_zero]
      have hS_anti : reverseAt (rankNat M) (properSum Q₀ M) = - properSum Q₀ M :=
        properSum_antipalindromic hQ₀_deg fun F hF =>
          (hQ₀ _ (hQ_proper F hF).1 (hQ_proper F hF).2).2.2
      have hmain := reverseAt_sub_truncHalf hrpos (properSum Q₀ M) hS_deg hS_anti
      have hground_mem : M.E.toFinite.toFinset ∈ flats M := by
        rw [mem_flats_iff, Set.Finite.coe_toFinset]; exact M.ground_isFlat
      rw [← Finset.add_sum_erase _ _ hground_mem]
      have hcg : M.contract M.E = Matroid.emptyOn (Fin n) :=
        Matroid.ground_eq_empty_iff.mp (by simp)
      have hE_term :
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict (M.E.toFinite.toFinset : Set (Fin n))) *
            Q (M.restrict (M.E.toFinite.toFinset : Set (Fin n))) *
            reverseAt (rankNat (M.contract (M.E.toFinite.toFinset : Set (Fin n))))
              (characteristic (M.contract (M.E.toFinite.toFinset : Set (Fin n)))) =
          (-1 : Polynomial ℤ) ^ rankNat M * Q M := by
        rw [Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, hcg,
          characteristic_emptyOn_eq,
          show rankNat (Matroid.emptyOn (Fin n)) = 0 by simp [rankNat, Matroid.eRank_emptyOn],
          show reverseAt 0 1 = 1 by simp [reverseAt], mul_one]
      rw [hE_term]
      have hsum_Q :
          ∑ F ∈ (flats M).erase M.E.toFinite.toFinset,
            (-1 : Polynomial ℤ) ^ rankNat (M.restrict (F : Set (Fin n))) *
            Q (M.restrict (F : Set (Fin n))) *
            reverseAt (rankNat (M.contract (F : Set (Fin n))))
              (characteristic (M.contract (F : Set (Fin n)))) =
          (-1 : Polynomial ℤ) ^ rankNat M * properSum Q₀ M := by
        unfold properSum
        rw [← mul_assoc, ← pow_add, show rankNat M + rankNat M = 2 * rankNat M by omega,
          pow_mul, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring, one_pow, one_mul]
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [hQ_agree _ (hQ_proper F hF).1]
      rw [hsum_Q, hQM]
      let p := truncHalf (rankNat M) (properSum Q₀ M)
      let S := properSum Q₀ M
      change (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) p =
        (-1 : Polynomial ℤ) ^ rankNat M * p + (-1 : Polynomial ℤ) ^ rankNat M * S
      have hrev_p : reverseAt (rankNat M) p = p + S := by
        have : reverseAt (rankNat M) p - p = S := hmain
        linear_combination this
      rw [hrev_p, mul_add]

private theorem target_proof : ∀ n : ℕ, ∃ Q : FiniteMatroid n → Polynomial ℤ, IsInverseKLFamily Q := by
  intro n
  obtain ⟨Q, hQ⟩ := exists_inverseKL_upto n n
  refine ⟨Q, fun M hML => hQ M ?_ hML⟩
  calc M.E.ncard ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = n := by simp

end Arxiv250701332R1H1Proof

theorem OMA.solution : OMA.R_arxiv_2507_01332_R1.H1 :=
  Arxiv250701332R1H1Proof.target_proof
