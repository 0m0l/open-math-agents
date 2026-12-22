import OMAStatements.S_mo_510247

open OMA.S_mo_510247

lemma contract_snoc_lt {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) (j : Fin n) :
    Fin.contractNth (Fin.castSucc (Fin.castSucc j)) (· * ·) (Fin.snoc g r : Fin (n + 2) → G) =
      Fin.snoc (Fin.contractNth (Fin.castSucc j) (· * ·) g) r := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last, Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    rw [Fin.succ_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (k : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp [Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp [Fin.snoc_castSucc]
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]

lemma contract_snoc_mid {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    Fin.contractNth (Fin.castSucc (Fin.last n)) (· * ·) (Fin.snoc g r : Fin (n + 2) → G) =
      Fin.snoc (fun i : Fin n => g (Fin.castSucc i)) (g (Fin.last n) * r) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last, Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
    simp [Fin.snoc_castSucc, Fin.succ_last]
  · rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp [Fin.snoc_castSucc]

lemma contract_snoc_last {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    Fin.contractNth (Fin.last (n + 1)) (· * ·) (Fin.snoc g r : Fin (n + 2) → G) = g := by
  funext k
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by rw [Fin.val_last]; exact k.isLt)]
  simp [Fin.snoc_castSucc]


lemma snoc_zero' {G : Type} (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    (Fin.snoc g r : Fin (n + 2) → G) 0 = g 0 := by
  have : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
  rw [this, Fin.snoc_castSucc]

lemma snoc_tail' {G : Type} (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    (fun i : Fin (n + 1) => (Fin.snoc g r : Fin (n + 2) → G) i.succ) =
      Fin.snoc (fun i : Fin n => g i.succ) r := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [Fin.snoc_last]
  · have : (Fin.castSucc k).succ = Fin.castSucc k.succ := rfl
    rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma cocycle_pt {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) (g : Fin (n + 1) → G) (r : G) :
    g 0 • f (Fin.snoc (fun k : Fin n => g k.succ) r) +
      ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        f (Fin.snoc (Fin.contractNth (Fin.castSucc j) (· * ·) g) r) +
      ((-1 : ℤ) ^ (n + 1)) • f (Fin.snoc (fun k : Fin n => g (Fin.castSucc k)) (g (Fin.last n) * r)) +
      ((-1 : ℤ) ^ (n + 2)) • f g = 0 := by
  have h := congrFun hf (Fin.snoc g r)
  simp only [dcoch, Pi.zero_apply] at h
  rw [snoc_zero', snoc_tail', Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  simp only [contract_snoc_lt, contract_snoc_mid, contract_snoc_last, Fin.val_castSucc,
    Fin.val_last] at h
  rw [← h]
  abel


lemma cocycle_sum {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) {ι : Type} [Fintype ι]
    (s : ι → G) (g : Fin (n + 1) → G) :
    g 0 • ∑ i, f (Fin.snoc (fun k : Fin n => g k.succ) (s i)) +
      ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        ∑ i, f (Fin.snoc (Fin.contractNth (Fin.castSucc j) (· * ·) g) (s i)) +
      ((-1 : ℤ) ^ (n + 1)) •
        ∑ i, f (Fin.snoc (fun k : Fin n => g (Fin.castSucc k)) (g (Fin.last n) * s i)) +
      ((-1 : ℤ) ^ (n + 2)) • ((Fintype.card ι) • f g) = 0 := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun i _ => cocycle_pt n f hf g (s i))
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.smul_sum] at h
  exact h


lemma contract_last {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) :
    Fin.contractNth (Fin.last n) (· * ·) g = fun k : Fin n => g (Fin.castSucc k) := by
  funext k
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by rw [Fin.val_last]; exact k.isLt)]

lemma zsmul_rat {M : Type} [AddCommGroup M] [Module ℚ M] (z : ℤ) (m : M) :
    z • m = (z : ℚ) • m := (Int.cast_smul_eq_zsmul ℚ z m).symm

lemma core {G M : Type} [Group G] [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) {ι : Type} [Fintype ι] [Nonempty ι]
    (s : ι → G)
    (hs : ∀ g : G, ∃ σ : ι ≃ ι, ∀ (x : Fin n → G) (i : ι),
      f (Fin.snoc x (g * s i)) = f (Fin.snoc x (s (σ i)))) :
    dcoch n (fun x : Fin n → G =>
      (((-1 : ℚ) ^ (n + 1) / (Fintype.card ι : ℚ)) • ∑ i, f (Fin.snoc x (s i)))) = f := by
  funext g
  have hE := cocycle_sum n f hf s g
  obtain ⟨σ, hσ⟩ := hs (g (Fin.last n))
  have h3 : ∑ i, f (Fin.snoc (fun k : Fin n => g (Fin.castSucc k)) (g (Fin.last n) * s i)) =
      ∑ i, f (Fin.snoc (fun k : Fin n => g (Fin.castSucc k)) (s i)) := by
    simp only [hσ]
    exact Equiv.sum_comp σ (fun i => f (Fin.snoc (fun k : Fin n => g (Fin.castSucc k)) (s i)))
  rw [h3] at hE
  simp only [dcoch]
  rw [Fin.sum_univ_castSucc, contract_last]
  set c : ℚ := (-1 : ℚ) ^ (n + 1) / (Fintype.card ι : ℚ) with hc
  have hN : (Fintype.card ι : ℚ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this.ne'
  have e1 : g 0 • (c • ∑ i, f (Fin.snoc (fun i : Fin n => g i.succ) (s i))) =
      c • (g 0 • ∑ i, f (Fin.snoc (fun i : Fin n => g i.succ) (s i))) :=
    map_rat_smul (DistribSMul.toAddMonoidHom M (g 0)) c _
  have e2 : ∀ (z : ℤ) (m : M), z • (c • m) = c • (z • m) := fun z m => smul_comm z c m
  simp only [e1, e2, Fin.val_castSucc, Fin.val_last]
  rw [← Finset.smul_sum, ← smul_add, ← smul_add]
  have hE' := eq_neg_of_add_eq_zero_left hE
  rw [← add_assoc, hE', zsmul_rat, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_neg, smul_smul]
  have hp : ((-1 : ℚ) ^ (n + 1)) * ((-1) ^ (n + 2)) = -1 := by
    rw [← pow_add, show n + 1 + (n + 2) = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul]
    simp
  have : c * (((-1 : ℤ) ^ (n + 2) : ℤ) * (Fintype.card ι : ℚ)) = -1 := by
    rw [hc]
    push_cast
    field_simp
    exact hp
  rw [this]
  simp


lemma loc_snoc {G M : Type} [TopologicalSpace G] (n : ℕ) (f : (Fin (n + 1) → G) → M)
    (hf : IsLocallyConstant f) (c : G) :
    IsLocallyConstant (fun x : Fin n → G => f (Fin.snoc x c)) := by
  have hc : Continuous (fun x : Fin n → G => (Fin.snoc x c : Fin (n + 1) → G)) := by
    exact Continuous.finSnoc continuous_id continuous_const
  exact hf.comp_continuous hc

lemma uniform_open {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) (f : (Fin (n + 1) → G) → M)
    (hf : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup G, ∀ (x : Fin n → G) (g u : G), u ∈ U →
      f (Fin.snoc x (g * u)) = f (Fin.snoc x g) := by
  let a : ((Fin n → G) × G) × G → M := fun p => f (Fin.snoc p.1.1 (p.1.2 * p.2))
  let b : ((Fin n → G) × G) × G → M := fun p => f (Fin.snoc p.1.1 p.1.2)
  have ha : IsLocallyConstant a := by
    have hc : Continuous (fun p : ((Fin n → G) × G) × G =>
        (Fin.snoc p.1.1 (p.1.2 * p.2) : Fin (n + 1) → G)) := by
      apply Continuous.finSnoc
      · fun_prop
      · fun_prop
    exact hf.comp_continuous hc
  have hb : IsLocallyConstant b := by
    have hc : Continuous (fun p : ((Fin n → G) × G) × G =>
        (Fin.snoc p.1.1 p.1.2 : Fin (n + 1) → G)) := by
      apply Continuous.finSnoc
      · fun_prop
      · fun_prop
    exact hf.comp_continuous hc
  have hO : IsOpen {p : ((Fin n → G) × G) × G | a p = b p} := by
    have : {p : ((Fin n → G) × G) × G | a p = b p} =
        ⋃ m : M, (a ⁻¹' {m} ∩ b ⁻¹' {m}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨a p, rfl, h.symm⟩
      · rintro ⟨m, h1, h2⟩
        rw [h1, h2]
    rw [this]
    exact isOpen_iUnion fun m => (ha.isOpen_fiber m).inter (hb.isOpen_fiber m)
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (Set.univ : Set ((Fin n → G) × G)))
    (isCompact_singleton : IsCompact ({1} : Set G)) hO (by
      rintro ⟨p, q⟩ ⟨-, hq⟩
      have hq' : q = 1 := hq
      subst hq'
      simp [a, b])
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv
    (htv rfl)
  refine ⟨U, fun x g w hw => ?_⟩
  have := huv (Set.mk_mem_prod (hsu (Set.mem_univ (x, g))) (hU hw))
  exact this


lemma loc_sum {G M : Type} [TopologicalSpace G] {ι : Type} [Fintype ι] [AddCommGroup M]
    [Module ℚ M] {n : ℕ} (F : ι → (Fin n → G) → M) (hF : ∀ i, IsLocallyConstant (F i)) (c : ℚ) :
    IsLocallyConstant (fun x => c • ∑ i, F i x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  choose U hU hxU hUe using fun i => (IsLocallyConstant.iff_exists_open _).mp (hF i) x
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hxU, fun y hy => ?_⟩
  have : ∀ i, F i y = F i x := fun i => hUe i y (Set.mem_iInter.mp hy i)
  simp only [this]

theorem OMA.solution : type_of% @OMA.S_mo_510247.main := by
  intro G _ _ _ _ _ M _ _ _ _ n f hf hcoc
  obtain ⟨U, hU⟩ := uniform_open n f hf
  have : Finite (G ⧸ U.toSubgroup) := inferInstance
  have : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  have : Nonempty (G ⧸ U.toSubgroup) := ⟨1⟩
  have hs : ∀ g : G, ∃ σ : (G ⧸ U.toSubgroup) ≃ (G ⧸ U.toSubgroup),
      ∀ (x : Fin n → G) (i : G ⧸ U.toSubgroup),
        f (Fin.snoc x (g * (Quotient.out i : G))) = f (Fin.snoc x (Quotient.out (σ i) : G)) := by
    intro g
    refine ⟨MulAction.toPerm g, fun x i => ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (g * (Quotient.out i : G))
    have h1 : (MulAction.toPerm g) i = (QuotientGroup.mk (g * (Quotient.out i : G)) :
        G ⧸ U.toSubgroup) := by
      conv_lhs => rw [← Quotient.out_eq i]
      rfl
    rw [h1, hu]
    exact (hU x _ _ u.2).symm
  refine ⟨_, ?_, core n f hcoc (fun i : G ⧸ U.toSubgroup => (Quotient.out i : G)) hs⟩
  exact loc_sum (fun i x => f (Fin.snoc x (Quotient.out i : G)))
    (fun i => loc_snoc n f hf _) _
