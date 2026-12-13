import OMAStatements.S_arxiv_2607_06808

open OMA.S_arxiv_2607_06808 Filter Set TopologicalSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  intro X _ _ _ hno_seq hno_disj htwo
  rcases htwo with ⟨K, hK, hsplit⟩
  have hK1_compact : CompactSpace (K 1) := isCompact_iff_compactSpace.1 (hK 1).2
  have hK1_metr : MetrizableSpace (K 1) := by
    by_contra hnotM
    rcases hsplit 0 with ⟨A, B, _, _, hdisj, ⟨eA⟩, ⟨eB⟩⟩
    have hA_comp : IsCompact A := by
      have hr : A = Set.range (fun x : K 1 => (eA x : X)) := by
        ext x
        constructor
        · intro hx
          exact ⟨eA.symm ⟨x, hx⟩, by simp⟩
        · rintro ⟨y, rfl⟩
          exact (eA y).2
      rw [hr]
      exact isCompact_range (continuous_subtype_val.comp eA.continuous)
    have hB_comp : IsCompact B := by
      have hr : B = Set.range (fun x : K 1 => (eB x : X)) := by
        ext x
        constructor
        · intro hx
          exact ⟨eB.symm ⟨x, hx⟩, by simp⟩
        · rintro ⟨y, rfl⟩
          exact (eB y).2
      rw [hr]
      exact isCompact_range (continuous_subtype_val.comp eB.continuous)
    have hnotMA : ¬ MetrizableSpace A := fun hMA => hnotM eA.isEmbedding.metrizableSpace
    have hnotMB : ¬ MetrizableSpace B := fun hMB => hnotM eB.isEmbedding.metrizableSpace
    have hempty := hno_disj A B hA_comp.isClosed hB_comp.isClosed hdisj hnotMA hnotMB
    exact hempty.false (eA.symm.trans eB)
  have hbound : ∀ (m n : ℕ), (K n).Finite → 2 ^ m ≤ (K n).ncard := by
    intro m
    induction m with
    | zero =>
      intro n hfin
      have hpos : 0 < (K n).ncard := (Set.ncard_pos hfin).2 (hK n).1
      omega
    | succ m ih =>
      intro n hfin
      rcases hsplit n with ⟨A, B, hAsub, hBsub, hdisj, ⟨eA⟩, ⟨eB⟩⟩
      have hAfin : A.Finite := hfin.subset hAsub
      have hBfin : B.Finite := hfin.subset hBsub
      have : Finite A := hAfin.to_subtype
      have hKnext_fin : (K (n + 1)).Finite :=
        Set.finite_coe_iff.1 (Finite.of_equiv A eA.toEquiv.symm)
      have hAcard : A.ncard = (K (n + 1)).ncard := by
        rw [Set.ncard_def, Set.ncard_def]
        exact (Nat.card_congr eA.toEquiv).symm
      have hBcard : B.ncard = (K (n + 1)).ncard := by
        rw [Set.ncard_def, Set.ncard_def]
        exact (Nat.card_congr eB.toEquiv).symm
      have hih := ih (n + 1) hKnext_fin
      have hunion : A.ncard + B.ncard ≤ (K n).ncard := by
        rw [← Set.ncard_union_eq hdisj hAfin hBfin]
        exact Set.ncard_le_ncard (Set.union_subset hAsub hBsub) hfin
      rw [hAcard, hBcard] at hunion
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, Nat.mul_two]
      omega
  have hK1_inf : (K 1).Infinite := by
    intro hfin
    have hle := hbound (K 1).ncard 1 hfin
    have hlt := Nat.lt_two_pow_self (n := (K 1).ncard)
    omega
  have : Infinite (K 1) := Set.infinite_coe_iff.2 hK1_inf
  let v : ℕ ↪ K 1 := Infinite.natEmbedding (K 1)
  obtain ⟨y, _, φ, hφ, htend⟩ :=
    (isCompact_univ (X := K 1)).isSeqCompact (fun n => Set.mem_univ (v n))
  have hinj : Function.Injective (fun n => (v (φ n) : X)) :=
    Subtype.val_injective.comp (v.injective.comp hφ.injective)
  have htendX : Tendsto (fun n => (v (φ n) : X)) atTop (𝓝 (y : X)) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  exact hno_seq (fun n => (v (φ n) : X)) (y : X) hinj htendX
