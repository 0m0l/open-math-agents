import OMAStatements.S_mo_354183

open OMA.S_mo_354183
open Set

theorem OMA.solution : type_of% @OMA.S_mo_354183.main := by
  classical
  intro X _ _ _ _ _ G _ _ _ hf hp hc n
  constructor
  · intro h
    by_contra hn
    letI : Nontrivial X := not_subsingleton_iff_nontrivial.mp (fun hs => by
      letI := hs
      exact hn inferInstance)
    let K := CompactExhaustion.choice X
    have hfin (L : Set X) (hL : IsCompact L) (x : X) :
        (L ∩ range (fun g : G => g • x)).Finite := by
      let M := L ∪ {x}
      have hM : IsCompact M := hL.union isCompact_singleton
      refine ((hp M hM).image (fun g : G => g • x)).subset ?_
      rintro y ⟨hy, g, rfl⟩
      refine ⟨g, ?_, rfl⟩
      exact ⟨g • x, ⟨x, Or.inr rfl, rfl⟩, Or.inl hy⟩
    have hnext (s : Finset X) :
        ∃ y : X, ∀ x ∈ s, K.find x < K.find y ∧ ∀ g : G, g • x ≠ y := by
      let m := s.sup K.find
      have hne : ∃ z : X, z ∉ K m := by
        by_contra! hh
        exact hn ⟨(show K m = univ from eq_univ_of_forall hh) ▸ K.isCompact m⟩
      obtain ⟨z, hz⟩ := hne
      obtain ⟨L, hL, hzL, hLK⟩ :=
        exists_compact_subset (K.isCompact m).isClosed.isOpen_compl hz
      have hLi : L.Infinite := infinite_of_mem_nhds z (mem_interior_iff_mem_nhds.mp hzL)
      let B := ⋃ x ∈ (s : Set X), L ∩ range (fun g : G => g • x)
      have hB : B.Finite := s.finite_toSet.biUnion (fun x _ => hfin L hL x)
      have hex : ∃ y ∈ L, y ∉ B := by
        by_contra! hb
        exact hLi (hB.subset hb)
      obtain ⟨y, hy, hyB⟩ := hex
      refine ⟨y, fun x hx => ⟨?_, ?_⟩⟩
      · have hm : m < K.find y := lt_of_not_ge (fun hl =>
          hLK hy ((K.mem_iff_find_le).2 hl))
        exact lt_of_le_of_lt (Finset.le_sup hx) hm
      · intro g hg
        apply hyB
        exact mem_iUnion₂.mpr ⟨x, hx, hy, g, hg⟩
    obtain ⟨a, _, ha⟩ := exists_seq_of_forall_finset_exists
      (fun _ : X => True)
      (fun x y => K.find x < K.find y ∧ ∀ g : G, g • x ≠ y)
      (fun s _ => by obtain ⟨y, hy⟩ := hnext s; exact ⟨y, trivial, hy⟩)
    have hab (i : ℕ) : i ≤ K.find (a i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have ht := (ha i (i+1) (Nat.lt_succ_self i)).1
        omega
    let t : stdSimplex ℝ (Fin (n + 1)) := Classical.choice inferInstance
    let f : C(stdSimplex ℝ (Fin (n + 1)), X) → ℤ :=
      fun σ => if σ t ∈ range a then 1 else 0
    have hinj (x : X) : Function.Injective (fun g : G => g • x) := by
      intro g k hk
      change g • x = k • x at hk
      have he : (k⁻¹ * g) • x = x := by rw [mul_smul, hk, inv_smul_smul]
      have ht := hf _ _ he
      simpa using congrArg (fun p : G => k * p) ht
    have hfs (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
        {g : G | f (ContinuousMap.comp ⟨fun x => g • x, continuous_const_smul g⟩ σ) ≠ 0}.Finite := by
      apply Set.Subsingleton.finite
      intro g hg k hk
      have hg' : g • σ t ∈ range a := by
        by_contra hh
        apply hg
        change (if g • σ t ∈ range a then (1 : ℤ) else 0) = 0
        rw [if_neg hh]
      have hk' : k • σ t ∈ range a := by
        by_contra hh
        apply hk
        change (if k • σ t ∈ range a then (1 : ℤ) else 0) = 0
        rw [if_neg hh]
      obtain ⟨i, hi⟩ := hg'
      obtain ⟨j, hj⟩ := hk'
      have hij : i = j := by
        rcases lt_trichotomy i j with hlt | he | hgt
        · exfalso
          apply (ha i j hlt).2 (k * g⁻¹)
          rw [hi, hj, mul_smul, inv_smul_smul]
        · exact he
        · exfalso
          apply (ha j i hgt).2 (g * k⁻¹)
          rw [hi, hj, mul_smul, inv_smul_smul]
      apply hinj (σ t)
      change g • σ t = k • σ t
      rw [← hi, ← hj, hij]
    obtain ⟨L, hL, hzero⟩ := h f hfs
    obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hL
    have hx : a (m+1) ∉ L := by
      intro hx
      have hh := K.mem_iff_find_le.mp (hm hx)
      have hh' := hab (m+1)
      omega
    let σ := ContinuousMap.const (stdSimplex ℝ (Fin (n+1))) (a (m+1))
    have hd : Disjoint (range σ) L := by
      rw [Set.disjoint_left]
      rintro x ⟨u, rfl⟩
      exact hx
    have h1 : f σ = 1 := by
      simp [f, σ]
    have h0 := hzero σ hd
    omega
  · intro h _ _
    exact ⟨univ, h.isCompact_univ, fun σ hs => by
      obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (n+1))) := inferInstance
      exact False.elim (Set.disjoint_left.mp hs (mem_range_self t) (mem_univ _))⟩
