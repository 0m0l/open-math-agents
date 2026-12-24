import OMAStatements.S_mo_372739

open OMA.S_mo_372739

namespace OMA.P_mo_372739

open Set Metric Topology

lemma fin_of_discrete {X : Type} [TopologicalSpace X] {K S : Set X} (hK : IsCompact K)
    (hSK : S ⊆ K) (h : ∀ T ⊆ S, IsClosed T) : S.Finite := by
  have hS : IsCompact S := hK.of_isClosed_subset (h S subset_rfl) hSK
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S => (S \ {(x : X)})ᶜ)
    (fun x => (h _ diff_subset).isOpen_compl) (by
      intro y hy
      simp only [mem_iUnion]
      exact ⟨⟨y, hy⟩, by simp⟩)
  refine (t.finite_toSet.image (fun x : S => (x : X))).subset ?_
  intro y hy
  have := ht hy
  simp only [mem_iUnion, mem_compl_iff, mem_diff, mem_singleton_iff, not_and, not_not] at this
  obtain ⟨x, hx, hxy⟩ := this
  exact ⟨x, hx, (hxy hy).symm⟩

lemma finite_image_of {X ι : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (c : X → ι) (hT : ∀ T : Set X, InjOn c T → IsClosed T) : (c '' K).Finite := by
  classical
  have hg : ∀ i ∈ c '' K, ∃ x ∈ K, c x = i := fun i hi => hi
  choose g hgK hgc using hg
  let S : Set X := {x | ∃ i, ∃ hi : i ∈ c '' K, g i hi = x}
  have hSK : S ⊆ K := by
    rintro x ⟨i, hi, rfl⟩
    exact hgK i hi
  have hinj : InjOn c S := by
    rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, rfl⟩ hxy
    rw [hgc, hgc] at hxy
    subst hxy
    rfl
  have hSf : S.Finite := fin_of_discrete hK hSK (fun T hTS => hT T (hinj.mono hTS))
  refine (hSf.image c).subset ?_
  intro i hi
  exact ⟨g i hi, ⟨i, hi, rfl⟩, hgc i hi⟩

lemma tri_to_ct {X : Type} [TopologicalSpace X] [T2Space X] (h : Triangulable X) :
    CompactTriangulation X := by
  classical
  obtain ⟨V, c, hw⟩ := h
  refine ⟨V, c, fun K hK => finite_image_of hK _ (fun T hT => hw T (fun x => ?_))⟩
  apply Set.Finite.isClosed
  apply Set.Finite.of_finite_image _ (hT.mono inter_subset_left)
  refine ((c.coord x).support.powerset.finite_toSet).subset ?_
  rintro s ⟨y, ⟨-, hy⟩, rfl⟩
  simpa using hy

lemma ct_to_tri {X : Type} [TopologicalSpace X] [T2Space X] (hC : CompactTest X)
    (h : CompactTriangulation X) : Triangulable X := by
  obtain ⟨V, c, hw⟩ := h
  refine ⟨V, c, fun A hA => hC A (fun K hK => ?_)⟩
  have hF := hw K hK
  have heq : A ∩ K = (⋃ s ∈ (fun x => (c.coord x).support) '' K,
      A ∩ {y | (c.coord y).support ⊆ s}) ∩ K := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, mem_image, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨hyA, hyK⟩
      exact ⟨⟨_, ⟨y, hyK, rfl⟩, hyA, subset_rfl⟩, hyK⟩
    · rintro ⟨⟨_, _, hyA, _⟩, hyK⟩
      exact ⟨hyA, hyK⟩
  rw [heq]
  refine IsClosed.inter (hF.isClosed_biUnion ?_) hK.isClosed
  rintro s ⟨x, -, rfl⟩
  exact hA x

lemma cw_to_ccd {X : Type} [TopologicalSpace X] [T2Space X] (hC : CWComplex (univ : Set X)) :
    CompactCellDecomposition X := by
  classical
  have hcov : ∀ x : X, ∃ p : Σ n, RelCWComplex.cell (univ : Set X) n,
      x ∈ RelCWComplex.openCell p.1 p.2 := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
    simp only [mem_iUnion] at hx
    obtain ⟨n, j, h⟩ := hx
    exact ⟨⟨n, j⟩, h⟩
  choose c hc using hcov
  have huniq : ∀ (x : X) (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
      x ∈ RelCWComplex.openCell n j → c x = ⟨n, j⟩ := by
    intro x n j hx
    apply RelCWComplex.eq_of_not_disjoint_openCell
    rw [not_disjoint_iff]
    exact ⟨x, hc x, hx⟩
  have hclosedT : ∀ T : Set X, InjOn c T → IsClosed T := by
    intro T hT
    rw [CWComplex.closed (univ : Set X) T (subset_univ _)]
    intro n j
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n j
    let Q : Set (Σ n, RelCWComplex.cell (univ : Set X) n) :=
      insert ⟨n, j⟩ (⋃ m ∈ {m : ℕ | m < n}, Sigma.mk m '' ((I m : Set _)))
    have hQ : Q.Finite := by
      refine Set.Finite.insert _ ?_
      exact (Set.finite_lt_nat n).biUnion (fun m _ => (I m).finite_toSet.image _)
    apply Set.Finite.isClosed
    apply Set.Finite.of_finite_image _ (hT.mono inter_subset_left)
    refine hQ.subset ?_
    rintro p ⟨y, ⟨-, hy⟩, rfl⟩
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hy
    rcases hy with hy | hy
    · have := hI hy
      simp only [mem_iUnion, exists_prop] at this
      obtain ⟨m, hm, i, hi, hyi⟩ := this
      rw [huniq y m i hyi]
      refine Or.inr ?_
      simp only [mem_iUnion, mem_setOf_eq, mem_image, exists_prop]
      exact ⟨m, hm, i, hi, rfl⟩
    · rw [huniq y n j hy]
      exact Or.inl rfl
  refine ⟨?_, fun n => RelCWComplex.cell (univ : Set X) n, fun n i => RelCWComplex.map n i,
    fun n i => RelCWComplex.source_eq n i, fun n i => RelCWComplex.continuousOn n i,
    fun n i => RelCWComplex.continuousOn_symm n i, RelCWComplex.pairwiseDisjoint,
    CWComplex.iUnion_openCell_eq_complex, ?_, ?_⟩
  · intro A hA
    rw [CWComplex.closed (univ : Set X) A (subset_univ _)]
    intro n j
    exact hA _ RelCWComplex.isCompact_closedCell
  · intro n i x hx
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
    have := hI (mem_image_of_mem _ hx)
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨m, hm, j, -, hj⟩ := this
    exact ⟨m, hm, j, hj⟩
  · intro K hK
    refine (finite_image_of hK c hclosedT).subset ?_
    rintro ⟨n, j⟩ ⟨y, hyK, hy⟩
    exact ⟨y, hyK, huniq y n j hy⟩

lemma ccd_to_cw {X : Type} [TopologicalSpace X] [T2Space X] (h : CompactCellDecomposition X) :
    Nonempty (CWComplex (univ : Set X)) := by
  classical
  obtain ⟨hCT, I, f, hsrc, hcont, hsymm, hdisj, hunion, hmaps, hfin⟩ := h
  have hcl : ∀ n i, f n i '' ball 0 1 ⊆ f n i '' closedBall 0 1 :=
    fun n i => image_mono ball_subset_closedBall
  refine ⟨{
    cell := I
    map := f
    source_eq := hsrc
    continuousOn := hcont
    continuousOn_symm := hsymm
    pairwiseDisjoint' := hdisj
    mapsTo' := ?_
    closed' := ?_
    union' := ?_ }⟩
  · intro n i
    have hL : IsCompact (f n i '' sphere 0 1) :=
      (isCompact_sphere _ _).image_of_continuousOn ((hcont n i).mono sphere_subset_closedBall)
    have hP := hfin _ hL
    refine ⟨fun m => (hP.preimage (sigma_mk_injective.injOn (s := _))).toFinset, ?_⟩
    intro x hx
    have := hmaps n i hx
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨m, hm, j, hj⟩ := this
    refine ⟨m, hm, j, ?_, hcl m j hj⟩
    simp only [Set.Finite.mem_toFinset, mem_preimage, mem_setOf_eq]
    exact ⟨f n i x, mem_image_of_mem _ hx, hj⟩
  · intro A _ hA
    refine hCT A (fun K hK => ?_)
    have hP := hfin K hK
    have heq : A ∩ K = (⋃ p ∈ {p : Σ n, I n | (K ∩ (f p.1 p.2 '' ball 0 1)).Nonempty},
        A ∩ f p.1 p.2 '' closedBall 0 1) ∩ K := by
      ext y
      simp only [mem_inter_iff, mem_iUnion, mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨hyA, hyK⟩
        have hy : y ∈ (⋃ n, ⋃ i, f n i '' ball 0 1) := by rw [hunion]; exact mem_univ y
        simp only [mem_iUnion] at hy
        obtain ⟨n, i, hi⟩ := hy
        exact ⟨⟨⟨n, i⟩, ⟨y, hyK, hi⟩, hyA, hcl n i hi⟩, hyK⟩
      · rintro ⟨⟨_, _, hyA, _⟩, hyK⟩
        exact ⟨hyA, hyK⟩
    rw [heq]
    exact (hP.isClosed_biUnion (fun p _ => hA p.1 p.2)).inter hK.isClosed
  · apply eq_univ_of_univ_subset
    rw [← hunion]
    exact iUnion_mono fun n => iUnion_mono fun i => hcl n i

end OMA.P_mo_372739

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_372739.main := by
  intro X _ _
  have h1 : Nonempty (CWComplex (Set.univ : Set X)) ↔ CompactCellDecomposition X :=
    ⟨fun ⟨h⟩ => OMA.P_mo_372739.cw_to_ccd h, fun h => OMA.P_mo_372739.ccd_to_cw h⟩
  refine ⟨h1, ⟨?_, ?_⟩⟩
  · rintro ⟨hc, ht⟩
    exact ⟨h1.1 hc, fun hct => ht (OMA.P_mo_372739.ct_to_tri (h1.1 hc).1 hct)⟩
  · rintro ⟨hc, ht⟩
    exact ⟨h1.2 hc, fun h => ht (OMA.P_mo_372739.tri_to_ct h)⟩
