import OMAReductions.R_Arxiv_2107_00295_independentDominationOdd_R1

/-! In a subcubic graph without isolated vertices, one may choose a vertex
such that deleting its closed neighborhood isolates fewer vertices than its
degree. Add that vertex and the new isolated vertices to the independent
dominating set, then recurse on the remainder. -/


open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def nb (S : Finset V) (v : V) := S.filter (G.Adj v)

-- The vertices left isolated after removing v and its neighbors.
private def q1 (S : Finset V) (v : V) :=
  S.filter fun x ↦ x ≠ v ∧ nb G S x ⊆ nb G S v

private lemma q2 {S : Finset V} (hS : S.Nonempty)
    (hn : ∀ v ∈ S, (nb G S v).Nonempty) (hdeg : ∀ v ∈ S, (nb G S v).card ≤ 3) :
    ∃ v ∈ S, (q1 G S v).card < (nb G S v).card := by
  classical
  let N := nb G S
  let Z := q1 G S
  have z0 (x y : V) : y ∈ N x ↔ y ∈ S ∧ G.Adj x y := mem_filter
  have z1 (x y : V) : y ∈ Z x ↔ y ∈ S ∧ y ≠ x ∧ N y ⊆ N x := mem_filter
  obtain ⟨v, hv, z33⟩ := S.exists_min_image (fun x ↦ (N x).card) hS
  by_cases z10 : (Z v).card < (N v).card
  · exact ⟨v,hv,z10⟩
  let T := insert v (Z v)
  have z37 : T.card = (Z v).card + 1 := card_insert_of_notMem (by simp [Z,q1])
  have z16 {t : V} (ht : t ∈ T) : t ∈ S ∧ N t = N v := by
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨hv,rfl⟩
    obtain ⟨z15, _, hs⟩ := (z1 _ _).mp ht
    exact ⟨z15,eq_of_subset_of_card_le hs (z33 t z15)⟩
  obtain ⟨w,hw⟩ := hn v hv
  change w ∈ N v at hw
  have z20 := ((z0 _ _).mp hw).1
  have z14 : T ⊆ N w := by
    intro t ht
    obtain ⟨z15,z39⟩ := z16 ht
    exact (z0 _ _).mpr ⟨z15, (((z0 _ _).mp (z39.symm ▸ hw)).2).symm⟩
  have z38 := card_le_card z14
  have z27 := hdeg w z20
  have z34 := card_pos.mpr (hn v hv)
  change 0 < (N v).card at z34
  change (N w).card ≤ 3 at z27
  -- Any vertex touching a twin of v belongs to the common neighborhood of v.
  have z18 {x t : V} (hx : x ∈ S) (ht : t ∈ T) (hxt : G.Adj x t) : x ∈ N v := by
    rw [← (z16 ht).2]
    exact (z0 _ _).mpr ⟨hx,hxt.symm⟩
  refine ⟨w,z20,?_⟩
  change (Z w).card < (N w).card
  by_cases hall : T = N w
  · have z7 : Z w ⊆ (N v).erase w := by
      intro x hx
      obtain ⟨z4,z17,z9⟩ := (z1 _ _).mp hx
      obtain ⟨t,ht⟩ := hn x z4
      exact mem_erase.mpr ⟨z17, z18 z4 (hall.symm ▸ z9 ht) ((z0 _ _).mp ht).2⟩
    have h := card_le_card z7
    rw [card_erase_of_mem hw] at h
    omega
  · have z47 : T.card < (N w).card :=
      lt_of_not_ge (fun h ↦ hall (eq_of_subset_of_card_le z14 h))
    have hc : ((N w) \ T).card = 1 := by rw [card_sdiff_of_subset z14]; omega
    obtain ⟨y,hy⟩ := card_eq_one.mp hc
    have z30 : y ∈ N w := (mem_sdiff.mp (show y ∈ N w \ T by simp [hy])).1
    have z23 := ((z0 _ _).mp z30).1
    have z40 := (z0 y w).mpr ⟨z20,((z0 _ _).mp z30).2.symm⟩
    have z25 : (N v).card ≤ 1 := by omega
    have z26 : N v = {w} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hw)
      (by simpa only [card_singleton] using z25) |>.symm
    have z7 : Z w ⊆ (N y).erase w := by
      intro x hx
      obtain ⟨z4,z17,z9⟩ := (z1 _ _).mp hx
      obtain ⟨t,ht⟩ := hn x z4
      have ha := ((z0 _ _).mp ht).2
      have z13 : t ∉ T := by
        intro h
        have h' := z18 z4 h ha
        exact z17 (by simpa [z26] using h')
      have z48 : t = y := by
        have h := mem_sdiff.mpr ⟨z9 ht,z13⟩
        simpa [hy] using h
      subst t
      exact mem_erase.mpr ⟨z17, (z0 _ _).mpr ⟨z4,ha.symm⟩⟩
    have h := card_le_card z7
    have z28 := hdeg y z23
    change (N y).card ≤ 3 at z28
    rw [card_erase_of_mem z40] at h
    omega

private lemma q3 (S : Finset V) (hn : ∀ v ∈ S, (nb G S v).Nonempty)
    (hdeg : ∀ v ∈ S, (nb G S v).card ≤ 3) :
    ∃ D ⊆ S, G.IsIndepSet (D : Set V) ∧
      (∀ x ∈ S, x ∈ D ∨ ∃ y ∈ D, G.Adj x y) ∧ 2 * D.card ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅, by simp, by simp [SimpleGraph.IsIndepSet], by simp, by simp⟩
    obtain ⟨v,hv,z10⟩ := q2 G hS hn hdeg
    let N := nb G S v
    let Z := q1 G S v
    let A := insert v N
    let R := (S \ A) \ Z
    change Z.card < N.card at z10
    have z0 {x : V} : x ∈ N ↔ x ∈ S ∧ G.Adj v x := mem_filter
    have z1 {x : V} : x ∈ Z ↔ x ∈ S ∧ x ≠ v ∧ nb G S x ⊆ N := mem_filter
    have vn : v ∉ N := fun h ↦ G.loopless.irrefl v (z0.mp h).2
    have vz : v ∉ Z := fun h ↦ (z1.mp h).2.1 rfl
    have z8 {x y : V} (hx : x ∈ Z) (hy : y ∈ S) (ha : G.Adj x y) : y ∈ N :=
      (z1.mp hx).2.2 (mem_filter.mpr ⟨hy,ha⟩)
    have zn {x : V} (hx : x ∈ Z) : x ∉ N := fun h ↦
      vn (z8 hx hv (z0.mp h).2.symm)
    have z19 {x : V} : x ∈ A ↔ x = v ∨ x ∈ N := mem_insert
    have z31 : A ⊆ S := fun x hx ↦ (z19.mp hx).elim (fun h ↦ h ▸ hv) (fun h ↦ (z0.mp h).1)
    have z36 : Z ⊆ S \ A := fun x hx ↦ mem_sdiff.mpr
      ⟨(z1.mp hx).1, fun h ↦ (z19.mp h).elim (z1.mp hx).2.1 (zn hx)⟩
    have z6 {x : V} : x ∈ R ↔ x ∈ S ∧ x ≠ v ∧ x ∉ N ∧ x ∉ Z := by
      simp [R,A,and_assoc,not_or]
    have z24 : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ (z6.mp hx).1, fun h ↦ (z6.mp (h.symm ▸ hv)).2.1 rfl⟩
    have z44 : ∀ x ∈ R, (nb G R x).Nonempty := by
      intro x hx
      obtain ⟨z4,z21,z9,z22⟩ := z6.mp hx
      have z13 : ¬ nb G S x ⊆ N := fun h ↦ z22 (z1.mpr ⟨z4,z21,h⟩)
      obtain ⟨y,hy,z41⟩ := Finset.not_subset.mp z13
      obtain ⟨z23,z2⟩ := mem_filter.mp hy
      have z42 : y ≠ v := by
        rintro rfl
        exact z9 (z0.mpr ⟨z4,z2.symm⟩)
      have z43 : y ∉ Z := fun h ↦ z9 (z8 h z4 z2.symm)
      exact ⟨y,mem_filter.mpr ⟨z6.mpr ⟨z23,z42,z41,z43⟩,z2⟩⟩
    have z35 : ∀ x ∈ R, (nb G R x).card ≤ 3 := by
      intro x hx
      exact (card_le_card (filter_subset_filter _ (Finset.ssubset_iff_subset_ne.mp z24).1)).trans
        (hdeg x (z6.mp hx).1)
    obtain ⟨D,hd,hi,z32,z45⟩ := ih R z24 z44 z35
    let C := insert v (Z ∪ D)
    have z5 {x : V} : x ∈ C ↔ x = v ∨ x ∈ Z ∨ x ∈ D := by simp [C]
    have z3 {x : V} (hx : x ∈ D) := z6.mp (hd hx)
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases z5.mp hx with rfl | h | h
      · exact hv
      · exact (z1.mp h).1
      · exact (z3 h).1
    · intro x hx y hy z29 z2
      change x ∈ C at hx
      change y ∈ C at hy
      rcases z5.mp hx with rfl | hxZ | hxD <;> rcases z5.mp hy with rfl | z12 | z11
      · exact z29 rfl
      · exact zn z12 (z0.mpr ⟨(z1.mp z12).1,z2⟩)
      · exact (z3 z11).2.2.1 (z0.mpr ⟨(z3 z11).1,z2⟩)
      · exact zn hxZ (z0.mpr ⟨(z1.mp hxZ).1,z2.symm⟩)
      · exact zn z12 (z8 hxZ (z1.mp z12).1 z2)
      · exact (z3 z11).2.2.1 (z8 hxZ (z3 z11).1 z2)
      · exact (z3 hxD).2.2.1 (z0.mpr ⟨(z3 hxD).1,z2.symm⟩)
      · exact (z3 hxD).2.2.1 (z8 z12 (z3 hxD).1 z2.symm)
      · exact hi hxD z11 z29 z2
    · intro x z4
      by_cases hx : x ∈ C
      · exact Or.inl hx
      right
      by_cases hn : x ∈ N
      · exact ⟨v,z5.mpr (Or.inl rfl),(z0.mp hn).2.symm⟩
      have z21 : x ≠ v := fun h ↦ hx (z5.mpr (Or.inl h))
      have z22 : x ∉ Z := fun h ↦ hx (z5.mpr (Or.inr (Or.inl h)))
      rcases z32 x (z6.mpr ⟨z4,z21,hn,z22⟩) with h | ⟨y,hy,z2⟩
      · exact False.elim (hx (z5.mpr (Or.inr (Or.inr h))))
      · exact ⟨y,z5.mpr (Or.inr (Or.inr hy)),z2⟩
    · have hc : C.card ≤ (Z ∪ D).card + 1 := card_insert_le _ _
      have hu := card_union_le Z D
      have ha : A.card = N.card + 1 := card_insert_of_notMem vn
      have hz : R.card + Z.card = (S \ A).card := card_sdiff_add_card_eq_card z36
      have z46 := card_sdiff_add_card_eq_card z31
      omega



open Finset SimpleGraph

theorem OMA.solution : OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H1 := by
  intro V _ _ G _ z3 z2
  classical
  have z0 (x : V) : nb G univ x = G.neighborFinset x := by
    ext y
    simp [nb]
  have hn : ∀ x ∈ (univ : Finset V), (nb G univ x).Nonempty := by
    intro x _
    rw [z0, ← card_pos, card_neighborFinset_eq_degree]
    exact z3.trans_le (G.minDegree_le_degree _)
  have hd : ∀ x ∈ (univ : Finset V), (nb G univ x).card ≤ 3 := by
    intro x _
    rw [z0, card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree x).trans z2
  obtain ⟨D, _, hi, z1, hc⟩ := q3 G univ hn hd
  have hD : G.IsNIndepDominatingSet D.card D := ⟨hi, fun x ↦ z1 x (mem_univ x), rfl⟩
  have z4 : G.indepDominationNumber ≤ D.card := Nat.sInf_le ⟨D,hD⟩
  simpa using (Nat.mul_le_mul_left 2 z4).trans hc
