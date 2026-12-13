import OMAStatements.S_mo_301381

open OMA.S_mo_301381

private lemma meets_pairMask {n : ℕ} (c : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask c) i j ↔ c i = c j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [Meets, pairMask, edges, min_eq_left hij.le, max_eq_right hij.le, hij, hij.ne]
  · simp [Meets]
  · simp [Meets, pairMask, edges, min_eq_right hji.le, max_eq_left hji.le, hji, hji.ne.symm,
      eq_comm]

private lemma partitionCodes_represents (n : ℕ) (S : Setoid (Fin n)) :
    ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ S.r i j := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, by simp [partitionCodes], ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    let S' : Setoid (Fin n) :=
      ⟨fun i j => S.r i.castSucc j.castSucc,
        ⟨fun _ => S.iseqv.refl _, fun h => S.iseqv.symm h, fun h k => S.iseqv.trans h k⟩⟩
    obtain ⟨c, hc, hcode⟩ := ih S'
    obtain ⟨t, ht, hcross⟩ :
        ∃ t ∈ insert (Fin.last n) (Finset.univ.image (fun i => (c i).castSucc)),
          ∀ i, (c i).castSucc = t ↔ S.r i.castSucc (Fin.last n) := by
      by_cases hex : ∃ j : Fin n, S.r j.castSucc (Fin.last n)
      · obtain ⟨j, hj⟩ := hex
        refine ⟨(c j).castSucc, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, by simp, rfl⟩), ?_⟩
        intro i
        rw [Fin.castSucc_inj, hcode]
        exact ⟨fun h => S.iseqv.trans h hj, fun h => S.iseqv.trans h (S.iseqv.symm hj)⟩
      · refine ⟨Fin.last n, Finset.mem_insert_self _ _, ?_⟩
        intro i
        exact iff_of_false (Fin.castSucc_ne_last _) (fun h => hex ⟨i, h⟩)
    refine ⟨Fin.lastCases t (fun i => (c i).castSucc), ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa only [Fin.lastCases_last, iff_true_left] using S.iseqv.refl (Fin.last n)
        · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc, eq_comm] using
            (hcross j).trans ⟨S.iseqv.symm, S.iseqv.symm⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hcross i
        · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
          change c i = c j ↔ S'.r i j
          exact hcode i j

private lemma round_subset_edges {n : ℕ} {r : Round n} (hr : r ∈ rounds n) : r ⊆ edges n := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.filter_subset _ _

private lemma round_of_setoid (n : ℕ) (S : Setoid (Fin n)) :
    ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j := by
  obtain ⟨c, hc, hcode⟩ := partitionCodes_represents n S
  have hm : pairMask c ∈ rounds n := Finset.mem_image.mpr ⟨c, hc, rfl⟩
  refine ⟨pairMask c, ⟨hm, fun i j => (meets_pairMask c i j).trans (hcode i j)⟩, ?_⟩
  intro r hr
  ext e
  by_cases he : e.1 < e.2
  · simpa [Meets, he.ne, min_eq_left he.le, max_eq_right he.le, meets_pairMask] using
      (hr.2 e.1 e.2).trans ((meets_pairMask c e.1 e.2).trans (hcode e.1 e.2)).symm
  · have he' : e ∉ edges n := by simpa [edges] using he
    exact iff_of_false (fun h => he' (round_subset_edges hr.1 h))
      (fun h => he' (round_subset_edges hm h))

private lemma pairMask_mem_rounds {n : ℕ} (c : Fin n → Fin n) : pairMask c ∈ rounds n := by
  obtain ⟨d, hd, he⟩ := partitionCodes_represents n (Setoid.ker c)
  have hpair : pairMask d = pairMask c := by
    ext e
    simp only [pairMask, Finset.mem_filter]
    exact and_congr_right (fun _ => he e.1 e.2)
  exact Finset.mem_image.mpr ⟨d, hd, hpair⟩

private lemma empty_cover {E : Type*} [LinearOrder E] (rows : Finset (Finset E))
    (K : Finset (Finset E)) : IsExactCover rows ∅ K ↔ K = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨x, hx⟩ := (h.1 r hr).2.1
    exact Finset.notMem_empty x ((h.1 r hr).2.2 hx)
  · rintro rfl
    simp [IsExactCover]

private lemma cover_insert {E : Type*} [LinearOrder E] {rows K : Finset (Finset E)}
    {U r : Finset E} (hr : r ∈ rows) (hrne : r.Nonempty) (hrU : r ⊆ U)
    (hK : IsExactCover rows (U \ r) K) : IsExactCover rows U (insert r K) := by
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hr, hrne, hrU⟩
    · have h := hK.1 t ht
      exact ⟨h.1, h.2.1, h.2.2.trans Finset.sdiff_subset⟩
  · intro e he
    by_cases her : e ∈ r
    · refine ⟨r, ⟨Finset.mem_insert_self _ _, her⟩, ?_⟩
      rintro t ⟨ht, het⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rfl
      · exact (Finset.mem_sdiff.mp ((hK.1 t ht).2.2 het)).2 her |>.elim
    · obtain ⟨t, ⟨ht, het⟩, htuniq⟩ := hK.2 e (Finset.mem_sdiff.mpr ⟨he, her⟩)
      refine ⟨t, ⟨Finset.mem_insert_of_mem ht, het⟩, ?_⟩
      rintro a ⟨ha, hea⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (her hea).elim
      · exact htuniq a ⟨ha, hea⟩

private lemma cover_erase {E : Type*} [LinearOrder E] {rows K : Finset (Finset E)}
    {U r : Finset E} (hK : IsExactCover rows U K) (hr : r ∈ K) :
    IsExactCover rows (U \ r) (K.erase r) := by
  constructor
  · intro t ht
    obtain ⟨htne, htK⟩ := Finset.mem_erase.mp ht
    have h := hK.1 t htK
    refine ⟨h.1, h.2.1, ?_⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨h.2.2 hx, fun hxr => htne ?_⟩
    obtain ⟨u, _, hu⟩ := hK.2 x (h.2.2 hx)
    exact (hu t ⟨htK, hx⟩).trans (hu r ⟨hr, hxr⟩).symm
  · intro x hx
    obtain ⟨hxU, hxr⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨t, ⟨ht, hxt⟩, htuniq⟩ := hK.2 x hxU
    refine ⟨t, ⟨Finset.mem_erase.mpr ⟨fun h => hxr (h ▸ hxt), ht⟩, hxt⟩, ?_⟩
    exact fun a ha => htuniq a ⟨(Finset.mem_erase.mp ha.1).2, ha.2⟩

private lemma coverSearch_correct {E : Type*} [LinearOrder E] (rows : Finset (Finset E))
    (t : ℕ) (U : Finset E) (K : Finset (Finset E)) (ht : U.card ≤ t) :
    K ∈ coverSearch rows t U ↔ IsExactCover rows U K := by
  induction t generalizing U K with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp ht)
    subst U
    simp [coverSearch, empty_cover]
  | succ t ih =>
    by_cases hU : U.Nonempty
    · rw [coverSearch, dif_pos hU]
      have hmin := U.min'_mem hU
      have hcard (r : Finset E) (hr : U.min' hU ∈ r) : (U \ r).card ≤ t := by
        have hss : U \ r ⊂ U := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro he
          have hmem : U.min' hU ∈ U \ r := by rw [he]; exact hmin
          exact (Finset.mem_sdiff.mp hmem).2 hr
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hss).trans_le ht)
      constructor
      · intro h
        obtain ⟨r, hr, h'⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hr, hmr, hrU⟩ := Finset.mem_filter.mp hr
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h'
        exact cover_insert hr ⟨_, hmr⟩ hrU ((ih _ _ (hcard r hmr)).mp hL)
      · intro h
        obtain ⟨r, ⟨hr, hmr⟩, _⟩ := h.2 _ hmin
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨(h.1 r hr).1, hmr,
          (h.1 r hr).2.2⟩, Finset.mem_image.mpr ⟨K.erase r, ?_, Finset.insert_erase hr⟩⟩
        exact (ih _ _ (hcard r hmr)).mpr (cover_erase h hr)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hU
      subst U
      simp [coverSearch, empty_cover]

local instance klatschEdgeOrder (n : ℕ) : LinearOrder (Edge n) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

private lemma exactCovers_correct {n : ℕ} (K : Schedule n) :
    K ∈ exactCovers (rounds n) (edges n) ↔ IsExactCover (rounds n) (edges n) K :=
  coverSearch_correct _ _ _ _ (le_refl _)

private lemma exactCover_isKlatsch {n : ℕ} {K : Schedule n}
    (hK : IsExactCover (rounds n) (edges n) K) : IsKlatsch K := by
  refine ⟨?_, hK.2⟩
  intro r hr
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hK.1 r hr).1
  exact ⟨c, rfl⟩

private lemma insert_empty_isKlatsch {n : ℕ} {K : Schedule n}
    (hK : IsKlatsch K) : IsKlatsch (insert ∅ K) := by
  constructor
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · refine ⟨id, ?_⟩
      ext e
      simp only [pairMask, edges, Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
        Finset.notMem_empty, iff_false]
      exact fun h => h.1.ne h.2
    · exact hK.1 r hr
  · intro e he
    obtain ⟨r, ⟨hr, her⟩, huniq⟩ := hK.2 e he
    refine ⟨r, ⟨Finset.mem_insert_of_mem hr, her⟩, ?_⟩
    rintro t ⟨ht, het⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (Finset.notMem_empty e het).elim
    · exact huniq t ⟨ht, het⟩

private lemma erase_empty_exactCover {n : ℕ} {K : Schedule n} (hK : IsKlatsch K) :
    IsExactCover (rounds n) (edges n) (K.erase ∅) := by
  constructor
  · intro r hr
    obtain ⟨hne, hrK⟩ := Finset.mem_erase.mp hr
    obtain ⟨c, rfl⟩ := hK.1 r hrK
    have hround := pairMask_mem_rounds c
    exact ⟨hround, Finset.nonempty_iff_ne_empty.mpr hne, round_subset_edges hround⟩
  · intro e he
    obtain ⟨r, ⟨hr, her⟩, huniq⟩ := hK.2 e he
    have hrne : r ≠ ∅ := fun h => by subst r; exact Finset.notMem_empty e her
    exact ⟨r, ⟨Finset.mem_erase.mpr ⟨hrne, hr⟩, her⟩,
      fun t ht => huniq t ⟨(Finset.mem_erase.mp ht.1).2, ht.2⟩⟩

private lemma mem_labeled_iff {n : ℕ} (K : Schedule n) : K ∈ labeled n ↔ IsKlatsch K := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact exactCover_isKlatsch ((exactCovers_correct K).mp h)
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h
      exact insert_empty_isKlatsch (exactCover_isKlatsch ((exactCovers_correct L).mp hL))
  · intro h
    have hcover := (exactCovers_correct (K.erase ∅)).mpr (erase_empty_exactCover h)
    by_cases hmem : ∅ ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hcover, Finset.insert_erase hmem⟩)
    · exact Finset.mem_union_left _ ((Finset.erase_eq_of_notMem hmem) ▸ hcover)

private lemma isKlatsch_card {n : ℕ} {K : Schedule n} (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  let L := K.erase ∅
  have hL := erase_empty_exactCover hK
  let pick (r : L) : edges n :=
    ⟨(hL.1 r r.property).2.1.choose, (hL.1 r r.property).2.2 (hL.1 r r.property).2.1.choose_spec⟩
  have hpick (r : L) : (pick r).val ∈ r.val := (hL.1 r r.property).2.1.choose_spec
  have hInj : Function.Injective pick := by
    intro r t h
    apply Subtype.ext
    obtain ⟨a, _, ha⟩ := hL.2 (pick r) (pick r).property
    calc
      r.val = a := ha r ⟨r.property, hpick r⟩
      _ = t.val := (ha t ⟨t.property, by rw [h]; exact hpick t⟩).symm
  have hcard : L.card ≤ (edges n).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hInj
  by_cases hmem : ∅ ∈ K
  · rw [← Finset.card_erase_add_one hmem]
    exact Nat.add_le_add_right hcard 1
  · simpa [L, Finset.erase_eq_of_notMem hmem] using hcard.trans (Nat.le_succ _)

private lemma moveEdge_sorted {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    moveEdge σ (min a b, max a b) = (min (σ a) (σ b), max (σ a) (σ b)) := by
  rcases lt_or_gt_of_ne h with hab | hba
  · simp [moveEdge, min_eq_left hab.le, max_eq_right hab.le, hab]
  · simp [moveEdge, min_eq_right hba.le, max_eq_left hba.le, hba, min_comm, max_comm]

private lemma moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  rcases e with ⟨a, b⟩
  by_cases h : a < b
  · simp [moveEdge, h, min_eq_left h.le, max_eq_right h.le]
  · simp [moveEdge, h]

private lemma moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge (σ * τ) e = moveEdge σ (moveEdge τ e) := by
  rcases e with ⟨a, b⟩
  by_cases h : a < b
  · simp only [moveEdge, h, ↓reduceIte, Equiv.Perm.mul_apply]
    exact (moveEdge_sorted σ (fun he => h.ne (τ.injective he))).symm
  · simp [moveEdge, h]

private lemma relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  have hround (r : Round n) : moveRound 1 r = r := by
    simp only [moveRound, show moveEdge (1 : Equiv.Perm (Fin n)) = id from
      funext moveEdge_one, Finset.image_id]
  simp only [relabel, show moveRound (1 : Equiv.Perm (Fin n)) = id from
    funext hround, Finset.image_id]

private lemma relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n) :
    relabel (σ * τ) K = relabel σ (relabel τ K) := by
  have hround (r : Round n) : moveRound (σ * τ) r = moveRound σ (moveRound τ r) := by
    simp only [moveRound, Finset.image_image, Function.comp_def]
    exact congrArg (fun f => r.image f) (funext (moveEdge_mul σ τ))
  simp only [relabel, Finset.image_image, Function.comp_def]
  exact congrArg (fun f => K.image f) (funext hround)

private lemma orbitSearch_correct {A G : Type*} [LinearOrder A] [Group G] [Fintype G]
    (act : G → A → A) (hOne : ∀ x, act 1 x = x)
    (hMul : ∀ g h x, act (g * h) x = act g (act h x))
    (k : ℕ) (X : Finset A) (hk : X.card ≤ k) :
    fastOrbitAux act k X ⊆ X ∧
      ∀ x ∈ X, ∃! a, a ∈ fastOrbitAux act k X ∧ ∃ g, act g x = a := by
  have hOrbit (a b : A) : b ∈ orbitOf act a ↔ ∃ g, act g a = b := by
    simp [orbitOf]
  have hSymm {a b : A} (h : ∃ g, act g a = b) : ∃ g, act g b = a := by
    obtain ⟨g, rfl⟩ := h
    exact ⟨g⁻¹, by rw [← hMul, inv_mul_cancel, hOne]⟩
  have hTrans {a b c : A} (hab : ∃ g, act g a = b) (hbc : ∃ g, act g b = c) :
      ∃ g, act g a = c := by
    obtain ⟨g, rfl⟩ := hab
    obtain ⟨h, rfl⟩ := hbc
    exact ⟨h * g, hMul _ _ _⟩
  induction k generalizing X with
  | zero =>
    have hX := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    subst X
    simp [fastOrbitAux]
  | succ k ih =>
    by_cases hX : X.Nonempty
    · rw [fastOrbitAux, dif_pos hX]
      let a := X.min' hX
      have ha : a ∈ X := X.min'_mem hX
      have horbit : a ∈ orbitOf act a := (hOrbit a a).mpr ⟨1, hOne a⟩
      let Y := X \ orbitOf act a
      have hY : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (show a ∈ Y by rw [h]; exact ha)).2 horbit⟩
      obtain ⟨hSub, hUnique⟩ := ih Y (Nat.le_of_lt_succ ((Finset.card_lt_card hY).trans_le hk))
      refine ⟨Finset.insert_subset ha (hSub.trans Finset.sdiff_subset), ?_⟩
      intro x hx
      by_cases hxorb : x ∈ orbitOf act a
      · have hax := (hOrbit a x).mp hxorb
        refine ⟨a, ⟨Finset.mem_insert_self _ _, hSymm hax⟩, ?_⟩
        rintro b ⟨hb, hxb⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rfl
        · exact ((Finset.mem_sdiff.mp (hSub hb)).2 ((hOrbit a b).mpr (hTrans hax hxb))).elim
      · have hxY : x ∈ Y := Finset.mem_sdiff.mpr ⟨hx, hxorb⟩
        obtain ⟨b, ⟨hb, hxb⟩, hbuniq⟩ := hUnique x hxY
        refine ⟨b, ⟨Finset.mem_insert_of_mem hb, hxb⟩, ?_⟩
        rintro c ⟨hc, hxc⟩
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (hxorb ((hOrbit a x).mpr (hSymm hxc))).elim
        · exact hbuniq c ⟨hc, hxc⟩
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hX
      subst X
      simp [fastOrbitAux]

theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  let : LinearOrder (Schedule n) :=
    LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective
  obtain ⟨hSub, hUnique⟩ := orbitSearch_correct relabel relabel_one relabel_mul
    (labeled n).card (labeled n) (le_refl _)
  refine ⟨round_of_setoid n, fun K h => (mem_labeled_iff K).mp (hSub h), ?_⟩
  intro K hK
  exact ⟨hUnique K ((mem_labeled_iff K).mpr hK), isKlatsch_card hK⟩
