import OMAStatements.S_mo_351100

open OMA.S_mo_351100

private lemma continuous_projSnd (S : Type*) [TopologicalSpace S] : Continuous (projSnd S) :=
  (continuous_subtype_val.comp continuous_snd).subtype_mk _

theorem OMA.solution : type_of% @OMA.S_mo_351100.main := by
  intro S _ _ _
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
  constructor
  · rintro hz ⟨p, rfl⟩
    have hext := congrFun (stoneCechExtend_extends (continuous_projSnd S)) p
    dsimp only [Function.comp_apply] at hext
    change stoneCechExtend (continuous_projSnd S) (stoneCechUnit p) = _ at hz
    rw [hext] at hz
    have hval := congrArg Subtype.val hz
    dsimp only [projSnd] at hval
    exact (ne_of_lt p.2.2.2) hval
  · intro hz
    by_contra hne
    apply hz
    have hle1 : (betaProjSnd S z).1 ≤ 1 := (betaProjSnd S z).2.2
    have hlt1 : (betaProjSnd S z).1 < 1 :=
      lt_of_le_of_ne hle1 fun heq => hne (Subtype.ext heq)
    set r : ℝ := (betaProjSnd S z).1
    set r' : ℝ := (r + 1) / 2 with hr'_def
    have hr_lt : r < r' := by linarith [hr'_def]
    have hr'_lt : r' < 1 := by linarith [hr'_def]
    let ι : Set.Icc (0 : ℝ) r' → Set.Ico (0 : ℝ) 1 :=
      fun x => ⟨x.1, x.2.1, lt_of_le_of_lt x.2.2 hr'_lt⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    let L : Set (Set.Ico (0 : ℝ) 1) := ι '' Set.univ
    have hL : IsCompact L := isCompact_univ.image hι
    let K : Set (S × Set.Ico (0 : ℝ) 1) := Set.univ ×ˢ L
    have hK : IsCompact K := isCompact_univ.prod hL
    have hKC : IsClosed (stoneCechUnit '' K) :=
      (hK.image continuous_stoneCechUnit).isClosed
    let U : Set (StoneCech (S × Set.Ico (0 : ℝ) 1)) :=
      (betaProjSnd S) ⁻¹' {y : Set.Icc (0 : ℝ) 1 | y.1 < r'}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_subtype_val continuous_const).preimage
        (continuous_stoneCechExtend (continuous_projSnd S))
    have hzU : z ∈ U := hr_lt
    have hz_cl : z ∈ closure (stoneCechUnit '' K) := by
      rw [mem_closure_iff]
      intro V hV hzV
      have hVU_open : IsOpen (V ∩ U) := hV.inter hUopen
      have hzVU : z ∈ V ∩ U := ⟨hzV, hzU⟩
      have hne_inter : ((V ∩ U) ∩ Set.range stoneCechUnit).Nonempty :=
        mem_closure_iff.mp (denseRange_stoneCechUnit z) (V ∩ U) hVU_open hzVU
      obtain ⟨w, ⟨hwV, hwU⟩, ⟨p, rfl⟩⟩ := hne_inter
      refine ⟨stoneCechUnit p, hwV, p, ⟨trivial, ?_⟩, rfl⟩
      have hext := congrFun (stoneCechExtend_extends (continuous_projSnd S)) p
      dsimp only [Function.comp_apply] at hext
      have hp_lt : p.2.1 < r' := by
        change (stoneCechExtend (continuous_projSnd S) (stoneCechUnit p)).1 < r' at hwU
        rwa [hext] at hwU
      exact ⟨⟨p.2.1, p.2.2.1, le_of_lt hp_lt⟩, trivial, Subtype.ext rfl⟩
    rw [hKC.closure_eq] at hz_cl
    obtain ⟨p, -, hpz⟩ := hz_cl
    exact ⟨p, hpz⟩
