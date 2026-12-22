import OMAStatements.S_mo_458591

private abbrev PSpace :=
  { f : C(unitInterval, unitInterval) // Monotone f ∧ Function.Surjective f }

private lemma map_zero_of_mem (f : PSpace) : f.1 0 = 0 := by
  rcases f.2.2 0 with ⟨x, hx⟩
  have hle : f.1 0 ≤ f.1 x := f.2.1 (unitInterval.nonneg x)
  rw [hx] at hle
  exact le_antisymm hle (unitInterval.nonneg (f.1 0))

private lemma map_one_of_mem (f : PSpace) : f.1 1 = 1 := by
  rcases f.2.2 1 with ⟨x, hx⟩
  have hle : f.1 x ≤ f.1 1 := f.2.1 (unitInterval.le_one x)
  rw [hx] at hle
  exact le_antisymm (unitInterval.le_one (f.1 1)) hle

private lemma surjective_of_monotone_endpoints (f : C(unitInterval, unitInterval))
    (h0 : f 0 = 0) (h1 : f 1 = 1) : Function.Surjective f := by
  intro y
  have hsub : Set.Icc (f 0 : ℝ) (f 1 : ℝ) ⊆ Set.range (fun x : unitInterval => (f x : ℝ)) := by
    have hconn : IsConnected (Set.univ : Set unitInterval) := isConnected_univ
    have himg : IsConnected ((fun x : unitInterval => (f x : ℝ)) '' Set.univ) :=
      hconn.image _ (continuous_subtype_val.comp f.continuous).continuousOn
    rw [Set.image_univ] at himg
    exact himg.Icc_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  have hy : (y : ℝ) ∈ Set.Icc (f 0 : ℝ) (f 1 : ℝ) := by
    rw [h0, h1]
    exact ⟨y.2.1, y.2.2⟩
  rcases hsub hy with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

private def interpVal (t : unitInterval) (f : PSpace) (x : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (f.1 x : ℝ) + (t : ℝ) * (x : ℝ), by
    constructor
    · nlinarith [t.2.1, t.2.2, (f.1 x).2.1, x.2.1]
    · nlinarith [t.2.1, t.2.2, (f.1 x).2.2, x.2.2]⟩

private def interpMap (t : unitInterval) (f : PSpace) : PSpace :=
  ⟨⟨fun x => interpVal t f x, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_subtype_val.comp f.1.continuous)).add
      (continuous_const.mul continuous_subtype_val)⟩,
   by
    constructor
    · intro x y hxy
      change (1 - (t : ℝ)) * (f.1 x : ℝ) + (t : ℝ) * (x : ℝ) ≤
        (1 - (t : ℝ)) * (f.1 y : ℝ) + (t : ℝ) * (y : ℝ)
      have hf : (f.1 x : ℝ) ≤ (f.1 y : ℝ) := f.2.1 hxy
      have hx : (x : ℝ) ≤ (y : ℝ) := hxy
      nlinarith [t.2.1, t.2.2]
    · refine surjective_of_monotone_endpoints _ ?_ ?_
      · ext
        change (1 - (t : ℝ)) * (f.1 0 : ℝ) + (t : ℝ) * (0 : ℝ) = 0
        rw [map_zero_of_mem f]
        simp
      · ext
        change (1 - (t : ℝ)) * (f.1 1 : ℝ) + (t : ℝ) * (1 : ℝ) = 1
        rw [map_one_of_mem f]
        simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_458591.main := by
  let idP : PSpace := ⟨ContinuousMap.id unitInterval, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨idP, ⟨⟨⟨fun p => interpMap p.1 p.2, ?_⟩, ?_, ?_⟩⟩⟩
  · refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun q : (unitInterval × PSpace) × unitInterval =>
        (1 - (q.1.1 : ℝ)) * ((q.1.2.1 q.2 : unitInterval) : ℝ)) := by
      refine Continuous.mul ?_ ?_
      · exact continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      · refine continuous_subtype_val.comp ?_
        exact continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    have h2 : Continuous (fun q : (unitInterval × PSpace) × unitInterval =>
        (q.1.1 : ℝ) * (q.2 : ℝ)) := by
      exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact h1.add h2
  · intro f
    ext x
    change (1 - (0 : ℝ)) * (f.1 x : ℝ) + (0 : ℝ) * (x : ℝ) = (f.1 x : ℝ)
    ring
  · intro f
    ext x
    change (1 - (1 : ℝ)) * (f.1 x : ℝ) + (1 : ℝ) * (x : ℝ) = (x : ℝ)
    ring
