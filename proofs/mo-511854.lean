import OMAStatements.S_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_511854

theorem OMA.solution : type_of% @OMA.S_mo_511854.main := by
  constructor
  · intro X E π s z hs hz
    have same (c : PullbackCone z s) : c.fst = c.snd := by
      simpa only [Category.assoc, hs, hz, Category.comp_id] using
        congrArg (fun f => f ≫ π) c.condition
    have eq (c : PullbackCone z s) : c.fst ≫ s = c.fst ≫ z := by
      rw [c.condition, same c]
    have pb : IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
      unfold zeroInclusion
      refine ⟨⟨(equalizer.condition s z).symm⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c => equalizer.lift c.fst (eq c)) ?_ ?_ ?_⟩⟩
      · intro c
        exact equalizer.lift_ι _ _
      · intro c
        exact (equalizer.lift_ι _ _).trans (same c)
      · intro c m hm _
        apply (cancel_mono (equalizer.ι s z)).mp
        exact hm.trans (equalizer.lift_ι c.fst (eq c)).symm
    refine ⟨pb, fun h => ?_⟩
    exact MorphismProperty.of_isPullback pb (show IsProper z by infer_instance)
  constructor
  · intro a
    unfold constantSection lineProjection point line
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact Polynomial.eval_C
  have empty : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
    constructor
    intro x
    let y : point := zeroInclusion (constantSection 1) (constantSection 0) x
    have e : constantSection 1 y = constantSection 0 y :=
      congrArg (fun f => f x) (equalizer.condition (constantSection 1) (constantSection 0))
    have mem : Polynomial.X ∈ (constantSection 0 y).asIdeal := by
      change Polynomial.eval (0 : ℚ) Polynomial.X ∈ y.asIdeal
      simp
    rw [← e] at mem
    change Polynomial.eval (1 : ℚ) Polynomial.X ∈ y.asIdeal at mem
    rw [Polynomial.eval_X] at mem
    exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr mem)
  refine ⟨empty, ?_⟩
  intro A _ flatPull push h
  obtain ⟨β, hβ⟩ := h
  have hb : β = 0 := by
    ext x
    exact empty.false x |>.elim
  simp [hb] at hβ
