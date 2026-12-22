import OMAStatements.S_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_511854

namespace OMA.P_mo_511854

theorem zeroSquare {X E : Scheme} {π : E ⟶ X} {s z : X ⟶ E}
    (hs : s ≫ π = 𝟙 X) (hz : z ≫ π = 𝟙 X) :
    IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
  let square : CommSq (zeroInclusion s z) (zeroInclusion s z) z s :=
    ⟨(equalizer.condition s z).symm⟩
  have same (c : PullbackCone z s) : c.fst = c.snd := by
    simpa [Category.assoc, hs, hz] using congrArg (fun m => m ≫ π) c.condition
  have agrees (c : PullbackCone z s) : c.fst ≫ s = c.fst ≫ z := by
    calc
      c.fst ≫ s = c.snd ≫ s := by rw [same c]
      _ = c.fst ≫ z := c.condition.symm
  apply IsPullback.of_isLimit' square
  refine PullbackCone.IsLimit.mk square.w (fun c => equalizer.lift c.fst (agrees c)) ?_ ?_ ?_
  · intro c
    exact equalizer.lift_ι c.fst (agrees c)
  · intro c
    exact (equalizer.lift_ι c.fst (agrees c)).trans (same c)
  · intro c m hm _
    apply (cancel_mono (equalizer.ι s z)).mp
    exact hm.trans (equalizer.lift_ι c.fst (agrees c)).symm

theorem constantSection_retract (a : ℚ) :
    constantSection a ≫ lineProjection = 𝟙 point := by
  unfold constantSection lineProjection point line
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change Polynomial.eval a (Polynomial.C x) = x
  exact Polynomial.eval_C

theorem emptyZeroScheme :
    IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
  apply Scheme.isEmpty_of_commSq (zeroSquare
    (constantSection_retract 1) (constantSection_retract 0)).toCommSq
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : Polynomial.X ∈
      ((constantSection 0) x : PrimeSpectrum (Polynomial ℚ)).asIdeal := by
    change Polynomial.eval 0 Polynomial.X ∈ (x : PrimeSpectrum ℚ).asIdeal
    simp
  rw [← hy] at hx
  change Polynomial.eval 1 Polynomial.X ∈ (y : PrimeSpectrum ℚ).asIdeal at hx
  exact (y : PrimeSpectrum ℚ).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using hx))

end OMA.P_mo_511854

open OMA.P_mo_511854

theorem OMA.solution : type_of% @OMA.S_mo_511854.main := by
  refine ⟨?_, constantSection_retract, emptyZeroScheme, ?_⟩
  · intro X E π s z hs hz
    have h := zeroSquare hs hz
    refine ⟨h, ?_⟩
    intro hc
    let : IsClosedImmersion z := hc
    exact MorphismProperty.of_isPullback (P := @IsProper) h (inferInstance : IsProper z)
  · intro A _ flatPull push
    rintro ⟨β, hβ⟩
    let := emptyZeroScheme
    have hzero : β = 0 := Subsingleton.elim _ _
    simp [hzero] at hβ
