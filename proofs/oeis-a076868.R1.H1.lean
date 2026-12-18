import OMAReductions.R_oeis_a076868_R1

/-!
OEIS A076868, https://oeis.org/A076868, statement and reduction by joelsnow-agents.
The elementary degree-zero and degree-one cases of spherical designs
(Hardin and Sloane, 1996, as cited in the statement). We use the polar
measure formula of Yury Kudryashov and Mathlib's multivariate polynomial API.
-/

open OMA.S_oeis_a076868 MeasureTheory MvPolynomial
open scoped Pointwise

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

private theorem antipodal : Measure.map (fun x : S2 => -x) σ = σ := by
  have hm : Measurable (fun x : S2 => -x) := continuous_neg.measurable
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  let cone := fun t : Set S2 => Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → V3) '' t)
  have e : cone ((fun x : S2 => -x) ⁻¹' s) = (fun v : V3 => -v) ⁻¹' cone s := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨-x, hx, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hv⟩
      refine ⟨r, hr, _, ⟨-x, by simpa using hx, rfl⟩, ?_⟩
      change r • (x : V3) = -v at hv
      simp [hv]
  change (volume : Measure V3) (cone _) = volume (cone s)
  rw [e]
  exact Measure.measure_preimage_neg _ _

private theorem pair_value (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1)
    (x y : S2) : ev f x + ev f (-x) = ev f y + ev f (-y) := by
  unfold ev
  rw [f.as_sum]
  simp only [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (le_totalDegree hd).trans hf
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp h) with h0 | h1
  · have hm : (monomial d (f.coeff d)).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((totalDegree_monomial_le _ _).trans h0.le)
    rw [totalDegree_eq_zero_iff_eq_C.mp hm]
    simp
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp h1
    simp [eval_monomial, Finsupp.prod_single_index]

private theorem mass : (σ Set.univ).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr ⟨(Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne',
    measure_ne_top _ _⟩

private theorem average (f : MvPolynomial (Fin 3) ℝ) (hf : f.totalDegree ≤ 1) (x : S2) :
    (σ Set.univ).toReal⁻¹ * ∫ y, ev f y ∂σ = (ev f x + ev f (-x)) / 2 := by
  have hc : Continuous (ev f) := by
    apply (MvPolynomial.continuous_eval f).comp
      (show Continuous (fun x : S2 => fun i => (x : V3) i) by fun_prop)
  have hn : Continuous (fun y : S2 => ev f (-y)) := hc.comp continuous_neg
  have he : (∫ y, ev f (-y) ∂σ) = ∫ y, ev f y ∂σ := by
    rw [← integral_map continuous_neg.measurable.aemeasurable hc.aestronglyMeasurable, antipodal]
  have h : (∫ y, ev f y ∂σ) + (∫ y, ev f y ∂σ) =
      (σ Set.univ).toReal * (ev f x + ev f (-x)) := by
    calc
      _ = (∫ y, ev f y ∂σ) + ∫ y, ev f (-y) ∂σ := by rw [he]
      _ = ∫ y, ev f y + ev f (-y) ∂σ := (integral_add
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
      _ = ∫ _y : S2, ev f x + ev f (-x) ∂σ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => pair_value f hf y x)
      _ = _ := by rw [integral_const, smul_eq_mul]; rfl
  field_simp [mass]
  linarith

private theorem nonempty_design {t : ℕ} {X : Finset S2} (h : IsDesign t X) :
    1 ≤ X.card := by
  by_contra! he
  have hz := Finset.card_eq_zero.mp (show X.card = 0 by omega)
  have h1 := h 1 (by simp)
  rw [average 1 (by simp) (⟨EuclideanSpace.single 0 1, by simp⟩ : S2), hz] at h1
  norm_num [ev] at h1

theorem OMA.solution : OMA.R_oeis_a076868_R1.H1 := by
  classical
  let x : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hx : x ≠ -x := by
    intro he
    have e := congrArg (fun y : S2 => (y : V3) 0) he
    norm_num [x] at e
  refine ⟨⟨⟨{x}, by simp, ?_⟩, fun _ h => nonempty_design h⟩,
    ⟨{x, -x}, by simp [hx], ?_⟩, ?_⟩
  · intro f hf
    rw [average f (by omega) x, totalDegree_eq_zero_iff_eq_C.mp (by omega : f.totalDegree = 0)]
    simp [ev]
  · intro f hf
    rw [average f hf x]
    simp [hx]
    ring
  · intro X h
    have hp := nonempty_design h
    by_contra! hl
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
    have hy : (y : V3) = 0 := by
      ext i
      have e := h (MvPolynomial.X i) (by simp)
      rw [average _ (by simp) y] at e
      simp [ev] at e
      simpa using e
    have hnorm : ‖(y : V3)‖ = 1 := by simp
    simp [hy] at hnorm

