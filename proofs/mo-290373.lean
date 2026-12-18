import OMAStatements.S_mo_290373

open MeasureTheory

/-- The overlap estimate follows by integrating the square of (1+fg). -/
theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ hM _ hθ hf hg hfb hgb hfn hgn hoverlap
  have boundedIntegrable (u : α → ℝ) (C : ℝ) (hu : Measurable u)
      (hbound : ∀ x, |u x| ≤ C) : Integrable u μ :=
    Integrable.of_bound hu.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x)
  have sqBound (u B : ℝ) (hu : |u| ≤ B) : |u ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have ifs : Integrable (fun x => f x ^ 2) μ :=
    boundedIntegrable _ (M ^ 2) (hf.pow_const 2) (fun x => sqBound _ _ (hfb x))
  have igs : Integrable (fun x => g x ^ 2) μ :=
    boundedIntegrable _ (M ^ 2) (hg.pow_const 2) (fun x => sqBound _ _ (hgb x))
  have ip : Integrable (fun x => (f x * g x) ^ 2) μ := by
    apply boundedIntegrable _ ((M * M) ^ 2) ((hf.mul hg).pow_const 2)
    intro x
    apply sqBound
    change |f x * g x| ≤ M * M
    rw [abs_mul]
    exact mul_le_mul (hfb x) (hgb x) (abs_nonneg _) hM.le
  have iOne : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
  have iLeft : Integrable (fun x => f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) μ :=
    (((ifs.add igs).sub iOne).sub ip)
  have hsumBound (x : α) : |f x + g x| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [hfb x, hgb x])
  have isu : Integrable (fun x => |f x + g x|) μ :=
    boundedIntegrable _ (2 * M) (hf.add hg).abs (fun x => by simpa using hsumBound x)
  have hcompare : (∫ x, f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2 ∂μ) ≤
      ∫ x, (2 * M) * |f x + g x| ∂μ := by
    apply integral_mono iLeft (isu.const_mul (2 * M))
    intro x
    change f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2 ≤ (2 * M) * |f x + g x|
    calc
      _ ≤ (f x + g x) ^ 2 := by nlinarith only [sq_nonneg (1 + f x * g x)]
      _ = |f x + g x| * |f x + g x| := by rw [← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsumBound x) (abs_nonneg _)
  have hOne : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by simp
  have hsubProduct := integral_sub ((ifs.add igs).sub iOne) ip
  have hsubOne := integral_sub (ifs.add igs) iOne
  simp only [Pi.sub_apply, Pi.add_apply] at hsubProduct hsubOne
  rw [hsubProduct, hsubOne, integral_add ifs igs, hfn, hgn, hOne,
      integral_const_mul] at hcompare
  have htwoM : 0 < 2 * M := by positivity
  have hlower : (1 - θ) / (2 * M) ≤ ∫ x, |f x + g x| ∂μ := by
    apply (div_le_iff₀ htwoM).2
    linarith
  have ifa : Integrable (fun x => |f x|) μ :=
    boundedIntegrable _ M hf.abs (fun x => by simpa using hfb x)
  have iga : Integrable (fun x => |g x|) μ :=
    boundedIntegrable _ M hg.abs (fun x => by simpa using hgb x)
  have hA : (∫ x, |f x| ∂μ) ≤ M := by
    calc
      _ ≤ ∫ _ : α, M ∂μ := integral_mono ifa (integrable_const M) hfb
      _ = M := by simp
  have hB : (∫ x, |g x| ∂μ) ≤ M := by
    calc
      _ ≤ ∫ _ : α, M ∂μ := integral_mono iga (integrable_const M) hgb
      _ = M := by simp
  have hcoeff : 0 ≤ (1 - θ) / (4 * M ^ 2) :=
    div_nonneg (sub_nonneg.mpr hθ.le) (by positivity)
  calc
    _ ≤ ((1 - θ) / (4 * M ^ 2)) * (2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff
    _ = (1 - θ) / (2 * M) := by field_simp <;> ring
    _ ≤ _ := hlower
