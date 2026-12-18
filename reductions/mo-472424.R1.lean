import OMAStatements.S_mo_472424

/-! Credit: @bigdegenenergy.

The homothety case requires only convergence of curvature at one point of
nonzero limiting curvature. The complementary case retains the disk problem's
completeness and pinching assumptions.
-/

namespace OMA.R_mo_472424_R1

open Set Filter
open scoped ContDiff Topology
open OMA.S_mo_472424 (Plane disk curvature smoothMetric smoothLocalLimit)

/-- Positive homotheties, with only one-point curvature convergence. -/
def H1 : Prop :=
  ∀ (q : ℕ → Plane → ℝ) (q₀ : Plane → ℝ) (c : ℕ → ℝ) (x₀ : Plane),
    ContDiffOn ℝ ∞ q₀ disk → (∀ x ∈ disk, 0 < q₀ x) →
    (∀ n, 0 < c n ∧ ∀ x ∈ disk, q n x = c n * q₀ x) →
    x₀ ∈ disk → curvature q₀ x₀ ≠ 0 →
    Tendsto (fun n => curvature (q n) x₀) atTop (𝓝 (curvature q₀ x₀)) →
    smoothLocalLimit q q₀

/-- The remainder: at least one term is not a positive homothety of the limit. -/
def H2 : Prop :=
  ∀ (a b : ℝ), 0 < b → b ≤ a →
    ∀ (q : ℕ → Plane → ℝ) (q₀ : Plane → ℝ),
      (∀ n, smoothMetric (q n)) → smoothMetric q₀ →
      (∀ n, ∀ x ∈ disk, -a ≤ curvature (q n) x ∧ curvature (q n) x ≤ -b) →
      (∀ x ∈ disk, -a ≤ curvature q₀ x ∧ curvature q₀ x ≤ -b) →
      smoothLocalLimit (fun n => curvature (q n)) (curvature q₀) →
      (∃ n, ¬ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ disk, q n x = c * q₀ x) →
      smoothLocalLimit q q₀

theorem curvature_homothety {p f : Plane → ℝ} {c : ℝ} {x : Plane}
    (hf : ContDiffOn ℝ ∞ f disk) (hp : ∀ y ∈ disk, 0 < f y)
    (hc : 0 < c) (heq : ∀ y ∈ disk, p y = c * f y) (hx : x ∈ disk) :
    curvature p x = curvature f x / c := by
  have hu : UniqueDiffOn ℝ disk := Metric.isOpen_ball.uniqueDiffOn
  have hlog : EqOn (fun y => Real.log (p y))
      (fun y => Real.log c + Real.log (f y)) disk := by
    intro y hy
    change Real.log (p y) = Real.log c + Real.log (f y)
    rw [heq y hy, Real.log_mul hc.ne' (hp y hy).ne']
  have hs : ContDiffWithinAt ℝ 2 (fun y => Real.log (f y)) disk x :=
    ((contDiffOn_infty.mp hf 2) x hx).log (hp x hx).ne'
  have hd : iteratedFDerivWithin ℝ 2 (fun y => Real.log (p y)) disk x =
      iteratedFDerivWithin ℝ 2 (fun y => Real.log (f y)) disk x := by
    rw [iteratedFDerivWithin_congr hlog hx 2,
      fun_iteratedFDerivWithin_add_apply contDiffWithinAt_const hs hu hx,
      iteratedFDerivWithin_const_of_ne (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_add]
  unfold curvature
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hu hx,
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hu hx,
    hd, heq x hx]
  rw [div_div]
  congr 1
  ring

/-- The one-point curvature ratio controls the common scalar in every derivative. -/
theorem homothety_case : H1 := by
  intro q q₀ c x₀ hq₀ hpos hc hx₀ hne hlim
  have hscale (n : ℕ) : curvature (q n) x₀ = curvature q₀ x₀ / c n :=
    curvature_homothety hq₀ hpos (hc n).1 (hc n).2 hx₀
  have hratio (n : ℕ) : curvature q₀ x₀ / curvature (q n) x₀ = c n := by
    rw [hscale n, div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]
  have hcLim : Tendsto c atTop (𝓝 1) := by
    have h := tendsto_const_nhds.div hlim hne
      (f := fun _ : ℕ => curvature q₀ x₀)
    have heq : (fun _ : ℕ => curvature q₀ x₀) / (fun n => curvature (q n) x₀) = c :=
      funext hratio
    rwa [heq, div_self hne] at h
  intro k K hK hsub
  have hu : UniqueDiffOn ℝ disk := Metric.isOpen_ball.uniqueDiffOn
  have hqk := contDiffOn_infty.mp hq₀ k
  have hcont := (hqk.continuousOn_iteratedFDerivWithin (m := k) le_rfl hu).mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [(Metric.tendsto_nhds.mp hcLim) (ε / B) (div_pos hε hB)] with n hn x hx
  have hderiv : iteratedFDerivWithin ℝ k (q n) disk x =
      c n • iteratedFDerivWithin ℝ k q₀ disk x := by
    have heq : EqOn (q n) (c n • q₀) disk := (hc n).2
    rw [iteratedFDerivWithin_congr heq (hsub hx) k,
      iteratedFDerivWithin_const_smul_apply (hqk x (hsub hx)) hu (hsub hx)]
  have hsubeq : c n • iteratedFDerivWithin ℝ k q₀ disk x - iteratedFDerivWithin ℝ k q₀ disk x =
      (c n - 1) • iteratedFDerivWithin ℝ k q₀ disk x := by
    rw [sub_smul, one_smul]
  rw [hderiv, dist_comm, dist_eq_norm, hsubeq, norm_smul]
  rw [dist_eq_norm] at hn
  exact (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hB).mp hn)

theorem main : H1 → H2 → type_of% @OMA.S_mo_472424.main := by
  classical
  intro h₁ h₂ a b hb hba q q₀ hq hq₀ hpin hpin₀ hconv
  by_cases hh : ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ disk, q n x = c * q₀ x
  · choose c hc using hh
    have hz : (0 : Plane) ∈ disk := by simp [disk]
    have hnz : curvature q₀ 0 ≠ 0 := ne_of_lt ((hpin₀ 0 hz).2.trans_lt (neg_neg_of_pos hb))
    have ht := (hconv 0 {0} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
      (mem_singleton (0 : Plane))
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Plane) ℝ 0
    have hev (f : Plane → ℝ) : ev (iteratedFDerivWithin ℝ 0 f disk 0) = f 0 := by
      change iteratedFDerivWithin ℝ 0 f disk 0 0 = f 0
      exact iteratedFDerivWithin_zero_apply (𝕜 := ℝ) _
    have ht' := (ev.continuous.tendsto (iteratedFDerivWithin ℝ 0 (curvature q₀) disk 0)).comp ht
    change Tendsto (fun n => ev (iteratedFDerivWithin ℝ 0 (curvature (q n)) disk 0))
      atTop (𝓝 (ev (iteratedFDerivWithin ℝ 0 (curvature q₀) disk 0))) at ht'
    simp only [hev] at ht'
    exact h₁ q q₀ c 0 hq₀.1 hq₀.2.1 hc hz hnz ht'
  · exact h₂ a b hb hba q q₀ hq hq₀ hpin hpin₀ hconv (not_forall.mp hh)

end OMA.R_mo_472424_R1
