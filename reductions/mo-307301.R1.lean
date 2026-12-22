import OMAStatements.S_mo_307301

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_307301_R1

open scoped ContDiff
open Set OMA.S_mo_307301

/-- Euclidean affine homotheties: a pointwise divergence identity, with no
closedness or co-closedness required of the input. -/
def H1 : Prop :=
  ∀ (n q : ℕ), q + 1 < n → ∀ (S U : Set (Coord n)), IsOpen S → IsOpen U →
    ∀ (g h : MetricCoefficients n) (f : Coord n → Coord n)
      (c : ℝ) (b : Coord n), c ≠ 0 →
      (∀ x ∈ S, g x = 1) → (∀ y ∈ U, h y = 1) →
      (∀ x ∈ S, f x = c • x + b) →
      ∀ (form : Form n (q + 1)), ContDiffOn ℝ ∞ form U →
        ∀ x ∈ S ∩ f ⁻¹' U, ∀ vs : Fin q → Coord n,
          (∑ i : Fin n, (fderiv ℝ (raisedDensity g (pull f form)) x (Pi.single i 1))
            (Fin.cons (Pi.single i 1) vs)) =
          c ^ (q + 2) * (∑ i : Fin n,
            (fderiv ℝ (raisedDensity h form) (f x) (Pi.single i 1))
              (Fin.cons (Pi.single i 1) vs))

/-- Outside the Euclidean homothety case, it suffices to study the test
at one source point, allowing the harmonic test forms on any neighborhood
of its image. -/
def H2 : Prop :=
  ∀ (n q : ℕ), q + 1 < n → ∀ (S T : Set (Coord n)), IsOpen S → IsOpen T →
    ∀ (g h : MetricCoefficients n), IsChartMetric g S → IsChartMetric h T →
    ∀ f : Coord n → Coord n, ContDiffOn ℝ ∞ f S → MapsTo f S T →
      (¬ ((∀ x ∈ S, g x = 1) ∧ (∀ y ∈ T, h y = 1) ∧
        (∃ (c : ℝ) (b : Coord n), c ≠ 0 ∧ ∀ x ∈ S, f x = c • x + b))) →
      ∀ x ∈ S,
        (∀ V : Set (Coord n), IsOpen V → V ⊆ T → f x ∈ V →
          ∀ η : Form n (q + 1), ContDiffOn ℝ ∞ η V →
            (∀ y ∈ V, extDeriv η y = 0) → CoclosedOn h V η →
            ∀ vs : Fin q → Coord n,
              (∑ i : Fin n, (fderiv ℝ (raisedDensity g (pull f η)) x (Pi.single i 1))
                (Fin.cons (Pi.single i 1) vs)) = 0) →
        ∀ U : Set (Coord n), IsOpen U → U ⊆ T → f x ∈ U →
          ∀ form : Form n (q + 1), ContDiffOn ℝ ∞ form U → CoclosedOn h U form →
            ∀ vs : Fin q → Coord n,
              (∑ i : Fin n, (fderiv ℝ (raisedDensity g (pull f form)) x (Pi.single i 1))
                (Fin.cons (Pi.single i 1) vs)) = 0

private theorem raisedDensity_eq_of_metric_one {n k : ℕ}
    (g : MetricCoefficients n) (form : Form n k) {x : Coord n} (hx : g x = 1) :
    raisedDensity g form x = form x := by
  ext v
  simp [raisedDensity, hx, Matrix.mulVecLin_one, ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- The affine case, verified without using the complementary hypothesis. -/
theorem euclidean_homothety : H1 := by
  classical
  intro n q _ S U hS hU g h f c b _ hg hh hfb form hform x hx vs
  have hfd (z : Coord n) (hz : z ∈ S) :
      HasFDerivAt f (c • ContinuousLinearMap.id ℝ (Coord n)) z := by
    have ha : HasFDerivAt (fun y : Coord n => c • y + b)
        (c • ContinuousLinearMap.id ℝ (Coord n)) z :=
      ((hasFDerivAt_id z).const_smul c).add_const b
    exact ha.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨S, hS.mem_nhds hz, hfb⟩)
  have hd : HasFDerivAt form (fderiv ℝ form (f x)) (f x) :=
    (hform.differentiableOn (by simp) (f x) hx.2 |>.differentiableAt
      (hU.mem_nhds hx.2)).hasFDerivAt
  have htarget : fderiv ℝ (raisedDensity h form) (f x) = fderiv ℝ form (f x) := by
    apply HasFDerivAt.fderiv (hd.congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hx.2] with y hy
    exact raisedDensity_eq_of_metric_one h form (hh y hy)
  have hpull (z : Coord n) (hz : z ∈ S) :
      raisedDensity g (pull f form) z = c ^ (q + 1) • form (f z) := by
    rw [raisedDensity_eq_of_metric_one g (pull f form) (hg z hz)]
    ext v
    rw [pull, (hfd z hz).fderiv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simpa [Function.comp_def] using (form (f z)).map_smul_univ (fun _ => c) v
  have hsource : fderiv ℝ (raisedDensity g (pull f form)) x =
      c ^ (q + 2) • fderiv ℝ form (f x) := by
    have hcomp := ((hd.comp x (hfd x hx.1)).const_smul (c ^ (q + 1)))
    have hp := hcomp.congr_of_eventuallyEq (f₁ := raisedDensity g (pull f form)) (by
      filter_upwards [hS.mem_nhds hx.1] with z hz
      exact hpull z hz)
    rw [hp.fderiv]
    ext v
    simp [pow_succ, smul_smul]
  rw [hsource, htarget, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_307301.main := by
  classical
  intro h₁ h₂ n q hq S T hS hT g h hg hh f hf hmap hpres
  intro U hU hUT form hform _ hc x hx vs
  by_cases he : (∀ x ∈ S, g x = 1) ∧ (∀ y ∈ T, h y = 1) ∧
      (∃ (c : ℝ) (b : Coord n), c ≠ 0 ∧ ∀ x ∈ S, f x = c • x + b)
  · obtain ⟨heg, heh, c, b, hc0, hefb⟩ := he
    rw [h₁ n q hq S U hS hU g h f c b hc0 heg (fun y hy => heh y (hUT hy))
      hefb form hform x hx vs, hc (f x) hx.2 vs, mul_zero]
  · refine h₂ n q hq S T hS hT g h hg hh f hf hmap he x hx.1 ?_ U hU hUT hx.2 form hform hc vs
    intro V hV hVT hxV η hη hd hδη ws
    exact hpres V hV hVT η hη hd hδη x ⟨hx.1, hxV⟩ ws

end OMA.R_mo_307301_R1
