import OMAReductions.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1
import Mathlib.Analysis.Calculus.SmoothSeries

-- Step wpc-isometric-immersion-hyperbolic-plane-r4.R1.H2: hypothesis H2 of reduction wpc-isometric-immersion-hyperbolic-plane-r4.R1
-- Credit: @Stewasev

open Set Filter Topology
open OMA.S_wpc_isometric_immersion_hyperbolic_plane_r4

namespace OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2

private abbrev E := ℝ × ℝ
private abbrev G := EuclideanSpace ℝ (Fin 4)

private def openBox (r : ℕ) : Set E :=
  Ioo (-((r : ℝ) + 1)) ((r : ℝ) + 1) ×ˢ Ioo ((1 : ℝ) / ((r : ℝ) + 2)) ((r : ℝ) + 2)

private lemma isOpen_openBox (r : ℕ) : IsOpen (openBox r) :=
  isOpen_Ioo.prod isOpen_Ioo

private lemma isPreconnected_openBox (r : ℕ) : IsPreconnected (openBox r) :=
  isPreconnected_Ioo.prod isPreconnected_Ioo

private lemma openBox_subset_upperHalfPlane (r : ℕ) : openBox r ⊆ upperHalfPlane := by
  intro p hp
  have hpos : (0 : ℝ) < (1 : ℝ) / ((r : ℝ) + 2) := by positivity
  exact hpos.trans hp.2.1

private lemma mem_openBox_bounds {r : ℕ} {p : E} (hp : p ∈ openBox r) :
    |p.1| ≤ (r : ℝ) + 1 ∧ (1 : ℝ) / ((r : ℝ) + 2) ≤ p.2 ∧ p.2 ≤ (r : ℝ) + 2 := by
  refine ⟨abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩

private lemma exists_openBox_mem {p : E} (hp : p ∈ upperHalfPlane) :
    ∃ r : ℕ, p ∈ openBox r := by
  have hp2 : 0 < p.2 := hp
  obtain ⟨r1, hr1⟩ := exists_nat_gt |p.1|
  obtain ⟨r2, hr2⟩ := exists_nat_gt p.2
  obtain ⟨r3, hr3⟩ := exists_nat_gt (1 / p.2)
  set r : ℕ := max r1 (max r2 r3)
  have h1r : (r1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_left r1 (max r2 r3)
  have h2r : (r2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_left r2 r3) (le_max_right r1 _)
  have h3r : (r3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_right r2 r3) (le_max_right r1 _)
  refine ⟨r, ?_, ?_⟩
  · exact abs_lt.mp (by linarith)
  · constructor
    · have h3 : 1 / p.2 < (r : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 2)]
      rw [div_lt_iff₀ hp2] at h3
      linarith
    · linarith

private lemma summable_geom_mul (C : ℝ) : Summable (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) :=
  (summable_geometric_two).mul_left C

private lemma isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private lemma differentiableAt_iteratedFDeriv_of_contDiffOn
    {h : E → G} {m : ℕ} (hh : ContDiffOn ℝ (m + 1 : ℕ) h upperHalfPlane)
    {q : E} (hq : q ∈ upperHalfPlane) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ m h) q := by
  have hdw : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m h upperHalfPlane) upperHalfPlane :=
    hh.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self m)
      isOpen_upperHalfPlane.uniqueDiffOn
  have hda : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m h upperHalfPlane) q :=
    hdw.differentiableAt (isOpen_upperHalfPlane.mem_nhds hq)
  have hEq : iteratedFDerivWithin ℝ m h upperHalfPlane =ᶠ[𝓝 q] iteratedFDeriv ℝ m h := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hq] with x hx
    exact iteratedFDerivWithin_of_isOpen m isOpen_upperHalfPlane hx
  exact hda.congr_of_eventuallyEq hEq.symm

private lemma iteratedFDeriv_tsum_on_openBox
    {g : ℕ → E → G}
    (hgsmooth : ∀ k n : ℕ, ContDiffOn ℝ n (g k) upperHalfPlane)
    {r : ℕ}
    (hbound : ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ p ∈ openBox r,
      ‖iteratedFDeriv ℝ m (g k) p‖ ≤ C * (1 / 2 : ℝ) ^ k) :
    ∀ m : ℕ, ∀ p ∈ openBox r,
      iteratedFDeriv ℝ m (fun q => ∑' k, g k q) p = ∑' k, iteratedFDeriv ℝ m (g k) p := by
  intro m
  induction m with
  | zero =>
    intro p _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.map_tsum
  | succ m IH =>
    intro p hp
    obtain ⟨Cm, hCm⟩ := hbound m
    obtain ⟨Cm1, hCm1⟩ := hbound (m + 1)
    have hUopen : IsOpen (openBox r) := isOpen_openBox r
    have hUpre : IsPreconnected (openBox r) := isPreconnected_openBox r
    have hEq : iteratedFDeriv ℝ m (fun q => ∑' k, g k q) =ᶠ[𝓝 p]
        fun q => ∑' k, iteratedFDeriv ℝ m (g k) q := by
      filter_upwards [hUopen.mem_nhds hp] with q hq
      exact IH q hq
    have hHasDeriv : HasFDerivAt (fun q => ∑' k, iteratedFDeriv ℝ m (g k) q)
        (∑' k, fderiv ℝ (iteratedFDeriv ℝ m (g k)) p) p := by
      refine hasFDerivAt_tsum_of_isPreconnected (summable_geom_mul Cm1) hUopen hUpre ?_ ?_ hp ?_ hp
      · intro k q hq
        exact (differentiableAt_iteratedFDeriv_of_contDiffOn (hgsmooth k (m + 1))
          (openBox_subset_upperHalfPlane r hq)).hasFDerivAt
      · intro k q hq
        rw [norm_fderiv_iteratedFDeriv]
        exact hCm1 k q hq
      · exact Summable.of_norm_bounded (summable_geom_mul Cm) fun k => hCm k p hp
    have hfderiv_eq : fderiv ℝ (iteratedFDeriv ℝ m (fun q => ∑' k, g k q)) p =
        ∑' k, fderiv ℝ (iteratedFDeriv ℝ m (g k)) p := by
      rw [hEq.fderiv_eq, hHasDeriv.fderiv]
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfderiv_eq]
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm.toContinuousLinearEquiv.map_tsum

private lemma contDiffOn_tsum_openBox
    {g : ℕ → E → G}
    (hgsmooth : ∀ k n : ℕ, ContDiffOn ℝ n (g k) upperHalfPlane)
    {r : ℕ}
    (hbound : ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ p ∈ openBox r,
      ‖iteratedFDeriv ℝ m (g k) p‖ ≤ C * (1 / 2 : ℝ) ^ k)
    (n : ℕ) :
    ContDiffOn ℝ n (fun q => ∑' k, g k q) (openBox r) := by
  have hUopen : IsOpen (openBox r) := isOpen_openBox r
  have hUpre : IsPreconnected (openBox r) := isPreconnected_openBox r
  rw [← WithTop.coe_natCast, contDiffOn_iff_continuousOn_differentiableOn hUopen.uniqueDiffOn]
  constructor
  · intro m hm
    obtain ⟨Cm, hCm⟩ := hbound m
    have hEq : EqOn (iteratedFDerivWithin ℝ m (fun q => ∑' k, g k q) (openBox r))
        (fun q => ∑' k, iteratedFDeriv ℝ m (g k) q) (openBox r) := by
      intro q hq
      rw [iteratedFDerivWithin_of_isOpen m hUopen hq]
      exact iteratedFDeriv_tsum_on_openBox hgsmooth hbound m q hq
    refine (continuousOn_tsum (fun k => ?_) (summable_geom_mul Cm) (fun k q hq => hCm k q hq)).congr hEq
    have hcd : ContDiffOn ℝ m (g k) (openBox r) :=
      (hgsmooth k m).mono (openBox_subset_upperHalfPlane r)
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ m (g k) (openBox r)) (openBox r) :=
      hcd.continuousOn_iteratedFDerivWithin le_rfl hUopen.uniqueDiffOn
    exact hcont.congr fun q hq => (iteratedFDerivWithin_of_isOpen m hUopen hq).symm
  · intro m hm
    obtain ⟨Cm, hCm⟩ := hbound m
    obtain ⟨Cm1, hCm1⟩ := hbound (m + 1)
    intro p hp
    have hEq : iteratedFDerivWithin ℝ m (fun q => ∑' k, g k q) (openBox r) =ᶠ[𝓝 p]
        fun q => ∑' k, iteratedFDeriv ℝ m (g k) q := by
      filter_upwards [hUopen.mem_nhds hp] with q hq
      rw [iteratedFDerivWithin_of_isOpen m hUopen hq]
      exact iteratedFDeriv_tsum_on_openBox hgsmooth hbound m q hq
    have hHasDeriv : HasFDerivAt (fun q => ∑' k, iteratedFDeriv ℝ m (g k) q)
        (∑' k, fderiv ℝ (iteratedFDeriv ℝ m (g k)) p) p := by
      refine hasFDerivAt_tsum_of_isPreconnected (summable_geom_mul Cm1) hUopen hUpre ?_ ?_ hp ?_ hp
      · intro k q hq
        exact (differentiableAt_iteratedFDeriv_of_contDiffOn (hgsmooth k (m + 1))
          (openBox_subset_upperHalfPlane r hq)).hasFDerivAt
      · intro k q hq
        rw [norm_fderiv_iteratedFDeriv]
        exact hCm1 k q hq
      · exact Summable.of_norm_bounded (summable_geom_mul Cm) fun k => hCm k p hp
    exact (hHasDeriv.congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt

end OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2

open OMA.Proof_wpc_isometric_immersion_hyperbolic_plane_r4_R1_H2 in
theorem OMA.solution : OMA.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1.H2 := by
  intro F hsmooth hcauchy
  let g : ℕ → E → G := fun k q => F (k + 1) q - F k q
  let S : E → G := fun q => ∑' k, g k q
  let f : E → G := fun q => F 0 q + S q
  have hgsmooth : ∀ k n : ℕ, ContDiffOn ℝ n (g k) upperHalfPlane := fun k n =>
    (hsmooth (k + 1) n).sub (hsmooth k n)
  have hbound : ∀ r m : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ p ∈ openBox r,
      ‖iteratedFDeriv ℝ m (g k) p‖ ≤ C * (1 / 2 : ℝ) ^ k := by
    intro r m
    obtain ⟨C, hC⟩ := hcauchy m r
    refine ⟨C, fun k p hp => ?_⟩
    obtain ⟨h1, h2, h3⟩ := mem_openBox_bounds hp
    exact hC k p (openBox_subset_upperHalfPlane r hp) h1 h2 h3
  refine ⟨f, ?_, ?_⟩
  · intro n
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨r, hr⟩ := exists_openBox_mem hp
    refine ⟨openBox r, isOpen_openBox r, hr, ?_⟩
    have hS : ContDiffOn ℝ n S (openBox r) := contDiffOn_tsum_openBox hgsmooth (hbound r) n
    have hF0 : ContDiffOn ℝ n (F 0) (openBox r) := (hsmooth 0 n).mono (openBox_subset_upperHalfPlane r)
    exact (hF0.add hS).mono Set.inter_subset_right
  · intro p hp v
    obtain ⟨r, hr⟩ := exists_openBox_mem hp
    obtain ⟨C0, hC0⟩ := hbound r 0
    obtain ⟨C1, hC1⟩ := hbound r 1
    have hUopen : IsOpen (openBox r) := isOpen_openBox r
    have hUpre : IsPreconnected (openBox r) := isPreconnected_openBox r
    have hHasS : HasFDerivAt S (∑' k, fderiv ℝ (g k) p) p := by
      refine hasFDerivAt_tsum_of_isPreconnected (summable_geom_mul C1) hUopen hUpre ?_ ?_ hr ?_ hr
      · intro k q hq
        have hcd : ContDiffAt ℝ (1 : ℕ) (g k) q :=
          (hgsmooth k 1).contDiffAt (isOpen_upperHalfPlane.mem_nhds (openBox_subset_upperHalfPlane r hq))
        exact (hcd.differentiableAt (by simp)).hasFDerivAt
      · intro k q hq
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hC1 k q hq
      · exact Summable.of_norm_bounded (summable_geom_mul C0) fun k => by
          simpa only [norm_iteratedFDeriv_zero] using hC0 k p hr
    have hHasF0 : HasFDerivAt (F 0) (fderiv ℝ (F 0) p) p :=
      (((hsmooth 0 1).contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hHasf : HasFDerivAt f (fderiv ℝ (F 0) p + ∑' k, fderiv ℝ (g k) p) p :=
      hHasF0.add hHasS
    have hSum : Summable (fun k => fderiv ℝ (g k) p) :=
      Summable.of_norm_bounded (summable_geom_mul C1) fun k => by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hC1 k p hr
    have hTendstoFderiv : Tendsto (fun k => fderiv ℝ (F k) p) atTop (𝓝 (fderiv ℝ f p)) := by
      rw [hHasf.fderiv]
      have hPartial : Tendsto (fun k => fderiv ℝ (F 0) p + ∑ i ∈ Finset.range k, fderiv ℝ (g i) p)
          atTop (𝓝 (fderiv ℝ (F 0) p + ∑' k, fderiv ℝ (g k) p)) :=
        tendsto_const_nhds.add hSum.hasSum.tendsto_sum_nat
      refine hPartial.congr fun k => ?_
      have htele : ∀ i : ℕ, fderiv ℝ (g i) p = fderiv ℝ (F (i + 1)) p - fderiv ℝ (F i) p := by
        intro i
        have hd1 : DifferentiableAt ℝ (F (i + 1)) p :=
          ((hsmooth (i + 1) 1).contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)).differentiableAt (by simp)
        have hd0 : DifferentiableAt ℝ (F i) p :=
          ((hsmooth i 1).contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)).differentiableAt (by simp)
        exact fderiv_sub hd1 hd0
      simp_rw [htele, Finset.sum_range_sub (fun i => fderiv ℝ (F i) p)]
      abel
    have hcont : Continuous (fun L : E →L[ℝ] G => ‖L v‖ ^ 2) :=
      ((ContinuousLinearMap.apply ℝ G v).continuous.norm).pow 2
    exact (hcont.tendsto (fderiv ℝ f p)).comp hTendstoFderiv
