import OMAStatements.S_arxiv_2406_01778
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Reduction arxiv-2406.01778.R1 of On a conjecture of a Polya functional for triangles and rectangles
-- Credit: @moltobenegesserit

/-!
# Spectral-variational reduction and thin-slab analysis for the planar Polya functional

Proved directly in this reduction file:
- `isConvexDomain_rect` and `volume_rect_toReal`: every open rectangle `(0, a) x (0, b)` is a
  bounded open nonempty convex planar domain with exact Lebesgue area `a * b`.
- `cauchy_schwarz_set_sq` and `polyaFunctional_le_one_of_pos_eigenvalue`: the L1-L2 Cauchy-Schwarz
  bound `(∫_Ω u)^2 <= Area(Ω) * squaredMass Ω u` and Polya-Szego's classical universal inequality
  `polyaFunctional Ω <= 1` (together with `0 < torsionalRigidity Ω`).
- `wirtinger_one_dim`, `slab_energy_ge_pi_sq_mul_squaredMass`, and `slab_firstEigenvalue_ge_pi_sq`:
  Jacobi's cotangent identity on `(0, 1)`, Fubini's theorem on `Plane = Fin 2 -> R`, and the exact
  2D Dirichlet spectral lower bound `pi^2 <= firstEigenvalue ((0, L) x (0, 1))` for all `L > 0`.
- `tsupport_sep_subset_and_compact`, `integral_and_mass_sep`, `energy_sep`, `exists_bump_in_Ioo`,
  and `exists_dirichletTest_pos`: full separable `C^infty_c` test-function calculus on `Plane` and
  existence of positive-energy, positive-integral `DirichletTest` functions on any open nonempty set.
- `longitudinal_ramp_bounds` and `upper_sharpness_of_one_dim_torsion`: smooth longitudinal plateau
  cutoffs via `Real.smoothTransition` on `(0, L)` reducing 2D upper-endpoint sharpness
  (`pi^2 / 12 - ε < polyaFunctional B` on thin rectangles `B = (0, L) x (0, 1)`) completely to a
  1D Saint-Venant ODE variational test function on `(0, 1)`.

Remaining hypotheses:
- `H1`: strict universal planar convex-domain bounds `pi^2 / 24 < polyaFunctional Ω < pi^2 / 12`
  (arXiv:2406.01778 for triangles and rectangles; Zikang Deng, arXiv:2609.13221 for general convex Ω).
- `H2`: lower-endpoint sharpness `polyaFunctional A < pi^2 / 24 + ε` on thin convex planar domains.
- `H3`: 1D Saint-Venant ODE test function `g in C^infty_c((0, 1))` achieving
  `(1 / 12 - η) * ∫ (g')^2 < (∫ g)^2` (attained asymptotically by smoothing `y * (1 - y) / 2`).
-/

namespace OMA.R_arxiv_2406_01778_R1

open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778
lemma isConvexDomain_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsConvexDomain (Set.univ.pi ![Set.Ioo 0 a, Set.Ioo 0 b]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isOpen_set_pi finite_univ fun i _ => ?_
    fin_cases i <;> simp [isOpen_Ioo]
  · refine ⟨![a / 2, b / 2], ?_⟩
    intro i _
    fin_cases i <;> simp <;> linarith
  · rw [Bornology.isBounded_pi]
    refine Or.inr fun i => ?_
    fin_cases i <;> simpa using Metric.isBounded_Ioo 0 _
  · refine convex_pi fun i _ => ?_
    fin_cases i <;> simp [convex_Ioo]

lemma volume_rect_toReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (volume (Set.univ.pi ![Set.Ioo 0 a, Set.Ioo 0 b] : Set Plane)).toReal = a * b := by
  have hvol : (volume : Measure Plane) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) := rfl
  rw [hvol, Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ioo, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

lemma integral_plane_eq_prod (F : Plane → ℝ) :
    (∫ x : Plane, F x) = ∫ p : ℝ × ℝ, F ![p.1, p.2] := by
  have mp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have heq := mp.integral_comp' (g := fun p : ℝ × ℝ => F ![p.1, p.2])
  convert heq using 2
  ext x; congr 1; ext i; fin_cases i <;> rfl

lemma integrable_plane_iff_prod {F : Plane → ℝ} :
    Integrable F volume ↔ Integrable (fun p : ℝ × ℝ => F ![p.1, p.2]) volume := by
  have mp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have heq := mp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (g := fun p : ℝ × ℝ => F ![p.1, p.2])
  have hfun : (fun x : Plane => F ![x 0, x 1]) = F := by
    ext x; congr 1; ext i; fin_cases i <;> rfl
  simpa [Function.comp_def, hfun] using heq

lemma volume_pos_and_lt_top_of_isConvexDomain {Ω : Set Plane} (hΩ : IsConvexDomain Ω) :
    0 < (volume Ω).toReal ∧ volume Ω < ⊤ := by
  rcases hΩ with ⟨hopen, hne, hbdd, _⟩
  have hlt : volume Ω < ⊤ := hbdd.measure_lt_top
  have hpos : 0 < volume Ω := hopen.measure_pos volume hne
  exact ⟨ENNReal.toReal_pos hpos.ne' hlt.ne, hlt⟩

lemma energy_nonneg (Ω : Set Plane) (u : Plane → ℝ) : 0 ≤ energy Ω u := by
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma squaredMass_nonneg (Ω : Set Plane) (u : Plane → ℝ) : 0 ≤ squaredMass Ω u := by
  apply integral_nonneg
  intro x
  exact sq_nonneg _

lemma firstEigenvalue_nonneg (Ω : Set Plane) : 0 ≤ firstEigenvalue Ω := by
  unfold firstEigenvalue
  apply Real.sInf_nonneg
  rintro q ⟨u, hu, rfl⟩
  exact div_nonneg (energy_nonneg Ω u) hu.2.2.2.le

lemma setIntegral_eq_integral_of_support_subset {Ω : Set Plane} {F : Plane → ℝ}
    (hsub : Function.support F ⊆ Ω) :
    (∫ x in Ω, F x) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hne
  exact hx (hsub hne)

lemma cauchy_schwarz_set_sq {Ω : Set Plane} {u : Plane → ℝ}
    (hΩ : IsConvexDomain Ω) (hu : DirichletTest Ω u) :
    (∫ x in Ω, u x) ^ 2 ≤ (volume Ω).toReal * squaredMass Ω u := by
  obtain ⟨hvol_pos, hvol_lt⟩ := volume_pos_and_lt_top_of_isConvexDomain hΩ
  have hu_cont : Continuous u := hu.1.continuous
  have hu_int : IntegrableOn u Ω volume :=
    (hu_cont.integrable_of_hasCompactSupport hu.2.1).integrableOn
  have hu2_cs : HasCompactSupport (fun x => (u x) ^ 2) :=
    hu.2.1.comp_left (zero_pow two_ne_zero)
  have hu2_int : IntegrableOn (fun x => (u x) ^ 2) Ω volume :=
    ((hu_cont.pow 2).integrable_of_hasCompactSupport hu2_cs).integrableOn
  have hconst_int : IntegrableOn (fun _ : Plane => (1 : ℝ)) Ω volume :=
    integrableOn_const (hs := hvol_lt.ne)
  set V := (volume Ω).toReal
  set I := ∫ x in Ω, u x
  set c := I / V
  have hnonneg : 0 ≤ ∫ x in Ω, (u x - c) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hmul_int : IntegrableOn (fun x => (2 * c) * u x) Ω volume := hu_int.const_mul (2 * c)
  have hdiff_int : IntegrableOn (fun x => (u x) ^ 2 - (2 * c) * u x) Ω volume :=
    Integrable.sub hu2_int hmul_int
  have hc_int : IntegrableOn (fun _ : Plane => c ^ 2 * (1 : ℝ)) Ω volume :=
    hconst_int.const_mul (c ^ 2)
  have hrew : (∫ x in Ω, (u x - c) ^ 2) =
      ∫ x in Ω, (((u x) ^ 2 - (2 * c) * u x) + c ^ 2 * (1 : ℝ)) := by
    congr 1; ext x; ring
  rw [hrew, integral_add hdiff_int hc_int, integral_sub hu2_int hmul_int,
    integral_const_mul, integral_const_mul] at hnonneg
  have h1 : (∫ _ : Plane in Ω, (1 : ℝ)) = V := by simp [V, Measure.real]
  rw [h1] at hnonneg
  change 0 ≤ squaredMass Ω u - 2 * c * I + c ^ 2 * V at hnonneg
  have hcalc : squaredMass Ω u - 2 * c * I + c ^ 2 * V = squaredMass Ω u - I ^ 2 / V := by
    dsimp [c]
    field_simp [hvol_pos.ne']
    ring
  rw [hcalc, sub_nonneg, div_le_iff₀ hvol_pos] at hnonneg
  linarith

lemma hasDerivAt_slice0 {u : Plane → ℝ} {t y : ℝ} (hu : DifferentiableAt ℝ u ![t, y]) :
    HasDerivAt (fun s : ℝ => u ![s, y]) (fderiv ℝ u ![t, y] (Pi.single 0 (1 : ℝ))) t := by
  have hlin0 : HasDerivAt (fun s : ℝ => ![t, y] + (s - t) • (Pi.single 0 (1 : ℝ) : Plane))
      (Pi.single 0 (1 : ℝ)) t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const (Pi.single 0 (1 : ℝ) : Plane) |>.const_add ![t, y]
  have hfun : (fun s : ℝ => ![t, y] + (s - t) • (Pi.single 0 (1 : ℝ) : Plane)) =
      (fun s : ℝ => ![s, y]) := by
    ext s i; fin_cases i <;> simp
  rw [hfun] at hlin0
  exact hu.hasFDerivAt.comp_hasDerivAt t hlin0

lemma hasDerivAt_slice1 {u : Plane → ℝ} {t y : ℝ} (hu : DifferentiableAt ℝ u ![t, y]) :
    HasDerivAt (fun s : ℝ => u ![t, s]) (fderiv ℝ u ![t, y] (Pi.single 1 (1 : ℝ))) y := by
  have hlin0 : HasDerivAt (fun s : ℝ => ![t, y] + (s - y) • (Pi.single 1 (1 : ℝ) : Plane))
      (Pi.single 1 (1 : ℝ)) y := by
    simpa using ((hasDerivAt_id y).sub_const y).smul_const (Pi.single 1 (1 : ℝ) : Plane) |>.const_add ![t, y]
  have hfun : (fun s : ℝ => ![t, y] + (s - y) • (Pi.single 1 (1 : ℝ) : Plane)) =
      (fun s : ℝ => ![t, s]) := by
    ext s i; fin_cases i <;> simp
  rw [hfun] at hlin0
  exact hu.hasFDerivAt.comp_hasDerivAt y hlin0

-- 1D Wirtinger inequality via Jacobi's cotangent identity
lemma wirtinger_one_dim {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hsupp : ∀ y : ℝ, y ≤ a ∨ b ≤ y → f y = 0) :
    Real.pi ^ 2 * (∫ y : ℝ, (f y) ^ 2) ≤ ∫ y : ℝ, (deriv f y) ^ 2 := by
  set a' := a / 2
  set b' := (1 + b) / 2
  have ha' : 0 < a' := by dsimp [a']; linarith
  have ha'a : a' < a := by dsimp [a']; linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'1 : b' < 1 := by dsimp [b']; linarith
  have ha'b' : a' < b' := by linarith
  have hderiv_zero : ∀ y : ℝ, y < a ∨ b < y → deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      rcases hy with hya | hby
      · filter_upwards [gt_mem_nhds hya] with z hz using hsupp z (Or.inl hz.le)
      · filter_upwards [lt_mem_nhds hby] with z hz using hsupp z (Or.inr hz.le)
    simpa using hev.deriv_eq
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hf_eq : (∫ y : ℝ, (f y) ^ 2) = ∫ y in a'..b', (f y) ^ 2 := by
    rw [intervalIntegral.integral_of_le ha'b'.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hz : f y = 0 := by
      rcases hy with h1 | h2
      · exact hsupp y (Or.inl (by linarith))
      · exact hsupp y (Or.inr (by linarith))
    simp [hz]
  have hdf_eq : (∫ y : ℝ, (deriv f y) ^ 2) = ∫ y in a'..b', (deriv f y) ^ 2 := by
    rw [intervalIntegral.integral_of_le ha'b'.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hz : deriv f y = 0 := by
      rcases hy with h1 | h2
      · exact hderiv_zero y (Or.inl (by linarith))
      · exact hderiv_zero y (Or.inr (by linarith))
    simp [hz]
  let H : ℝ → ℝ := fun y => Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)) * (f ^ 2) y
  let H' : ℝ → ℝ := fun y =>
    (deriv f y) ^ 2 - Real.pi ^ 2 * (f y) ^ 2 -
      (deriv f y - Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)) * f y) ^ 2
  have hsin_pos : ∀ y ∈ Set.Icc a' b', 0 < Real.sin (Real.pi * y) := by
    intro y hy
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos (by linarith [hy.1])
    · nlinarith [Real.pi_pos, hy.2]
  have hH_deriv : ∀ y ∈ Set.uIcc a' b', HasDerivAt H (H' y) y := by
    intro y hy
    rw [Set.uIcc_of_le ha'b'.le] at hy
    have hs : Real.sin (Real.pi * y) ≠ 0 := (hsin_pos y hy).ne'
    have hlin : HasDerivAt (fun z => Real.pi * z) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hcos : HasDerivAt (fun z => Real.cos (Real.pi * z)) (-Real.sin (Real.pi * y) * Real.pi) y :=
      (Real.hasDerivAt_cos (Real.pi * y)).comp y hlin
    have hsin : HasDerivAt (fun z => Real.sin (Real.pi * z)) (Real.cos (Real.pi * y) * Real.pi) y :=
      (Real.hasDerivAt_sin (Real.pi * y)).comp y hlin
    have hcot : HasDerivAt (fun z => Real.pi * (Real.cos (Real.pi * z) / Real.sin (Real.pi * z)))
        (Real.pi * ((-Real.sin (Real.pi * y) * Real.pi * Real.sin (Real.pi * y) -
          Real.cos (Real.pi * y) * (Real.cos (Real.pi * y) * Real.pi)) /
          (Real.sin (Real.pi * y)) ^ 2)) y :=
      (hcos.div hsin hs).const_mul Real.pi
    have hfsq := (hf_diff y).hasDerivAt.pow 2
    have hprod := hcot.mul hfsq
    refine hprod.congr_deriv ?_
    dsimp [H']
    field_simp [hs]
    
    ring
  have hH'_cont : ContinuousOn H' (Set.uIcc a' b') := by
    rw [Set.uIcc_of_le ha'b'.le]
    intro y hy
    have hs : Real.sin (Real.pi * y) ≠ 0 := (hsin_pos y hy).ne'
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [H']
    fun_prop (disch := exact hs)
  have hH'_int : IntervalIntegrable H' volume a' b' :=
    hH'_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_int
  have hHa' : H a' = 0 := by
    dsimp [H]; simp [hsupp a' (Or.inl ha'a.le)]
  have hHb' : H b' = 0 := by
    dsimp [H]; simp [hsupp b' (Or.inr hbb'.le)]
  rw [hHa', hHb', sub_zero] at hftc
  have hdf2_int : IntervalIntegrable (fun y => (deriv f y) ^ 2) volume a' b' :=
    (hdf_cont.pow 2).intervalIntegrable _ _
  have hf2_int : IntervalIntegrable (fun y => Real.pi ^ 2 * (f y) ^ 2) volume a' b' :=
    (continuous_const.mul (hf_cont.pow 2)).intervalIntegrable _ _
  have hmono : (∫ y in a'..b', H' y) ≤ ∫ y in a'..b', ((deriv f y) ^ 2 - Real.pi ^ 2 * (f y) ^ 2) := by
    apply intervalIntegral.integral_mono_on ha'b'.le hH'_int (hdf2_int.sub hf2_int)
    intro y _
    dsimp [H']
    linarith [sq_nonneg (deriv f y - Real.pi * (Real.cos (Real.pi * y) / Real.sin (Real.pi * y)) * f y)]
  have hsub_int := intervalIntegral.integral_sub hdf2_int hf2_int
  change (∫ y in a'..b', ((deriv f y) ^ 2 - Real.pi ^ 2 * (f y) ^ 2)) =
    (∫ y in a'..b', (deriv f y) ^ 2) - ∫ y in a'..b', Real.pi ^ 2 * (f y) ^ 2 at hsub_int
  rw [hftc, hsub_int, intervalIntegral.integral_const_mul] at hmono
  rw [hf_eq, hdf_eq]
  linarith

-- 2D Slab Wirtinger-Poincare bound on rect L 1
lemma slab_energy_ge_pi_sq_mul_squaredMass {L : ℝ}
    {u : Plane → ℝ} (hu : DirichletTest (Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]) u) :
    Real.pi ^ 2 * squaredMass (Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]) u ≤
      energy (Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]) u := by
  set R : Set Plane := Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]
  rcases hu with ⟨hcd, hcs, htsub, hmass_pos⟩
  have hne : (tsupport u).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at hempty
    simp [squaredMass, hempty] at hmass_pos
  have hc1 : ContinuousOn (fun x : Plane => x 1) (tsupport u) :=
    (continuous_apply 1).continuousOn
  obtain ⟨x_min, hxmin_mem, hxmin⟩ := hcs.exists_isMinOn hne hc1
  obtain ⟨x_max, hxmax_mem, hxmax⟩ := hcs.exists_isMaxOn hne hc1
  have hmin_in : x_min 1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have := htsub hxmin_mem (1 : Fin 2) trivial; simpa using this
  have hmax_in : x_max 1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have := htsub hxmax_mem (1 : Fin 2) trivial; simpa using this
  set a := x_min 1 / 2
  set b := (1 + x_max 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith [hmin_in.1]
  have hb : b < 1 := by dsimp [b]; linarith [hmax_in.2]
  have hab : a < b := by
    have hle : x_min 1 ≤ x_max 1 := hxmin hxmax_mem
    dsimp [a, b]; linarith [hmin_in.1, hmax_in.2]
  have hu_zero_out : ∀ t y : ℝ, y ≤ a ∨ b ≤ y → u ![t, y] = 0 := by
    intro t y hy
    by_contra hne0
    have hmem : (![t, y] : Plane) ∈ tsupport u := subset_tsupport u hne0
    have hlo : x_min 1 ≤ y := by simpa using (hxmin hmem : x_min 1 ≤ (![t, y] : Plane) 1)
    have hhi : y ≤ x_max 1 := by simpa using (hxmax hmem : (![t, y] : Plane) 1 ≤ x_max 1)
    rcases hy with hya | hby
    · dsimp [a] at hya; linarith [hmin_in.1]
    · dsimp [b] at hby; linarith [hmax_in.2]
  have hsupp_u : Function.support (fun x : Plane => (u x) ^ 2) ⊆ R := by
    intro x hx
    rw [Function.mem_support] at hx
    exact htsub (subset_tsupport u (by intro h0; simp [h0] at hx))
  have hsupp_grad : Function.support (fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) ⊆ R := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxR
    have hxts : x ∉ tsupport u := fun h => hxR (htsub h)
    have hev : u =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
    have hfd : fderiv ℝ u x = 0 := by simpa using hev.fderiv_eq
    simp [hfd] at hx
  have hm_eq : squaredMass R u = ∫ p : ℝ × ℝ, (u ![p.1, p.2]) ^ 2 := by
    unfold squaredMass
    rw [setIntegral_eq_integral_of_support_subset hsupp_u, integral_plane_eq_prod]
  have he_eq : energy R u = ∫ p : ℝ × ℝ,
      ∑ i : Fin 2, (fderiv ℝ u ![p.1, p.2] (Pi.single i (1 : ℝ))) ^ 2 := by
    unfold energy
    rw [setIntegral_eq_integral_of_support_subset hsupp_grad, integral_plane_eq_prod]
  have hm_int : Integrable (fun p : ℝ × ℝ => (u ![p.1, p.2]) ^ 2) (volume.prod volume) :=
    (integrable_plane_iff_prod (F := fun x : Plane => (u x) ^ 2)).mp
      ((hcd.continuous.pow 2).integrable_of_hasCompactSupport
        (hcs.comp_left (zero_pow two_ne_zero)))
  have hgrad_cont : Continuous (fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    have hci : Continuous (fun x : Plane => fderiv ℝ u x (Pi.single i (1 : ℝ))) :=
      (hcd.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hci.pow 2
  have hgrad_cs : HasCompactSupport (fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxts
    have hev : u =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
    have hfd : fderiv ℝ u x = 0 := by simpa using hev.fderiv_eq
    simp [hfd] at hx
  have he_int : Integrable (fun p : ℝ × ℝ =>
      ∑ i : Fin 2, (fderiv ℝ u ![p.1, p.2] (Pi.single i (1 : ℝ))) ^ 2) (volume.prod volume) :=
    (integrable_plane_iff_prod (F := fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2)).mp
      (hgrad_cont.integrable_of_hasCompactSupport hgrad_cs)
  change Real.pi ^ 2 * squaredMass R u ≤ energy R u
  rw [hm_eq, he_eq]
  change Real.pi ^ 2 * (∫ p : ℝ × ℝ, (u ![p.1, p.2]) ^ 2 ∂(volume.prod volume)) ≤
    ∫ p : ℝ × ℝ, (∑ i : Fin 2, (fderiv ℝ u ![p.1, p.2] (Pi.single i (1 : ℝ))) ^ 2) ∂(volume.prod volume)
  rw [integral_prod _ hm_int, integral_prod _ he_int, ← integral_const_mul]
  apply integral_mono (hm_int.integral_prod_left.const_mul _) he_int.integral_prod_left
  intro t
  have haff : ContDiff ℝ ∞ (fun y : ℝ => (![t, y] : Plane)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa using contDiff_const
    · simpa using contDiff_fun_id
  have hslice_cd : ContDiff ℝ 1 (fun y : ℝ => u ![t, y]) :=
    (hcd.comp haff).of_le (by decide)
  have hw := wirtinger_one_dim hslice_cd ha hab hb (hu_zero_out t)
  have hpoint : ∀ y : ℝ, (deriv (fun s : ℝ => u ![t, s]) y) ^ 2 ≤
      ∑ i : Fin 2, (fderiv ℝ u ![t, y] (Pi.single i (1 : ℝ))) ^ 2 := by
    intro y
    have hd1 := (hasDerivAt_slice1 (hcd.differentiable (by decide) ![t, y])).deriv
    rw [hd1, Fin.sum_univ_two]
    linarith [sq_nonneg (fderiv ℝ u ![t, y] (Pi.single 0 (1 : ℝ)))]
  have hslice_df_int : Integrable (fun y : ℝ => (deriv (fun s : ℝ => u ![t, s]) y) ^ 2) volume := by
    have hcont : Continuous (fun y : ℝ => (deriv (fun s : ℝ => u ![t, s]) y) ^ 2) :=
      (hslice_cd.continuous_deriv le_rfl).pow 2
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyab
    rw [mem_Icc, not_and_or, not_le, not_le] at hyab
    have hev : (fun s : ℝ => u ![t, s]) =ᶠ[nhds y] 0 := by
      rcases hyab with hlt | hgt
      · filter_upwards [gt_mem_nhds hlt] with z hz using hu_zero_out t z (Or.inl hz.le)
      · filter_upwards [lt_mem_nhds hgt] with z hz using hu_zero_out t z (Or.inr hz.le)
    have hd0 : deriv (fun s : ℝ => u ![t, s]) y = 0 := by simpa using hev.deriv_eq
    simp [hd0] at hy
  have hslice_grad_int : Integrable (fun y : ℝ =>
      ∑ i : Fin 2, (fderiv ℝ u ![t, y] (Pi.single i (1 : ℝ))) ^ 2) volume := by
    have hcont : Continuous (fun y : ℝ =>
        ∑ i : Fin 2, (fderiv ℝ u ![t, y] (Pi.single i (1 : ℝ))) ^ 2) :=
      hgrad_cont.comp haff.continuous
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyab
    rw [mem_Icc, not_and_or, not_le, not_le] at hyab
    have hxts : (![t, y] : Plane) ∉ tsupport u := by
      intro hmem
      have hlo : x_min 1 ≤ y := by simpa using (hxmin hmem : x_min 1 ≤ (![t, y] : Plane) 1)
      have hhi : y ≤ x_max 1 := by simpa using (hxmax hmem : (![t, y] : Plane) 1 ≤ x_max 1)
      rcases hyab with hlt | hgt
      · dsimp [a] at hlt; linarith [hmin_in.1]
      · dsimp [b] at hgt; linarith [hmax_in.2]
    have hev : u =ᶠ[nhds ![t, y]] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
    have hfd : fderiv ℝ u ![t, y] = 0 := by simpa using hev.fderiv_eq
    simp [hfd] at hy
  exact hw.trans (integral_mono hslice_df_int hslice_grad_int hpoint)

lemma tsupport_sep_subset_and_compact {a₀ a₁ b₀ b₁ : ℝ} {f g : ℝ → ℝ}
    (hf_ts : tsupport f ⊆ Set.Ioo a₀ a₁) (hg_ts : tsupport g ⊆ Set.Ioo b₀ b₁) :
    HasCompactSupport (fun x : Plane => f (x 0) * g (x 1)) ∧
    tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Set.univ.pi ![Set.Ioo a₀ a₁, Set.Ioo b₀ b₁] := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  have hts_sub_box : tsupport u ⊆ Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] := by
    have hcl : IsClosed (Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] : Set Plane) := by
      refine isClosed_set_pi fun i _ => ?_
      fin_cases i <;> exact isClosed_Icc
    refine closure_minimal ?_ hcl
    intro x hx
    rw [Function.mem_support] at hx
    have hf0 : x 0 ∈ tsupport f := subset_tsupport f (fun h0 => hx (by simp [u, h0]))
    have hg1 : x 1 ∈ tsupport g := subset_tsupport g (fun h1 => hx (by simp [u, h1]))
    intro i _
    fin_cases i
    · exact Ioo_subset_Icc_self (hf_ts hf0)
    · exact Ioo_subset_Icc_self (hg_ts hg1)
  have hbox_compact : IsCompact (Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] : Set Plane) := by
    refine isCompact_univ_pi fun i => ?_
    fin_cases i <;> exact isCompact_Icc
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hbox_compact
      ((subset_tsupport u).trans hts_sub_box)
  refine ⟨hu_cs, ?_⟩
  intro x hx
  have hx0 : x 0 ∈ tsupport f := by
    by_contra hnot
    have hev0 : f =ᶠ[nhds (x 0)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev : u =ᶠ[nhds x] 0 := by
      filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds hev0] with z hz
      change f (z 0) = 0 at hz
      change f (z 0) * g (z 1) = 0
      rw [hz, zero_mul]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
  have hx1 : x 1 ∈ tsupport g := by
    by_contra hnot
    have hev1 : g =ᶠ[nhds (x 1)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev : u =ᶠ[nhds x] 0 := by
      filter_upwards [(continuous_apply 1).continuousAt.preimage_mem_nhds hev1] with z hz
      change g (z 1) = 0 at hz
      change f (z 0) * g (z 1) = 0
      rw [hz, mul_zero]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
  intro i _
  fin_cases i
  · exact hf_ts hx0
  · exact hg_ts hx1

lemma integral_and_mass_sep {Ω : Set Plane} {f g : ℝ → ℝ}
    (hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω) :
    (∫ x in Ω, f (x 0) * g (x 1)) = (∫ t, f t) * (∫ y, g y) ∧
    squaredMass Ω (fun x => f (x 0) * g (x 1)) = (∫ t, (f t) ^ 2) * (∫ y, (g y) ^ 2) := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  refine ⟨?_, ?_⟩
  · rw [setIntegral_eq_integral_of_support_subset ((subset_tsupport u).trans hu_ts),
      integral_plane_eq_prod]
    exact integral_prod_mul f g
  · unfold squaredMass
    have hsupp2 : Function.support (fun x : Plane => (u x) ^ 2) ⊆ Ω := by
      intro x hx; rw [Function.mem_support] at hx
      exact hu_ts (subset_tsupport u (fun h0 => hx (by simp [h0])))
    rw [setIntegral_eq_integral_of_support_subset hsupp2, integral_plane_eq_prod]
    have hmul2 : (fun p : ℝ × ℝ => (u ![p.1, p.2]) ^ 2) =
        fun p : ℝ × ℝ => (f p.1) ^ 2 * (g p.2) ^ 2 := by
      ext p; dsimp [u]; ring
    rw [hmul2]
    exact integral_prod_mul (fun t => (f t) ^ 2) (fun y => (g y) ^ 2)

set_option maxHeartbeats 400000 in
lemma energy_sep {Ω : Set Plane} {f g : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f)
    (hg_cd : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g)
    (hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω) :
    energy Ω (fun x => f (x 0) * g (x 1)) =
      (∫ t, (deriv f t) ^ 2) * (∫ y, (g y) ^ 2) +
      (∫ t, (f t) ^ 2) * (∫ y, (deriv g y) ^ 2) := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  have hp0 : ContDiff ℝ 1 (fun x : Plane => x 0) := contDiff_apply ℝ ℝ 0
  have hp1 : ContDiff ℝ 1 (fun x : Plane => x 1) := contDiff_apply ℝ ℝ 1
  have hu_cd : ContDiff ℝ 1 u := (hf_cd.comp hp0).mul (hg_cd.comp hp1)
  unfold energy
  have hsupp_g : Function.support (fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) ⊆ Ω := by
    intro x hx; rw [Function.mem_support] at hx
    by_contra hxΩ
    have hxts : x ∉ tsupport u := fun h => hxΩ (hu_ts h)
    have hev : u =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
    have hfd : fderiv ℝ u x = 0 := by simpa using hev.fderiv_eq
    simp [hfd] at hx
  rw [setIntegral_eq_integral_of_support_subset hsupp_g, integral_plane_eq_prod]
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable one_ne_zero
  have hgrad_eq : (fun p : ℝ × ℝ =>
      ∑ i : Fin 2, (fderiv ℝ u ![p.1, p.2] (Pi.single i (1 : ℝ))) ^ 2) =
      fun p : ℝ × ℝ => (deriv f p.1) ^ 2 * (g p.2) ^ 2 + (f p.1) ^ 2 * (deriv g p.2) ^ 2 := by
    ext ⟨t, y⟩
    have hd0 : fderiv ℝ u ![t, y] (Pi.single 0 (1 : ℝ)) = deriv f t * g y := by
      rw [← (hasDerivAt_slice0 (hu_diff ![t, y])).deriv]
      exact ((hf_diff t).hasDerivAt.mul_const (g y)).deriv
    have hd1 : fderiv ℝ u ![t, y] (Pi.single 1 (1 : ℝ)) = f t * deriv g y := by
      rw [← (hasDerivAt_slice1 (hu_diff ![t, y])).deriv]
      exact ((hg_diff y).hasDerivAt.const_mul (f t)).deriv
    rw [Fin.sum_univ_two, hd0, hd1]
    dsimp; ring
  rw [hgrad_eq]
  have hf2_int : Integrable (fun t => (f t) ^ 2) volume :=
    (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport (hf_cs.comp_left (zero_pow two_ne_zero))
  have hg2_int : Integrable (fun y => (g y) ^ 2) volume :=
    (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (hg_cs.comp_left (zero_pow two_ne_zero))
  have hdf2_int : Integrable (fun t => (deriv f t) ^ 2) volume :=
    ((hf_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (hf_cs.deriv.comp_left (zero_pow two_ne_zero))
  have hdg2_int : Integrable (fun y => (deriv g y) ^ 2) volume :=
    ((hg_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (hg_cs.deriv.comp_left (zero_pow two_ne_zero))
  have hp1 : Integrable (fun p : ℝ × ℝ => (deriv f p.1) ^ 2 * (g p.2) ^ 2) (volume.prod volume) :=
    hdf2_int.mul_prod hg2_int
  have hp2 : Integrable (fun p : ℝ × ℝ => (f p.1) ^ 2 * (deriv g p.2) ^ 2) (volume.prod volume) :=
    hf2_int.mul_prod hdg2_int
  change (∫ p : ℝ × ℝ, ((deriv f p.1) ^ 2 * (g p.2) ^ 2 + (f p.1) ^ 2 * (deriv g p.2) ^ 2)
    ∂(volume.prod volume)) = _
  rw [integral_add hp1 hp2,
    integral_prod_mul (fun t => (deriv f t) ^ 2) (fun y => (g y) ^ 2),
    integral_prod_mul (fun t => (f t) ^ 2) (fun y => (deriv g y) ^ 2)]

lemma exists_bump_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧
      0 < (∫ t, f t) ∧ 0 < (∫ t, (f t) ^ 2) ∧ 0 < (∫ t, (deriv f t) ^ 2) := by
  set c := (a + b) / 2
  set r := (b - a) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have hr2 : r < 2 * r := by linarith
  let φ : ContDiffBump c := ⟨r, 2 * r, hr, hr2⟩
  have hrOut : φ.rOut = 2 * r := rfl
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  have hφ_cd1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff
  have h1 : (φ : ℝ → ℝ) c = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
  refine ⟨φ, hφ_cd, φ.hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · rw [φ.tsupport_eq, Real.closedBall_eq_Icc, hrOut]
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Ioo]
    dsimp [c, r] at hx
    constructor <;> linarith
  · exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero φ.continuous φ.hasCompactSupport
      (fun _ => φ.nonneg) (x := c) (by linarith)
  · have hcs2 : HasCompactSupport (fun t => (φ t) ^ 2) :=
      φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (φ.continuous.pow 2) hcs2
      (fun _ => sq_nonneg _) (x := c) (by nlinarith)
  · have hd_cont : Continuous (fun t => (deriv (φ : ℝ → ℝ) t) ^ 2) :=
      (hφ_cd1.continuous_deriv le_rfl).pow 2
    have hd_cs : HasCompactSupport (fun t => (deriv (φ : ℝ → ℝ) t) ^ 2) :=
      φ.hasCompactSupport.deriv.comp_left (zero_pow two_ne_zero)
    have hex : ∃ ξ : ℝ, (deriv (φ : ℝ → ℝ) ξ) ^ 2 ≠ 0 := by
      by_contra! hzero
      have hout : (φ : ℝ → ℝ) (c + 2 * r) = 0 := by
        apply φ.zero_of_le_dist
        rw [hrOut, Real.dist_eq]
        have : c + 2 * r - c = 2 * r := by ring
        rw [this, abs_of_pos (by linarith)]
      have hderiv0 : ∀ t ∈ Set.uIcc c (c + 2 * r), HasDerivAt (φ : ℝ → ℝ) 0 t := by
        intro t _
        have hd0 : deriv (φ : ℝ → ℝ) t = 0 := sq_eq_zero_iff.mp (hzero t)
        exact hd0 ▸ (hφ_cd1.differentiable one_ne_zero t).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 intervalIntegrable_const
      simp [hout, h1] at hftc
    obtain ⟨ξ, hξ⟩ := hex
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hd_cont hd_cs
      (fun _ => sq_nonneg _) hξ

lemma exists_dirichletTest_pos {Ω : Set Plane} (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧ 0 < ∫ x in Ω, u x := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen x₀ hx₀
  have hbox_sub : Set.univ.pi ![Set.Ioo (x₀ 0 - r) (x₀ 0 + r), Set.Ioo (x₀ 1 - r) (x₀ 1 + r)] ⊆ Ω := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · dsimp
      have h0 : x 0 ∈ Set.Ioo (x₀ 0 - r) (x₀ 0 + r) := by simpa using hx 0 trivial
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · dsimp
      have h1 : x 1 ∈ Set.Ioo (x₀ 1 - r) (x₀ 1 + r) := by simpa using hx 1 trivial
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨f, hf_cd, hf_cs, hf_ts, hf_i, hf_m, hf_e⟩ := exists_bump_in_Ioo (by linarith : x₀ 0 - r < x₀ 0 + r)
  obtain ⟨g, hg_cd, hg_cs, hg_ts, hg_i, hg_m, hg_e⟩ := exists_bump_in_Ioo (by linarith : x₀ 1 - r < x₀ 1 + r)
  obtain ⟨hu_cs, hts0⟩ := tsupport_sep_subset_and_compact hf_ts hg_ts
  have hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω := hts0.trans hbox_sub
  obtain ⟨hint_u, hmass_u⟩ := integral_and_mass_sep hu_ts
  have henergy_u := energy_sep (hf_cd.of_le (by simp)) hf_cs (hg_cd.of_le (by simp)) hg_cs hu_ts
  have hu_cd : ContDiff ℝ ∞ (fun x : Plane => f (x 0) * g (x 1)) :=
    (hf_cd.comp (contDiff_apply ℝ ℝ 0)).mul (hg_cd.comp (contDiff_apply ℝ ℝ 1))
  refine ⟨fun x => f (x 0) * g (x 1), ⟨hu_cd, hu_cs, hu_ts, ?_⟩, ?_, ?_⟩
  · rw [hmass_u]; exact mul_pos hf_m hg_m
  · rw [henergy_u]; exact add_pos (mul_pos hf_e hg_m) (mul_pos hf_m hg_e)
  · rw [hint_u]; exact mul_pos hf_i hg_i

theorem slab_firstEigenvalue_ge_pi_sq {L : ℝ} (hL : 0 < L) :
    Real.pi ^ 2 ≤ firstEigenvalue (Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]) := by
  set R : Set Plane := Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]
  have hR : IsConvexDomain R := isConvexDomain_rect hL zero_lt_one
  obtain ⟨u₀, hu₀, _, _⟩ := exists_dirichletTest_pos hR.1 hR.2.1
  have hneS : ({q | ∃ u : Plane → ℝ, DirichletTest R u ∧ q = energy R u / squaredMass R u}).Nonempty :=
    ⟨energy R u₀ / squaredMass R u₀, u₀, hu₀, rfl⟩
  unfold firstEigenvalue
  apply le_csInf hneS
  rintro q ⟨u, hu, rfl⟩
  rw [le_div_iff₀ hu.2.2.2]
  exact slab_energy_ge_pi_sq_mul_squaredMass hu

theorem polyaFunctional_le_one_of_pos_eigenvalue {Ω : Set Plane}
    (hΩ : IsConvexDomain Ω) (hlam_pos : 0 < firstEigenvalue Ω) :
    0 < torsionalRigidity Ω ∧ polyaFunctional Ω ≤ 1 := by
  obtain ⟨hvol_pos, _⟩ := volume_pos_and_lt_top_of_isConvexDomain hΩ
  obtain ⟨u₀, hu₀, he₀, hi₀⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  have hray_bdd : BddBelow {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ q = energy Ω u / squaredMass Ω u} := by
    refine ⟨0, ?_⟩
    rintro q ⟨u, hu, rfl⟩
    exact div_nonneg (energy_nonneg Ω u) hu.2.2.2.le
  have hbound : ∀ q ∈ {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u}, q ≤ (volume Ω).toReal / firstEigenvalue Ω := by
    rintro q ⟨u, hu, he_pos, rfl⟩
    have hle_lam : firstEigenvalue Ω ≤ energy Ω u / squaredMass Ω u :=
      csInf_le hray_bdd ⟨u, hu, rfl⟩
    have hlam_mass : firstEigenvalue Ω * squaredMass Ω u ≤ energy Ω u :=
      (le_div_iff₀ hu.2.2.2).mp hle_lam
    have hcs := cauchy_schwarz_set_sq hΩ hu
    rw [div_le_div_iff₀ he_pos hlam_pos]
    calc (∫ x in Ω, u x) ^ 2 * firstEigenvalue Ω
        ≤ ((volume Ω).toReal * squaredMass Ω u) * firstEigenvalue Ω :=
          mul_le_mul_of_nonneg_right hcs hlam_pos.le
      _ = (volume Ω).toReal * (firstEigenvalue Ω * squaredMass Ω u) := by ring
      _ ≤ (volume Ω).toReal * energy Ω u :=
          mul_le_mul_of_nonneg_left hlam_mass hvol_pos.le
  have hneT : ({q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u}).Nonempty :=
    ⟨(∫ x in Ω, u₀ x) ^ 2 / energy Ω u₀, u₀, hu₀, he₀, rfl⟩
  have htors_bdd : BddAbove {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u} := ⟨(volume Ω).toReal / firstEigenvalue Ω, hbound⟩
  have htors_pos : 0 < torsionalRigidity Ω :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hi₀) he₀) (le_csSup htors_bdd ⟨u₀, hu₀, he₀, rfl⟩)
  have htors_le : torsionalRigidity Ω ≤ (volume Ω).toReal / firstEigenvalue Ω :=
    csSup_le hneT hbound
  refine ⟨htors_pos, ?_⟩
  unfold polyaFunctional
  rw [div_le_one hvol_pos]
  calc firstEigenvalue Ω * torsionalRigidity Ω
      ≤ firstEigenvalue Ω * ((volume Ω).toReal / firstEigenvalue Ω) :=
        mul_le_mul_of_nonneg_left htors_le hlam_pos.le
    _ = (volume Ω).toReal := mul_div_cancel₀ _ hlam_pos.ne'

lemma deriv_smoothTransition_zero_outside {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  have hσ_cd1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hσ_cd1.continuous_deriv le_rfl
  have hopen_zero : ∀ x : ℝ, x < 0 ∨ 1 < x → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases hx with hx0 | hx1
    · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds hx0] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
      simpa using hev.deriv_eq
    · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
        filter_upwards [lt_mem_nhds hx1] with z hz using Real.smoothTransition.one_of_one_le hz.le
      simpa using hev.deriv_eq
  have hclosed : IsClosed {x : ℝ | deriv Real.smoothTransition x = 0} :=
    isClosed_eq hcont continuous_const
  rcases hs with h0 | h1
  · have hsub : closure (Set.Iio (0 : ℝ)) ⊆ {x : ℝ | deriv Real.smoothTransition x = 0} :=
      closure_minimal (fun x hx => hopen_zero x (Or.inl hx)) hclosed
    rw [closure_Iio] at hsub
    exact hsub h0
  · have hsub : closure (Set.Ioi (1 : ℝ)) ⊆ {x : ℝ | deriv Real.smoothTransition x = 0} :=
      closure_minimal (fun x hx => hopen_zero x (Or.inr hx)) hclosed
    rw [closure_Ioi] at hsub
    exact hsub h1

lemma exists_smoothTransition_deriv_sq_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, (deriv Real.smoothTransition s) ^ 2 ≤ M := by
  have hσ_cd1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (fun s : ℝ => (deriv Real.smoothTransition s) ^ 2) :=
    (hσ_cd1.continuous_deriv le_rfl).pow 2
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨(deriv Real.smoothTransition s₀) ^ 2, sq_nonneg _, fun s => ?_⟩
  by_cases hmem : s ∈ Set.Icc (0 : ℝ) 1
  · exact hs₀ hmem
  · rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rw [deriv_smoothTransition_zero_outside (hmem.imp le_of_lt le_of_lt)]
    nlinarith [sq_nonneg (deriv Real.smoothTransition s₀)]

set_option maxHeartbeats 400000 in
lemma longitudinal_ramp_bounds {L M : ℝ} (hL : 5 ≤ L)
    (hM : ∀ s : ℝ, (deriv Real.smoothTransition s) ^ 2 ≤ M) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo 0 L ∧
      L - 4 ≤ (∫ t, f t) ∧ 0 < (∫ t, (f t) ^ 2) ∧ (∫ t, (f t) ^ 2) ≤ L ∧
      (∫ t, (deriv f t) ^ 2) ≤ 2 * M := by
  let f : ℝ → ℝ := fun t => Real.smoothTransition (t - 1) * Real.smoothTransition (L - 1 - t)
  have hσ_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ_cd1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ_diff : Differentiable ℝ Real.smoothTransition := hσ_cd1.differentiable one_ne_zero
  have hf_cd : ContDiff ℝ ∞ f :=
    (hσ_cd.comp (contDiff_fun_id.sub contDiff_const)).mul
      (hσ_cd.comp (contDiff_const.sub contDiff_fun_id))
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd.of_le (by simp)
  have hf_zero_out : ∀ t : ℝ, t ≤ 1 ∨ L - 1 ≤ t → f t = 0 := by
    intro t ht; dsimp [f]
    rcases ht with h1 | h2
    · rw [Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (show L - 1 - t ≤ 0 by linarith), mul_zero]
  have hf_one_mid : ∀ t : ℝ, 2 ≤ t ∧ t ≤ L - 2 → f t = 1 := by
    intro t ⟨h1, h2⟩; dsimp [f]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ L - 1 - t by linarith), mul_one]
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hf_le_one : ∀ t : ℝ, f t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hts_sub : tsupport f ⊆ Set.Icc 1 (L - 1) := by
    refine closure_minimal ?_ isClosed_Icc
    intro t ht; rw [Function.mem_support] at ht; rw [mem_Icc]
    by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    exact ht (hf_zero_out t (hnot.imp le_of_lt le_of_lt))
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport f).trans hts_sub)
  have hf_ts_open : tsupport f ⊆ Set.Ioo 0 L :=
    hts_sub.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cs
  have hf2_cs : HasCompactSupport (fun t => (f t) ^ 2) := hf_cs.comp_left (zero_pow two_ne_zero)
  have hf2_int : Integrable (fun t => (f t) ^ 2) volume :=
    (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport hf2_cs
  have hint_lo : L - 4 ≤ ∫ t, f t := by
    have hsub : (∫ _ in Set.Ioc 2 (L - 2), (1 : ℝ)) ≤ ∫ t in Set.Ioc 2 (L - 2), f t := by
      refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hf_int.integrableOn
        measurableSet_Ioc fun t ht => ?_
      rw [hf_one_mid t ⟨ht.1.le, ht.2⟩]
    have hall : (∫ t in Set.Ioc 2 (L - 2), f t) ≤ ∫ t, f t :=
      setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nonneg)
    have hval : (∫ _ in Set.Ioc 2 (L - 2), (1 : ℝ)) = L - 4 := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2 - 2)]
      ring
    linarith
  have hf2_pos : 0 < ∫ t, (f t) ^ 2 := by
    have hf3 : f (5 / 2) = 1 := hf_one_mid (5 / 2) ⟨by linarith, by linarith⟩
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hf_cd.continuous.pow 2) hf2_cs (fun _ => sq_nonneg _) (x := 5 / 2) (by nlinarith)
  have hf2_hi : (∫ t, (f t) ^ 2) ≤ L := by
    have hsupp2 : Function.support (fun t => (f t) ^ 2) ⊆ Set.Ioc 0 L := by
      intro t ht; rw [Function.mem_support] at ht
      have hne0 : f t ≠ 0 := fun h0 => ht (by rw [h0]; norm_num)
      have hmem := hf_ts_open (subset_tsupport f hne0)
      exact ⟨hmem.1, hmem.2.le⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      by_contra hne; exact ht (hsupp2 hne))]
    have hle1 : (∫ t in Set.Ioc 0 L, (f t) ^ 2) ≤ ∫ _ in Set.Ioc 0 L, (1 : ℝ) := by
      refine setIntegral_mono_on hf2_int.integrableOn (integrableOn_const (hs := by simp))
        measurableSet_Ioc fun t _ => ?_
      nlinarith [hf_nonneg t, hf_le_one t]
    have hval : (∫ _ in Set.Ioc 0 L, (1 : ℝ)) = L := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ L)]
    linarith
  have hdf_Formula : ∀ t : ℝ, deriv f t =
      deriv Real.smoothTransition (t - 1) * Real.smoothTransition (L - 1 - t) -
        Real.smoothTransition (t - 1) * deriv Real.smoothTransition (L - 1 - t) := by
    intro t
    have hd1 := ((hσ_diff (t - 1)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const 1))
    have hsub2 := (hasDerivAt_const t (L - 1)).sub (hasDerivAt_id t)
    have hd2 := ((hσ_diff (L - 1 - t)).hasDerivAt.comp t hsub2)
    have hprod := hd1.mul hd2
    have heq_f : ((Real.smoothTransition ∘ fun x => id x - 1) *
        (Real.smoothTransition ∘ HSub.hSub (L - 1))) = f := rfl
    rw [heq_f] at hprod
    rw [hprod.deriv]
    dsimp
    ring
  have hdf_supp_two : ∀ t : ℝ, t ∉ Set.Ioc 1 2 ∪ Set.Ioc (L - 2) (L - 1) → (deriv f t) ^ 2 = 0 := by
    intro t ht
    rw [mem_union, mem_Ioc, mem_Ioc, not_or, not_and_or, not_and_or, not_lt, not_le, not_lt, not_le] at ht
    rw [hdf_Formula t]
    rcases ht with ⟨h1 | h2, h3 | h4⟩
    · rw [deriv_smoothTransition_zero_outside (Or.inl (show t - 1 ≤ 0 by linarith)),
        deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ L - 1 - t by linarith))]; ring
    · linarith
    · rw [deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ t - 1 by linarith)),
        deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ L - 1 - t by linarith))]; ring
    · rw [deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ t - 1 by linarith)),
        deriv_smoothTransition_zero_outside (Or.inl (show L - 1 - t ≤ 0 by linarith))]; ring
  have hdf_le_M : ∀ t : ℝ, (deriv f t) ^ 2 ≤ M := by
    intro t
    rw [hdf_Formula t]
    by_cases ht2 : t ≤ 2
    · have hd2 : deriv Real.smoothTransition (L - 1 - t) = 0 :=
        deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ L - 1 - t by linarith))
      rw [hd2]
      have h01 := Real.smoothTransition.nonneg (L - 1 - t)
      have h11 := Real.smoothTransition.le_one (L - 1 - t)
      have hsq1 : (Real.smoothTransition (L - 1 - t)) ^ 2 ≤ 1 := by nlinarith
      calc (deriv Real.smoothTransition (t - 1) * Real.smoothTransition (L - 1 - t) -
            Real.smoothTransition (t - 1) * 0) ^ 2
          = (deriv Real.smoothTransition (t - 1)) ^ 2 * (Real.smoothTransition (L - 1 - t)) ^ 2 := by ring
        _ ≤ (deriv Real.smoothTransition (t - 1)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ ≤ M := by simpa using hM (t - 1)
    · have hd1 : deriv Real.smoothTransition (t - 1) = 0 :=
        deriv_smoothTransition_zero_outside (Or.inr (show 1 ≤ t - 1 by linarith))
      rw [hd1]
      have h01 := Real.smoothTransition.nonneg (t - 1)
      have h11 := Real.smoothTransition.le_one (t - 1)
      have hsq1 : (Real.smoothTransition (t - 1)) ^ 2 ≤ 1 := by nlinarith
      calc (0 * Real.smoothTransition (L - 1 - t) -
            Real.smoothTransition (t - 1) * deriv Real.smoothTransition (L - 1 - t)) ^ 2
          = (deriv Real.smoothTransition (L - 1 - t)) ^ 2 * (Real.smoothTransition (t - 1)) ^ 2 := by ring
        _ ≤ (deriv Real.smoothTransition (L - 1 - t)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ ≤ M := by simpa using hM (L - 1 - t)
  have hdf2_int : Integrable (fun t => (deriv f t) ^ 2) volume :=
    ((hf_cd1.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (hf_cs.deriv.comp_left (zero_pow two_ne_zero))
  have hdf_int_hi : (∫ t, (deriv f t) ^ 2) ≤ 2 * M := by
    let S : Set ℝ := Set.Ioc 1 2 ∪ Set.Ioc (L - 2) (L - 1)
    have hS_meas : MeasurableSet S := measurableSet_Ioc.union measurableSet_Ioc
    have hS_lt : volume S < ⊤ :=
      lt_top_iff_ne_top.mpr ((measure_union_le _ _).trans_lt (by simp [Real.volume_Ioc])).ne
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) hdf_supp_two]
    have hleM : (∫ t in S, (deriv f t) ^ 2) ≤ ∫ _ in S, M :=
      setIntegral_mono_on hdf2_int.integrableOn (integrableOn_const (hs := hS_lt.ne))
        hS_meas fun t _ => hdf_le_M t
    have hvolS : (volume S).toReal ≤ 2 := by
      have hdisj : Disjoint (Set.Ioc 1 2) (Set.Ioc (L - 2) (L - 1)) := by
        rw [Set.disjoint_iff]
        intro t ⟨ht1, ht2⟩; linarith [ht1.2, ht2.1]
      rw [measure_union hdisj measurableSet_Ioc,
        ENNReal.toReal_add measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
      simp [Real.volume_Ioc]
      norm_num
    have hconstS : (∫ _ in S, M) = (volume S).toReal * M := by simp [Measure.real, mul_comm]
    have hM_nn : 0 ≤ M := (sq_nonneg _).trans (hM 0)
    nlinarith
  exact ⟨f, hf_cd, hf_cs, hf_ts_open, hint_lo, hf2_pos, hf2_hi, hdf_int_hi⟩

-- Reduction of 2D upper-endpoint sharpness on thin rectangles to 1D Saint-Venant ODE test function
set_option maxHeartbeats 400000 in
theorem upper_sharpness_of_one_dim_torsion
    (h1d : ∀ η : ℝ, 0 < η → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Set.Ioo 0 1 ∧ 0 < (∫ y, g y) ∧ 0 < (∫ y, (g y) ^ 2) ∧
      0 < (∫ y, (deriv g y) ^ 2) ∧ (1 / 12 - η) * (∫ y, (deriv g y) ^ 2) < (∫ y, g y) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set Plane, IsConvexDomain B ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  set η := min (1 / 24) (ε / (2 * Real.pi ^ 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hpi2))
  obtain ⟨g, hg_cd, hg_cs, hg_ts, hg_i, hg_m, hg_e, hg_ratio⟩ := h1d η hη_pos
  obtain ⟨M, hM_nn, hM⟩ := exists_smoothTransition_deriv_sq_bound
  set Ig := ∫ y, g y
  set Mg := ∫ y, (g y) ^ 2
  set Eg := ∫ y, (deriv g y) ^ 2
  set c := (1 / 12 - η) + (Ig ^ 2 / Eg - (1 / 12 - η)) / 2
  have hc_gt : 1 / 12 - η < c := by
    dsimp [c]
    have : 1 / 12 - η < Ig ^ 2 / Eg := (lt_div_iff₀ hg_e).mpr hg_ratio
    linarith
  have hc_lt : c < Ig ^ 2 / Eg := by
    dsimp [c]
    have : 1 / 12 - η < Ig ^ 2 / Eg := (lt_div_iff₀ hg_e).mpr hg_ratio
    linarith
  have hc_pos : 0 < c := by
    have : η ≤ 1 / 24 := min_le_left _ _
    linarith
  have hgap : 0 < Ig ^ 2 - c * Eg := by
    have := (lt_div_iff₀ hg_e).mp hc_lt
    linarith
  set L := max 5 ((8 * Ig ^ 2 + c * (2 * M * Mg) + 1) / (Ig ^ 2 - c * Eg))
  have hL5 : 5 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hL_large : (8 * Ig ^ 2 + c * (2 * M * Mg) + 1) / (Ig ^ 2 - c * Eg) ≤ L := le_max_right _ _
  obtain ⟨f, hf_cd, hf_cs, hf_ts, hf_i_lo, hf_m_pos, hf_m_hi, hf_e_hi⟩ :=
    longitudinal_ramp_bounds hL5 hM
  set B : Set Plane := Set.univ.pi ![Set.Ioo 0 L, Set.Ioo 0 1]
  have hB_conv : IsConvexDomain B := isConvexDomain_rect hL_pos zero_lt_one
  obtain ⟨hu_cs, hu_ts⟩ := tsupport_sep_subset_and_compact hf_ts hg_ts
  obtain ⟨hint_u, hmass_u⟩ := integral_and_mass_sep (Ω := B) hu_ts
  have henergy_u := energy_sep (Ω := B) (hf_cd.of_le (by simp)) hf_cs (hg_cd.of_le (by simp)) hg_cs hu_ts
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  have hu_cd : ContDiff ℝ ∞ u :=
    (hf_cd.comp (contDiff_apply ℝ ℝ 0)).mul (hg_cd.comp (contDiff_apply ℝ ℝ 1))
  have hu_mass_pos : 0 < squaredMass B u := by rw [hmass_u]; exact mul_pos hf_m_pos hg_m
  have hu_dir : DirichletTest B u := ⟨hu_cd, hu_cs, hu_ts, hu_mass_pos⟩
  have hf_e_nn : 0 ≤ ∫ t, (deriv f t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hu_energy_pos : 0 < energy B u := by
    rw [henergy_u]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hf_e_nn hg_m.le) (mul_pos hf_m_pos hg_e)
  have hlam_ge : Real.pi ^ 2 ≤ firstEigenvalue B := slab_firstEigenvalue_ge_pi_sq hL_pos
  have hlam_pos : 0 < firstEigenvalue B := lt_of_lt_of_le hpi2 hlam_ge
  have hray_bdd : BddBelow {q | ∃ v : Plane → ℝ, DirichletTest B v ∧ q = energy B v / squaredMass B v} := by
    refine ⟨0, ?_⟩
    rintro q ⟨v, hv, rfl⟩
    exact div_nonneg (energy_nonneg B v) hv.2.2.2.le
  have htors_bdd : BddAbove {q | ∃ v : Plane → ℝ, DirichletTest B v ∧ 0 < energy B v ∧
      q = (∫ x in B, v x) ^ 2 / energy B v} := by
    refine ⟨(volume B).toReal / firstEigenvalue B, ?_⟩
    rintro q ⟨v, hv, hev, rfl⟩
    have hvolB_pos := (volume_pos_and_lt_top_of_isConvexDomain hB_conv).1
    have hle_lam : firstEigenvalue B ≤ energy B v / squaredMass B v := csInf_le hray_bdd ⟨v, hv, rfl⟩
    have hlam_mass : firstEigenvalue B * squaredMass B v ≤ energy B v := (le_div_iff₀ hv.2.2.2).mp hle_lam
    have hcs := cauchy_schwarz_set_sq hB_conv hv
    rw [div_le_div_iff₀ hev hlam_pos]
    calc (∫ x in B, v x) ^ 2 * firstEigenvalue B
        ≤ ((volume B).toReal * squaredMass B v) * firstEigenvalue B :=
          mul_le_mul_of_nonneg_right hcs hlam_pos.le
      _ = (volume B).toReal * (firstEigenvalue B * squaredMass B v) := by ring
      _ ≤ (volume B).toReal * energy B v := mul_le_mul_of_nonneg_left hlam_mass hvolB_pos.le
  have htors_ge_u : (∫ x in B, u x) ^ 2 / energy B u ≤ torsionalRigidity B :=
    le_csSup htors_bdd ⟨u, hu_dir, hu_energy_pos, rfl⟩
  have hnum_lo : ((L - 4) * Ig) ^ 2 ≤ (∫ x in B, u x) ^ 2 := by
    rw [hint_u]
    have hpos1 : 0 ≤ (L - 4) * Ig := mul_nonneg (by linarith) hg_i.le
    have hle1 : (L - 4) * Ig ≤ (∫ t, f t) * Ig := mul_le_mul_of_nonneg_right hf_i_lo hg_i.le
    nlinarith
  have hden_hi : energy B u ≤ 2 * M * Mg + L * Eg := by
    rw [henergy_u]
    have h1 : (∫ t, (deriv f t) ^ 2) * Mg ≤ (2 * M) * Mg :=
      mul_le_mul_of_nonneg_right hf_e_hi hg_m.le
    have h2 : (∫ t, (f t) ^ 2) * Eg ≤ L * Eg :=
      mul_le_mul_of_nonneg_right hf_m_hi hg_e.le
    linarith
  have hquad : c * L * (2 * M * Mg + L * Eg) < ((L - 4) * Ig) ^ 2 := by
    have hmulL : 8 * Ig ^ 2 + c * (2 * M * Mg) + 1 ≤ L * (Ig ^ 2 - c * Eg) :=
      (div_le_iff₀ hgap).mp hL_large
    have hexp : ((L - 4) * Ig) ^ 2 - c * L * (2 * M * Mg + L * Eg) =
        L * (L * (Ig ^ 2 - c * Eg) - (8 * Ig ^ 2 + c * (2 * M * Mg))) + 16 * Ig ^ 2 := by ring
    have hinner : 1 ≤ L * (Ig ^ 2 - c * Eg) - (8 * Ig ^ 2 + c * (2 * M * Mg)) := by
      linarith only [hmulL]
    have hL1 : 1 ≤ L := by linarith only [hL5]
    have hprod_ge : 1 * 1 ≤ L * (L * (Ig ^ 2 - c * Eg) - (8 * Ig ^ 2 + c * (2 * M * Mg))) :=
      mul_le_mul hL1 hinner zero_le_one (by linarith only [hL1])
    have hsqIg : 0 ≤ Ig ^ 2 := sq_nonneg Ig
    linarith only [hexp, hprod_ge, hsqIg]
  have hden2_pos : 0 < 2 * M * Mg + L * Eg := lt_of_lt_of_le hu_energy_pos hden_hi
  have hcL_lt : c * L < torsionalRigidity B := by
    have h1 : c * L < ((L - 4) * Ig) ^ 2 / (2 * M * Mg + L * Eg) := (lt_div_iff₀ hden2_pos).mpr hquad
    have h2 : ((L - 4) * Ig) ^ 2 / (2 * M * Mg + L * Eg) ≤ (∫ x in B, u x) ^ 2 / energy B u := by
      calc ((L - 4) * Ig) ^ 2 / (2 * M * Mg + L * Eg)
          ≤ (∫ x in B, u x) ^ 2 / (2 * M * Mg + L * Eg) :=
            div_le_div_of_nonneg_right hnum_lo hden2_pos.le
        _ ≤ (∫ x in B, u x) ^ 2 / energy B u :=
            div_le_div_of_nonneg_left (sq_nonneg _) hu_energy_pos hden_hi
    exact lt_of_lt_of_le h1 (h2.trans htors_ge_u)
  refine ⟨B, hB_conv, ?_⟩
  unfold polyaFunctional
  have hvolB : (volume B).toReal = L := by
    simpa using volume_rect_toReal hL_pos.le zero_le_one
  rw [hvolB]
  have hprod_gt : Real.pi ^ 2 * (c * L) < firstEigenvalue B * torsionalRigidity B := by
    calc Real.pi ^ 2 * (c * L)
        < Real.pi ^ 2 * torsionalRigidity B := mul_lt_mul_of_pos_left hcL_lt hpi2
      _ ≤ firstEigenvalue B * torsionalRigidity B :=
          mul_le_mul_of_nonneg_right hlam_ge (lt_trans (mul_pos hc_pos hL_pos) hcL_lt).le
  have hdiv_gt : Real.pi ^ 2 * c < firstEigenvalue B * torsionalRigidity B / L := by
    rw [lt_div_iff₀ hL_pos]
    linarith
  have hη_eps : Real.pi ^ 2 * η ≤ ε / 2 := by
    have hle : η ≤ ε / (2 * Real.pi ^ 2) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle hpi2.le
    have hsimp : Real.pi ^ 2 * (ε / (2 * Real.pi ^ 2)) = ε / 2 := by
      field_simp [hpi2.ne']
    linarith
  have hpi_c : Real.pi ^ 2 / 12 - ε < Real.pi ^ 2 * c := by
    have hm : Real.pi ^ 2 * (1 / 12 - η) < Real.pi ^ 2 * c := mul_lt_mul_of_pos_left hc_gt hpi2
    have hdist : Real.pi ^ 2 * (1 / 12 - η) = Real.pi ^ 2 / 12 - Real.pi ^ 2 * η := by ring
    linarith only [hm, hdist, hη_eps, hε]
  exact lt_trans hpi_c hdiv_gt

def H1 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω →
    Real.pi ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < Real.pi ^ 2 / 12

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Set Plane, IsConvexDomain A ∧
    polyaFunctional A < Real.pi ^ 2 / 24 + ε

def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    tsupport g ⊆ Set.Ioo 0 1 ∧ 0 < (∫ y, g y) ∧ 0 < (∫ y, (g y) ^ 2) ∧
    0 < (∫ y, (deriv g y) ^ 2) ∧ (1 / 12 - η) * (∫ y, (deriv g y) ^ 2) < (∫ y, g y) ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2406_01778.main := by
  intro h1 h2 h3
  refine ⟨h1, fun ε hε => ?_⟩
  obtain ⟨A, hA_conv, hA_lt⟩ := h2 ε hε
  obtain ⟨B, hB_conv, hB_gt⟩ := upper_sharpness_of_one_dim_torsion h3 hε
  exact ⟨A, B, hA_conv, hB_conv, hA_lt, hB_gt⟩

end OMA.R_arxiv_2406_01778_R1
