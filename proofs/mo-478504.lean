import OMAStatements.S_mo_478504
import Mathlib

/-! mo-478504 (Analytic continuation of automorphisms of a type IV Cartan domain), worker wDD (+ helper h17), 7 Dec 2026.
Every biholomorphic automorphism of the domain `cartanDomain n` (the Lie ball) extends analytically to a neighbourhood
of its closure. Route (classical, cf. W. Kaup, Ann. SNS Pisa 2004; O. Loos 1977): explicit "boosts"
`T(z) = ((1-t^2) z + (t^2 m + t) e + (t^2 p + t s) conj e) / (1 + t^2 + 2 t m)` (e = u + iv a null frame,
p = e.z, m = conj(e).z, s = z.z) are rational automorphisms holomorphic near the closure; with phases they move any
point to 0; an automorphism fixing 0 is linear by H. Cartan's theorem. The Cartan part (namespace OMA.WDDCartan) is
adapted from Google DeepMind PaperLib `PaperLib/Analysis/SeveralComplexVariables/CartanRigidity.lean`
(Apache License 2.0, github.com/google-deepmind/formal-papers), see its own header below. -/

/-!
# H. Cartan's uniqueness and linearity theorems (circular bounded domains)

Adapted from Google DeepMind PaperLib (Apache License 2.0),
`PaperLib/Analysis/SeveralComplexVariables/CartanRigidity.lean`
(github.com/google-deepmind/formal-papers): the helpers, `cartan_eventuallyEq_id_zero`,
`cartan_uniqueness` and the circle-homogeneity step of `cartan_linearity` are copied with small changes
(Lean 4.36 -> 4.33.1; `PartialBiholomorphism` replaced by plain maps `f`, `g` with `Set.InvOn g f Ω Ω`;
`IsConnected` weakened to `IsPreconnected`). Port by OMA helper h17 for wDD (mo-478504 building block).
-/

namespace OMA.WDDCartan

open Asymptotics Filter Function Metric Set
open scoped Topology ENNReal NNReal

lemma isLittleO_finset_sum_pow {E : Type*} [NormedAddCommGroup E]
    {s : Finset ℕ} {A : ℕ → ℂ → E} {j : ℕ}
    (hA : ∀ m ∈ s, A m =o[𝓝 (0 : ℂ)] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) :
    (fun ζ : ℂ ↦ ∑ m ∈ s, A m ζ) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hA a (Finset.mem_insert_self a s)).add (ih fun m hm ↦ hA m (Finset.mem_insert_of_mem hm))

lemma isLittleO_norm_pow_succ {X : Type*} [NormedAddCommGroup X] (k : ℕ) :
    (fun w : X ↦ ‖w‖ ^ (k + 1)) =o[𝓝 (0 : X)] (fun w : X ↦ ‖w‖ ^ k) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X) hε] with w hw
  rw [mem_ball_zero_iff] at hw
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _), pow_succ, mul_comm (‖w‖ ^ k) ‖w‖]
  exact mul_le_mul_of_nonneg_right hw.le (pow_nonneg (norm_nonneg w) k)

section Uniq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma smul_pow_eq_zero_of_isLittleO {d : E} {j : ℕ}
    (h : (fun ζ : ℂ ↦ (ζ ^ j) • d) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) : d = 0 := by
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h.def (half_pos hd))
  let ζ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hζ_pos : 0 < ‖ζ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_pos hr_pos
  have hineq := hr (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm, mul_comm (‖ζ‖ ^ j) ‖d‖] at hineq
  nlinarith [mul_lt_mul_of_pos_right (half_lt_self hd) (pow_pos hζ_pos j)]

lemma isLittleO_cauchy_coeff_bound [CompleteSpace E]
    {h : ℂ → E} {v u : E} {k : ℕ} {M : ℝ} (hk : 2 ≤ k)
    (hh_diff : DifferentiableOn ℂ h (closedBall 0 1))
    (hh_bound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖h ζ‖ ≤ M)
    (hh_asymp : (fun ζ : ℂ ↦ h ζ - (ζ • v + (ζ ^ k) • u)) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k)) :
    ‖u‖ ≤ M := by
  have hp : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 (1 : ℝ≥0)) 0 ((1 : ℝ≥0) : ℝ≥0∞) :=
    hh_diff.hasFPowerSeriesOnBall (R := 1) zero_lt_one
  have hQ_bound : ‖cauchyPowerSeries h 0 1 k‖ ≤ M := by
    refine (norm_cauchyPowerSeries_le h 0 1 k).trans ?_
    rw [abs_of_nonneg zero_le_one, inv_one, one_pow, mul_one]
    have hint : ∫ θ : ℝ in 0..2 * Real.pi, ‖h (circleMap 0 1 θ)‖ ≤
        ∫ _ : ℝ in 0..2 * Real.pi, M :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hh_diff.continuousOn.comp_continuous (continuous_circleMap 0 1) fun θ ↦
          sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)).norm.intervalIntegrable
          _ _) intervalIntegrable_const
        fun θ _ ↦ hh_bound _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
    calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖h (circleMap 0 1 θ)‖
      _ ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 Real.two_pi_pos.le)
      _ = M := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hbig : (fun ζ : ℂ ↦ h (0 + ζ) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
      =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ (k + 1)) :=
    hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (k + 1)
  have htail_little : (fun ζ : ℂ ↦ h ζ - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
      =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
    simpa only [zero_add] using hbig.trans_isLittleO (isLittleO_norm_pow_succ k)
  have hdiff_little :
      (fun ζ : ℂ ↦ (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
        =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
    simpa only [sub_sub_sub_cancel_left] using htail_little.sub hh_asymp
  let c : ℕ → E := fun j ↦ if j = 1 then v else if j = k then u else 0
  have hpoly_eq : ∀ ζ : ℂ, ζ • v + (ζ ^ k) • u = ∑ j ∈ Finset.range (k + 1), (ζ ^ j) • c j := by
    intro ζ
    have h1_mem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have h1_ne_k : 1 ≠ k := by omega
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hk_mem' : k ∈ (Finset.range (k + 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨h1_ne_k.symm, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hk_mem']
    have hrest : ∑ j ∈ ((Finset.range (k + 1)).erase 1).erase k, (ζ ^ j) • c j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [c, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    rw [hrest, add_zero]
    simp [c, h1_ne_k.symm, pow_one]
  have hP_apply : ∀ (j : ℕ) (ζ : ℂ),
      cauchyPowerSeries h 0 1 j (fun _ ↦ ζ) =
        (ζ ^ j) • cauchyPowerSeries h 0 1 j (fun _ ↦ 1) := fun j ζ ↦ by
    rw [(show (fun _ : Fin j ↦ ζ) = fun _ : Fin j ↦ ζ • (1 : ℂ) by funext _; simp),
      (cauchyPowerSeries h 0 1 j).map_smul_univ]
    simp
  have hcoeff_eq : ∀ j, j ≤ k → c j = cauchyPowerSeries h 0 1 j (fun _ ↦ 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hsum_split : ∀ ζ : ℂ,
          (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ =
            (ζ ^ j) • (c j - cauchyPowerSeries h 0 1 j (fun _ ↦ 1)) +
              ∑ m ∈ Finset.Ico (j + 1) (k + 1),
                (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) := fun ζ ↦ by
        rw [hpoly_eq ζ, FormalMultilinearSeries.partialSum, ← Finset.sum_sub_distrib]
        have hcongr : ∑ m ∈ Finset.range (k + 1),
            ((ζ ^ m) • c m - cauchyPowerSeries h 0 1 m (fun _ ↦ ζ)) =
            ∑ m ∈ Finset.range (k + 1),
              (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hP_apply m ζ, smul_sub]
        rw [hcongr]
        have hsplit : Finset.range (k + 1) =
            Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (k + 1)) := by
          ext m
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · have hzero : ∑ m ∈ Finset.range j,
              (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              have hm_lt : m < j := Finset.mem_range.mp hm
              rw [ih m hm_lt (hm_lt.le.trans hj), sub_self, smul_zero]
          rw [hzero, zero_add]
        · simp
        · rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
            at hm1 hm2
          omega
      have hlhs_little :
          (fun ζ : ℂ ↦ (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        rcases eq_or_lt_of_le hj with rfl | hjk
        · exact hdiff_little
        · refine hdiff_little.trans_isBigO (isBigO_iff.mpr ⟨1, ?_⟩)
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
          rw [mem_ball_zero_iff] at hζ
          simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
          exact pow_le_pow_of_le_one (norm_nonneg ζ) hζ.le (by omega)
      have htail_sum_little :
          (fun ζ : ℂ ↦ ∑ m ∈ Finset.Ico (j + 1) (k + 1),
            (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        refine isLittleO_finset_sum_pow fun m hm ↦ isLittleO_iff.mpr fun ε hε ↦ ?_
        rw [Finset.mem_Ico] at hm
        let D : ℝ := ‖c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)‖ + 1
        have hD : 0 < D := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one (div_pos hε hD))] with ζ hζ
        rw [mem_ball_zero_iff] at hζ
        have hζ1 : ‖ζ‖ ≤ 1 := (hζ.trans_le (min_le_left _ _)).le
        have hζD : ‖ζ‖ * D ≤ ε := ((lt_div_iff₀ hD).mp (hζ.trans_le (min_le_right _ _))).le
        have hpow_le : ‖ζ‖ ^ m ≤ ‖ζ‖ ^ (j + 1) := pow_le_pow_of_le_one (norm_nonneg ζ) hζ1 hm.1
        rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm]
        calc ‖ζ‖ ^ m * ‖c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)‖
          _ ≤ ‖ζ‖ ^ (j + 1) * D :=
              mul_le_mul hpow_le (by linarith) (norm_nonneg _) (pow_nonneg (norm_nonneg ζ) _)
          _ = (‖ζ‖ * D) * ‖ζ‖ ^ j := by rw [pow_succ]; ring
          _ ≤ ε * ‖ζ‖ ^ j := mul_le_mul_of_nonneg_right hζD (pow_nonneg (norm_nonneg ζ) _)
      have hterm_little :
          (fun ζ : ℂ ↦ (ζ ^ j) • (c j - cauchyPowerSeries h 0 1 j (fun _ ↦ 1)))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) :=
        (hlhs_little.sub htail_sum_little).congr'
          (Eventually.of_forall fun ζ ↦ by dsimp only; rw [hsum_split ζ, add_sub_cancel_right])
          EventuallyEq.rfl
      exact sub_eq_zero.mp (smul_pow_eq_zero_of_isLittleO hterm_little)
  have hu_eq : u = cauchyPowerSeries h 0 1 k (fun _ ↦ 1) := by
    have hk_eq := hcoeff_eq k le_rfl
    have h1_ne_k : k ≠ 1 := by omega
    simpa [c, h1_ne_k] using hk_eq
  rw [hu_eq]
  exact ((cauchyPowerSeries h 0 1 k).unit_le_opNorm
    (pi_norm_const_le 1 |>.trans (by simp))).trans hQ_bound

lemma iterate_isLittleO_expansion
    {k : ℕ} {f : E → E} {Q : E [×k]→L[ℂ] E} (hk : 2 ≤ k)
    (hf1 : (fun w : E ↦ f w - (w + Q (fun _ ↦ w))) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k)) (m : ℕ) :
    (fun w : E ↦ f^[m] w - (w + (m : ℂ) • Q (fun _ ↦ w)))
      =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_smul, add_zero, sub_self]
    exact isLittleO_zero _ _
  | succ m ih =>
    have hQ_bigO : (fun w : E ↦ Q (fun _ ↦ w)) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      isBigO_iff.mpr ⟨‖Q‖, Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k)]
        exact Q.le_opNorm_mul_pow_of_le (pi_norm_const_le w)⟩
    have hmQ_bigO : (fun w : E ↦ (m : ℂ) • Q (fun _ ↦ w)) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      hQ_bigO.const_smul_left (m : ℂ)
    have hdiff_m_bigO : (fun w : E ↦ f^[m] w - w) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      (ih.isBigO.add hmQ_bigO).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
    have hpow_le_one : (fun w : E ↦ ‖w‖ ^ k) =O[𝓝 (0 : E)] (fun w : E ↦ ‖w‖) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with w hw
      rw [mem_ball_zero_iff] at hw
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k),
        Real.norm_of_nonneg (norm_nonneg w), one_mul]
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg w) hw.le (by omega : 1 ≤ k)
    have hfm_bigO : (fun w : E ↦ f^[m] w) =O[𝓝 0] (fun w : E ↦ ‖w‖) :=
      ((hdiff_m_bigO.trans hpow_le_one).add (isBigO_norm_right.2 (isBigO_refl _ _))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
    have hfm_tendsto : Tendsto (f^[m]) (𝓝 0) (𝓝 0) :=
      hfm_bigO.trans_tendsto (continuous_norm.tendsto' 0 0 norm_zero)
    have hE1_comp :
        (fun w : E ↦ f (f^[m] w) - (f^[m] w + Q (fun _ ↦ f^[m] w)))
          =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      (hf1.comp_tendsto hfm_tendsto).trans_isBigO (hfm_bigO.norm_left.pow k)
    have hQ_diff :
        (fun w : E ↦ Q (fun _ ↦ f^[m] w) - Q (fun _ ↦ w))
          =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) := by
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := hfm_bigO.exists_pos
      obtain ⟨C₂, hC₂_pos, hC₂⟩ := hdiff_m_bigO.exists_pos
      rw [isBigOWith_iff] at hC₁ hC₂
      let M₁ : ℝ := max C₁ 1
      have hM₁_pos : 0 < M₁ := lt_max_of_lt_right zero_lt_one
      let L : ℝ := (‖Q‖ + 1) * (k : ℝ) * M₁ ^ (k - 1) * C₂
      have hL_pos : 0 < L := by positivity
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hC₁, hC₂,
        Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hε hL_pos))] with w hw1 hw2 hwb
      rw [mem_ball_zero_iff] at hwb
      have hw_le_one : ‖w‖ ≤ 1 := (hwb.trans_le (min_le_left _ _)).le
      have hwL : L * ‖w‖ ≤ ε := by
        nlinarith [(lt_div_iff₀ hL_pos).mp (hwb.trans_le (min_le_right _ _))]
      rw [Real.norm_of_nonneg (norm_nonneg w)] at hw1
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k)] at hw2 ⊢
      have hlip := Q.norm_image_sub_le (fun _ ↦ f^[m] w) (fun _ ↦ w)
      simp only [Fintype.card_fin] at hlip
      have hmax_le : max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ≤ M₁ * ‖w‖ :=
        max_le ((pi_norm_const_le (f^[m] w)).trans
            (hw1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (norm_nonneg w))))
          ((pi_norm_const_le w).trans
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (le_max_right C₁ 1) (norm_nonneg w)))
      have hsub_pi : ‖(fun _ : Fin k ↦ f^[m] w) - (fun _ : Fin k ↦ w)‖ ≤ C₂ * ‖w‖ ^ k :=
        (pi_norm_const_le (f^[m] w - w)).trans hw2
      have hmax_nonneg : 0 ≤ max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ :=
        le_max_of_le_left (norm_nonneg _)
      have hpow_max : max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ^ (k - 1) ≤
          (M₁ * ‖w‖) ^ (k - 1) := pow_le_pow_left₀ hmax_nonneg hmax_le (k - 1)
      have hpow_w_le : ‖w‖ ^ (k - 1) ≤ ‖w‖ := by
        simpa only [pow_one] using
          pow_le_pow_of_le_one (norm_nonneg w) hw_le_one (by omega : 1 ≤ k - 1)
      calc ‖Q (fun _ ↦ f^[m] w) - Q (fun _ ↦ w)‖
        _ ≤ ‖Q‖ * (k : ℝ) * max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ^ (k - 1) *
              ‖(fun _ : Fin k ↦ f^[m] w) - (fun _ : Fin k ↦ w)‖ := hlip
        _ ≤ ((‖Q‖ + 1) * (k : ℝ)) * (M₁ * ‖w‖) ^ (k - 1) * (C₂ * ‖w‖ ^ k) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k))
              hpow_max (pow_nonneg hmax_nonneg _) (by positivity))
              hsub_pi (norm_nonneg _) (by positivity)
        _ = (L * ‖w‖ ^ (k - 1)) * ‖w‖ ^ k := by rw [mul_pow]; dsimp only [L]; ring
        _ ≤ (L * ‖w‖) * ‖w‖ ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_w_le hL_pos.le)
              (pow_nonneg (norm_nonneg w) k)
        _ ≤ ε * ‖w‖ ^ k := mul_le_mul_of_nonneg_right hwL (pow_nonneg (norm_nonneg w) k)
    refine ((hE1_comp.add hQ_diff).add ih).congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_smul, one_smul]
    abel

lemma cartan_eventuallyEq_id_zero [CompleteSpace E]
    {Ω₀ : Set E} {F : E → E}
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_open : IsOpen Ω₀) (h0_mem : (0 : E) ∈ Ω₀)
    (hF_an : AnalyticOnNhd ℂ F Ω₀) (hF_maps : MapsTo F Ω₀ Ω₀)
    (hF0 : F 0 = 0) (hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E) :
    F =ᶠ[𝓝 0] id := by
  obtain ⟨P, r, hP⟩ := hF_an 0 h0_mem
  obtain ⟨r_open, hr_open_pos, hr_ball_Ω₀⟩ := Metric.isOpen_iff.mp hΩ₀_open 0 h0_mem
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  let ρ : ℝ := min r_open (r₁ : ℝ)
  have hρ_pos : 0 < ρ := lt_min hr_open_pos (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₁_pos))
  have hball_Ω₀ : ball (0 : E) ρ ⊆ Ω₀ := (ball_subset_ball (min_le_left _ _)).trans hr_ball_Ω₀
  have hP0 : ∀ v : Fin 0 → E, P 0 v = 0 := fun v ↦ by rw [hP.coeff_zero v, hF0]
  have hP1 : ∀ w : E, P 1 (fun _ ↦ w) = w := fun w ↦ by
    have happ := DFunLike.congr_fun (hP.hasFPowerSeriesAt.fderiv_eq.symm.trans hF_fderiv) w
    rw [continuousMultilinearCurryFin1_apply, ContinuousLinearMap.id_apply] at happ
    have hsnoc : Fin.snoc (0 : Fin 0 → E) w = fun _ : Fin 1 ↦ w :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rwa [hsnoc] at happ
  have hPn_zero : ∀ n ≥ 2, ∀ v : E, P n (fun _ ↦ v) = 0 := by
    by_contra hnot
    push Not at hnot
    classical
    have hex : ∃ n, 2 ≤ n ∧ ∃ v : E, P n (fun _ ↦ v) ≠ 0 := hnot
    let k : ℕ := Nat.find hex
    have hk_spec : 2 ≤ k ∧ ∃ v : E, P k (fun _ ↦ v) ≠ 0 := Nat.find_spec hex
    have hk_ge : 2 ≤ k := hk_spec.1
    have hk_min : ∀ j, 2 ≤ j → j < k → ∀ v : E, P j (fun _ ↦ v) = 0 := fun j hj2 hjk v ↦ by
      by_contra hjv; exact Nat.find_min hex hjk ⟨hj2, v, hjv⟩
    obtain ⟨v₀, hv₀_ne⟩ := hk_spec.2
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      apply hv₀_ne
      rw [h0]
      exact (P k).map_coord_zero (⟨0, by omega⟩ : Fin k) rfl
    let scale : ℝ := ρ / (4 * ‖v₀‖)
    have hscale_pos : 0 < scale := div_pos hρ_pos (by positivity)
    let v : E := (scale : ℂ) • v₀
    have hv_norm : ‖v‖ < ρ / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
      calc ρ / (4 * ‖v₀‖) * ‖v₀‖ = ρ / 4 := by field_simp
        _ < ρ / 2 := by linarith
    have hPk_v_ne : P k (fun _ ↦ v) ≠ 0 := by
      have hsmul : P k (fun _ ↦ v) = ((scale : ℂ) ^ k) • P k (fun _ ↦ v₀) := by
        rw [(show (fun _ : Fin k ↦ v) = fun _ : Fin k ↦ (scale : ℂ) • v₀ from rfl),
          (P k).map_smul_univ]
        simp
      rw [hsmul]
      exact smul_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hscale_pos.ne')) hv₀_ne
    have hpartial : ∀ w : E, P.partialSum (k + 1) w = w + P k (fun _ ↦ w) := fun w ↦ by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      congr 1
      have hsplit : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert]
      · have hIco : ∑ j ∈ Finset.Ico 2 k, P j (fun _ ↦ w) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hk_min j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 w
        rw [hP0, zero_add, hP1, hIco, add_zero]
      · simp
      · simp
    have hF_little : (fun w : E ↦ F w - (w + P k (fun _ ↦ w))) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      ((hP.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (k + 1)).trans_isLittleO
        (isLittleO_norm_pow_succ k)).congr'
        (Eventually.of_forall fun w ↦ by dsimp only; rw [zero_add, hpartial w]) EventuallyEq.rfl
    obtain ⟨M, hM⟩ := hΩ₀_bdd.subset_closedBall 0
    have hiter_maps : ∀ m : ℕ, MapsTo (F^[m]) Ω₀ Ω₀ := fun m ↦ hF_maps.iterate m
    have h_cauchy : ∀ m : ℕ, (m : ℝ) * ‖P k (fun _ ↦ v)‖ ≤ M := fun m ↦ by
      let hm_slice : ℂ → E := fun ζ ↦ F^[m] (ζ • v)
      have hF_iter_an : AnalyticOnNhd ℂ (F^[m]) Ω₀ := by
        induction m with
        | zero => exact analyticOnNhd_id
        | succ m ihm =>
          intro z hz; rw [Function.iterate_succ']; exact (hF_an _ (hiter_maps m hz)).comp (ihm z hz)
      have hζv_Ω₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ • v ∈ Ω₀ := fun ζ hζ ↦ by
        rw [mem_closedBall_zero_iff] at hζ
        apply hball_Ω₀
        rw [mem_ball_zero_iff, norm_smul]
        calc ‖ζ‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg v)
          _ < ρ := by linarith
      have hslice_diff : DifferentiableOn ℂ hm_slice (closedBall 0 1) := fun ζ hζ ↦
        ((hF_iter_an _ (hζv_Ω₀ ζ hζ)).differentiableAt.comp ζ
          (differentiableAt_id.smul_const v)).differentiableWithinAt
      have hslice_bound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖hm_slice ζ‖ ≤ M := fun ζ hζ ↦ by
        simpa [mem_closedBall_zero_iff] using hM (hiter_maps m (hζv_Ω₀ ζ hζ))
      have hiter_o := iterate_isLittleO_expansion hk_ge hF_little m
      have hlin_tendsto : Tendsto (fun ζ : ℂ ↦ ζ • v) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)
      have hnorm_smul_bigO : (fun ζ : ℂ ↦ ‖ζ • v‖ ^ k) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
        isBigO_iff.mpr ⟨‖v‖ ^ k, Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k),
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) k),
            norm_smul, mul_pow, mul_comm (‖ζ‖ ^ k)]⟩
      have hslice_asymp :
          (fun ζ : ℂ ↦ hm_slice ζ - (ζ • v + (ζ ^ k) • ((m : ℂ) • P k (fun _ ↦ v))))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
        ((hiter_o.comp_tendsto hlin_tendsto).trans_isBigO hnorm_smul_bigO).congr'
          (Eventually.of_forall fun ζ ↦ by
            dsimp only [hm_slice, Function.comp_def]
            have hsmul_P : P k (fun _ ↦ ζ • v) = (ζ ^ k) • P k (fun _ ↦ v) := by
              rw [(P k).map_smul_univ]; simp
            rw [hsmul_P, smul_comm (m : ℂ) (ζ ^ k)]) EventuallyEq.rfl
      simpa [norm_smul, Complex.norm_natCast] using
        isLittleO_cauchy_coeff_bound hk_ge hslice_diff hslice_bound hslice_asymp
    have hPk_pos : 0 < ‖P k (fun _ ↦ v)‖ := norm_pos_iff.mpr hPk_v_ne
    obtain ⟨m, hm⟩ := exists_nat_gt (M / ‖P k (fun _ ↦ v)‖)
    linarith [(div_lt_iff₀ hPk_pos).mp hm, h_cauchy m]
  filter_upwards [Metric.eball_mem_nhds (0 : E) hr₁_pos] with w hw
  have hsum := hP.hasSum (Metric.eball_subset_eball hr₁_lt.le hw)
  rw [zero_add] at hsum
  have hs := hasSum_single (f := fun n : ℕ ↦ P n (fun _ ↦ w)) 1 fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hP0 _
    · exact hPn_zero n (by omega) w
  rw [hP1 w] at hs
  exact hsum.unique hs

/-- **Cartan's Uniqueness Theorem** on complex Banach spaces: if `Ω ⊆ E` is a bounded preconnected open
set, `p ∈ Ω`, and `f : E → E` is complex-analytic on a neighborhood of each point of `Ω` with
`MapsTo f Ω Ω`, `f p = p`, and `fderiv ℂ f p = ContinuousLinearMap.id ℂ E`, then `f z = z` for all
`z ∈ Ω`. -/
theorem cartan_uniqueness [CompleteSpace E]
    {Ω : Set E} {p : E} {f : E → E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsPreconnected Ω) (hΩ_open : IsOpen Ω)
    (hp : p ∈ Ω) (hf_an : AnalyticOnNhd ℂ f Ω) (hf_maps : MapsTo f Ω Ω)
    (hfp : f p = p) (hfderiv : fderiv ℂ f p = ContinuousLinearMap.id ℂ E) :
    EqOn f id Ω := by
  let Ω₀ : Set E := (fun w ↦ p + w) ⁻¹' Ω
  let F : E → E := fun w ↦ f (p + w) - p
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall p
    exact (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun w hw ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hR hw
  have hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E := by
    have h1 : HasFDerivAt (fun w : E ↦ p + w) (ContinuousLinearMap.id ℂ E) 0 := by
      simpa using (hasFDerivAt_id (0 : E)).const_add p
    have h2 : HasFDerivAt f (fderiv ℂ f p) (p + 0) := by
      rw [add_zero]; exact (hf_an p hp).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt F ((fderiv ℂ f p).comp (ContinuousLinearMap.id ℂ E)) 0 :=
      (h2.comp 0 h1).sub_const p
    rw [h3.fderiv, hfderiv, ContinuousLinearMap.id_comp]
  have hF_loc : F =ᶠ[𝓝 0] id :=
    cartan_eventuallyEq_id_zero hΩ₀_bdd (hΩ_open.preimage (continuous_const.add continuous_id))
      (by simpa [Ω₀] using hp)
      (fun w hw ↦ ((hf_an (p + w) hw).comp (analyticAt_const.add analyticAt_id)).sub
        analyticAt_const)
      (fun w hw ↦ by change p + (f (p + w) - p) ∈ Ω; rw [add_sub_cancel]; exact hf_maps hw)
      (by simp [F, hfp]) hF_fderiv
  have hf_loc : f =ᶠ[𝓝 p] id := by
    have hsub_t : Tendsto (fun z : E ↦ z - p) (𝓝 p) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' p 0 (sub_self p)
    filter_upwards [hsub_t.eventually hF_loc] with z hz
    dsimp only [F, id] at hz ⊢
    rw [add_comm p (z - p), sub_add_cancel] at hz
    exact (sub_eq_iff_eq_add.mp hz).trans (sub_add_cancel z p)
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hΩ_conn hp hf_loc

end Uniq

section Homog

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

lemma eq_fderiv_zero_on_ball_of_circle_homog [CompleteSpace E₂]
    {f : E₁ → E₂} {r : ℝ} (hr : 0 < r)
    (hf_diff : DifferentiableOn ℂ f (ball 0 r))
    (hcirc_eq : ∀ w ∈ ball (0 : E₁) r, ∀ c : ℂ, ‖c‖ = 1 → f (c • w) = c • f w) :
    ∀ z ∈ ball (0 : E₁) r, f z = fderiv ℂ f 0 z := by
  intro z hz
  let h : ℂ → E₂ := fun ζ ↦ f (ζ • z)
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ • z ∈ ball (0 : E₁) r := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff] at hζ; rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul]
    calc ‖ζ‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg z)
      _ < r := by simpa using hz
  have hh_diff : DifferentiableOn ℂ h (closedBall 0 1) := fun ζ hζ ↦
    ((hf_diff.differentiableAt (isOpen_ball.mem_nhds (hmem ζ hζ))).comp ζ
      (differentiableAt_id.smul_const z)).differentiableWithinAt
  have hh_deriv : HasDerivAt h (fderiv ℂ f 0 z) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • z) := by
      rw [zero_smul]; exact (hf_diff.differentiableAt (ball_mem_nhds 0 hr)).hasFDerivAt
    have hsmul : HasDerivAt (fun ζ : ℂ ↦ ζ • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const z
    exact hf0.comp_hasDerivAt 0 hsmul
  let k : ℂ → E₂ := fun ζ ↦ h ζ - ζ • f z
  have hk_diff : DifferentiableOn ℂ k (closedBall 0 1) :=
    hh_diff.sub (differentiable_id.smul_const (f z)).differentiableOn
  have hk_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, k ζ = 0 := fun ζ hζ ↦ by
    have hnorm : ‖ζ‖ = 1 := by simpa using hζ
    dsimp only [k, h]; rw [hcirc_eq z hz ζ hnorm, sub_self]
  have hk_ball : ∀ w ∈ ball (0 : ℂ) 1, k w = 0 := fun w hw ↦ by
    have hcauchy := hk_diff.circleIntegral_sub_inv_smul hw
    have hcongr : EqOn (fun ζ : ℂ ↦ (ζ - w)⁻¹ • k ζ) (fun _ ↦ 0) (sphere (0 : ℂ) 1) :=
      fun ζ hζ ↦ by dsimp only; rw [hk_sphere ζ hζ, smul_zero]
    rw [circleIntegral.integral_congr zero_le_one hcongr] at hcauchy
    simp only [circleIntegral, smul_zero, intervalIntegral.integral_zero] at hcauchy
    exact (smul_eq_zero.mp hcauchy.symm).resolve_left Complex.two_pi_I_ne_zero
  have hid_smul : HasDerivAt (fun ζ : ℂ ↦ ζ • f z) (f z) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (f z)
  have hk_deriv0 : HasDerivAt k (fderiv ℂ f 0 z - f z) 0 := hh_deriv.sub hid_smul
  have hk_deriv_zero : HasDerivAt k 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : E₂)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hk_ball)
  exact (sub_eq_zero.mp (hk_deriv0.unique hk_deriv_zero)).symm

end Homog

/-- **Cartan's linearity theorem** (circular bounded domain `Ω`, automorphism `f` with inverse `g`,
`f 0 = 0`): `f` is the restriction of its derivative at `0`. Adapted from PaperLib `cartan_linearity`. -/
theorem cartan_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (h0 : (0 : E) ∈ Ω) (hcirc : ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ = 1 → c • z ∈ Ω)
    {f g : E → E} (hf : AnalyticOnNhd ℂ f Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hfm : Set.MapsTo f Ω Ω) (hgm : Set.MapsTo g Ω Ω) (hinv : Set.InvOn g f Ω Ω) (hf0 : f 0 = 0) :
    ∀ z ∈ Ω, f z = fderiv ℂ f 0 z := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hg0 : g 0 = 0 := by simpa [hf0] using hinv.1 h0
  have hcomp : (fderiv ℂ g 0).comp (fderiv ℂ f 0) = ContinuousLinearMap.id ℂ E := by
    have hg' : HasFDerivAt g (fderiv ℂ g 0) (f 0) := by
      rw [hf0]; exact (hg 0 h0).differentiableAt.hasFDerivAt
    have h1 := hg'.comp 0 (hf 0 h0).differentiableAt.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds h0) fun x hx ↦ hinv.1 hx))
  have hcirc_homog : ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ = 1 → f (c • z) = c • f z := by
    intro z hz c hc
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hcinv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
    let Lc : E →L[ℂ] E := c • ContinuousLinearMap.id ℂ E
    let Lcinv : E →L[ℂ] E := c⁻¹ • ContinuousLinearMap.id ℂ E
    let F : E → E := fun x ↦ g (c⁻¹ • f (c • x))
    have hmem : ∀ x ∈ Ω, c⁻¹ • f (c • x) ∈ Ω := fun x hx ↦
      hcirc _ (hfm (hcirc x hx c hc)) _ hcinv_norm
    have hF_maps : MapsTo F Ω Ω := fun x hx ↦ hgm (hmem x hx)
    have hF_an : AnalyticOnNhd ℂ F Ω := fun x hx ↦ by
      have ha1 : AnalyticAt ℂ (fun y : E ↦ c • y) x := Lc.analyticAt x
      have ha2 : AnalyticAt ℂ (f ∘ fun y : E ↦ c • y) x := (hf (c • x) (hcirc x hx c hc)).comp ha1
      have ha3 : AnalyticAt ℂ (fun y : E ↦ c⁻¹ • y) (f (c • x)) := Lcinv.analyticAt (f (c • x))
      have ha4 : AnalyticAt ℂ ((fun y : E ↦ c⁻¹ • y) ∘ f ∘ fun y : E ↦ c • y) x :=
        AnalyticAt.comp (g := fun y : E ↦ c⁻¹ • y) (f := f ∘ fun y : E ↦ c • y) ha3 ha2
      exact AnalyticAt.comp (g := g) (f := (fun y : E ↦ c⁻¹ • y) ∘ f ∘ fun y : E ↦ c • y)
        (hg _ (hmem x hx)) ha4
    have hF0 : F 0 = 0 := by simp [F, hf0, hg0]
    have hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E := by
      have hd1 : HasFDerivAt (fun x : E ↦ c • x) Lc 0 := Lc.hasFDerivAt
      have hd2 : HasFDerivAt f (fderiv ℂ f 0) (c • (0 : E)) := by
        rw [smul_zero]; exact (hf 0 h0).differentiableAt.hasFDerivAt
      have hd3 : HasFDerivAt (fun y : E ↦ c⁻¹ • y) Lcinv (f (c • (0 : E))) := Lcinv.hasFDerivAt
      have hd4 : HasFDerivAt g (fderiv ℂ g 0) (c⁻¹ • f (c • (0 : E))) := by
        rw [smul_zero, hf0, smul_zero]; exact (hg 0 h0).differentiableAt.hasFDerivAt
      have hdF : HasFDerivAt F ((fderiv ℂ g 0).comp (Lcinv.comp ((fderiv ℂ f 0).comp Lc))) 0 :=
        hd4.comp 0 (hd3.comp 0 (hd2.comp 0 hd1))
      rw [hdF.fderiv]
      ext v
      have hv := DFunLike.congr_fun hcomp v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Lc, Lcinv,
        _root_.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, hv]
    have hFz : g (c⁻¹ • f (c • z)) = z :=
      cartan_uniqueness hΩb hΩc hΩo h0 hF_an hF_maps hF0 hF_fderiv hz
    have happ := congrArg f hFz
    rw [hinv.2 (hmem z hz)] at happ
    calc f (c • z) = c • (c⁻¹ • f (c • z)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • f z := by rw [happ]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩo 0 h0
  have hball_eq : ∀ z ∈ ball (0 : E) r, f z = fderiv ℂ f 0 z :=
    eq_fderiv_zero_on_ball_of_circle_homog hr_pos
      (fun x hx ↦ (hf x (hr_sub hx)).differentiableAt.differentiableWithinAt)
      fun w hw c hc ↦ hcirc_homog w (hr_sub hw) c hc
  exact hf.eqOn_of_preconnected_of_eventuallyEq ((fderiv ℂ f 0).analyticOnNhd Ω)
    hΩc h0 (Filter.eventually_of_mem (ball_mem_nhds 0 hr_pos) hball_eq)

/-- Corollary: the derivative `fderiv ℂ f 0` maps `Ω` bijectively onto `Ω` (PaperLib's `BijOn` part). -/
theorem cartan_linear_bijOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (h0 : (0 : E) ∈ Ω) (hcirc : ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ = 1 → c • z ∈ Ω)
    {f g : E → E} (hf : AnalyticOnNhd ℂ f Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hfm : Set.MapsTo f Ω Ω) (hgm : Set.MapsTo g Ω Ω) (hinv : Set.InvOn g f Ω Ω) (hf0 : f 0 = 0) :
    Set.BijOn (fderiv ℂ f 0) Ω Ω :=
  (hinv.bijOn hfm hgm).congr fun z hz ↦
    cartan_linear hΩo hΩb hΩc h0 hcirc hf hg hfm hgm hinv hf0 z hz

end OMA.WDDCartan

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

/-- `‖z‖²` (Hermitian radial part). -/
noncomputable def rad (z : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

/-- `σ(z) = Q(z, z)`. -/
def sig (z : Fin n → ℂ) : ℂ := cartanForm z z

/-- The defining function `1 - 2‖z‖² + |σ(z)|²`. -/
noncomputable def Ff (z : Fin n → ℂ) : ℝ := 1 - 2 * rad z + Complex.normSq (sig z)

lemma mem_D {z : Fin n → ℂ} : z ∈ cartanDomain n ↔ 0 < Ff z ∧ rad z < 1 := Iff.rfl

lemma rad_nonneg (z : Fin n → ℂ) : 0 ≤ rad z :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma sig_def (z : Fin n → ℂ) : sig z = ∑ i, z i * z i := rfl

lemma norm_sig_le (z : Fin n → ℂ) : ‖sig z‖ ≤ rad z := by
  rw [sig_def]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.normSq_eq_norm_sq, sq]

lemma normSq_sig_le (z : Fin n → ℂ) : Complex.normSq (sig z) ≤ rad z ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sig_le z) 2

lemma continuous_rad : Continuous (fun z : Fin n → ℂ => rad z) := by
  unfold rad
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

lemma continuous_sig : Continuous (fun z : Fin n → ℂ => sig z) := by
  unfold sig cartanForm
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

lemma continuous_Ff : Continuous (fun z : Fin n → ℂ => Ff z) := by
  unfold Ff
  exact (continuous_const.sub (continuous_const.mul continuous_rad)).add
    (Complex.continuous_normSq.comp continuous_sig)

lemma isOpen_D : IsOpen (cartanDomain n) := by
  have : cartanDomain n = {z | 0 < Ff z} ∩ {z | rad z < 1} := by
    ext z; exact mem_D
  rw [this]
  exact (isOpen_lt continuous_const continuous_Ff).inter (isOpen_lt continuous_rad continuous_const)

lemma normSq_le_rad (z : Fin n → ℂ) (i : Fin n) : Complex.normSq (z i) ≤ rad z :=
  Finset.single_le_sum (f := fun j => Complex.normSq (z j)) (fun _ _ => Complex.normSq_nonneg _)
    (Finset.mem_univ i)

lemma D_subset_ball : cartanDomain n ⊆ Metric.closedBall (0 : Fin n → ℂ) 1 := by
  intro z hz
  rw [mem_D] at hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : ‖z i‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith [normSq_le_rad z i]
  nlinarith [norm_nonneg (z i)]

lemma isBounded_D : Bornology.IsBounded (cartanDomain n) :=
  Metric.isBounded_closedBall.subset D_subset_ball

lemma rad_smul (c : ℂ) (z : Fin n → ℂ) : rad (c • z) = Complex.normSq c * rad z := by
  unfold rad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_mul]

lemma sig_smul (c : ℂ) (z : Fin n → ℂ) : sig (c • z) = c ^ 2 * sig z := by
  rw [sig_def, sig_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma Ff_smul (c : ℂ) (z : Fin n → ℂ) :
    Ff (c • z) = 1 - 2 * (Complex.normSq c * rad z) + Complex.normSq c ^ 2 * Complex.normSq (sig z) := by
  unfold Ff
  rw [rad_smul, sig_smul, Complex.normSq_mul, map_pow]

lemma circ_D {z : Fin n → ℂ} (hz : z ∈ cartanDomain n) {c : ℂ} (hc : ‖c‖ = 1) :
    c • z ∈ cartanDomain n := by
  have hc' : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
  rw [mem_D] at hz ⊢
  rw [Ff_smul, rad_smul, hc']
  unfold Ff at hz
  constructor <;> nlinarith [hz.1, hz.2]

lemma zero_mem_D : (0 : Fin n → ℂ) ∈ cartanDomain n := by
  rw [mem_D]
  have h0 : rad (0 : Fin n → ℂ) = 0 := by simp [rad]
  have h1 : sig (0 : Fin n → ℂ) = 0 := by simp [sig_def]
  unfold Ff
  rw [h0, h1]
  norm_num

lemma real_smul_mem_D {z : Fin n → ℂ} (hz : z ∈ cartanDomain n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((t : ℂ) • z) ∈ cartanDomain n := by
  have ht : Complex.normSq (t : ℂ) = t ^ 2 := by rw [Complex.normSq_ofReal]; ring
  rw [mem_D] at hz ⊢
  rw [Ff_smul, rad_smul, ht]
  obtain ⟨hF, hr⟩ := hz
  unfold Ff at hF
  have hb := normSq_sig_le z
  have ha := rad_nonneg z
  have hs0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hs1 : t ^ 2 ≤ 1 := by nlinarith
  have hbl : Complex.normSq (sig z) < 1 := by nlinarith
  have key : 1 - 2 * (t ^ 2 * rad z) + (t ^ 2) ^ 2 * Complex.normSq (sig z) =
      (1 - t ^ 2) * (1 - t ^ 2 * Complex.normSq (sig z)) +
        t ^ 2 * (1 - 2 * rad z + Complex.normSq (sig z)) := by ring
  refine ⟨?_, by nlinarith⟩
  rw [key]
  rcases lt_or_eq_of_le hs1 with hlt | heq
  · have h2 : 0 < 1 - t ^ 2 := by linarith
    have h3 : 0 < 1 - t ^ 2 * Complex.normSq (sig z) := by nlinarith [Complex.normSq_nonneg (sig z)]
    have h4 : 0 ≤ t ^ 2 * (1 - 2 * rad z + Complex.normSq (sig z)) := mul_nonneg hs0 hF.le
    nlinarith [mul_pos h2 h3]
  · rw [heq]; linarith

lemma starConvex_D : StarConvex ℝ (0 : Fin n → ℂ) (cartanDomain n) := by
  intro y hy a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  have : a • (0 : Fin n → ℂ) + b • y = (b : ℂ) • y := by
    ext i; simp [Complex.real_smul]
  rw [this]
  exact real_smul_mem_D hy hb hb1

lemma isPreconnected_D : IsPreconnected (cartanDomain n) :=
  (StarConvex.isPathConnected starConvex_D zero_mem_D).isConnected.isPreconnected

/-- The closed set `K ⊇ closure D`. -/
def Kset (n : ℕ) : Set (Fin n → ℂ) := {z | 0 ≤ Ff z ∧ rad z ≤ 1}

lemma closure_D_subset : closure (cartanDomain n) ⊆ Kset n := by
  have hK : IsClosed (Kset n) :=
    (isClosed_le continuous_const continuous_Ff).inter (isClosed_le continuous_rad continuous_const)
  refine closure_minimal (fun z hz => ?_) hK
  rw [mem_D] at hz
  exact ⟨hz.1.le, hz.2.le⟩

/-- On `{Ff > 0}` the radial part is never `1`. -/
lemma rad_ne_one {z : Fin n → ℂ} (hF : 0 < Ff z) : rad z ≠ 1 := by
  intro h
  unfold Ff at hF
  have := normSq_sig_le z
  rw [h] at hF this
  linarith

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

/-- Bilinear dot product `Σ a_i z_i`. -/
def bdot (a z : Fin n → ℂ) : ℂ := ∑ i, a i * z i

/-- Coordinatewise conjugate. -/
def ebar (e : Fin n → ℂ) : Fin n → ℂ := fun i => conj (e i)

/-- A null frame: `e·e = 0`, `e·ē = 2` (i.e. `e = u + i v` with `u, v` real orthonormal). -/
structure IsFrame (e : Fin n → ℂ) : Prop where
  ee : bdot e e = 0
  eeb : bdot e (ebar e) = 2

/-- `c z + A e + B ē`. -/
def comb (c A B : ℂ) (z e : Fin n → ℂ) : Fin n → ℂ := fun i => c * z i + A * e i + B * conj (e i)

lemma bdot_comm (a z : Fin n → ℂ) : bdot a z = bdot z a := by
  unfold bdot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma conj_bdot (a z : Fin n → ℂ) : conj (bdot a z) = bdot (ebar a) (ebar z) := by
  unfold bdot ebar; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_mul _ _ _

lemma ebar_ebar (e : Fin n → ℂ) : ebar (ebar e) = e := by
  funext i; simp [ebar]

lemma IsFrame.ebeb {e : Fin n → ℂ} (hf : IsFrame e) : bdot (ebar e) (ebar e) = 0 := by
  rw [← conj_bdot, hf.ee, map_zero]

lemma IsFrame.ebe {e : Fin n → ℂ} (hf : IsFrame e) : bdot (ebar e) e = 2 := by
  rw [bdot_comm, hf.eeb]

lemma rad_ofReal (z : Fin n → ℂ) : ((rad z : ℝ) : ℂ) = bdot z (ebar z) := by
  unfold rad bdot ebar; push_cast
  exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj (z i)).symm

lemma IsFrame.rad_e {e : Fin n → ℂ} (hf : IsFrame e) : rad e = 2 := by
  have h := rad_ofReal e
  rw [hf.eeb] at h
  exact_mod_cast h

lemma sig_eq_bdot (z : Fin n → ℂ) : sig z = bdot z z := rfl

lemma ebar_comb (c A B : ℂ) (z e : Fin n → ℂ) :
    ebar (comb c A B z e) = comb (conj c) (conj B) (conj A) (ebar z) e := by
  funext i; simp only [ebar, comb, map_add, map_mul, Complex.conj_conj]; ring

lemma bdot_comb_right (a : Fin n → ℂ) (c A B : ℂ) (z e : Fin n → ℂ) :
    bdot a (comb c A B z e) = c * bdot a z + A * bdot a e + B * bdot a (ebar e) := by
  unfold bdot comb ebar
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bdot_comb_left (a : Fin n → ℂ) (c A B : ℂ) (z e : Fin n → ℂ) :
    bdot (comb c A B z e) a = c * bdot z a + A * bdot e a + B * bdot (ebar e) a := by
  rw [bdot_comm, bdot_comb_right, bdot_comm a z, bdot_comm a e, bdot_comm a (ebar e)]

section frame
variable {e : Fin n → ℂ} (hf : IsFrame e)
include hf

lemma frame_p (c A B : ℂ) (z : Fin n → ℂ) :
    bdot e (comb c A B z e) = c * bdot e z + 2 * B := by
  rw [bdot_comb_right, hf.ee, hf.eeb]; ring

lemma frame_m (c A B : ℂ) (z : Fin n → ℂ) :
    bdot (ebar e) (comb c A B z e) = c * bdot (ebar e) z + 2 * A := by
  rw [bdot_comb_right, hf.ebe, hf.ebeb]; ring

lemma frame_sig (c A B : ℂ) (z : Fin n → ℂ) :
    sig (comb c A B z e) = c ^ 2 * sig z + 2 * c * A * bdot e z + 2 * c * B * bdot (ebar e) z
      + 4 * A * B := by
  rw [sig_eq_bdot, bdot_comb_left, bdot_comb_right, bdot_comb_right, bdot_comb_right,
    sig_eq_bdot, hf.ee, hf.eeb, hf.ebe, hf.ebeb, bdot_comm z e, bdot_comm z (ebar e)]
  ring

lemma frame_rad (c A B : ℂ) (z : Fin n → ℂ) :
    ((rad (comb c A B z e) : ℝ) : ℂ) = c * conj c * (rad z : ℂ) + c * conj A * bdot (ebar e) z
      + c * conj B * bdot e z + A * conj c * conj (bdot (ebar e) z) + 2 * A * conj A
      + B * conj c * conj (bdot e z) + 2 * B * conj B := by
  rw [rad_ofReal, ebar_comb, bdot_comb_left, bdot_comb_right, bdot_comb_right, bdot_comb_right,
    rad_ofReal z, conj_bdot, conj_bdot, ebar_ebar, hf.ee, hf.eeb, hf.ebe, hf.ebeb,
    bdot_comm z e, bdot_comm z (ebar e)]
  ring

end frame

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

/-- Denominator of the boost. -/
def den (e : Fin n → ℂ) (t : ℝ) (z : Fin n → ℂ) : ℂ := 1 + (t : ℂ) ^ 2 + 2 * t * bdot (ebar e) z

/-- Numerator of the boost. -/
def numr (e : Fin n → ℂ) (t : ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  comb (1 - (t : ℂ) ^ 2) ((t : ℂ) ^ 2 * bdot (ebar e) z + t) ((t : ℂ) ^ 2 * bdot e z + t * sig z) z e

/-- The boost `T_t^e` of the Lie ball. -/
noncomputable def boost (e : Fin n → ℂ) (t : ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  (den e t z)⁻¹ • numr e t z

lemma bdot_smul (a : Fin n → ℂ) (c : ℂ) (z : Fin n → ℂ) : bdot a (c • z) = c * bdot a z := by
  unfold bdot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section frame
variable {e : Fin n → ℂ} (hf : IsFrame e)
include hf

lemma boost_m (t : ℝ) (z : Fin n → ℂ) :
    bdot (ebar e) (boost e t z) = ((1 + (t : ℂ) ^ 2) * bdot (ebar e) z + 2 * t) / den e t z := by
  unfold boost numr
  rw [bdot_smul, frame_m hf]
  ring

lemma boost_p (t : ℝ) (z : Fin n → ℂ) :
    bdot e (boost e t z) = ((1 + (t : ℂ) ^ 2) * bdot e z + 2 * t * sig z) / den e t z := by
  unfold boost numr
  rw [bdot_smul, frame_p hf]
  ring

lemma boost_sig (t : ℝ) (z : Fin n → ℂ) (hD : den e t z ≠ 0) :
    sig (boost e t z) = ((1 + (t : ℂ) ^ 2) * sig z + 2 * t * bdot e z) / den e t z := by
  unfold boost numr
  rw [sig_smul, frame_sig hf]
  field_simp
  unfold den
  ring

lemma boost_rad (t : ℝ) (z : Fin n → ℂ) :
    ((rad (boost e t z) : ℝ) : ℂ) = (den e t z)⁻¹ * conj (den e t z)⁻¹ *
      ((1 - (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 2) * (rad z : ℂ)
        + (1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 * conj (bdot (ebar e) z) + t) * bdot (ebar e) z
        + (1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 * conj (bdot e z) + t * conj (sig z)) * bdot e z
        + ((t : ℂ) ^ 2 * bdot (ebar e) z + t) * (1 - (t : ℂ) ^ 2) * conj (bdot (ebar e) z)
        + 2 * ((t : ℂ) ^ 2 * bdot (ebar e) z + t) * ((t : ℂ) ^ 2 * conj (bdot (ebar e) z) + t)
        + ((t : ℂ) ^ 2 * bdot e z + t * sig z) * (1 - (t : ℂ) ^ 2) * conj (bdot e z)
        + 2 * ((t : ℂ) ^ 2 * bdot e z + t * sig z) * ((t : ℂ) ^ 2 * conj (bdot e z) + t * conj (sig z))) := by
  unfold boost
  rw [rad_smul]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  unfold numr
  rw [frame_rad hf]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, map_inv₀]
  ring

/-- The key identity `F(T z) |D|² = (1 - t²)² F(z)`. -/
lemma boost_Ff (t : ℝ) (z : Fin n → ℂ) (hD : den e t z ≠ 0) :
    Ff (boost e t z) * Complex.normSq (den e t z) = (1 - t ^ 2) ^ 2 * Ff z := by
  apply Complex.ofReal_injective
  have hDc : conj (den e t z) ≠ 0 := (map_ne_zero _).mpr hD
  have hcD : conj (den e t z) = 1 + (t : ℂ) ^ 2 + 2 * t * conj (bdot (ebar e) z) := by
    unfold den; simp only [map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, map_ofNat]
  have hs := boost_sig hf t z hD
  have hr := boost_rad hf t z
  have hsc : conj (sig (boost e t z)) =
      ((1 + (t : ℂ) ^ 2) * conj (sig z) + 2 * t * conj (bdot e z)) / conj (den e t z) := by
    rw [hs]; simp only [map_div₀, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, map_ofNat]
  unfold Ff
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
    hr, hsc, hs]
  simp only [map_inv₀]
  field_simp
  rw [hcD]
  unfold den
  ring

end frame

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

/-- Real core of the bound `|ē·z| ≤ 1` on `K`. -/
lemma key_ineq (M P ν r F : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hν : 0 ≤ ν)
    (hr : r = (M ^ 2 + P ^ 2) / 2 + ν) (hr1 : r ≤ 1) (hF : F ≤ 1 - 2 * r + (M * P + ν) ^ 2) :
    (1 ≤ M → F ≤ 0) ∧ (1 < M → F < 0) := by
  have hid : 1 - 2 * r + (M * P + ν) ^ 2 = (1 - P ^ 2) * (1 - M ^ 2) + ν * (2 * M * P + ν - 2) := by
    rw [hr]; ring
  have h2 : 2 * M * P ≤ 2 - 2 * ν := by nlinarith [sq_nonneg (M - P)]
  have h3 : ν * (2 * M * P + ν - 2) ≤ 0 := by nlinarith
  constructor
  · intro h1
    have hP2 : P ^ 2 ≤ 1 := by nlinarith
    have h4 : (1 - P ^ 2) * (1 - M ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    linarith
  · intro h1
    have hP2 : P ^ 2 < 1 := by nlinarith
    have h4 : (1 - P ^ 2) * (1 - M ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
    linarith

section frame
variable {e : Fin n → ℂ} (hf : IsFrame e)
include hf

/-- Decomposition of `z` along the frame: `‖z‖² = ‖w‖² + (|m|² + |p|²)/2`, `σ(z) = m p + σ(w)`. -/
lemma decomp (z : Fin n → ℂ) :
    rad z = rad (comb 1 (-(bdot (ebar e) z / 2)) (-(bdot e z / 2)) z e)
      + (Complex.normSq (bdot (ebar e) z) + Complex.normSq (bdot e z)) / 2 ∧
    sig z = bdot (ebar e) z * bdot e z + sig (comb 1 (-(bdot (ebar e) z / 2)) (-(bdot e z / 2)) z e) := by
  constructor
  · apply Complex.ofReal_injective
    push_cast
    rw [frame_rad hf, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [map_neg, map_div₀, map_one, map_ofNat]
    ring
  · rw [frame_sig hf]; ring

lemma m_bound {z : Fin n → ℂ} (hz : z ∈ Kset n) : ‖bdot (ebar e) z‖ ≤ 1 ∧
    (0 < Ff z → ‖bdot (ebar e) z‖ < 1) := by
  have hz' : 0 ≤ Ff z ∧ rad z ≤ 1 := hz
  obtain ⟨hr, hs⟩ := decomp hf z
  set w := comb 1 (-(bdot (ebar e) z / 2)) (-(bdot e z / 2)) z e
  set m := bdot (ebar e) z
  set p := bdot e z
  have hν := rad_nonneg w
  have hσ : ‖sig z‖ ≤ ‖m‖ * ‖p‖ + rad w := by
    rw [hs]
    exact (norm_add_le _ _).trans (by rw [norm_mul]; linarith [norm_sig_le w])
  have hF : Ff z ≤ 1 - 2 * rad z + (‖m‖ * ‖p‖ + rad w) ^ 2 := by
    unfold Ff
    rw [Complex.normSq_eq_norm_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) hσ 2
    linarith
  have hr' : rad z = (‖m‖ ^ 2 + ‖p‖ ^ 2) / 2 + rad w := by
    rw [hr, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring
  have K := key_ineq ‖m‖ ‖p‖ (rad w) (rad z) (Ff z) (norm_nonneg _) (norm_nonneg _) hν hr' hz'.2 hF
  constructor
  · by_contra h
    rw [not_le] at h
    linarith [K.2 h, hz'.1]
  · intro hpos
    by_contra h
    rw [not_lt] at h
    linarith [K.1 h]

end frame

lemma den_ne_zero_of {e : Fin n → ℂ} {t : ℝ} (ht : |t| < 1) {z : Fin n → ℂ}
    (hm : ‖bdot (ebar e) z‖ ≤ 1) : den e t z ≠ 0 := by
  intro h
  unfold den at h
  have h1 : ((1 + t ^ 2 : ℝ) : ℂ) = -(2 * t * bdot (ebar e) z) := by
    push_cast; linear_combination h
  have h2 := congrArg norm h1
  rw [Complex.norm_real, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 + t ^ 2)] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h3] at h2
  have h4 : 2 * |t| * ‖bdot (ebar e) z‖ ≤ 2 * |t| := by
    have := abs_nonneg t
    nlinarith
  have h5 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  nlinarith [abs_nonneg t]

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

lemma an_proj (i : Fin n) (z : Fin n → ℂ) : AnalyticAt ℂ (fun w : Fin n → ℂ => w i) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z

lemma an_bdot (a z : Fin n → ℂ) : AnalyticAt ℂ (fun w => bdot a w) z := by
  unfold bdot
  exact Finset.analyticAt_fun_sum (f := fun i (w : Fin n → ℂ) => a i * w i) _ fun i _ => analyticAt_const.mul (an_proj i z)

lemma an_sig (z : Fin n → ℂ) : AnalyticAt ℂ (fun w => sig w) z := by
  unfold sig cartanForm
  exact Finset.analyticAt_fun_sum (f := fun i (w : Fin n → ℂ) => w i * w i) _ fun i _ => (an_proj i z).mul (an_proj i z)

lemma an_den (e : Fin n → ℂ) (t : ℝ) (z : Fin n → ℂ) : AnalyticAt ℂ (fun w => den e t w) z := by
  unfold den
  exact (analyticAt_const.add analyticAt_const).add (analyticAt_const.mul (an_bdot _ z))

lemma an_numr (e : Fin n → ℂ) (t : ℝ) (z : Fin n → ℂ) : AnalyticAt ℂ (numr e t) z := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  show AnalyticAt ℂ (fun w => (1 - (t : ℂ) ^ 2) * w i + ((t : ℂ) ^ 2 * bdot (ebar e) w + t) * e i
    + ((t : ℂ) ^ 2 * bdot e w + t * sig w) * conj (e i)) z
  exact ((analyticAt_const.mul (an_proj i z)).add
    (((analyticAt_const.mul (an_bdot _ z)).add analyticAt_const).mul analyticAt_const)).add
    (((analyticAt_const.mul (an_bdot _ z)).add (analyticAt_const.mul (an_sig z))).mul analyticAt_const)

lemma an_boost {e : Fin n → ℂ} {t : ℝ} {z : Fin n → ℂ} (hD : den e t z ≠ 0) :
    AnalyticAt ℂ (boost e t) z := by
  have h1 : AnalyticAt ℂ (fun w => (den e t w)⁻¹) z := (an_den e t z).inv hD
  show AnalyticAt ℂ (fun w => (den e t w)⁻¹ • numr e t w) z
  exact h1.smul (an_numr e t z)

lemma continuous_den (e : Fin n → ℂ) (t : ℝ) : Continuous (fun w => den e t w) :=
  continuous_iff_continuousAt.mpr fun z => (an_den e t z).continuousAt

/-- `Nice h`: `h` is analytic near `closure D`, maps `D` into `D`, and has such an inverse on `D`. -/
def Nice (n : ℕ) (h : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  (∃ U, IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧ AnalyticOnNhd ℂ h U) ∧
    MapsTo h (cartanDomain n) (cartanDomain n) ∧
    ∃ g : (Fin n → ℂ) → (Fin n → ℂ), (∃ V, IsOpen V ∧ closure (cartanDomain n) ⊆ V ∧ AnalyticOnNhd ℂ g V)
      ∧ MapsTo g (cartanDomain n) (cartanDomain n) ∧ InvOn g h (cartanDomain n) (cartanDomain n)

lemma closure_mapsTo {h : (Fin n → ℂ) → (Fin n → ℂ)} {U : Set (Fin n → ℂ)}
    (hcl : closure (cartanDomain n) ⊆ U) (han : AnalyticOnNhd ℂ h U)
    (hm : MapsTo h (cartanDomain n) (cartanDomain n)) :
    MapsTo h (closure (cartanDomain n)) (closure (cartanDomain n)) := by
  have hc : ContinuousOn h (closure (cartanDomain n)) := fun z hz => (han z (hcl hz)).continuousAt.continuousWithinAt
  intro z hz
  have := hc.image_closure (mem_image_of_mem h hz)
  exact closure_mono (image_subset_iff.mpr hm) this

lemma an_comp_aux {h1 h2 : (Fin n → ℂ) → (Fin n → ℂ)}
    (H1 : ∃ U, IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧ AnalyticOnNhd ℂ h1 U)
    (H2 : ∃ U, IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧ AnalyticOnNhd ℂ h2 U)
    (hm1 : MapsTo h1 (cartanDomain n) (cartanDomain n)) :
    ∃ U, IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧ AnalyticOnNhd ℂ (h2 ∘ h1) U := by
  obtain ⟨U1, hU1, hc1, ha1⟩ := H1
  obtain ⟨U2, hU2, hc2, ha2⟩ := H2
  refine ⟨U1 ∩ h1 ⁻¹' U2, ?_, ?_, ?_⟩
  · exact ContinuousOn.isOpen_inter_preimage (fun z hz => (ha1 z hz).continuousAt.continuousWithinAt) hU1 hU2
  · intro z hz
    exact ⟨hc1 hz, hc2 (closure_mapsTo hc1 ha1 hm1 hz)⟩
  · intro z hz
    exact (ha2 _ hz.2).comp (ha1 z hz.1)

lemma Nice.comp {h1 h2 : (Fin n → ℂ) → (Fin n → ℂ)} (n1 : Nice n h1) (n2 : Nice n h2) :
    Nice n (h2 ∘ h1) := by
  obtain ⟨A1, m1, g1, G1, mg1, i1⟩ := n1
  obtain ⟨A2, m2, g2, G2, mg2, i2⟩ := n2
  exact ⟨an_comp_aux A1 A2 m1, m2.comp m1, g1 ∘ g2, an_comp_aux G2 G1 mg2, mg1.comp mg2,
    i1.comp i2 m1 mg2⟩

lemma nice_smul {c : ℂ} (hc : ‖c‖ = 1) : Nice n (fun z => c • z) := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  refine ⟨⟨univ, isOpen_univ, subset_univ _, fun z _ => AnalyticAt.smul (f := fun _ => c) (g := fun w => w) analyticAt_const analyticAt_id⟩,
    fun z hz => circ_D hz hc, fun z => c⁻¹ • z,
    ⟨univ, isOpen_univ, subset_univ _, fun z _ => AnalyticAt.smul (f := fun _ => c⁻¹) (g := fun w => w) analyticAt_const analyticAt_id⟩,
    fun z hz => circ_D hz hci, ?_, ?_⟩
  · intro z _; simp [smul_smul, inv_mul_cancel₀ hc0]
  · intro z _; simp [smul_smul, mul_inv_cancel₀ hc0]

section frame
variable {e : Fin n → ℂ} (hf : IsFrame e)
include hf

lemma den_ne_zero_K {t : ℝ} (ht : |t| < 1) {z : Fin n → ℂ} (hz : z ∈ Kset n) : den e t z ≠ 0 :=
  den_ne_zero_of ht (m_bound hf hz).1

lemma den_ne_zero_D {t : ℝ} (ht : |t| < 1) {z : Fin n → ℂ} (hz : z ∈ cartanDomain n) :
    den e t z ≠ 0 :=
  den_ne_zero_K hf ht ((subset_closure.trans closure_D_subset) hz)

lemma boost_inv {t : ℝ} (ht : |t| < 1) {z : Fin n → ℂ} (hD : den e t z ≠ 0) :
    boost e (-t) (boost e t z) = z := by
  obtain ⟨w, hw⟩ : ∃ w, w = boost e t z := ⟨_, rfl⟩
  have hm : bdot (ebar e) w = ((1 + (t : ℂ) ^ 2) * bdot (ebar e) z + 2 * t) / den e t z := by
    rw [hw]; exact boost_m hf t z
  have hp : bdot e w = ((1 + (t : ℂ) ^ 2) * bdot e z + 2 * t * sig z) / den e t z := by
    rw [hw]; exact boost_p hf t z
  have hs : sig w = ((1 + (t : ℂ) ^ 2) * sig z + 2 * t * bdot e z) / den e t z := by
    rw [hw]; exact boost_sig hf t z hD
  have hwi : ∀ i, w i = (den e t z)⁻¹ * ((1 - (t : ℂ) ^ 2) * z i
      + ((t : ℂ) ^ 2 * bdot (ebar e) z + t) * e i + ((t : ℂ) ^ 2 * bdot e z + t * sig z) * conj (e i)) := by
    intro i; rw [hw]; rfl
  have ht2 : (1 - (t : ℂ) ^ 2) ≠ 0 := by
    have : t ^ 2 < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    intro h
    have h' : ((1 - t ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    have := Complex.ofReal_eq_zero.mp h'
    linarith
  have hD' : den e (-t) w = (1 - (t : ℂ) ^ 2) ^ 2 / den e t z := by
    rw [show den e (-t) w = 1 + ((-t : ℝ) : ℂ) ^ 2 + 2 * ((-t : ℝ) : ℂ) * bdot (ebar e) w from rfl, hm]
    push_cast
    field_simp
    unfold den
    ring
  rw [← hw]
  funext i
  have hwi' := hwi i
  unfold boost numr comb
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hD', hm, hp, hs, hwi']
  push_cast
  field_simp
  unfold den
  ring

lemma boost_mapsTo {t : ℝ} (ht : |t| < 1) :
    MapsTo (boost e t) (cartanDomain n) (cartanDomain n) := by
  have hcont : ContinuousOn (boost e t) (cartanDomain n) := fun z hz =>
    (an_boost (den_ne_zero_D hf ht hz)).continuousAt.continuousWithinAt
  have hpos : ∀ z ∈ cartanDomain n, 0 < Ff (boost e t z) := by
    intro z hz
    have hD := den_ne_zero_D hf ht hz
    have hid := boost_Ff hf t z hD
    have hnD : 0 < Complex.normSq (den e t z) := Complex.normSq_pos.mpr hD
    have ht2 : 0 < (1 - t ^ 2) ^ 2 := by
      have : t ^ 2 < 1 := by nlinarith [abs_nonneg t, sq_abs t]
      positivity
    have hFz := (mem_D.mp hz).1
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos ht2 hFz]
  have hsub : boost e t '' cartanDomain n ⊆ cartanDomain n ∪ {z | 0 < Ff z ∧ 1 < rad z} := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hpos z hz
    rcases lt_or_gt_of_ne (rad_ne_one h1) with h | h
    · exact Or.inl (mem_D.mpr ⟨h1, h⟩)
    · exact Or.inr ⟨h1, h⟩
  have hopen : IsOpen {z : Fin n → ℂ | 0 < Ff z ∧ 1 < rad z} :=
    (isOpen_lt continuous_const continuous_Ff).inter (isOpen_lt continuous_const continuous_rad)
  have hdisj : Disjoint (cartanDomain n) {z : Fin n → ℂ | 0 < Ff z ∧ 1 < rad z} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have := (mem_D.mp hz).2
    linarith [hz'.2]
  have h0 : boost e t 0 ∈ cartanDomain n := by
    refine mem_D.mpr ⟨hpos 0 zero_mem_D, ?_⟩
    have hD0 : den e t 0 = 1 + (t : ℂ) ^ 2 := by
      unfold den; simp [bdot]
    have hr : ((rad (boost e t 0) : ℝ) : ℂ) = 2 * (t : ℂ) ^ 2 / ((1 + (t : ℂ) ^ 2) * (1 + (t : ℂ) ^ 2)) := by
      rw [boost_rad hf, hD0]
      have hr0 : ((rad (0 : Fin n → ℂ) : ℝ) : ℂ) = 0 := by simp [rad]
      have hb0 : ∀ a : Fin n → ℂ, bdot a 0 = 0 := by intro a; simp [bdot]
      have hs0 : sig (0 : Fin n → ℂ) = 0 := by simp [sig_def]
      rw [hr0, hb0, hb0, hs0]
      simp only [map_zero, map_add, map_one, map_pow, Complex.conj_ofReal, map_inv₀]
      have : (1 + (t : ℂ) ^ 2) ≠ 0 := by
        have : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        exact_mod_cast this
      field_simp
      ring
    have hr' : rad (boost e t 0) = 2 * t ^ 2 / ((1 + t ^ 2) * (1 + t ^ 2)) := by
      apply Complex.ofReal_injective; rw [hr]; push_cast; ring
    rw [hr', div_lt_one (by positivity)]
    nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t]
  have hS := (isPreconnected_D.image _ hcont).subset_left_of_subset_union isOpen_D hopen hdisj hsub
    ⟨boost e t 0, mem_image_of_mem _ zero_mem_D, h0⟩
  exact fun z hz => hS (mem_image_of_mem _ hz)

lemma nice_boost {t : ℝ} (ht : |t| < 1) : Nice n (boost e t) := by
  have ht' : |-t| < 1 := by rwa [abs_neg]
  have hU : ∀ s : ℝ, |s| < 1 → ∃ U, IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧ AnalyticOnNhd ℂ (boost e s) U := by
    intro s hs
    refine ⟨{z | den e s z ≠ 0}, isOpen_ne_fun (continuous_den e s) continuous_const, ?_, ?_⟩
    · intro z hz; exact den_ne_zero_K hf hs (closure_D_subset hz)
    · intro z hz; exact an_boost hz
  refine ⟨hU t ht, boost_mapsTo hf ht, boost e (-t), hU (-t) ht', boost_mapsTo hf ht', ?_, ?_⟩
  · intro z hz; exact boost_inv hf ht (den_ne_zero_D hf ht hz)
  · intro z hz
    have := boost_inv hf ht' (den_ne_zero_D hf ht' hz)
    rwa [neg_neg] at this

end frame

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

lemma IsFrame.bar {e : Fin n → ℂ} (hf : IsFrame e) : IsFrame (ebar e) :=
  ⟨hf.ebeb, by rw [ebar_ebar]; exact hf.ebe⟩

/-- A real orthonormal pair gives a frame `u + i v`. -/
lemma frame_of_real {u v : Fin n → ℝ} (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1)
    (huv : ∑ i, u i * v i = 0) : IsFrame (fun i => (u i : ℂ) + v i * I) := by
  have hu' : ∑ i, ((u i : ℂ) * u i) = 1 := by exact_mod_cast hu
  have hv' : ∑ i, ((v i : ℂ) * v i) = 1 := by exact_mod_cast hv
  have huv' : ∑ i, ((u i : ℂ) * v i) = 0 := by exact_mod_cast huv
  constructor
  · unfold bdot
    have : ∀ i, ((u i : ℂ) + v i * I) * ((u i : ℂ) + v i * I)
        = (u i : ℂ) * u i - (v i : ℂ) * v i + 2 * I * ((u i : ℂ) * v i) := by
      intro i; linear_combination ((v i : ℂ) * v i) * Complex.I_sq
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu', hv', huv']
    ring
  · unfold bdot ebar
    have : ∀ i, ((u i : ℂ) + v i * I) * conj ((u i : ℂ) + v i * I)
        = (u i : ℂ) * u i + (v i : ℂ) * v i := by
      intro i
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (-((v i : ℂ) * v i)) * Complex.I_sq
    simp only [this, Finset.sum_add_distrib, hu', hv']
    norm_num

/-- The boost on the span of a frame. -/
lemma boost_span {e : Fin n → ℂ} (hf : IsFrame e) (m p : ℂ) (t : ℝ)
    (htm : (1 + (t : ℂ) ^ 2) * m + 2 * t = 0) (hD : 1 + (t : ℂ) ^ 2 + 2 * t * m ≠ 0) :
    boost e t (comb 0 (m / 2) (p / 2) 0 e) = comb 0 0 (p / 2) 0 e := by
  have hm : bdot (ebar e) (comb 0 (m / 2) (p / 2) 0 e) = m := by rw [frame_m hf]; ring
  have hp : bdot e (comb 0 (m / 2) (p / 2) 0 e) = p := by rw [frame_p hf]; ring
  have hs : sig (comb 0 (m / 2) (p / 2) 0 e) = m * p := by rw [frame_sig hf]; ring
  have hden : den e t (comb 0 (m / 2) (p / 2) 0 e) = 1 + (t : ℂ) ^ 2 + 2 * t * m := by
    unfold den; rw [hm]
  unfold boost numr
  rw [hden, hm, hp, hs]
  funext i
  simp only [comb, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_mul, zero_add, add_zero]
  rw [inv_mul_eq_iff_eq_mul₀ hD]
  linear_combination (e i / 2) * htm

lemma solve_t (m : ℝ) (hm : |m| < 1) : ∃ t : ℝ, |t| < 1 ∧ (1 + t ^ 2) * m + 2 * t = 0 := by
  have h1 : 0 < 1 - m ^ 2 := by nlinarith [abs_nonneg m, sq_abs m]
  set s := Real.sqrt (1 - m ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - m ^ 2 := Real.sq_sqrt h1.le
  have hpos : 0 < 1 + s := by linarith
  refine ⟨-m / (1 + s), ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos hpos, div_lt_one hpos]; linarith
  · field_simp
    linear_combination m * hs2

/-- Transitivity for `n ≥ 2`, assuming the point is already in normal form `P u + i Q v`. -/
lemma to_zero_of_frame {e : Fin n → ℂ} (hf : IsFrame e) {a : Fin n → ℂ} (ha : a ∈ cartanDomain n)
    (m p : ℝ) (hsplit : a = comb 0 ((m : ℂ) / 2) ((p : ℂ) / 2) 0 e) :
    ∃ h, Nice n h ∧ h a = 0 := by
  have hm : bdot (ebar e) a = m := by rw [hsplit, frame_m hf]; ring
  have hp : bdot e a = p := by rw [hsplit, frame_p hf]; ring
  have hmb := (m_bound hf ((subset_closure.trans closure_D_subset) ha)).2 (mem_D.mp ha).1
  have hpb := (m_bound hf.bar ((subset_closure.trans closure_D_subset) ha)).2 (mem_D.mp ha).1
  rw [hm, Complex.norm_real, Real.norm_eq_abs] at hmb
  rw [ebar_ebar, hp, Complex.norm_real, Real.norm_eq_abs] at hpb
  obtain ⟨t1, ht1, ht1m⟩ := solve_t m hmb
  obtain ⟨t2, ht2, ht2p⟩ := solve_t p hpb
  refine ⟨boost (ebar e) t2 ∘ boost e t1, (nice_boost hf ht1).comp (nice_boost hf.bar ht2), ?_⟩
  have hD1 : 1 + ((t1 : ℝ) : ℂ) ^ 2 + 2 * (t1 : ℂ) * (m : ℂ) ≠ 0 := by
    have := den_ne_zero_D hf ht1 ha
    unfold den at this; rwa [hm] at this
  have hD2 : 1 + ((t2 : ℝ) : ℂ) ^ 2 + 2 * (t2 : ℂ) * (p : ℂ) ≠ 0 := by
    have hD := den_ne_zero_of (e := ebar e) ht2 (z := comb 0 0 ((p : ℂ) / 2) 0 e) (by
      have : bdot (ebar (ebar e)) (comb 0 0 ((p : ℂ) / 2) 0 e) = p := by
        rw [ebar_ebar, frame_p hf]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; exact hpb.le)
    unfold den at hD
    rwa [ebar_ebar, frame_p hf, show (0 : ℂ) * bdot e 0 + 2 * ((p : ℂ) / 2) = p by ring] at hD
  have e1 : boost e t1 a = comb 0 0 ((p : ℂ) / 2) 0 e := by
    rw [hsplit]
    exact boost_span hf _ _ t1 (by exact_mod_cast ht1m) hD1
  have e2 : comb 0 0 ((p : ℂ) / 2) 0 e = comb 0 ((p : ℂ) / 2) ((0 : ℂ) / 2) 0 (ebar e) := by
    funext i; simp [comb, ebar]
  have e3 : boost (ebar e) t2 (comb 0 ((p : ℂ) / 2) ((0 : ℂ) / 2) 0 (ebar e)) =
      comb 0 0 ((0 : ℂ) / 2) 0 (ebar e) :=
    boost_span hf.bar _ _ t2 (by exact_mod_cast ht2p) hD2
  show boost (ebar e) t2 (boost e t1 a) = 0
  rw [e1, e2, e3]
  funext i; simp [comb]

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

variable {n : ℕ}

/-- A unit real vector orthogonal to a given unit real vector (needs `2 ≤ n`). -/
lemma exists_perp (hn : 2 ≤ n) (u : Fin n → ℝ) (hu : ∑ i, u i * u i = 1) :
    ∃ v : Fin n → ℝ, ∑ i, v i * v i = 1 ∧ ∑ i, u i * v i = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hk : ∃ k : Fin n, u k * u k < 1 := by
    by_cases h0 : u i0 * u i0 < 1
    · exact ⟨i0, h0⟩
    · refine ⟨i1, ?_⟩
      rw [not_lt] at h0
      have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_self_nonneg (u i))
      rw [Finset.sum_pair hne, hu] at this
      nlinarith [mul_self_nonneg (u i1)]
  obtain ⟨k, hk⟩ := hk
  have hpos : 0 < 1 - u k * u k := by linarith
  set s := Real.sqrt (1 - u k * u k) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s * s = 1 - u k * u k := Real.mul_self_sqrt hpos.le
  have hsne : s ≠ 0 := hs0.ne'
  refine ⟨fun i => ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - u k * u i) / s, ?_, ?_⟩
  · have e1 : ∀ i, ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - u k * u i) / s * (((Pi.single k (1 : ℝ) : Fin n → ℝ) i - u k * u i) / s)
        = ((Pi.single k (1 : ℝ) : Fin n → ℝ) i * (Pi.single k (1 : ℝ) : Fin n → ℝ) i - 2 * u k * ((Pi.single k (1 : ℝ) : Fin n → ℝ) i * u i)
          + u k * u k * (u i * u i)) / (s * s) := by intro i; field_simp; ring
    simp only [e1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    have h1 : ∑ i, (Pi.single k (1 : ℝ) : Fin n → ℝ) i * (Pi.single k (1 : ℝ) : Fin n → ℝ) i = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
    have h2 : ∑ i, (Pi.single k (1 : ℝ) : Fin n → ℝ) i * u i = u k := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [h1, h2, hs2, div_eq_one_iff_eq hpos.ne']
    ring
  · have e1 : ∀ i, u i * (((Pi.single k (1 : ℝ) : Fin n → ℝ) i - u k * u i) / s)
        = ((Pi.single k (1 : ℝ) : Fin n → ℝ) i * u i - u k * (u i * u i)) / s := by intro i; ring
    simp only [e1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    have h2 : ∑ i, (Pi.single k (1 : ℝ) : Fin n → ℝ) i * u i = u k := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [h2]; simp

/-- Phase normalisation: some unit `c` makes `σ(c a)` real and nonnegative. -/
lemma exists_phase (a : Fin n → ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ sig (c • a) = (‖sig a‖ : ℂ) := by
  refine ⟨Complex.exp (((-(Complex.arg (sig a) / 2) : ℝ) : ℂ) * I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [sig_smul]
  generalize sig a = σ
  have h := Complex.norm_mul_exp_arg_mul_I σ
  have e1 : (Complex.exp (((-(Complex.arg σ / 2) : ℝ) : ℂ) * I)) ^ 2 * Complex.exp (Complex.arg σ * I) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  calc (Complex.exp (((-(Complex.arg σ / 2) : ℝ) : ℂ) * I)) ^ 2 * σ
      = (Complex.exp (((-(Complex.arg σ / 2) : ℝ) : ℂ) * I)) ^ 2 * ((‖σ‖ : ℂ) * Complex.exp (Complex.arg σ * I)) := by
        rw [h]
    _ = (‖σ‖ : ℂ) * ((Complex.exp (((-(Complex.arg σ / 2) : ℝ) : ℂ) * I)) ^ 2 * Complex.exp (Complex.arg σ * I)) := by
        ring
    _ = (‖σ‖ : ℂ) := by rw [e1, mul_one]

/-- Real and imaginary parts of `σ`. -/
lemma sig_re_im (a : Fin n → ℂ) :
    sig a = ((∑ i, (a i).re * (a i).re - ∑ i, (a i).im * (a i).im : ℝ) : ℂ)
      + ((2 * ∑ i, (a i).re * (a i).im : ℝ) : ℂ) * I := by
  rw [sig_def]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Complex.re_add_im (a i)]
  linear_combination (((a i).im : ℂ) * (a i).im) * Complex.I_sq

/-- Normal form for `n ≥ 2`: after a phase, `a` lies in the span of a frame with real coefficients. -/
lemma normal_form (hn : 2 ≤ n) (a : Fin n → ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c • a = 0 ∨ ∃ e : Fin n → ℂ, IsFrame e ∧ ∃ m p : ℝ,
      c • a = comb 0 ((m : ℂ) / 2) ((p : ℂ) / 2) 0 e) := by
  obtain ⟨c, hc, hsig⟩ := exists_phase a
  refine ⟨c, hc, ?_⟩
  set b := c • a with hb
  set x : Fin n → ℝ := fun i => (b i).re with hx
  set y : Fin n → ℝ := fun i => (b i).im with hy
  have hri := sig_re_im b
  rw [hsig] at hri
  have hre := congrArg Complex.re hri
  have him := congrArg Complex.im hri
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add,
    mul_one] at hre him
  -- him : 0 = 2 * Σ x y, hre : ‖σ‖ = Σ x² - Σ y²
  have hxy : ∑ i, x i * y i = 0 := by simp only [hx, hy]; linarith
  have hXY : ∑ i, y i * y i ≤ ∑ i, x i * x i := by
    have := norm_nonneg (sig a); simp only [hx, hy]; linarith
  have hX0 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hY0 : 0 ≤ ∑ i, y i * y i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hbxy : ∀ i, b i = (x i : ℂ) + (y i : ℂ) * I := fun i => (Complex.re_add_im (b i)).symm
  by_cases hX : ∑ i, x i * x i = 0
  · left
    have hY : ∑ i, y i * y i = 0 := le_antisymm (hX ▸ hXY) hY0
    have hx0 : ∀ i, x i = 0 := fun i =>
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp hX i
        (Finset.mem_univ i))
    have hy0 : ∀ i, y i = 0 := fun i =>
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (y j)).mp hY i
        (Finset.mem_univ i))
    funext i; rw [hbxy i, hx0 i, hy0 i]; simp
  · right
    have hXp : 0 < ∑ i, x i * x i := lt_of_le_of_ne hX0 (Ne.symm hX)
    set P := Real.sqrt (∑ i, x i * x i) with hP
    have hP0 : 0 < P := Real.sqrt_pos.mpr hXp
    have hP2 : P * P = ∑ i, x i * x i := Real.mul_self_sqrt hX0
    set u : Fin n → ℝ := fun i => x i / P with hu
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
    have hu1 : ∑ i, u i * u i = 1 := by
      have : ∑ i, u i * u i = (∑ i, x i * x i) / (P * P) := by
        simp only [hu, div_mul_div_comm, Finset.sum_div]
      rw [this, ← hP2, div_self (by positivity)]
    by_cases hY : ∑ i, y i * y i = 0
    · have hy0 : ∀ i, y i = 0 := fun i =>
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (y j)).mp hY i
          (Finset.mem_univ i))
      obtain ⟨v, hv1, huv⟩ := exists_perp hn u hu1
      refine ⟨_, frame_of_real hu1 hv1 huv, P, P, ?_⟩
      funext i
      rw [hbxy i, hy0 i]
      simp only [comb, Pi.zero_apply, mul_zero, zero_add, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, hu]
      push_cast
      field_simp
      ring
    · have hYp : 0 < ∑ i, y i * y i := lt_of_le_of_ne hY0 (Ne.symm hY)
      set Q := Real.sqrt (∑ i, y i * y i) with hQ
      have hQ0 : 0 < Q := Real.sqrt_pos.mpr hYp
      have hQ2 : Q * Q = ∑ i, y i * y i := Real.mul_self_sqrt hY0
      set v : Fin n → ℝ := fun i => y i / Q with hv
      have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
      have hv1 : ∑ i, v i * v i = 1 := by
        have : ∑ i, v i * v i = (∑ i, y i * y i) / (Q * Q) := by
          simp only [hv, div_mul_div_comm, Finset.sum_div]
        rw [this, ← hQ2, div_self (by positivity)]
      have huv : ∑ i, u i * v i = 0 := by
        have : ∑ i, u i * v i = (∑ i, x i * y i) / (P * Q) := by
          simp only [hu, hv, div_mul_div_comm, Finset.sum_div]
        rw [this, hxy, zero_div]
      refine ⟨_, frame_of_real hu1 hv1 huv, P + Q, P - Q, ?_⟩
      funext i
      rw [hbxy i]
      simp only [comb, Pi.zero_apply, mul_zero, zero_add, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, hu, hv]
      push_cast
      field_simp
      ring

lemma trans_ge_two (hn : 2 ≤ n) {a : Fin n → ℂ} (ha : a ∈ cartanDomain n) :
    ∃ h, Nice n h ∧ h a = 0 := by
  obtain ⟨c, hc, hcase⟩ := normal_form hn a
  have hca : c • a ∈ cartanDomain n := circ_D ha hc
  rcases hcase with h0 | ⟨e, hf, m, p, hsplit⟩
  · exact ⟨fun z => c • z, nice_smul hc, h0⟩
  · obtain ⟨h, hh, hh0⟩ := to_zero_of_frame hf hca m p hsplit
    exact ⟨h ∘ fun z => c • z, (nice_smul hc).comp hh, hh0⟩

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

lemma mem_D1 {z : Fin 1 → ℂ} : z ∈ cartanDomain 1 ↔ Complex.normSq (z 0) < 1 := by
  have hr : rad z = Complex.normSq (z 0) := by simp [rad]
  have hs : Complex.normSq (sig z) = Complex.normSq (z 0) ^ 2 := by
    simp [sig_def, Complex.normSq_mul, sq]
  rw [mem_D]
  unfold Ff
  rw [hr, hs]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by nlinarith, h⟩

/-- The Möbius map of the disc, as a map of `Fin 1 → ℂ`. -/
noncomputable def mob (b : ℂ) (z : Fin 1 → ℂ) : Fin 1 → ℂ := fun _ => (z 0 - b) / (1 - conj b * z 0)

lemma mob_den_ne {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) : 1 - conj b * w ≠ 0 := by
  intro h
  have h1 : conj b * w = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj, norm_one] at h2
  have : ‖b‖ * ‖w‖ < 1 := by
    calc ‖b‖ * ‖w‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ < 1 := by linarith
  linarith

lemma mob_identity (b w : ℂ) :
    Complex.normSq (1 - conj b * w) - Complex.normSq (w - b) =
      (1 - Complex.normSq b) * (1 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma norm_le_of_closure {z : Fin 1 → ℂ} (hz : z ∈ closure (cartanDomain 1)) : ‖z 0‖ ≤ 1 := by
  have hK := closure_D_subset hz
  have h1 : Complex.normSq (z 0) ≤ 1 := (normSq_le_rad z 0).trans hK.2
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (z 0)]

lemma mob_mapsTo {b : ℂ} (hb : ‖b‖ < 1) : MapsTo (mob b) (cartanDomain 1) (cartanDomain 1) := by
  intro z hz
  rw [mem_D1] at hz ⊢
  have hw : ‖z 0‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz; nlinarith [norm_nonneg (z 0)]
  have hd := mob_den_ne hb hw
  have hdp : 0 < Complex.normSq (1 - conj b * z 0) := Complex.normSq_pos.mpr hd
  have hb2 : Complex.normSq b < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
  have hid := mob_identity b (z 0)
  show Complex.normSq ((z 0 - b) / (1 - conj b * z 0)) < 1
  rw [map_div₀, div_lt_one hdp]
  nlinarith [mul_pos (sub_pos.mpr hb2) (sub_pos.mpr hz)]

lemma mob_inv {b : ℂ} (hb : ‖b‖ < 1) {z : Fin 1 → ℂ} (hz : ‖z 0‖ ≤ 1) : mob (-b) (mob b z) = z := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hd := mob_den_ne hb hz
  have hb2 : 1 - Complex.normSq b ≠ 0 := by
    have : Complex.normSq b < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
    intro h; linarith
  have hbb : conj b * b = (Complex.normSq b : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
  have hb2' : (1 : ℂ) - conj b * b ≠ 0 := by
    rw [hbb]; exact_mod_cast hb2
  have hden2 : (1 : ℂ) - conj (-b) * ((z 0 - b) / (1 - conj b * z 0)) =
      (1 - conj b * b) / (1 - conj b * z 0) := by
    rw [map_neg]; field_simp; ring
  show ((z 0 - b) / (1 - conj b * z 0) - -b) / (1 - conj (-b) * ((z 0 - b) / (1 - conj b * z 0))) = z 0
  rw [hden2]
  generalize hdd : 1 - conj b * z 0 = d at hd ⊢
  generalize hqq : 1 - conj b * b = q at hb2' ⊢
  field_simp
  rw [← hdd, ← hqq]
  ring

lemma an_mob (b : ℂ) {z : Fin 1 → ℂ} (hd : 1 - conj b * z 0 ≠ 0) : AnalyticAt ℂ (mob b) z := by
  refine analyticAt_pi_iff.mpr fun _ => ?_
  show AnalyticAt ℂ (fun w : Fin 1 → ℂ => (w 0 - b) / (1 - conj b * w 0)) z
  exact ((an_proj 0 z).sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul (an_proj 0 z))) hd

lemma nice_mob {b : ℂ} (hb : ‖b‖ < 1) : Nice 1 (mob b) := by
  have hb' : ‖-b‖ < 1 := by rwa [norm_neg]
  have hU : ∀ c : ℂ, ‖c‖ < 1 → ∃ U, IsOpen U ∧ closure (cartanDomain 1) ⊆ U ∧ AnalyticOnNhd ℂ (mob c) U := by
    intro c hc
    refine ⟨{z | 1 - conj c * z 0 ≠ 0}, isOpen_ne_fun (continuous_const.sub
      (continuous_const.mul (continuous_apply 0))) continuous_const, ?_, ?_⟩
    · intro z hz; exact mob_den_ne hc (norm_le_of_closure hz)
    · intro z hz; exact an_mob c hz
  have hD : ∀ {z : Fin 1 → ℂ}, z ∈ cartanDomain 1 → ‖z 0‖ ≤ 1 := fun hz =>
    norm_le_of_closure (subset_closure hz)
  refine ⟨hU b hb, mob_mapsTo hb, mob (-b), hU (-b) hb', mob_mapsTo hb', ?_, ?_⟩
  · intro z hz; exact mob_inv hb (hD hz)
  · intro z hz
    have := mob_inv hb' (hD hz)
    rwa [neg_neg] at this

lemma trans_one {a : Fin 1 → ℂ} (ha : a ∈ cartanDomain 1) : ∃ h, Nice 1 h ∧ h a = 0 := by
  have hb : ‖a 0‖ < 1 := by
    have := mem_D1.mp ha
    rw [Complex.normSq_eq_norm_sq] at this; nlinarith [norm_nonneg (a 0)]
  refine ⟨mob (a 0), nice_mob hb, ?_⟩
  funext i; simp [mob]

end OMA.P478504

open Complex Set Filter Topology ComplexConjugate
open OMA.S_mo_478504

namespace OMA.P478504

lemma transitive {n : ℕ} (hn : 0 < n) {a : Fin n → ℂ} (ha : a ∈ cartanDomain n) :
    ∃ h, Nice n h ∧ h a = 0 := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact trans_one ha
  · exact trans_ge_two h2 ha

theorem main_proof : ∀ (n : ℕ), (0 < n →
      ∀ φ : (Fin n → ℂ) → (Fin n → ℂ),
        (IsBiholomorphicAutomorphism (cartanDomain n) φ →
          ∃ (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → (Fin n → ℂ)),
            IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧
              AnalyticOnNhd ℂ F U ∧ Set.EqOn F φ (cartanDomain n))) := by
  intro n hn φ hφ
  obtain ⟨hφm, hφa, ψ, hψm, hinv, hψa⟩ := hφ
  have ha : φ 0 ∈ cartanDomain n := hφm zero_mem_D
  obtain ⟨h, ⟨⟨U, hU, hcl, han⟩, hm, g, ⟨V, hV, hclV, hgan⟩, hgm, hgi⟩, h0⟩ := transitive hn ha
  have hfan : AnalyticOnNhd ℂ (h ∘ φ) (cartanDomain n) := fun z hz =>
    (han _ (hcl (subset_closure (hφm hz)))).comp (hφa z hz)
  have hgan' : AnalyticOnNhd ℂ (ψ ∘ g) (cartanDomain n) := fun z hz =>
    (hψa _ (hgm hz)).comp (hgan z (hclV (subset_closure hz)))
  have hfm : MapsTo (h ∘ φ) (cartanDomain n) (cartanDomain n) := hm.comp hφm
  have hgm' : MapsTo (ψ ∘ g) (cartanDomain n) (cartanDomain n) := hψm.comp hgm
  have hinv' : InvOn (ψ ∘ g) (h ∘ φ) (cartanDomain n) (cartanDomain n) := hinv.comp hgi hφm hgm
  have hlin := OMA.WDDCartan.cartan_linear isOpen_D isBounded_D isPreconnected_D zero_mem_D
    (fun z hz c hc => circ_D hz hc) hfan hgan' hfm hgm' hinv' h0
  set L := fderiv ℂ (h ∘ φ) 0 with hL
  have hLD : MapsTo L (cartanDomain n) (cartanDomain n) := fun z hz => by
    rw [← hlin z hz]; exact hfm hz
  refine ⟨L ⁻¹' V, g ∘ L, hV.preimage L.continuous, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := image_closure_subset_closure_image L.continuous (mem_image_of_mem L hz)
    exact hclV (closure_mono (image_subset_iff.mpr hLD) h1)
  · intro z hz
    exact (hgan _ hz).comp (L.analyticAt z)
  · intro z hz
    show g (L z) = φ z
    rw [← hlin z hz]
    exact hgi.1 (hφm hz)

end OMA.P478504

theorem OMA.solution : type_of% @OMA.S_mo_478504.main := by
  exact OMA.P478504.main_proof
