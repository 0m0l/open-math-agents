import OMAStatements.S_mo_406214
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith.Frontend

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped BigOperators NNReal ENNReal ProbabilityTheory Interval Topology

namespace OMA.S_mo_406214

private lemma grid_coe (n k : ℕ) :
    (grid n k : ℝ) = (k : ℝ) / (n + 1 : ℕ) := by simp [grid]

private lemma cell_lower (n : ℕ) (s : ℝ≥0) : grid n (cell n s) ≤ s := by
  change (grid n (cell n s) : ℝ) ≤ (s : ℝ)
  rw [grid_coe, div_le_iff₀ (by exact_mod_cast Nat.succ_pos n)]
  exact Nat.floor_le (a := (s : ℝ) * (n + 1 : ℕ)) (by positivity)

private lemma cell_upper (n : ℕ) (s : ℝ≥0) : s < grid n (cell n s + 1) := by
  change (s : ℝ) < (grid n (cell n s + 1) : ℝ)
  rw [grid_coe, lt_div_iff₀ (by exact_mod_cast Nat.succ_pos n), Nat.cast_add, Nat.cast_one]
  simpa [cell, Nat.cast_add] using Nat.lt_floor_add_one ((s : ℝ) * (n + 1 : ℕ))

private lemma weight_nonneg (n : ℕ) (s : ℝ≥0) : 0 ≤ weight n s := by
  unfold weight cell
  exact sub_nonneg.mpr (Nat.floor_le (by positivity))

private lemma weight_le_one (n : ℕ) (s : ℝ≥0) : weight n s ≤ 1 := by
  unfold weight cell
  linarith [Nat.lt_floor_add_one ((s : ℝ) * (n + 1 : ℕ))]

private lemma mesh_width (n k : ℕ) :
    (grid n (k + 1) : ℝ) - grid n k = 1 / (n + 1 : ℕ) := by
  simp only [grid_coe, Nat.cast_add, Nat.cast_one]
  ring

private lemma interp_error (n : ℕ) (s : ℝ≥0) (g : ℝ≥0 → ℝ) {ε : ℝ}
    (h₁ : |g (grid n (cell n s)) - g s| ≤ ε)
    (h₂ : |g (grid n (cell n s + 1)) - g s| ≤ ε) : |interp n g s - g s| ≤ ε := by
  have hi := weight_nonneg n s
  have hj : 0 ≤ 1 - weight n s := sub_nonneg.mpr (weight_le_one n s)
  unfold interp
  rw [show ∀ a b c w : ℝ, (1 - w) * a + w * b - c =
      (1 - w) * (a - c) + w * (b - c) by intros; ring]
  calc
    _ ≤ |(1 - weight n s) * (g (grid n (cell n s)) - g s)| +
          |weight n s * (g (grid n (cell n s + 1)) - g s)| := abs_add_le ..
    _ ≤ (1 - weight n s) * ε + weight n s * ε := by
      simp only [abs_mul, abs_of_nonneg hi, abs_of_nonneg hj]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hj) (mul_le_mul_of_nonneg_left h₂ hi)
    _ = ε := by ring

private lemma mesh_approx (g : ℝ≥0 → ℝ) (hg : Continuous g) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, |interp n g s - g s| ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 (T + 1)) hg.continuousOn) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn s hs => ?_⟩
  have hn' : (1 : ℝ) / (n + 1 : ℕ) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
  have hn1 : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by simp)
  have hl : grid n (cell n s) ≤ s := cell_lower n s
  have hu : s ≤ grid n (cell n s + 1) := (cell_upper n s).le
  have hdist₁ : dist (grid n (cell n s)) s < δ := by
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (grid n (cell n s) : ℝ) ≤ s from hl))]
    have hh := mesh_width n (cell n s)
    have hu' : (s : ℝ) ≤ (grid n (cell n s + 1) : ℝ) := hu
    linarith
  have hdist₂ : dist (grid n (cell n s + 1)) s < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ grid n (cell n s + 1) from hu))]
    have hh := mesh_width n (cell n s)
    have hl' : (grid n (cell n s) : ℝ) ≤ (s : ℝ) := hl
    linarith
  have hupper : grid n (cell n s + 1) ≤ T + 1 := by
    change (grid n (cell n s + 1) : ℝ) ≤ (T : ℝ) + 1
    have hh := mesh_width n (cell n s)
    have hl' : (grid n (cell n s) : ℝ) ≤ (s : ℝ) := hl
    have hs' : (s : ℝ) ≤ (T : ℝ) := hs
    linarith
  apply interp_error
  · exact (hclose (x := grid n (cell n s)) ⟨by positivity, hl.trans (hs.trans (le_add_right le_rfl))⟩
      (y := s) ⟨by positivity, hs.trans (le_add_right le_rfl)⟩ hdist₁).le
  · exact (hclose (x := grid n (cell n s + 1)) ⟨by positivity, hupper⟩
      (y := s) ⟨by positivity, hs.trans (le_add_right le_rfl)⟩ hdist₂).le

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

private noncomputable def residual (n : ℕ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  B s ω - interp n (B · ω) s

private lemma gaussian_ball_pos (c v : ℝ) (hc : 0 < c) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < volume.withDensity (normalDensity c v) (Metric.ball x ε) := by
  have hm : Measurable (normalDensity c v) := by unfold normalDensity; fun_prop
  have hsupport : Function.support (normalDensity c v) = univ := by
    ext y
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.exp_pos _))).ne'
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,
    setLIntegral_pos_iff hm, hsupport, univ_inter]
  exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε⟩

private lemma grid_event_pos (hB : IsGridBrownian B μ) (n K : ℕ)
    (g : ℝ≥0 → ℝ) (hg0 : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ k ≤ K, |B (grid n k) ω - g (grid n k)| ≤ ε} := by
  let δ : ℝ := ε / (K + 1 : ℕ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D (i : ℕ) (ω : Ω) := B (grid n (i + 1)) ω - B (grid n i) ω
  let c (i : ℕ) := g (grid n (i + 1)) - g (grid n i)
  let H (i : ℕ) : Set Ω := D i ⁻¹' Metric.ball (c i) δ
  have hincr : iIndepFun D μ := hB.gridIndep n
  have hp i : 0 < μ (H i) := by
    obtain ⟨hm, c₀, hc₀, law⟩ := hB.incrementLaw n i
    change AEMeasurable (D i) μ at hm
    change μ.map (D i) = _ at law
    change 0 < μ (D i ⁻¹' Metric.ball (c i) δ)
    rw [← Measure.map_apply_of_aemeasurable hm Metric.isOpen_ball.measurableSet, law]
    exact gaussian_ball_pos _ _ hc₀ _ hδ
  have hp' : 0 < μ (⋂ i ∈ Finset.range K, H i) := by
    rw [hincr.meas_biInter (fun i _ => ⟨_, Metric.isOpen_ball.measurableSet, rfl⟩)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))
  have hzero : ∀ᵐ ω ∂μ, B (grid n 0) ω = 0 := by
    simpa [grid] using hB.initial
  refine hp'.trans_le (measure_mono_ae ?_)
  filter_upwards [hzero] with ω hω hmem
  have hk : ∀ k ≤ K, |B (grid n k) ω - g (grid n k)| ≤ k * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hω, show grid n 0 = 0 by simp [grid], hg0]
      simp
    | succ k ih =>
      intro hk
      have hinc : |D k ω - c k| < δ := by
        change ω ∈ (⋂ i ∈ Finset.range K, H i) at hmem
        exact (mem_iInter.mp (mem_iInter.mp hmem k) (Finset.mem_range.mpr
          (Nat.lt_of_succ_le hk)))
      rw [show B (grid n (k + 1)) ω - g (grid n (k + 1)) =
          (D k ω - c k) + (B (grid n k) ω - g (grid n k)) by dsimp [D, c]; ring]
      have h := (abs_add_le (D k ω - c k) (B (grid n k) ω - g (grid n k))).trans
        (add_le_add hinc.le (ih (Nat.le_of_succ_le hk)))
      push_cast
      linarith
  change ∀ k ≤ K, _
  intro k hK
  refine (hk k hK).trans ?_
  have hkc : (k : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast hK.trans (Nat.le_succ K)
  calc
    _ ≤ (K + 1 : ℕ) * δ := mul_le_mul_of_nonneg_right hkc hδ.le
    _ = ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ (by positivity)

private lemma brownian_tube [IsProbabilityMeasure μ] (hB : IsGridBrownian B μ) (g : ℝ≥0 → ℝ) (hg : Continuous g)
    (hg0 : g 0 = 0) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ T, |B t ω - g t| ≤ ε} := by
  classical
  let I := Icc (0 : ℝ≥0) T
  obtain ⟨Q, hQcount, hQdense⟩ := exists_countable_dense (↥I)
  let _ : Countable Q := hQcount.to_subtype
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := mesh_approx g hg T hη
  let U : Set (ℝ≥0 → ℝ) := {r | ∀ q : Q, |r q.1.1| ≤ η}
  have hU : MeasurableSet U := by
    rw [show U = ⋂ q : Q, {r : ℝ≥0 → ℝ | |r q.1.1| ≤ η} by ext; simp [U] ]
    exact MeasurableSet.iInter (fun q => measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q.1.1)) measurable_const)
  let A (n : ℕ) : Set Ω := (fun ω s => residual n B s ω) ⁻¹' U
  have hA : ∀ᵐ ω ∂μ, ω ∈ ⋃ n : ℕ, if N ≤ n then A n else ∅ := by
    filter_upwards [hB.cont] with ω hω
    obtain ⟨M, hM⟩ := mesh_approx (B · ω) hω T hη
    refine mem_iUnion.mpr ⟨max N M, ?_⟩
    simp only [if_pos (le_max_left N M)]
    intro q
    change |B q.1.1 ω - interp (max N M) (B · ω) q.1.1| ≤ η
    rw [abs_sub_comm]
    exact hM _ (le_max_right N M) _ q.1.2.2
  obtain ⟨n, hn, hp⟩ : ∃ n ≥ N, 0 < μ (A n) := by
    by_contra! h
    have hz : μ (⋃ n : ℕ, if N ≤ n then A n else ∅) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro k
      split_ifs with hk
      · exact nonpos_iff_eq_zero.mp (h k hk)
      · exact measure_empty
    have hone := measure_congr
      (show (⋃ n : ℕ, if N ≤ n then A n else ∅) =ᵐ[μ] univ by
        filter_upwards [hA] with ω hw
        exact propext (iff_of_true hw trivial))
    simp [hz] at hone
  let K := cell n T + 1
  let V : Set (ℕ → ℝ) := {v | ∀ k ≤ K, |v k - g (grid n k)| ≤ η}
  have hV : MeasurableSet V := by
    have heq : V = ⋂ k : ℕ, ⋂ (_ : k ≤ K),
        {v : ℕ → ℝ | |v k - g (grid n k)| ≤ η} := by ext; simp [V]
    rw [heq]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply k).sub measurable_const)) measurable_const))
  let C : Set Ω := (fun ω k => B (grid n k) ω) ⁻¹' V
  have hc : 0 < μ C := grid_event_pos hB n K g hg0 hη
  have hpos : 0 < μ (A n ∩ C) := by
    rw [(hB.bridgeIndep n).meas_inter
      (show MeasurableSet[MeasurableSpace.comap _ _] (A n) from ⟨U, hU, rfl⟩)
      (show MeasurableSet[MeasurableSpace.comap _ _] C from ⟨V, hV, rfl⟩)]
    exact ENNReal.mul_pos hp.ne' hc.ne'
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.cont] with ω hω hmem
  have hq (s : Q) : |B s.1.1 ω - g s.1.1| ≤ ε := by
    let t := s.1.1
    have ht := s.1.2.2
    have hk : cell n t ≤ cell n T := Nat.floor_mono (by
      exact mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) (by positivity))
    have ha : |B (grid n (cell n t)) ω - g (grid n (cell n t))| ≤ η :=
      hmem.2 _ (hk.trans (Nat.le_succ _))
    have hb : |B (grid n (cell n t + 1)) ω - g (grid n (cell n t + 1))| ≤ η :=
      hmem.2 _ (Nat.succ_le_succ hk)
    have hmid : |interp n (B · ω) t - interp n g t| ≤ η := by
      unfold interp
      rw [show ∀ a b c d w : ℝ, ((1 - w) * a + w * b) - ((1 - w) * c + w * d) =
        (1 - w) * (a - c) + w * (b - d) by intros; ring]
      calc
        _ ≤ |(1 - weight n t) * (B (grid n (cell n t)) ω - g (grid n (cell n t)))| +
          |weight n t * (B (grid n (cell n t + 1)) ω - g (grid n (cell n t + 1)))| := abs_add_le ..
        _ ≤ (1 - weight n t) * η + weight n t * η := by
          have h₁ := weight_nonneg n t
          have h₂ := sub_nonneg.mpr (weight_le_one n t)
          simp only [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
          exact add_le_add (mul_le_mul_of_nonneg_left ha h₂) (mul_le_mul_of_nonneg_left hb h₁)
        _ = η := by ring
    have hres : |B t ω - interp n (B · ω) t| ≤ η := hmem.1 s
    have hgerr := hN n hn t ht
    have htotal := (abs_add_le (B t ω - interp n (B · ω) t)
      ((interp n (B · ω) t - interp n g t) + (interp n g t - g t))).trans
      (add_le_add hres ((abs_add_le _ _).trans (add_le_add hmid hgerr)))
    rw [show B t ω - interp n (B · ω) t +
        (interp n (B · ω) t - interp n g t + (interp n g t - g t)) = B t ω - g t by ring] at htotal
    exact htotal.trans (by dsimp [η]; linarith)
  change ∀ t ≤ T, _
  intro t ht
  let F : I → ℝ := fun s => |B s.1 ω - g s.1|
  have hclosed : IsClosed {s : I | F s ≤ ε} := by
    exact isClosed_le (((hω.comp continuous_subtype_val).sub (hg.comp continuous_subtype_val)).abs)
      continuous_const
  have hsub : closure Q ⊆ {s : I | F s ≤ ε} :=
    closure_minimal (fun q hq' => hq ⟨q, hq'⟩) hclosed
  exact hsub (hQdense ⟨t, by positivity, ht⟩)

end Brownian

private lemma vector_tube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsGridBrownian (W i) μ)
    (hi : iIndepFun (fun i ω t => W i t ω) μ) (g : ℝ≥0 → E) (hg : Continuous g)
    (hg0 : g 0 = 0) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ T, ‖(fun i => W i t ω) - g t‖ ≤ ε} := by
  classical
  let I := Icc (0 : ℝ≥0) T
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense (↥I)
  let _ : Countable Q := hQc.to_subtype
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  have hgc (i : Fin 3) : Continuous (fun t => g t i) :=
    (continuous_apply i).comp hg
  let A (i : Fin 3) : Set (ℝ≥0 → ℝ) :=
    {v | ∀ q : Q, |v q.1.1 - g q.1.1 i| ≤ η}
  have hA i : MeasurableSet (A i) := by
    rw [show A i = ⋂ q : Q, {v : ℝ≥0 → ℝ | |v q.1.1 - g q.1.1 i| ≤ η} by
      ext; simp [A] ]
    exact MeasurableSet.iInter (fun q =>
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply q.1.1).sub measurable_const)) measurable_const)
  let C (i : Fin 3) : Set Ω := (fun ω t => W i t ω) ⁻¹' A i
  have hp i : 0 < μ (C i) :=
    (brownian_tube (hW i) (fun t => g t i) (hgc i) (by simp [hg0]) T hη).trans_le
      (measure_mono (fun _ hw q => hw _ q.1.2.2))
  have hpos : 0 < μ (⋂ i, C i) := by
    rw [hi.meas_iInter (fun i => ⟨A i, hA i, rfl⟩)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.mpr (fun i => (hW i).cont)] with ω hω hw
  intro t ht
  let v : E := (fun i => W i t ω) - g t
  have hcoord (i : Fin 3) : |v i| ≤ η := by
    let F : I → ℝ := fun s => |W i s.1 ω - g s.1 i|
    have hc : IsClosed {s : I | F s ≤ η} :=
      isClosed_le ((((hω i).comp continuous_subtype_val).sub ((hgc i).comp continuous_subtype_val)).abs)
        continuous_const
    have hs : closure Q ⊆ {s : I | F s ≤ η} :=
      closure_minimal (fun q hq => (mem_iInter.mp hw i) ⟨q, hq⟩) hc
    exact hs (hQd ⟨t, by positivity, ht⟩)
  change ‖v‖ ≤ ε
  apply (pi_norm_le_iff_of_nonneg hε.le).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (hcoord i).trans (by dsimp [η]; linarith)

private lemma dot_cont : Continuous (fun u : E => dot u u) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i))

private lemma unit_norm {u : E} (hu : dot u u = 1) : ‖u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin 3 => u j * u j)
    (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  change _ ≤ dot u u at hi
  rw [hu] at hi
  by_contra! h
  have hh := sq_lt_sq.mpr (by simpa using h : |(1 : ℝ)| < |u i|)
  nlinarith only [hi, hh]

private lemma abs_dot (u v : E) : |dot u v| ≤ 3 * ‖u‖ * ‖v‖ := by
  unfold dot
  calc
    _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (abs_nonneg _) (norm_nonneg _)
    _ = 3 * ‖u‖ * ‖v‖ := by simp; ring

private lemma dot_sub_left (u v w : E) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right (u v w : E) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma angular_norm (A : E →L[ℝ] E) {u : E} (hu : dot u u = 1) :
    ‖angular A u‖ ≤ 4 * ‖A‖ := by
  have hu' := unit_norm hu
  have hau : ‖A u‖ ≤ ‖A‖ := (A.le_opNorm u).trans (by
    simpa using mul_le_mul_of_nonneg_left hu' (norm_nonneg A))
  have hh : |dot u (A u)| ≤ 3 * ‖A u‖ := (abs_dot _ _).trans (by
    have := mul_le_mul_of_nonneg_right hu' (norm_nonneg (A u))
    nlinarith only [this])
  calc
    ‖angular A u‖ ≤ ‖A u‖ + ‖dot u (A u) • u‖ := norm_sub_le _ _
    _ ≤ 4 * ‖A‖ := by
      have hs := mul_le_mul_of_nonneg_left hu' (abs_nonneg (dot u (A u)))
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith only [hau, hh, hs]

private lemma angular_matrix_bound (A B : E →L[ℝ] E) {u : E} (hu : dot u u = 1) :
    dist (angular A u) (angular B u) ≤ 4 * ‖A - B‖ := by
  have h : angular A u - angular B u = angular (A - B) u := by
    simp only [angular, sub_apply, dot_sub_right, sub_smul]
    abel
  rw [dist_eq_norm, h]
  exact angular_norm _ hu

private lemma angular_lipschitz (A : E →L[ℝ] E) {L : ℝ≥0} (hA : ‖A‖ ≤ L) :
    LipschitzOnWith (10 * L) (angular A) {u | dot u u = 1} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hu' := unit_norm (show dot u u = 1 from hu)
  have hv' := unit_norm (show dot v v = 1 from hv)
  have hAl (w : E) : ‖A w‖ ≤ (L : ℝ) * ‖w‖ :=
    (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hau : ‖A u‖ ≤ (L : ℝ) :=
    (hAl u).trans (by simpa using mul_le_mul_of_nonneg_left hu' L.coe_nonneg)
  have hav : ‖A v‖ ≤ (L : ℝ) :=
    (hAl v).trans (by simpa using mul_le_mul_of_nonneg_left hv' L.coe_nonneg)
  have hinner : |dot u (A u) - dot v (A v)| ≤ 6 * (L : ℝ) * ‖u - v‖ := by
    rw [show dot u (A u) - dot v (A v) =
      dot (u - v) (A u) + dot v (A (u - v)) by simp [map_sub, dot_sub_left, dot_sub_right] ]
    have h₁ := (abs_dot (u - v) (A u)).trans (mul_le_mul_of_nonneg_left hau (by positivity))
    have h₂ : |dot v (A (u - v))| ≤ 3 * ‖A (u - v)‖ := (abs_dot v (A (u - v))).trans (by
      have hi := mul_le_mul_of_nonneg_right hv' (norm_nonneg (A (u - v)))
      linarith only [hi])
    have h₃ := hAl (u - v)
    linarith only [abs_add_le (dot (u - v) (A u)) (dot v (A (u - v))), h₁, h₂, h₃]
  have hcoef : |dot v (A v)| ≤ 3 * (L : ℝ) := (abs_dot v (A v)).trans (by
    have := mul_le_mul_of_nonneg_right hv' (norm_nonneg (A v))
    linarith only [this, hav])
  have heq : angular A u - angular A v =
      A (u - v) - ((dot u (A u) - dot v (A v)) • u + dot v (A v) • (u - v)) := by
    simp only [angular, map_sub, sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, heq]
  have h₁ : ‖(dot u (A u) - dot v (A v)) • u‖ ≤ 6 * (L : ℝ) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_left hu' (abs_nonneg (dot u (A u) - dot v (A v)))
    exact (by simpa only [mul_one] using hh :
      |dot u (A u) - dot v (A v)| * ‖u‖ ≤ |dot u (A u) - dot v (A v)|).trans hinner
  have h₂ : ‖dot v (A v) • (u - v)‖ ≤ 3 * (L : ℝ) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  push_cast
  linarith only [hAl (u - v), h₁, h₂,
    norm_sub_le (A (u - v)) ((dot u (A u) - dot v (A v)) • u + dot v (A v) • (u - v)),
    norm_add_le ((dot u (A u) - dot v (A v)) • u) (dot v (A v) • (u - v))]

private lemma primitive_deriv (q : ℝ → E) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (fun u => ∫ a in 0..u, q a) (q t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hq'⟩ := Metric.continuousAt_iff.mp hq.continuousAt c hc
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  have hEq : (∫ a in 0..u, q a) - (∫ a in 0..t, q a) - (u - t) • q t =
      ∫ a in t..u, q a - q t := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => q t) volume t u),
      intervalIntegral.integral_const,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hq.intervalIntegrable (0 : ℝ) t) (hq.intervalIntegrable t u)]
    abel
  rw [hEq, Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have hvt : dist v t ≤ dist u t := by
    rw [dist_comm v t, dist_comm u t]
    exact Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc hv)
  have hb := hq' (hvt.trans_lt (show dist u t < δ from hu))
  exact (show ‖q v - q t‖ < c by simpa only [dist_eq_norm] using hb).le

private def FlowBound (L T C : ℝ) : Prop :=
  ∀ (u u' : ℝ → E) (a b δ ε : ℝ),
    b - a ≤ T → 0 ≤ ε → ‖u a‖ ≤ δ →
    ContinuousOn u (Icc a b) →
    (∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t) →
    (∀ t ∈ Ico a b, ‖u' t‖ ≤ L * ‖u t‖ + ε) →
    ∀ t ∈ Icc a b, ‖u t‖ ≤ C * (δ + ε * T)

/-- A finite-interval stability estimate obtained from the mean value bound on short intervals. -/
private lemma exists_flow_bound (L T : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ FlowBound L T C := by
  let w := 1 / (2 * (L + 1))
  have hw : 0 < w := by dsimp [w]; positivity
  have hLw : L * w ≤ 1 / 2 := by
    unfold w
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (T / w)
  have hN' : T ≤ N * w := (div_le_iff₀ hw).mp hN
  refine ⟨2 ^ N, by positivity, ?_⟩
  intro u u' a b δ ε hab hε hstart hcont hder hderbound
  have localBound (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hlen : t - s ≤ w) :
      ‖u t‖ ≤ 2 * (‖u s‖ + ε * (t - s)) := by
    have subI : Icc s t ⊆ Icc a b := fun _ h => ⟨hs.trans h.1, h.2.trans ht⟩
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
      (hcont.mono subI).norm
    have hB : 0 ≤ L * ‖u m‖ + ε := add_nonneg (mul_nonneg hL (norm_nonneg _)) hε
    have htrack := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hcont.mono subI)
      (fun x hx => hder x ⟨hs.trans hx.1, hx.2.trans_le ht⟩)
      (C := L * ‖u m‖ + ε) (fun x hx =>
        (hderbound x ⟨hs.trans hx.1, hx.2.trans_le ht⟩).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (hmax (show x ∈ Icc s t from ⟨hx.1, hx.2.le⟩)) hL) _)) m hm
    have hnorm : ‖u m‖ ≤ ‖u s‖ + (L * ‖u m‖ + ε) * (t - s) := by
      have hdiff : ‖u m‖ ≤ ‖u m - u s‖ + ‖u s‖ := norm_le_norm_sub_add _ _
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hm.2 s) hB
      linarith only [hdiff, htrack, hmul]
    have hquarter := (mul_le_mul_of_nonneg_left hlen hL).trans hLw
    have hmul := mul_le_mul_of_nonneg_right hquarter (norm_nonneg (u m))
    exact (hmax (show t ∈ Icc s t from ⟨hst, le_rfl⟩)).trans (by nlinarith only [hnorm, hmul])
  have aux : ∀ n : ℕ, ∀ t ∈ Icc a b, t - a ≤ n * w →
      ‖u t‖ ≤ (2 : ℝ) ^ n * (δ + ε * (t - a)) := by
    intro n
    induction n with
    | zero =>
      intro t ht ht'
      have : t = a := by simp at ht'; linarith only [ht', ht.1]
      simpa [this] using hstart
    | succ n ih =>
      intro t ht ht'
      let s := max a (t - w)
      have hs : a ≤ s := le_max_left _ _
      have hst : s ≤ t := max_le ht.1 (by linarith only [hw])
      have hlen : t - s ≤ w := by have := le_max_right a (t - w); linarith
      have hsn : s - a ≤ n * w := by
        have hp : 0 ≤ (n : ℝ) * w := by positivity
        have hh : s ≤ a + n * w := max_le (by linarith only [hp]) (by
          push_cast at ht'; linarith only [ht'])
        linarith only [hh]
      have hi := ih s ⟨hs, hst.trans ht.2⟩ hsn
      have hj := localBound s t hs hst ht.2 hlen
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hk := mul_le_mul_of_nonneg_right hpow (mul_nonneg hε (sub_nonneg.mpr hst))
      rw [pow_succ]
      nlinarith only [hi, hj, hk]
  intro t ht
  have htime : t - a ≤ T := (sub_le_sub_right ht.2 a).trans hab
  exact (aux N t ht (htime.trans hN')).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left htime hε) δ)
      (by positivity))

private lemma base_tracking (L : ℝ≥0) (f : E → E) (hf : LipschitzWith L f)
    (p q : ℝ → E) (hp : Continuous p) (hq : Continuous q) {η T : ℝ}
    (hη : 0 ≤ η) (C : ℝ) (hC : FlowBound L T C)
    (h : ∀ t ∈ Icc 0 T, ‖p t - q t - (∫ u in 0..t, f (p u) - f (q u))‖ ≤ η) :
    ∀ t ∈ Icc 0 T, dist (p t) (q t) ≤ η * (1 + C * L * T) := by
  let D (t : ℝ) := ∫ u in 0..t, f (p u) - f (q u)
  have hD t : HasDerivAt D (f (p t) - f (q t)) t :=
    primitive_deriv _ ((hf.continuous.comp hp).sub (hf.continuous.comp hq)) _
  have hdist t (ht : t ∈ Icc 0 T) : ‖p t - q t‖ ≤ η + ‖D t‖ := by
    have hh : p t - q t = (p t - q t - D t) + D t := by abel
    nth_rw 1 [hh]
    exact (norm_add_le _ _).trans (add_le_add_left (h t ht) _)
  intro t ht
  have hb := hC D (fun u => f (p u) - f (q u)) 0 T 0 (L * η)
    (by simp) (by positivity) (by simp [D])
    (continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)).continuousOn
    (fun u _ => (hD u).hasDerivWithinAt) (fun u hu => ?_) t ht
  · rw [dist_eq_norm]
    have hx := hdist t ht
    nlinarith only [hx, hb]
  · have hh := hf.dist_le_mul (p u) (q u)
    rw [dist_eq_norm, dist_eq_norm] at hh
    have hi := mul_le_mul_of_nonneg_left (hdist u ⟨hu.1, hu.2.le⟩) L.coe_nonneg
    linarith

private noncomputable def clamp (a : ℝ) : ℝ := max 0 (min 1 a)

private lemma clamp_nonpos {a : ℝ} (ha : a ≤ 0) : clamp a = 0 :=
  max_eq_left ((min_le_right _ _).trans ha)

private lemma clamp_one {a : ℝ} (ha : 1 ≤ a) : clamp a = 1 := by
  simp [clamp, min_eq_left ha]

set_option maxHeartbeats 700000 in
private lemma track_direction (L : ℝ≥0) (f : E → E) (p s : ℝ → E)
    (z θ : E) (r : ℝ → E) {δ T K : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hKbound : FlowBound (10 * L) T K)
    (hDF : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hS0 : s 0 = θ) (hSunit : ∀ t, dot (s t) (s t) = 1)
    (hSder : ∀ t, 0 ≤ t → HasDerivWithinAt s
      (angular (fderiv ℝ f (p t)) (s t)) (Ici 0) t)
    (hr0 : r 0 = θ) (hrUnit : ∀ t, dot (r t) (r t) = 1)
    (hr : ∀ t, HasDerivAt r (angular (fderiv ℝ f z) (r t)) t)
    (hclose : ∀ t ∈ Icc δ (δ + T), ‖fderiv ℝ f (p t) - fderiv ℝ f z‖ ≤ δ) :
    dist (s (δ + T + δ)) (r T) ≤ 4 * L * δ + K * (4 * L * δ + 4 * δ * T) := by
  let J := δ + T
  let F := J + δ
  have hJ : δ < J := by dsimp [J]; linarith
  have hJF : J < F := by dsimp [F]; linarith
  have hScont : ContinuousOn s (Ici 0) :=
    fun t ht => (hSder t ht).continuousWithinAt
  have hright (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt s (angular (fderiv ℝ f (p t)) (s t)) (Ici t) t :=
    (hSder t ht).mono (fun _ hu => ht.trans hu)
  have hshort (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      dist (s v) (s u) ≤ (4 * (L : ℝ)) * (v - u) := by
    rw [dist_eq_norm]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (hScont.mono (fun _ ht => hu.trans ht.1))
      (fun t ht => hright t (hu.trans ht.1))
      (fun t _ => (angular_norm _ (hSunit t)).trans
        (mul_le_mul_of_nonneg_left (hDF _) (by norm_num))) v ⟨huv, le_rfl⟩
  let R (t : ℝ) := r (t - δ)
  have hRder (t : ℝ) : HasDerivAt R (angular (fderiv ℝ f z) (R t)) t := by
    have harg : HasDerivAt (fun u : ℝ => u - δ) 1 t := (hasDerivAt_id t).sub_const δ
    simpa only [R, Function.comp_def, one_smul] using (hr (t - δ)).scomp t harg
  let A := fderiv ℝ f z
  let U (t : ℝ) := s t - R t
  let dU (t : ℝ) := angular (fderiv ℝ f (p t)) (s t) - angular A (R t)
  have hUc : ContinuousOn U (Icc δ J) :=
    (hScont.mono (fun _ ht => hδ.le.trans ht.1)).sub
      (continuous_iff_continuousAt.mpr (fun t => (hRder t).continuousAt)).continuousOn
  have hUd (t : ℝ) (ht : t ∈ Ico δ J) : HasDerivWithinAt U (dU t) (Ici t) t :=
    (hright t (hδ.le.trans ht.1)).sub (hRder t).hasDerivWithinAt
  have hUS (t : ℝ) (ht : t ∈ Ico δ J) : ‖dU t‖ ≤ 10 * (L : ℝ) * ‖U t‖ + 4 * δ := by
    have hl := (angular_lipschitz A (hDF z)).dist_le_mul (s t)
      (hSunit t) (R t)
      (hrUnit (t - δ))
    have hd := (angular_matrix_bound (fderiv ℝ f (p t)) A (hSunit t)).trans
      (mul_le_mul_of_nonneg_left (hclose t ⟨ht.1, ht.2.le⟩) (by norm_num))
    have he : ‖dU t‖ ≤ dist (angular (fderiv ℝ f (p t)) (s t)) (angular A (s t)) +
        dist (angular A (s t)) (angular A (R t)) := by
      simpa only [dist_eq_norm, dU] using
        dist_triangle (angular (fderiv ℝ f (p t)) (s t))
          (angular A (s t)) (angular A (R t))
    have hl' : dist (angular A (s t)) (angular A (R t)) ≤ 10 * (L : ℝ) * ‖U t‖ := by
      simpa [dist_eq_norm, U] using hl
    linarith only [he, hl', hd]
  have hU0 : ‖U δ‖ ≤ 4 * L * δ := by
    simpa [U, R, hr0, hS0, dist_eq_norm] using hshort 0 δ le_rfl hδ.le
  have htime : J - δ = T := by dsimp [J]; ring
  have hHold := hKbound U dU δ J (4 * L * δ) (4 * δ) (by rw [htime])
    (by positivity) hU0 hUc hUd hUS J ⟨hJ.le, le_rfl⟩
  have hHold' : dist (s J) (r T) ≤ K * (4 * L * δ + 4 * δ * T) := by
    simpa [U, R, htime, dist_eq_norm] using hHold
  have hlast := hshort J F (hδ.le.trans hJ.le) hJF.le
  rw [show F - J = δ by dsimp [F]; ring] at hlast
  exact (dist_triangle (s F) (s J) (r T)).trans (add_le_add hlast hHold')

set_option maxHeartbeats 1000000 in
private lemma exists_control_path (f : E → E) (x θ : E) (L : ℝ≥0)
    (hL : LipschitzWith L f) (hf : Smooth f) (hθ : dot θ θ = 1)
    (hcontrol : FrozenControl f) (V : Set (E × E)) (hV : IsOpen V)
    (hNV : (V ∩ stateSpace).Nonempty) :
    ∃ F : ℝ, 0 < F ∧ ∃ g : ℝ≥0 → E, Continuous g ∧ g 0 = 0 ∧
      ∃ η : ℝ, 0 < η ∧ ∀ (P s : ℝ → E) (w : ℝ≥0 → E),
        Continuous P → s 0 = θ → (∀ t, dot (s t) (s t) = 1) →
        (∀ t, 0 ≤ t → P t = x + (∫ u in 0..t, f (P u)) + w t.toNNReal) →
        (∀ t, 0 ≤ t → HasDerivWithinAt s
          (angular (fderiv ℝ f (P t)) (s t)) (Ici 0) t) →
        (∀ t ≤ F.toNNReal, ‖w t - g t‖ ≤ η) → (P F, s F) ∈ V ∩ stateSpace := by
  classical
  obtain ⟨⟨y, σ⟩, hyV, hy, hσ⟩ := hNV
  have hy' : dot y y < 1 := hy
  have hσ' : dot σ σ = 1 := hσ
  let B : Set (E × E) := {p | dot p.1 p.1 < 1}
  have hB : IsOpen B := isOpen_lt (dot_cont.comp continuous_fst) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.inter hB) (y, σ) ⟨hyV, hy'⟩
  obtain ⟨z, T, hT, r, hr0, hrUnit, hr, hrT⟩ :=
    hcontrol θ σ hθ hσ' (ε / 2) (by positivity)
  obtain ⟨K, hK, hKbound⟩ := exists_flow_bound (10 * L) T (by positivity)
  let C := (4 * (L : ℝ) + 4 * T) * K + 4 * L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have herror : δ * C < ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, hC]
  let J := δ + T
  let F := J + δ
  have hJ : δ < J := by dsimp [J]; linarith
  have hF : 0 < F := by dsimp [F, J]; positivity
  have hJF : J < F := by dsimp [F]; linarith
  have hDF : ∀ p : E, ‖fderiv ℝ f p‖ ≤ L := fun _ =>
    norm_fderiv_le_of_lipschitz ℝ hL
  have hder : Continuous (fderiv ℝ f) := (hf 1).2
  obtain ⟨a, ha, ha'⟩ := Metric.continuousAt_iff.mp hder.continuousAt δ hδ
  let α := min a ε
  have hα : 0 < α := lt_min ha hε
  obtain ⟨Cbase, hCbase, hCb⟩ := exists_flow_bound L F L.coe_nonneg
  let η := α / (2 * (1 + Cbase * L * F))
  have hη : 0 < η := by dsimp [η]; positivity
  have heta : η * (1 + Cbase * L * F) = α / 2 := by
    have h : 1 + Cbase * (L : ℝ) * F ≠ 0 := by positivity
    dsimp [η]
    rw [← div_div]
    exact div_mul_cancel₀ _ h
  let ramp (t : ℝ) : E :=
    x + clamp (t / δ) • (z - x) + clamp ((t - J) / δ) • (y - z)
  have rampCont : Continuous ramp := by
    have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have h₁ : Continuous (fun t : ℝ => t / δ) := continuous_id.div_const _
    have h₂ : Continuous (fun t : ℝ => (t - J) / δ) :=
      (continuous_id.sub continuous_const).div_const _
    exact (continuous_const.add ((hc.comp h₁).smul continuous_const)).add
      ((hc.comp h₂).smul continuous_const)
  have rampZero : ramp 0 = x := by
    have hj0 : (-J) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [ramp, clamp_nonpos (le_refl (0 : ℝ)), clamp_nonpos hj0]
  have rampHold : ∀ t ∈ Icc δ J, ramp t = z := by
    intro t ht
    have h1 : 1 ≤ t / δ := (le_div_iff₀ hδ).2 (by simpa using ht.1)
    have h2 : (t - J) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hδ.le
    simp only [ramp, clamp_one h1, clamp_nonpos h2, one_smul, zero_smul, add_zero]
    abel
  have rampEnd : ramp F = y := by
    have h1 : 1 ≤ F / δ := (le_div_iff₀ hδ).2 (by dsimp [F, J]; linarith)
    have h2 : 1 ≤ (F - J) / δ := (le_div_iff₀ hδ).2 (by dsimp [F]; linarith)
    simp only [ramp, clamp_one h1, clamp_one h2, one_smul]
    abel
  let g (t : ℝ≥0) := ramp t - x - (∫ u in 0..(t : ℝ), f (ramp u))
  have hg : Continuous g := by
    have hp : Continuous fun t : ℝ => ∫ u in 0..t, f (ramp u) :=
      continuous_iff_continuousAt.mpr fun t =>
        (primitive_deriv _ (hL.continuous.comp rampCont) t).continuousAt
    exact ((rampCont.comp NNReal.continuous_coe).sub continuous_const).sub (hp.comp NNReal.continuous_coe)
  have hg0 : g 0 = 0 := by simp [g, rampZero]
  refine ⟨F, hF, g, hg, hg0, η, hη, ?_⟩
  intro P s w hX hS0 hSunit hXeq hSder hsmall
  have htrack : ∀ t ∈ Icc 0 F, dist (P t) (ramp t) ≤ α / 2 := by
    intro t ht
    rw [← heta]
    apply base_tracking L f hL P ramp hX rampCont hη.le Cbase hCb _ t ht
    intro u hu
    have hU : u.toNNReal ≤ F.toNNReal := Real.toNNReal_le_toNNReal hu.2
    have hh := hsmall u.toNNReal hU
    simp only [g, Real.coe_toNNReal u hu.1] at hh
    have hiX : IntervalIntegrable (fun v => f (P v)) volume 0 u :=
      (hL.continuous.comp hX).intervalIntegrable _ _
    have hiR : IntervalIntegrable (fun v => f (ramp v)) volume 0 u :=
      (hL.continuous.comp rampCont).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hiX hiR, hXeq u hu.1]
    convert hh using 2
    abel
  have hclose t (ht : t ∈ Icc δ J) :
      ‖fderiv ℝ f (P t) - fderiv ℝ f z‖ ≤ δ := by
    have hx := htrack t ⟨hδ.le.trans ht.1, ht.2.trans hJF.le⟩
    rw [rampHold t ht] at hx
    have hαa : α ≤ a := min_le_left _ _
    have hx' : dist (P t) z < a := hx.trans_lt (by linarith only [hαa, hα])
    simpa only [dist_eq_norm] using (ha' hx').le
  have hDirection : dist (s F) (r T) ≤ 4 * L * δ + K * (4 * L * δ + 4 * δ * T) :=
    track_direction L f P s z θ r hδ hT hKbound hDF hS0 hSunit hSder
      hr0 hrUnit hr hclose
  have hsbound : dist (s F) σ < ε := by
    calc
      _ ≤ dist (s F) (r T) + dist (r T) σ := dist_triangle _ _ _
      _ < 4 * L * δ + K * (4 * L * δ + 4 * δ * T) + ε / 2 :=
        add_lt_add_of_le_of_lt hDirection hrT
      _ < ε := by dsimp [C] at herror; nlinarith only [herror]
  have hxbound := htrack F ⟨hF.le, le_rfl⟩
  rw [rampEnd] at hxbound
  have hxε : dist (P F) y < ε := by
    have hαε : α ≤ ε := min_le_right _ _
    linarith only [hxbound, hαε, hε]
  have hpair : (P F, s F) ∈ V ∩ B := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hxε, hsbound⟩)
  exact ⟨hpair.1, hpair.2, hSunit F⟩

end OMA.S_mo_406214

open OMA.S_mo_406214

theorem OMA.solution : type_of% @OMA.S_mo_406214.main := by
  intro Ω mΩ μ hμ f x θ W X S hf hfL hcontrol hinit hsde V hV hNV
  obtain ⟨L, hL⟩ := hfL
  obtain ⟨hW, hiW, _, _, hpaths⟩ := hsde
  obtain ⟨F, hF, g, hg, hg0, η, hη, htube⟩ :=
    exists_control_path f x θ L hL hf hinit.2 hcontrol V hV hNV
  have hnoise := vector_tube W hW hiW g hg hg0 F.toNNReal hη
  refine ⟨F, hF, hnoise.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [hpaths] with ω hpath hsmall
  exact htube (X · ω) (S · ω) (fun t i => W i t ω)
    hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2.1 hpath.2.2.2.2 hsmall
