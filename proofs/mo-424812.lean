import OMAStatements.S_mo_424812
import Mathlib

/-!
# mo-424812: a fixed column of the Szego kernel can be unbounded (disproof)

Question: https://mathoverflow.net/questions/424812. Hardy-space convention: closure of the
boundary values of functions holomorphic inside and continuous up to the boundary (as in Lebl,
*Tasty Bits of Several Complex Variables*, section 5.3).

Counterexample in C^2, with s = |w|^2:
  Om = { |z - e^{i al(s)}|^2 < 1 - et(s) },
where al moves from -5pi/12 (s <= 7/12) to 5pi/12 (s >= 2/3), and et vanishes to second order at
s = 1/2 and at s = 3/4. It is smooth, bounded and connected, and is not claimed to be pseudoconvex.

Outline.
* Averages over |w| = const on the two lobes (s near 1/2 and near 3/4) glue to one holomorphic
  function on the union of two discs meeting at a corner at z = 0.
* Pair with ee eps z = z^(13/20)/(z+eps)^2. The singular contributions of the lobes carry the
  phases e^{-i pi/2} and e^{i pi/2}, so they cancel (`Zi_sum`, `ME`).
* If the column k_v were bounded, eps -> 0 would give |v_z|^(13/20-2) <= C ‖k_v‖ (`KEY`).
* Point evaluation gives ‖k_v‖ <= C/|v_z| along v_z -> 0 (`PE_lob`), a contradiction (`final`).

The idea of a rotating Hartogs domain is in the spirit of D. Barrett's example for the Bergman
projection (Ann. of Math. 119, 1984). All standard facts used come from Mathlib.
-/

open OMA.S_mo_424812 MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace SK

noncomputable def dl : ℝ := 5 * Real.pi / 6
noncomputable def ch (s : ℝ) : ℝ := Real.smoothTransition (12 * s - 7)
noncomputable def al (s : ℝ) : ℝ := dl * (ch s - 1 / 2)
noncomputable def et (s : ℝ) : ℝ := (1 - ch s) * (s - 1/2)^2 + ch s * (s - 3/4)^2
noncomputable def ce (s : ℝ) : ℂ := Complex.exp (al s * Complex.I)
noncomputable def rh (p : Space 2) : ℝ := ‖p 0 - ce (‖p 1‖^2)‖^2 - 1 + et (‖p 1‖^2)
def Om : Set (Space 2) := {p | rh p < 0}

lemma ch_zero {s : ℝ} (h : s ≤ 7/12) : ch s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma ch_one {s : ℝ} (h : 2/3 ≤ s) : ch s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma ch_nonneg (s : ℝ) : 0 ≤ ch s := Real.smoothTransition.nonneg _
lemma ch_le (s : ℝ) : ch s ≤ 1 := Real.smoothTransition.le_one _
lemma ch_contDiff : ContDiff ℝ ∞ ch := by
  unfold ch
  exact Real.smoothTransition.contDiff.comp (by fun_prop)
lemma al_contDiff : ContDiff ℝ ∞ al := by
  have := ch_contDiff
  unfold al; fun_prop
lemma et_contDiff : ContDiff ℝ ∞ et := by
  have := ch_contDiff
  unfold et; fun_prop
lemma ce_contDiff : ContDiff ℝ ∞ ce := by
  unfold ce
  have h : ContDiff ℝ ∞ (fun s : ℝ => ((al s : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp al_contDiff
  exact (h.mul contDiff_const).cexp
lemma et_nonneg (s : ℝ) : 0 ≤ et s := by
  have h1 := ch_nonneg s
  have h2 := ch_le s
  unfold et
  have : 0 ≤ 1 - ch s := by linarith
  positivity
lemma norm_ce (s : ℝ) : ‖ce s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma sq_contDiff : ContDiff ℝ ∞ (fun p : Space 2 => ‖p 1‖^2) := by
  have h : ContDiff ℝ ∞ (fun p : Space 2 => p 1) := by fun_prop
  exact h.norm_sq ℝ
lemma rh_contDiff : ContDiff ℝ ∞ rh := by
  unfold rh
  have h : ContDiff ℝ ∞ (fun p : Space 2 => p 0) := by fun_prop
  have h1 := ce_contDiff.comp sq_contDiff
  have h2 := et_contDiff.comp sq_contDiff
  exact (((h.sub h1).norm_sq ℝ).sub contDiff_const).add h2

lemma et_lt {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 2/3) : et s < 1 := by
  have h1 := ch_nonneg s
  have h2 := ch_le s
  unfold et
  have a : (s-1/2)^2 ≤ 9/16 := by nlinarith
  have b : (s-3/4)^2 ≤ 9/16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left b h1]
lemma et_big {s : ℝ} (h : 2/3 ≤ s) : et s = (s-3/4)^2 := by
  unfold et; rw [ch_one h]; ring
lemma et_small {s : ℝ} (h : s ≤ 7/12) : et s = (s-1/2)^2 := by
  unfold et; rw [ch_zero h]; ring
lemma et_lt_iff {s : ℝ} (h0 : 0 ≤ s) : et s < 1 ↔ s < 7/4 := by
  rcases le_total s (2/3) with h | h
  · exact ⟨fun _ => by linarith, fun _ => et_lt h0 h⟩
  · rw [et_big h]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

lemma Om_open : IsOpen Om := isOpen_lt rh_contDiff.continuous continuous_const

lemma Om_bdd : Bornology.IsBounded Om := by
  refine (Metric.isBounded_closedBall (x := (0 : Space 2)) (r := 4)).subset ?_
  intro p hp
  have hp : rh p < 0 := hp
  unfold rh at hp
  have h1 : et (‖p 1‖^2) < 1 := by nlinarith [sq_nonneg ‖p 0 - ce (‖p 1‖^2)‖]
  have h2 := (et_lt_iff (sq_nonneg _)).1 h1
  have h3 : ‖p 0 - ce (‖p 1‖^2)‖ < 1 := by
    nlinarith [et_nonneg (‖p 1‖^2), norm_nonneg (p 0 - ce (‖p 1‖^2))]
  have h4 : ‖p 0‖ ≤ 2 := by
    have := norm_sub_norm_le (p 0) (ce (‖p 1‖^2))
    rw [norm_ce] at this; linarith
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  constructor
  · norm_num
  · simp only [Fin.sum_univ_two]
    nlinarith [norm_nonneg (p 0)]

lemma frontier_eq {p : Space 2} (hp : p ∈ frontier Om) : rh p = 0 := by
  have := frontier_lt_subset_eq rh_contDiff.continuous continuous_const hp
  simpa using this

lemma rh_fderiv {p : Space 2} (hp : rh p = 0) : fderiv ℝ rh p ≠ 0 := by
  intro h0
  have hd : HasFDerivAt rh (0 : Space 2 →L[ℝ] ℝ) p := by
    have := (rh_contDiff.differentiable (by simp) p).hasFDerivAt
    rwa [h0] at this
  have key : ∀ v : Space 2, HasDerivAt (fun t : ℝ => rh (p + t • v)) 0 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have h2 : HasFDerivAt rh (0 : Space 2 →L[ℝ] ℝ) (p + (0:ℝ) • v) := by simpa using hd
    have h3 := h2.comp_hasDerivAt (0:ℝ) h1
    exact h3.congr_deriv (by simp)
  by_cases hz : p 0 = ce (‖p 1‖^2)
  · have he : et (‖p 1‖^2) = 1 := by
      unfold rh at hp; rw [hz] at hp; simp at hp; linarith
    have hs : ‖p 1‖^2 = 7/4 := by
      rcases le_total (‖p 1‖^2) (2/3) with h | h
      · have := et_lt (sq_nonneg _) h; linarith
      · rw [et_big h] at he; nlinarith
    have k := key (!₂[0, p 1])
    have e : (fun t : ℝ => rh (p + t • (!₂[0, p 1] : Space 2))) =ᶠ[nhds 0]
        fun t : ℝ => ((1+t)^2 * (7/4) - 3/4)^2 - 1 := by
      have : ∀ᶠ t : ℝ in nhds 0, -(1/10) < t := lt_mem_nhds (by norm_num)
      filter_upwards [this] with t ht
      have n : ‖p 1 + (t:ℂ) * p 1‖^2 = (1+t)^2 * (7/4) := by
        rw [← hs, show p 1 + (t:ℂ) * p 1 = ((1 + t : ℝ) : ℂ) * p 1 by push_cast; ring, norm_mul,
          mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have b : 2/3 ≤ (1+t)^2 * (7/4) := by nlinarith
      have cc : ce ((1+t)^2 * (7/4)) = ce (7/4) := by
        unfold ce al; rw [ch_one b, ch_one (by norm_num)]
      simp only [rh, PiLp.add_apply, PiLp.smul_apply]
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, smul_zero, add_zero]
      rw [n, cc, et_big b, hz, hs]; simp; ring
    have k2 := k.congr_of_eventuallyEq e.symm
    have k3 : HasDerivAt (fun t : ℝ => ((1+t)^2 * (7/4) - 3/4)^2 - 1) 7 0 := by
      have a1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
      exact ((((a1.pow 2).mul_const (7/4)).sub_const (3/4)).pow 2).sub_const 1 |>.congr_deriv (by norm_num [Pi.pow_apply])
    have := k2.unique k3; norm_num at this
  · have k := key (!₂[p 0 - ce (‖p 1‖^2), 0])
    have e : (fun t : ℝ => rh (p + t • (!₂[p 0 - ce (‖p 1‖^2), 0] : Space 2))) =
        fun t : ℝ => (1+t)^2 * ‖p 0 - ce (‖p 1‖^2)‖^2 - 1 + et (‖p 1‖^2) := by
      ext t
      simp only [rh, PiLp.add_apply, PiLp.smul_apply]
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, smul_zero, add_zero]
      rw [show p 0 + (t:ℂ) * (p 0 - ce (‖p 1‖^2)) - ce (‖p 1‖^2) = ((1+t:ℝ):ℂ) * (p 0 - ce (‖p 1‖^2)) by push_cast; ring,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e] at k
    have k3 : HasDerivAt (fun t : ℝ => (1+t)^2 * ‖p 0 - ce (‖p 1‖^2)‖^2 - 1 + et (‖p 1‖^2)) (2 * ‖p 0 - ce (‖p 1‖^2)‖^2) 0 := by
      have a1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
      exact (((a1.pow 2).mul_const (‖p 0 - ce (‖p 1‖^2)‖^2)).sub_const 1).add_const (et (‖p 1‖^2)) |>.congr_deriv (by norm_num)
    have := k.unique k3
    have h5 : 0 < ‖p 0 - ce (‖p 1‖^2)‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    nlinarith

lemma Om_conn : IsConnected Om := by
  let S : Set (ℂ × ℂ) := Metric.ball 0 1 ×ˢ Metric.ball 0 (Real.sqrt (7/4))
  have hS : IsConnected S :=
    ((convex_ball (0:ℂ) 1).isConnected (by simp)).prod
      ((convex_ball (0:ℂ) _).isConnected (Metric.nonempty_ball.2 (by positivity)))
  let g : ℂ × ℂ → Space 2 := fun q =>
    !₂[ce (‖q.2‖^2) + (Real.sqrt (1 - et (‖q.2‖^2)) : ℝ) * q.1, q.2]
  have hg : Continuous g := by
    have := ce_contDiff.continuous
    have := et_contDiff.continuous
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp; fun_prop
    · simp; fun_prop
  have hi : g '' S = Om := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h1 : ‖q.1‖ < 1 := by simpa using h1
      have h2 : ‖q.2‖ < Real.sqrt (7/4) := by simpa using h2
      have h3 : ‖q.2‖^2 < 7/4 := (Real.lt_sqrt (norm_nonneg _)).1 h2
      have h4 := (et_lt_iff (sq_nonneg _)).2 h3
      change rh (g q) < 0
      simp only [rh, g, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_sub_cancel_left, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by linarith)]
      have : ‖q.1‖^2 < 1 := by nlinarith [norm_nonneg q.1]
      nlinarith
    · intro hp
      have hp : rh p < 0 := hp
      unfold rh at hp
      have h1 : et (‖p 1‖^2) < 1 := by nlinarith [sq_nonneg ‖p 0 - ce (‖p 1‖^2)‖]
      have h2 := (et_lt_iff (sq_nonneg _)).1 h1
      have h3 : 0 < Real.sqrt (1 - et (‖p 1‖^2)) := Real.sqrt_pos.2 (by linarith)
      refine ⟨((p 0 - ce (‖p 1‖^2)) / (Real.sqrt (1 - et (‖p 1‖^2)) : ℝ), p 1), ⟨?_, ?_⟩, ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
        rw [div_lt_one h3]
        exact (Real.lt_sqrt (norm_nonneg _)).2 (by linarith)
      · simpa using (Real.lt_sqrt (norm_nonneg _)).2 h2
      · ext i
        fin_cases i
        · simp only [g]
          have : ((Real.sqrt (1 - et (‖p 1‖^2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
          simp; field_simp; ring
        · simp [g]
  rw [← hi]
  exact hS.image g hg.continuousOn

lemma Om_smooth : smoothDomain Om :=
  ⟨Om_open, Om_conn, Om_bdd, fun p hp => ⟨univ, isOpen_univ, mem_univ _, rh, rh_contDiff.contDiffOn,
    frontier_eq hp, rh_fderiv (frontier_eq hp), fun _ _ => Iff.rfl⟩⟩
end SK
open MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace SK
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

lemma haus_up (d : ℕ) {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (M : ℝ≥0) (hM : ∀ x ∈ s, ‖f' x‖ ≤ M)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    μH[(d:ℝ)] (f '' s) ≤ ((M + δ : ℝ≥0):ℝ≥0∞)^d * μH[(d:ℝ)] s := by
  obtain ⟨t, A, tdisj, tm, tc, ta, tA⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf (fun _ => δ) (fun _ => hδ.ne')
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : f '' s ⊆ ⋃ n, f '' (s ∩ t n) := by
      rw [← image_iUnion, ← inter_iUnion, inter_eq_left.2 tc]
  calc μH[(d:ℝ)] (f '' s) ≤ ∑' n, μH[(d:ℝ)] (f '' (s ∩ t n)) := (measure_mono h1).trans (measure_iUnion_le _)
      _ ≤ ∑' n, ((M + δ : ℝ≥0):ℝ≥0∞)^d * μH[(d:ℝ)] (s ∩ t n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        obtain ⟨y, hy, hAy⟩ := tA hne n
        have hl : LipschitzOnWith (M + δ) f (s ∩ t n) := by
          refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
          have e1 := (ta n) a ha b hb
          have e2 := (A n).le_opNorm (a - b)
          have e3 : ‖A n‖ ≤ M := by rw [hAy]; exact hM y hy
          have e4 := norm_le_norm_add_norm_sub' (f a - f b) (A n (a - b))
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add]
          nlinarith [mul_le_mul_of_nonneg_right e3 (norm_nonneg (a - b))]
        simpa using hl.hausdorffMeasure_image_le (d := (d:ℝ)) (by positivity)
      _ = ((M + δ : ℝ≥0):ℝ≥0∞)^d * μH[(d:ℝ)] s := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun i j h => (tdisj h).mono inter_subset_right inter_subset_right)
          (fun n => hs.inter (tm n)), ← inter_iUnion, inter_eq_left.2 tc]

lemma haus_low (d : ℕ) {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (m : ℝ≥0) (hm : ∀ x ∈ s, ∀ v, m * ‖v‖ ≤ ‖f' x v‖) (δ : ℝ≥0) (hδ : 0 < δ) (hδm : δ < m) :
    ((m - δ : ℝ≥0):ℝ≥0∞)^d * μH[(d:ℝ)] s ≤ μH[(d:ℝ)] (f '' s) := by
  obtain ⟨t, A, tdisj, tm, tc, ta, tA⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf (fun _ => δ) (fun _ => hδ.ne')
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcont : ContinuousOn f s := fun x hx => (hf x hx).continuousWithinAt
  have hme : ∀ n, MeasurableSet (f '' (s ∩ t n)) := fun n =>
    (hs.inter (tm n)).image_of_continuousOn_injOn (hcont.mono inter_subset_left) (hinj.mono inter_subset_left)
  have h1 : f '' s = ⋃ n, f '' (s ∩ t n) := by
      rw [← image_iUnion, ← inter_iUnion, inter_eq_left.2 tc]
  have hdis : Pairwise (Function.onFun Disjoint fun n => f '' (s ∩ t n)) := fun i j h =>
    ((tdisj h).mono inter_subset_right inter_subset_right).image hinj inter_subset_left inter_subset_left
  rw [h1, measure_iUnion hdis hme]
  have h2 : μH[(d:ℝ)] s = ∑' n, μH[(d:ℝ)] (s ∩ t n) := by
    rw [← measure_iUnion (fun i j h => (tdisj h).mono inter_subset_right inter_subset_right)
          (fun n => hs.inter (tm n)), ← inter_iUnion, inter_eq_left.2 tc]
  rw [h2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  obtain ⟨y, hy, hAy⟩ := tA hne n
  have hpos : 0 < m - δ := tsub_pos_of_lt hδm
  have hb : ∀ a ∈ s ∩ t n, ∀ b ∈ s ∩ t n, dist a b ≤ ((m-δ)⁻¹ : ℝ≥0) * dist (f a) (f b) := by
    intro a ha b hb
    have e1 := (ta n) a ha b hb
    have e2 := hm y hy (a - b)
    rw [← hAy] at e2
    have e3 : ‖A n (a-b)‖ ≤ ‖f a - f b‖ + ‖f a - f b - A n (a-b)‖ := by
      have := norm_sub_norm_le (A n (a-b)) (f a - f b)
      rw [norm_sub_rev (A n (a-b))] at this; linarith
    have e4 : ((m - δ : ℝ≥0):ℝ) = m - δ := NNReal.coe_sub hδm.le
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast hpos), e4]
    nlinarith
  have hl : AntilipschitzWith (m-δ)⁻¹ (fun x : (s ∩ t n : Set E) => f x) :=
    AntilipschitzWith.of_le_mul_dist fun a b => hb a a.2 b b.2
  have h3 := hl.le_hausdorffMeasure_image (d := (d:ℝ)) (by positivity) univ
  have h4 : μH[(d:ℝ)] (univ : Set (s ∩ t n : Set E)) = μH[(d:ℝ)] (s ∩ t n) := by
    have := (isometry_subtype_coe (s := s ∩ t n)).hausdorffMeasure_image (d := (d:ℝ)) (Or.inl (by positivity)) univ
    rw [← this]; simp
  rw [h4] at h3
  have h5 : (fun x : (s ∩ t n : Set E) => f x) '' univ = f '' (s ∩ t n) := by
    ext; simp
  rw [h5] at h3
  calc _ ≤ ((m - δ : ℝ≥0):ℝ≥0∞)^d * ((((m-δ)⁻¹ : ℝ≥0):ℝ≥0∞)^(d:ℝ) * μH[(d:ℝ)] (f '' (s ∩ t n))) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ENNReal.rpow_natCast, ← mul_pow, ← ENNReal.coe_mul, mul_inv_cancel₀ hpos.ne']; simp
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def cw (w : ℂ) : ℂ := ce (‖w‖^2)
noncomputable def Rw (w : ℂ) : ℝ := Real.sqrt (1 - et (‖w‖^2))
noncomputable def ez (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
noncomputable def ph (q : ℝ × ℂ) : Space 2 := !₂[cw q.2 + (Rw q.2 : ℂ) * ez q.1, q.2]
abbrev E3 := WithLp 2 (ℝ × ℂ)
noncomputable def LL : E3 ≃L[ℝ] (ℝ × ℂ) := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ
noncomputable def PH (q : E3) : Space 2 := ph (LL q)

lemma norm_ez (x : ℝ) : ‖ez x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cw_contDiff : ContDiff ℝ ∞ cw := ce_contDiff.comp (contDiff_norm_sq ℝ)
lemma Rw_contDiffAt {w : ℂ} (h : ‖w‖^2 < 7/4) : ContDiffAt ℝ ∞ Rw w := by
  have h1 := (et_lt_iff (sq_nonneg ‖w‖)).2 h
  have h2 : ContDiff ℝ ∞ (fun w : ℂ => 1 - et (‖w‖^2)) :=
    contDiff_const.sub (et_contDiff.comp (contDiff_norm_sq ℝ))
  exact h2.contDiffAt.sqrt (by linarith)
lemma ez_contDiff : ContDiff ℝ ∞ ez := by
  unfold ez
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
lemma ez_deriv (x : ℝ) : HasDerivAt ez (ez x * Complex.I) x := by
  unfold ez
  have h : HasDerivAt (fun x : ℝ => (x:ℂ) * Complex.I) Complex.I x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
  exact h.cexp

lemma ph_contDiffAt {q : ℝ × ℂ} (h : ‖q.2‖^2 < 7/4) : ContDiffAt ℝ ∞ ph q := by
  unfold ph
  rw [contDiffAt_piLp]
  intro i
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => cw q.2) q := cw_contDiff.contDiffAt.comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ((Rw q.2 : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q ((Rw_contDiffAt h).comp q contDiffAt_snd)
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ez q.1) q := ez_contDiff.contDiffAt.comp q contDiffAt_fst
  fin_cases i
  · simpa using h1.add (h2.mul h3)
  · simpa using (contDiffAt_snd : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2) q)

noncomputable def prr (i : Fin 2) : Space 2 →L[ℝ] ℂ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) i

lemma ph_fd1 {q : ℝ × ℂ} (h : ‖q.2‖^2 < 7/4) (v : ℝ × ℂ) : (fderiv ℝ ph q v) 1 = v.2 := by
  have h1 := ((ph_contDiffAt h).differentiableAt (by simp)).hasFDerivAt
  have h2 := (prr 1).hasFDerivAt.comp q h1
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) q := hasFDerivAt_snd
  have := (h2.unique h3)
  exact congrArg (fun L => L v) this

lemma ph_fd0 {q : ℝ × ℂ} (h : ‖q.2‖^2 < 7/4) (v : ℝ × ℂ) : (fderiv ℝ ph q v) 0 =
    fderiv ℝ cw q.2 v.2 + (fderiv ℝ Rw q.2 v.2 : ℝ) * ez q.1 + Rw q.2 * v.1 * Complex.I * ez q.1 := by
  have h1 := ((ph_contDiffAt h).differentiableAt (by simp)).hasFDerivAt
  have h2 := (prr 0).hasFDerivAt.comp q h1
  have a1 : HasFDerivAt (fun q : ℝ × ℂ => cw q.2) _ q :=
    ((cw_contDiff.differentiable (by simp)) q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have a2 : HasFDerivAt (fun q : ℝ × ℂ => ((Rw q.2 : ℝ) : ℂ)) _ q :=
    Complex.ofRealCLM.hasFDerivAt.comp q
      (((Rw_contDiffAt h).differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_snd)
  have a3 : HasFDerivAt (fun q : ℝ × ℂ => ez q.1) _ q :=
    (ez_deriv q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h3 := a1.add (a2.mul a3)
  have := congrArg (fun L => L v) (h2.unique h3)
  refine Eq.trans this ?_
  simp
  ring

lemma E3_norm (v : E3) : ‖v‖^2 = (LL v).1^2 + ‖(LL v).2‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [LL]

lemma sp_norm (p : Space 2) : ‖p‖^2 = ‖p 0‖^2 + ‖p 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

lemma PH_hasFDerivAt {q : E3} (h : ‖(LL q).2‖^2 < 7/4) :
    HasFDerivAt PH ((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) q :=
  ((ph_contDiffAt h).differentiableAt (by simp)).hasFDerivAt.comp q LL.hasFDerivAt

lemma low_bd (S : ℝ) (hS : S < 7/4) : ∃ m : ℝ≥0, 0 < m ∧ ∀ q : E3, ‖(LL q).2‖^2 ≤ S → ∀ v,
    m * ‖v‖ ≤ ‖((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) v‖ := by
  let K : Set ℂ := {w | ‖w‖^2 ≤ S}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) ?_
    intro w hw
    have hw : ‖w‖^2 ≤ S := hw
    rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg w]
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn
    ((cw_contDiff.continuous_fderiv (by simp)).continuousOn)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ Rw) (fun w hw =>
    (((Rw_contDiffAt (lt_of_le_of_lt hw hS)).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt)
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (f := fun w => (Rw w)⁻¹) (fun w hw => by
    have hw' := lt_of_le_of_lt hw hS
    refine ((Rw_contDiffAt hw').continuousAt.inv₀ ?_).continuousWithinAt
    have h1 := (et_lt_iff (sq_nonneg ‖w‖)).2 hw'
    exact (Real.sqrt_pos.2 (by linarith)).ne')
  let B : ℝ := (|C3| + 1) * (1 + |C1| + |C2|) + 1
  have hB : 0 < B := by positivity
  refine ⟨⟨B⁻¹, by positivity⟩, by exact_mod_cast (inv_pos.2 hB), fun q hq v => ?_⟩
  have hq' := lt_of_le_of_lt hq hS
  set u := ((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) v with hu
  have e1 : u 1 = (LL v).2 := ph_fd1 hq' _
  have e0 := ph_fd0 hq' (LL v)
  have b1 := hC1 _ hq
  have b2 := hC2 _ hq
  have b3 := hC3 _ hq
  have hR : 0 < Rw (LL q).2 := Real.sqrt_pos.2 (by
    have h1 := (et_lt_iff (sq_nonneg ‖(LL q).2‖)).2 hq'
    linarith)
  have n0 : ‖u 0‖ ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have n1 : ‖u 1‖ ≤ ‖u‖ := PiLp.norm_apply_le u 1
  rw [e1] at n1
  have c1 : ‖fderiv ℝ cw (LL q).2 (LL v).2‖ ≤ |C1| * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (b1.trans (le_abs_self _)) n1 (norm_nonneg _) (abs_nonneg _))
  have c2 : ‖((fderiv ℝ Rw (LL q).2 (LL v).2 : ℝ) : ℂ) * ez (LL q).1‖ ≤ |C2| * ‖u‖ := by
    rw [norm_mul, norm_ez, mul_one, Complex.norm_real]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (b2.trans (le_abs_self _)) n1 (norm_nonneg _) (abs_nonneg _))
  have c3 : Rw (LL q).2 * |(LL v).1| ≤ (1 + |C1| + |C2|) * ‖u‖ := by
    have : ‖(Rw (LL q).2 : ℂ) * (LL v).1 * Complex.I * ez (LL q).1‖ = Rw (LL q).2 * |(LL v).1| := by
      rw [norm_mul, norm_mul, norm_mul, norm_ez, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]; ring
    rw [← this]
    have e0' : (Rw (LL q).2 : ℂ) * (LL v).1 * Complex.I * ez (LL q).1 =
      u 0 - fderiv ℝ cw (LL q).2 (LL v).2 - ((fderiv ℝ Rw (LL q).2 (LL v).2 : ℝ) : ℂ) * ez (LL q).1 := by
      have : u 0 = _ := e0
      rw [this]; ring
    rw [e0']
    calc _ ≤ ‖u 0‖ + ‖fderiv ℝ cw (LL q).2 (LL v).2‖ + ‖((fderiv ℝ Rw (LL q).2 (LL v).2 : ℝ) : ℂ) * ez (LL q).1‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ _ := by linarith
  have c4 : |(LL v).1| ≤ |C3| * ((1 + |C1| + |C2|) * ‖u‖) := by
    have h5 : (Rw (LL q).2)⁻¹ ≤ |C3| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ b3).trans (le_abs_self _))
    calc |(LL v).1| = (Rw (LL q).2)⁻¹ * (Rw (LL q).2 * |(LL v).1|) := by field_simp
      _ ≤ _ := mul_le_mul h5 c3 (by positivity) (abs_nonneg _)
  have c5 : ‖v‖ ≤ |(LL v).1| + ‖(LL v).2‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [E3_norm]; nlinarith [abs_nonneg (LL v).1, norm_nonneg (LL v).2, sq_abs (LL v).1]
  change B⁻¹ * ‖v‖ ≤ ‖u‖
  rw [inv_mul_le_iff₀ hB]
  have : 0 ≤ (1 + |C1| + |C2|) * ‖u‖ := by positivity
  calc ‖v‖ ≤ _ := c5
    _ ≤ |C3| * ((1 + |C1| + |C2|) * ‖u‖) + ‖u‖ := by linarith
    _ ≤ B * ‖u‖ := by simp only [B]; nlinarith

lemma ph_frontier {q : ℝ × ℂ} (h : ‖q.2‖^2 < 7/4) : ph q ∈ frontier Om := by
  have h1 := (et_lt_iff (sq_nonneg ‖q.2‖)).2 h
  have hR : 0 < Rw q.2 := Real.sqrt_pos.2 (by linarith)
  have hR2 : Rw q.2 ^ 2 = 1 - et (‖q.2‖^2) := Real.sq_sqrt (by linarith)
  let g : ℝ → Space 2 := fun l => !₂[cw q.2 + (l * Rw q.2 : ℂ) * ez q.1, q.2]
  have hg : Continuous g := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp; fun_prop
    · simp; fun_prop
  have hr : ∀ l, rh (g l) = (l^2 - 1) * Rw q.2 ^2 := by
    intro l
    simp only [rh, g, cw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_sub_cancel_left, norm_mul, norm_ez, mul_one, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, hR2]; ring
  have g1 : g 1 = ph q := by simp [g, ph]
  rw [Om_open.frontier_eq]
  constructor
  · rw [← g1]
    have : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; simp
    refine map_mem_closure hg this ?_
    intro l hl
    change rh (g l) < 0
    rw [hr]; have := hl.1; have := hl.2
    have : l^2 - 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos this (by positivity)
  · intro hq
    have hq : rh (ph q) < 0 := hq
    rw [← g1, hr] at hq; simp at hq

lemma ph_inj {q q' : ℝ × ℂ} (h : ‖q.2‖^2 < 7/4) (he : ph q = ph q') {a0 : ℝ} (h1 : q.1 ∈ Ico a0 (a0 + 2*Real.pi))
    (h2 : q'.1 ∈ Ico a0 (a0 + 2*Real.pi)) : q = q' := by
  have a : q.2 = q'.2 := congrArg (fun p : Space 2 => p 1) he
  have b : cw q.2 + (Rw q.2 : ℂ) * ez q.1 = cw q'.2 + (Rw q'.2 : ℂ) * ez q'.1 :=
    congrArg (fun p : Space 2 => p 0) he
  rw [← a] at b
  have hR : (Rw q.2 : ℂ) ≠ 0 := by
    have h1 := (et_lt_iff (sq_nonneg ‖q.2‖)).2 h
    exact_mod_cast (Real.sqrt_pos.2 (by linarith) : 0 < Rw q.2).ne'
  have c : ez q.1 = ez q'.1 := mul_left_cancel₀ hR (add_left_cancel b)
  have d := injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (a := a0) (b := a0 + 2 * Real.pi) one_ne_zero (by simp)
  refine Prod.ext (d h1 h2 ?_) a
  simpa [circleMap, ez] using c

/-- vol = κ⁻¹ μH on E3 -/
lemma kap : ∃ κ : ℝ≥0, 0 < κ ∧ (μH[((3:ℕ):ℝ)] : Measure E3) = κ • volume := by
  have hf : Module.finrank ℝ E3 = 3 := by
    rw [LL.toLinearEquiv.finrank_eq]; simp [Complex.finrank_real_complex]
  haveI : (μH[((3:ℕ):ℝ)] : Measure E3).IsAddHaarMeasure := by
    rw [← hf]; infer_instance
  refine ⟨Measure.addHaarScalarFactor (μH[((3:ℕ):ℝ)] : Measure E3) (volume : Measure E3), ?_, ?_⟩
  · exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  · exact Measure.isAddLeftInvariant_eq_smul _ _

lemma vol_LL (s : Set (ℝ × ℂ)) (hs : MeasurableSet s) : volume (LL ⁻¹' s) = volume s :=
  (WithLp.volume_preserving_ofLp ℝ ℂ).measure_preimage hs.nullMeasurableSet

end SK

namespace SK
open scoped ENNReal NNReal Topology

lemma surf_eq : surface Om = (μH[((3:ℕ):ℝ)] : Measure (Space 2)).restrict (frontier Om) := by
  unfold surface; norm_num

lemma cw_cont : Continuous cw := cw_contDiff.continuous
lemma Rw_cont : Continuous Rw := by
  have := et_contDiff.continuous
  unfold Rw; fun_prop
lemma ez_cont : Continuous ez := ez_contDiff.continuous
lemma ph_cont : Continuous ph := by
  have := cw_cont
  have := Rw_cont
  have := ez_cont
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp; fun_prop
  · simp; fun_prop

lemma PH_injOn {T : Set (ℝ × ℂ)} {a0 : ℝ} (h1 : ∀ q ∈ T, q.1 ∈ Ico a0 (a0 + 2*Real.pi) ∧ ‖q.2‖^2 < 7/4) :
    InjOn PH (LL ⁻¹' T) := by
  intro x hx y hy hxy
  exact LL.injective (ph_inj (h1 _ hx).2 hxy (h1 _ hx).1 (h1 _ hy).1)

lemma img_eq (T : Set (ℝ × ℂ)) (B : Set (Space 2)) : PH '' (LL ⁻¹' (T ∩ ph ⁻¹' B)) = (ph '' T) ∩ B := by
  ext p; constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨LL q, h1, rfl⟩, h2⟩
  · rintro ⟨⟨q, h1, rfl⟩, h2⟩
    exact ⟨LL.symm q, by simp [h1]; exact h2, by simp [PH]⟩

lemma lower_meas (S : ℝ) (hS : S < 7/4) (a0 : ℝ) : ∃ C : ℝ≥0, ∀ g : Space 2 → ℝ≥0∞, Measurable g →
    ∫⁻ q in (Ico a0 (a0 + 2*Real.pi)) ×ˢ {w : ℂ | ‖w‖^2 ≤ S}, g (ph q) ≤ C * ∫⁻ p, g p ∂(surface Om) := by
  obtain ⟨m, hm, hl⟩ := low_bd S hS
  obtain ⟨κ, hκ, hk⟩ := kap
  set T : Set (ℝ × ℂ) := (Ico a0 (a0 + 2*Real.pi)) ×ˢ {w : ℂ | ‖w‖^2 ≤ S} with hT
  have hTm : MeasurableSet T := measurableSet_Ico.prod (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hT1 : ∀ q ∈ T, q.1 ∈ Ico a0 (a0 + 2*Real.pi) ∧ ‖q.2‖^2 < 7/4 := fun q hq => ⟨hq.1, lt_of_le_of_lt hq.2 hS⟩
  let c : ℝ≥0 := (m - m/2)^3 * κ
  have hm2 : m / 2 < m := NNReal.half_lt_self hm.ne'
  have hc : 0 < c := mul_pos (pow_pos (tsub_pos_of_lt hm2) 3) hκ
  refine ⟨c⁻¹, fun g hg => ?_⟩
  have hle : (volume.restrict T).map ph ≤ c⁻¹ • surface Om := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply ph_cont.measurable hB, Measure.restrict_apply (ph_cont.measurable hB), inter_comm,
      Measure.smul_apply]
    have hA : MeasurableSet (T ∩ ph ⁻¹' B) := hTm.inter (ph_cont.measurable hB)
    have hA' : MeasurableSet (LL ⁻¹' (T ∩ ph ⁻¹' B)) := LL.continuous.measurable hA
    have h1 := haus_low 3 (f := PH) (f' := fun q => (fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) hA'
      (fun x hx => (PH_hasFDerivAt (hT1 _ hx.1).2).hasFDerivWithinAt)
      ((PH_injOn hT1).mono (preimage_mono inter_subset_left)) m (fun x hx v => hl x hx.1.2 v) (m/2) (half_pos hm) hm2
    rw [img_eq, hk] at h1
    have h2 : (ph '' T) ∩ B ⊆ B ∩ frontier Om := by
      rintro p ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨h, ph_frontier (hT1 _ hq).2⟩
    have h3 : (c : ℝ≥0∞) * volume (T ∩ ph ⁻¹' B) ≤ surface Om B := by
      rw [surf_eq, Measure.restrict_apply hB]
      refine le_trans ?_ (h1.trans (measure_mono h2))
      rw [Measure.smul_apply, vol_LL _ hA, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
      simp [c]
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc.ne']
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc.ne')) (Or.inl (by simp)), mul_comm]
    exact h3
  calc _ = ∫⁻ p, g p ∂((volume.restrict T).map ph) := (lintegral_map hg ph_cont.measurable).symm
    _ ≤ ∫⁻ p, g p ∂(c⁻¹ • surface Om) := lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

lemma img_fin {f : E3 → Space 2} {f' : E3 → E3 →L[ℝ] Space 2} {K : Set E3} (hK : IsCompact K)
    (hf : ∀ x ∈ K, HasFDerivWithinAt f (f' x) K x) (M : ℝ≥0) (hM : ∀ x ∈ K, ‖f' x‖ ≤ M) :
    μH[((3:ℕ):ℝ)] (f '' K) < ⊤ := by
  obtain ⟨κ, hκ, hk⟩ := kap
  refine (haus_up 3 hK.measurableSet hf M hM 1 one_pos).trans_lt ?_
  rw [hk, Measure.smul_apply]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) hK.measure_lt_top)

lemma img_fin' {f : E3 → Space 2} {K : Set E3} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) : μH[((3:ℕ):ℝ)] (f '' K) < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ f) (fun x hx =>
    (((hf x hx).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt)
  exact img_fin hK (f' := fderiv ℝ f)
    (fun x hx => ((hf x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) ⟨|C|, abs_nonneg _⟩
    (fun x hx => (hC x hx).trans (le_abs_self _))

lemma exists_ez {u : ℂ} (hu : ‖u‖ = 1) : ∃ x ∈ Icc (-Real.pi) Real.pi, ez x = u :=
  ⟨u.arg, ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩, by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at this; simpa [ez] using this⟩

noncomputable def ph2 (q : ℝ × ℂ) : Space 2 :=
  !₂[ce (3/4) + q.2, ((Real.sqrt (3/4 + Real.sqrt (1 - ‖q.2‖^2)) : ℝ) : ℂ) * ez q.1]

lemma ph2_smooth {q : ℝ × ℂ} (h : ‖q.2‖^2 < 1) : ContDiffAt ℝ ∞ ph2 q := by
  unfold ph2
  rw [contDiffAt_piLp]
  intro i
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ez q.1) q := ez_contDiff.contDiffAt.comp q contDiffAt_fst
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖^2) q := contDiffAt_snd.norm_sq ℝ
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Real.sqrt (3/4 + Real.sqrt (1 - ‖q.2‖^2))) q :=
    (contDiffAt_const.add ((contDiffAt_const.sub h4).sqrt (by linarith))).sqrt (by positivity)
  fin_cases i
  · simpa using (contDiffAt_const.add contDiffAt_snd : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ce (3/4) + q.2) q)
  · simpa using (Complex.ofRealCLM.contDiff.contDiffAt.comp q h5).mul h3

lemma frontier_cover : frontier Om ⊆
    PH '' (LL ⁻¹' (Icc (-Real.pi) Real.pi ×ˢ {w : ℂ | ‖w‖^2 ≤ 3/2})) ∪
    (ph2 ∘ LL) '' (LL ⁻¹' (Icc (-Real.pi) Real.pi ×ˢ {w : ℂ | ‖w‖^2 ≤ 3/4})) := by
  intro p hp
  have h := frontier_eq hp
  unfold rh at h
  rcases le_total (‖p 1‖^2) (3/2) with hs | hs
  · left
    have h1 := (et_lt_iff (sq_nonneg ‖p 1‖)).2 (by linarith)
    have hR : 0 < Rw (p 1) := Real.sqrt_pos.2 (by linarith)
    have hR2 : Rw (p 1) ^ 2 = 1 - et (‖p 1‖^2) := Real.sq_sqrt (by linarith)
    have hn : ‖p 0 - cw (p 1)‖ = Rw (p 1) := by
      apply (sq_eq_sq₀ (norm_nonneg _) hR.le).1
      rw [hR2]; unfold cw; linarith
    have hR' : (Rw (p 1) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    obtain ⟨x, hx, hxe⟩ := exists_ez (u := (p 0 - cw (p 1)) / Rw (p 1)) (by
      rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne'])
    refine ⟨LL.symm (x, p 1), by simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact ⟨hx, hs⟩, ?_⟩
    ext i
    fin_cases i
    · simp [PH, ph, hxe]; field_simp; ring
    · simp [PH, ph]
  · right
    rw [et_big (by linarith)] at h
    have cc : ce (‖p 1‖^2) = ce (3/4) := by
      unfold ce al; rw [ch_one (by linarith), ch_one (by norm_num)]
    rw [cc] at h
    have h1 : Real.sqrt (1 - ‖p 0 - ce (3/4)‖^2) = ‖p 1‖^2 - 3/4 := by
      rw [show 1 - ‖p 0 - ce (3/4)‖^2 = (‖p 1‖^2 - 3/4)^2 by linarith]
      exact Real.sqrt_sq (by linarith)
    have hp1 : 0 < ‖p 1‖ := by
      by_contra h0
      have : ‖p 1‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this] at hs; norm_num at hs
    have hp' : (‖p 1‖ : ℂ) ≠ 0 := by exact_mod_cast hp1.ne'
    obtain ⟨x, hx, hxe⟩ := exists_ez (u := p 1 / ‖p 1‖) (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1, div_self hp1.ne'])
    refine ⟨LL.symm (x, p 0 - ce (3/4)), ?_, ?_⟩
    · simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      refine ⟨hx, ?_⟩
      change ‖p 0 - ce (3/4)‖^2 ≤ 3/4
      nlinarith
    · have h2 : (3/4 : ℝ) + (‖p 1‖^2 - 3/4) = ‖p 1‖^2 := by ring
      ext i
      fin_cases i
      · simp [ph2]
      · simp only [ph2, Function.comp, ContinuousLinearEquiv.apply_symm_apply, h1, hxe, h2,
          Real.sqrt_sq hp1.le]
        simp
        field_simp

lemma sigma_fin : IsFiniteMeasure (surface Om) := by
  constructor
  rw [surf_eq, Measure.restrict_apply_univ]
  have hc : ∀ r : ℝ, IsCompact (LL ⁻¹' (Icc (-Real.pi) Real.pi ×ˢ {w : ℂ | ‖w‖^2 ≤ r})) := by
    intro r
    refine LL.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod ?_)
    refine (isCompact_closedBall (0:ℂ) (|r| + 1)).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) ?_
    intro w hw
    have hw : ‖w‖^2 ≤ r := hw
    rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg w, le_abs_self r, abs_nonneg r]
  refine (measure_mono frontier_cover).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · refine img_fin' (hc _) fun x hx => ?_
    have : ‖(LL x).2‖^2 ≤ 3/2 := hx.2
    exact (ph_contDiffAt (by linarith)).comp x LL.contDiff.contDiffAt
  · refine img_fin' (hc _) fun x hx => ?_
    have : ‖(LL x).2‖^2 ≤ 3/4 := hx.2
    exact (ph2_smooth (by linarith)).comp x LL.contDiff.contDiffAt
end SK

namespace SK
open scoped ENNReal NNReal Topology

lemma den {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (τ : X → ℝ) (hτm : Measurable τ) (hτ0 : ∀ x, 0 ≤ τ x) (C q0 : ℝ) (hC : 0 < C) (hq0 : 0 < q0) (hτ : ∀ x, τ x < q0)
    (h : ∀ q, 0 < q → q ≤ q0 → ∀ B, MeasurableSet B → (∀ x ∈ B, τ x ≤ q) →
      ν B ≤ ENNReal.ofReal (1 + C*q) * μ B ∧ μ B ≤ ENNReal.ofReal (1 + C*q) * ν B)
    (g : X → ℂ) (hg : Integrable g μ) :
    Integrable g ν ∧ ‖∫ x, g x ∂ν - ∫ x, g x ∂μ‖ ≤ C * ∫ x, ‖g x‖ * τ x ∂μ := by
  have hac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    have := (h q0 hq0 le_rfl B hB (fun x _ => (hτ x).le)).1
    rw [h0, mul_zero] at this; exact le_antisymm this bot_le
  set J := ν.rnDeriv μ with hJ
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hν : μ.withDensity J = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have hB : ∀ B, MeasurableSet B → ∫⁻ x in B, J x ∂μ = ν B := fun B hB => by
    rw [← withDensity_apply _ hB, hν]
  have hfin : ∀ᵐ x ∂μ, J x < ⊤ := Measure.rnDeriv_lt_top _ _
  have key : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) ≤ q0 → τ x ≤ q →
      J x ≤ ENNReal.ofReal (1 + C*q) ∧ 1 ≤ ENNReal.ofReal (1 + C*q) * J x := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ) ≤ q0
    swap
    · exact Filter.Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hq
    have hS : MeasurableSet {x | τ x ≤ q} := measurableSet_le hτm measurable_const
    have k1 : ∀ᵐ x ∂(μ.restrict {x | τ x ≤ q}), J x ≤ ENNReal.ofReal (1 + C*q) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hJm fun B hB' _ => ?_
      rw [Measure.restrict_restrict hB', hB _ (hB'.inter hS), setLIntegral_const]
      exact (h q hq.1 hq.2 _ (hB'.inter hS) (fun x hx => hx.2)).1
    have k2 : ∀ᵐ x ∂(μ.restrict {x | τ x ≤ q}), 1 ≤ ENNReal.ofReal (1 + C*q) * J x := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun B hB' _ => ?_
      rw [Measure.restrict_restrict hB', lintegral_const_mul _ hJm, hB _ (hB'.inter hS), setLIntegral_const, one_mul]
      exact (h q hq.1 hq.2 _ (hB'.inter hS) (fun x hx => hx.2)).2
    rw [ae_restrict_iff' hS] at k1 k2
    filter_upwards [k1, k2] with x h1 h2 _ _ h3 using ⟨h1 h3, h2 h3⟩
  have key2 : ∀ᵐ x ∂μ, |(J x).toReal - 1| ≤ C * τ x := by
    filter_upwards [key, hfin] with x hx hf
    by_contra hcon
    push Not at hcon
    have h1 : τ x < min q0 (|(J x).toReal - 1| / C) := lt_min (hτ x) (by rw [lt_div_iff₀ hC]; linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    have hq0' : 0 < (q:ℝ) := (hτ0 x).trans_lt hq1
    obtain ⟨a, b⟩ := hx q hq0' (hq2.le.trans (min_le_left _ _)) hq1.le
    have hq3 : C * q < |(J x).toReal - 1| := by
      have := hq2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hC] at this; linarith
    have hpos : 0 < 1 + C * q := by positivity
    have a' : (J x).toReal ≤ 1 + C * q := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top a
      rwa [ENNReal.toReal_ofReal hpos.le] at this
    have b' : 1 ≤ (1 + C*q) * (J x).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) b
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_one] at this
    have hJ0 : 0 ≤ (J x).toReal := ENNReal.toReal_nonneg
    have : 0 < C * q := by positivity
    rcases abs_cases ((J x).toReal - 1) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at hq3; linarith
    · rw [e] at hq3; nlinarith
  have hint : Integrable (fun x => (J x).toReal • g x) μ := by
    refine Integrable.mono' (g := fun x => (1 + C * q0) * ‖g x‖) (hg.norm.const_mul _)
      (hJm.ennreal_toReal.aestronglyMeasurable.smul hg.1) ?_
    filter_upwards [key2] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    have := abs_le.1 hx
    have h3 : C * τ x ≤ C * q0 := by gcongr; exact (hτ x).le
    rw [abs_le]; constructor <;> linarith
  have e : ∫ x, g x ∂ν = ∫ x, (J x).toReal • g x ∂μ := by
    rw [← hν, integral_withDensity_eq_integral_toReal_smul hJm hfin]
  refine ⟨?_, ?_⟩
  · rw [← hν]; exact (integrable_withDensity_iff_integrable_smul' hJm hfin).2 hint
  rw [e, ← integral_sub hint hg, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ?_
  · refine ((hg.norm.mul_const q0).const_mul C).mono' ((hg.norm.1.mul hτm.aestronglyMeasurable).const_mul C) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC.le (mul_nonneg (norm_nonneg _) (hτ0 x)))]
    gcongr; exact (hτ x).le
  · filter_upwards [key2] with x hx
    have : (J x).toReal • g x - g x = ((J x).toReal - 1) • g x := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    calc _ ≤ (C * τ x) * ‖g x‖ := by gcongr
      _ = _ := by ring
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def em (z w : ℂ) : Space 2 := !₂[z, w]
lemma em0 (z w : ℂ) : (em z w) 0 = z := rfl
lemma em1 (z w : ℂ) : (em z w) 1 = w := rfl
lemma ph_em (q : ℝ × ℂ) : ph q = em (cw q.2 + (Rw q.2 : ℂ) * ez q.1) q.2 := rfl
lemma em_cont : Continuous (fun p : ℂ × ℂ => em p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp; fun_prop
  · simp; fun_prop
lemma em_diff1 (w : ℂ) : Differentiable ℂ (fun z => em z w) := by
  intro z
  unfold em
  rw [differentiableAt_piLp]
  intro i
  fin_cases i
  · simp
  · simp
lemma em_diff2 (z : ℂ) : Differentiable ℂ (fun w => em z w) := by
  intro w
  unfold em
  rw [differentiableAt_piLp]
  intro i
  fin_cases i
  · simp
  · simp

lemma Rw_pos {w : ℂ} (h : ‖w‖^2 < 7/4) : 0 < Rw w := Real.sqrt_pos.2 (by
  have := (et_lt_iff (sq_nonneg ‖w‖)).2 h; linarith)
lemma Rw_sq {w : ℂ} (h : ‖w‖^2 < 7/4) : Rw w ^ 2 = 1 - et (‖w‖^2) := Real.sq_sqrt (by
  have := (et_lt_iff (sq_nonneg ‖w‖)).2 h; linarith)
lemma Rw_le (w : ℂ) : Rw w ≤ 1 := by
  unfold Rw; refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩; have := et_nonneg (‖w‖^2); linarith

lemma em_mem {z w : ℂ} (h : ‖w‖^2 < 7/4) (hz : ‖z - cw w‖ < Rw w) : em z w ∈ Om := by
  change rh (em z w) < 0
  unfold rh; rw [em0, em1]
  have h1 := Rw_sq h
  have h2 : ‖z - cw w‖^2 < Rw w ^2 := by
    have := norm_nonneg (z - cw w); nlinarith
  unfold cw at h2; linarith

lemma em_mem' {z w : ℂ} (hz : em z w ∈ Om) : ‖w‖^2 < 7/4 ∧ ‖z - cw w‖ < Rw w := by
  have hz : rh (em z w) < 0 := hz
  unfold rh at hz; rw [em0, em1] at hz
  have h1 : ‖w‖^2 < 7/4 := (et_lt_iff (sq_nonneg _)).1 (by nlinarith [sq_nonneg ‖z - ce (‖w‖^2)‖])
  refine ⟨h1, ?_⟩
  have h2 := Rw_sq h1
  apply lt_of_pow_lt_pow_left₀ 2 (Rw_pos h1).le
  unfold cw; linarith

lemma em_cl {z w : ℂ} (h : ‖w‖^2 < 7/4) (hz : ‖z - cw w‖ ≤ Rw w) : em z w ∈ closure Om := by
  have h1 : z ∈ closure (Metric.ball (cw w) (Rw w)) := by
    rw [closure_ball _ (Rw_pos h).ne', mem_closedBall_iff_norm]; exact hz
  refine map_mem_closure (f := fun z => em z w) (em_diff1 w).continuous h1 ?_
  intro z hz
  exact em_mem h (mem_ball_iff_norm.1 hz)

lemma slice1 {f : Space 2 → ℂ} (hf : testFunction Om f) {w : ℂ} (h : ‖w‖^2 < 7/4) :
    DiffContOnCl ℂ (fun z => f (em z w)) (Metric.ball (cw w) (Rw w)) := by
  constructor
  · exact hf.1.comp (em_diff1 w).differentiableOn fun z hz => em_mem h (mem_ball_iff_norm.1 hz)
  · rw [closure_ball _ (Rw_pos h).ne']
    exact hf.2.comp (em_diff1 w).continuous.continuousOn fun z hz => em_cl h (mem_closedBall_iff_norm.1 hz)

lemma pois {g : ℂ → ℂ} {c z0 : ℂ} {R K : ℝ} (hg : DiffContOnCl ℂ g (Metric.ball c R)) (hz : z0 ∈ Metric.ball c R)
    (hK : ∀ z, ‖z - c‖ = R → poissonKernel c z0 z ≤ K) (a0 : ℝ) :
    ENNReal.ofReal (2 * Real.pi) * ‖g z0‖ₑ ≤ ENNReal.ofReal K * ∫⁻ θ in Ico a0 (a0 + 2*Real.pi), ‖g (c + R * ez θ)‖ₑ := by
  have hR : 0 < R := Metric.pos_of_mem_ball hz
  have hz' : ‖z0 - c‖ < R := mem_ball_iff_norm.1 hz
  have h1 := hg.circleAverage_poissonKernel_smul hz
  rw [Real.circleAverage_def] at h1
  have hper : Function.Periodic (fun θ => (poissonKernel c z0 • g) (circleMap c R θ)) (2 * Real.pi) := by
    intro θ; simp only [periodic_circleMap c R θ]
  have h2 := hper.intervalIntegral_add_eq 0 a0
  rw [zero_add] at h2
  rw [h2, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Ico_eq_integral_Ioc] at h1
  have h3 : (2 * Real.pi) * ‖g z0‖ = ‖∫ θ in Ico a0 (a0 + 2*Real.pi), (poissonKernel c z0 • g) (circleMap c R θ)‖ := by
    rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  calc _ = ENNReal.ofReal ((2 * Real.pi) * ‖g z0‖) := by
        rw [ENNReal.ofReal_mul (p := 2 * Real.pi) (by positivity), ofReal_norm]
    _ = ‖∫ θ in Ico a0 (a0 + 2*Real.pi), (poissonKernel c z0 • g) (circleMap c R θ)‖ₑ := by
        rw [h3, ofReal_norm]
    _ ≤ ∫⁻ θ in Ico a0 (a0 + 2*Real.pi), ‖(poissonKernel c z0 • g) (circleMap c R θ)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ θ in Ico a0 (a0 + 2*Real.pi), ENNReal.ofReal K * ‖g (c + R * ez θ)‖ₑ := by
        refine lintegral_mono fun θ => ?_
        have e : circleMap c R θ = c + R * ez θ := rfl
        have hn : ‖circleMap c R θ - c‖ = R := by
          rw [e, add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        have hP : 0 ≤ poissonKernel c z0 (circleMap c R θ) := by
          rw [poissonKernel_def, hn]
          have : ‖z0 - c‖^2 ≤ R^2 := by gcongr
          apply div_nonneg <;> [linarith; positivity]
        simp only [Pi.smul_apply', enorm_smul]
        rw [← e]
        gcongr
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hP]
        exact ENNReal.ofReal_le_ofReal (hK _ hn)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma pois_c {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hg : DiffContOnCl ℂ g (Metric.ball c R)) (a0 : ℝ) :
    ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ ≤ ∫⁻ θ in Ico a0 (a0 + 2*Real.pi), ‖g (c + R * ez θ)‖ₑ := by
  have := pois hg (Metric.mem_ball_self hR) (K := 1) (fun z hz => by
    rw [poissonKernel_def, hz, sub_self, sub_zero, norm_zero, hz]
    have : R^2 ≠ 0 := by positivity
    simp [this]) a0
  rwa [ENNReal.ofReal_one, one_mul] at this

lemma ind_meas {g : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s) (hg : ContinuousOn g s) : Measurable (s.indicator g) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const hs

lemma disc_mean {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball c R)) :
    ENNReal.ofReal (Real.pi * R^2) * ‖g c‖ₑ ≤ ∫⁻ w in Metric.ball c R, ‖g w‖ₑ := by
  set G := (Metric.ball c R).indicator g with hG
  have hGm : Measurable G := ind_meas measurableSet_ball hg.continuousOn
  have e1 : ∫⁻ w in Metric.ball c R, ‖g w‖ₑ = ∫⁻ w, ‖G (c + w)‖ₑ := by
    rw [lintegral_add_left_eq_self (μ := volume) (fun w => ‖G w‖ₑ) c,
      ← lintegral_indicator measurableSet_ball]
    congr 1; ext w
    by_cases h : w ∈ Metric.ball c R <;> simp [G, h]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm]
  have e2 : (polarCoord.target : Set (ℝ × ℝ)) = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have e3 : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = p.1 * ez p.2 := by
    intro p; rw [Complex.polarCoord_symm_apply]; unfold ez; rw [Complex.exp_mul_I]; push_cast; rfl
  have hez := ez_cont
  rw [e2, Measure.volume_eq_prod]
  simp only [e3, smul_eq_mul]
  rw [setLIntegral_prod _ (by
    apply Measurable.aemeasurable
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hGm.comp (by fun_prop : Continuous fun p : ℝ × ℝ => c + (p.1:ℂ) * ez p.2).measurable).enorm)]
  have e4 : ∀ r ∈ Ioo 0 R, ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * ‖G (c + r * ez θ)‖ₑ := by
    intro r hr
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    have hsub : Metric.closedBall c r ⊆ Metric.ball c R := Metric.closedBall_subset_ball hr.2
    have h1 := pois_c hr.1 ((hg.mono (by rw [closure_ball _ hr.1.ne']; exact hsub)).diffContOnCl) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, ← restrict_Ioo_eq_restrict_Ico] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1; ext θ
    have : c + r * ez θ ∈ Metric.ball c R := hsub (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr.1])
    simp only [G, indicator_of_mem this]
  calc ENNReal.ofReal (Real.pi * R^2) * ‖g c‖ₑ
      = (∫⁻ r in Ioo 0 R, ENNReal.ofReal r) * (ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ) := by
        have : ∫⁻ r in Ioo 0 R, ENNReal.ofReal r = ENNReal.ofReal (R^2/2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, integral_id]; simp
          · exact (continuous_id.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
        rw [this, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ = ∫⁻ r in Ioo 0 R, ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ) :=
        (lintegral_mul_const _ ENNReal.measurable_ofReal).symm
    _ ≤ ∫⁻ r in Ioo 0 R, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * ‖G (c + r * ez θ)‖ₑ :=
        setLIntegral_mono' measurableSet_Ioo e4
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

lemma ind_meas2 {f : Space 2 → ℂ} (hf : testFunction Om f) : Measurable ((closure Om).indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hf.2.measurable_piecewise continuousOn_const isClosed_closure.measurableSet

/-- quantitative point evaluation -/
lemma PE (S : ℝ) (hS : S < 7/4) : ∃ C : ℝ≥0, ∀ f, testFunction Om f → ∀ z0 w0 : ℂ, ∀ ε β : ℝ, 0 < ε → 0 < β →
    (∀ w ∈ Metric.ball w0 ε, ‖w‖^2 ≤ S ∧ ‖z0 - cw w‖ ≤ Rw w - β) →
    ENNReal.ofReal (Real.pi * ε^2) * ‖f (em z0 w0)‖ₑ ≤ ENNReal.ofReal (2/β) * (C * ∫⁻ p, ‖f p‖ₑ ∂(surface Om)) := by
  obtain ⟨C, hC⟩ := lower_meas S hS 0
  refine ⟨C, fun f hf z0 w0 ε β hε hβ h => ?_⟩
  have h74 : ∀ w ∈ Metric.ball w0 ε, ‖w‖^2 < 7/4 := fun w hw => (h w hw).1.trans_lt hS
  set F := (closure Om).indicator f with hF
  have hFm : Measurable F := ind_meas2 hf
  have hfr : ∀ q : ℝ × ℂ, ‖q.2‖^2 < 7/4 → F (ph q) = f (ph q) := fun q hq =>
    indicator_of_mem (frontier_subset_closure (ph_frontier hq)) _
  have h1 := disc_mean (g := fun w => f (em z0 w)) (c := w0) hε (hf.1.comp (em_diff2 z0).differentiableOn
    fun w hw => em_mem (h74 w hw) ((h w hw).2.trans_lt (by linarith)))
  have h2pi : (1:ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  have h2 : ∀ w ∈ Metric.ball w0 ε, ‖f (em z0 w)‖ₑ ≤
      ENNReal.ofReal (2/β) * ∫⁻ ψ in Ico 0 (0 + 2*Real.pi), ‖F (ph (ψ, w))‖ₑ := by
    intro w hw
    have hw' := h74 w hw
    have hb := (h w hw).2
    have := pois (slice1 hf hw') (z0 := z0) (K := 2/β) (mem_ball_iff_norm.2 (by linarith)) (fun z hz => by
      rw [poissonKernel_def, hz]
      have a1 : Rw w - ‖z0 - cw w‖ ≤ ‖z - cw w - (z0 - cw w)‖ := by
        rw [← hz]; exact norm_sub_norm_le _ _
      have a2 := norm_nonneg (z0 - cw w)
      have a3 := Rw_le w
      set d := ‖z0 - cw w‖
      set y := ‖z - cw w - (z0 - cw w)‖
      have a4 : 0 < y := by linarith
      rw [div_le_div_iff₀ (by positivity) hβ]
      have b1 : (Rw w ^2 - d^2) * β ≤ (Rw w ^2 - d^2) * (Rw w - d) := by
        apply mul_le_mul_of_nonneg_left (by linarith); nlinarith
      have b2 : (Rw w - d)^2 ≤ y^2 := by
        apply pow_le_pow_left₀ (by linarith) a1
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : Rw w + d ≤ 2) (sq_nonneg (Rw w - d))]) 0
    calc ‖f (em z0 w)‖ₑ ≤ ENNReal.ofReal (2 * Real.pi) * ‖f (em z0 w)‖ₑ := le_mul_of_one_le_left' h2pi
      _ ≤ _ := this
      _ = _ := by
        congr 2; ext ψ
        rw [hfr _ hw']; rfl
  have hm : Measurable fun q : ℝ × ℂ => ‖F (ph q)‖ₑ := (hFm.comp ph_cont.measurable).enorm
  calc _ ≤ _ := h1
    _ ≤ ∫⁻ w in Metric.ball w0 ε, ENNReal.ofReal (2/β) * ∫⁻ ψ in Ico 0 (0 + 2*Real.pi), ‖F (ph (ψ, w))‖ₑ :=
      setLIntegral_mono' measurableSet_ball h2
    _ ≤ ENNReal.ofReal (2/β) * ∫⁻ w in {w : ℂ | ‖w‖^2 ≤ S}, ∫⁻ ψ in Ico 0 (0 + 2*Real.pi), ‖F (ph (ψ, w))‖ₑ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact fun w hw => (h w hw).1
    _ = ENNReal.ofReal (2/β) * ∫⁻ q in (Ico 0 (0 + 2*Real.pi)) ×ˢ {w : ℂ | ‖w‖^2 ≤ S}, ‖F (ph q)‖ₑ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hm.aemeasurable]
    _ ≤ ENNReal.ofReal (2/β) * (C * ∫⁻ p, ‖F p‖ₑ ∂(surface Om)) := by
      gcongr; exact hC _ hFm.enorm
    _ ≤ _ := by
      gcongr with p
      by_cases hp : p ∈ closure Om <;> simp [F, hp]
end SK

namespace SK
open scoped ENNReal NNReal Topology

def lob (s0 : ℝ) : Prop := s0 = 1/2 ∨ s0 = 3/4
def TT (s0 : ℝ) : Set (ℝ × ℂ) := Ico (-Real.pi) (-Real.pi + 2*Real.pi) ×ˢ {w : ℂ | |‖w‖^2 - s0| < 1/12}

lemma lob_et {s0 s : ℝ} (h : lob s0) (hs : |s - s0| < 1/12) : et s = (s-s0)^2 ∧ ce s = ce s0 ∧ s < 7/8 ∧ 0 < s := by
  have := abs_lt.1 hs
  rcases h with rfl | rfl
  · refine ⟨et_small (by linarith), ?_, by linarith, by linarith⟩
    unfold ce al; rw [ch_zero (by linarith), ch_zero (by norm_num)]
  · refine ⟨et_big (by linarith), ?_, by linarith, by linarith⟩
    unfold ce al; rw [ch_one (by linarith), ch_one (by norm_num)]

lemma lob_open (s0 : ℝ) : IsOpen {w : ℂ | |‖w‖^2 - s0| < 1/12} := isOpen_lt (by fun_prop) continuous_const

lemma lob_fd {s0 : ℝ} (h : lob s0) {w : ℂ} (hw : |‖w‖^2 - s0| < 1/12) (v : ℂ) :
    fderiv ℝ cw w v = 0 ∧ |fderiv ℝ Rw w v| ≤ 3 * |‖w‖^2 - s0| * ‖v‖ := by
  have hn : {w : ℂ | |‖w‖^2 - s0| < 1/12} ∈ 𝓝 w := (lob_open s0).mem_nhds hw
  constructor
  · have : cw =ᶠ[𝓝 w] fun _ => ce s0 := by
      filter_upwards [hn] with x hx using (lob_et h hx).2.1
    rw [this.fderiv_eq]; simp
  · have e : Rw =ᶠ[𝓝 w] fun x => Real.sqrt (1 - (‖x‖^2 - s0)^2) := by
      filter_upwards [hn] with x hx
      unfold Rw; rw [(lob_et h hx).1]
    set t := ‖w‖^2 - s0 with ht
    have ht2 : t^2 ≤ 1/144 := by
      have := abs_lt.1 hw; nlinarith
    have hp : 0 < 1 - t^2 := by linarith
    have d1 : HasFDerivAt (fun x : ℂ => ‖x‖^2) (2 • (innerSL ℝ w)) w := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have d2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (s - s0)^2)) (-(2*t) / (2 * Real.sqrt (1 - t^2))) (‖w‖^2) := by
      have a : HasDerivAt (fun s : ℝ => 1 - (s-s0)^2) (-(2*t)) (‖w‖^2) := by
        have := (((hasDerivAt_id (‖w‖^2)).sub_const s0).pow 2).const_sub 1
        exact this.congr_deriv (by simp [t])
      exact a.sqrt hp.ne'
    have d3 := d2.comp_hasFDerivAt w d1
    have d4 : fderiv ℝ (fun x : ℂ => Real.sqrt (1 - (‖x‖^2 - s0)^2)) w = _ := d3.fderiv
    rw [e.fderiv_eq, d4]
    have hs : (99:ℝ)/100 ≤ Real.sqrt (1 - t^2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hw1 : ‖w‖ ≤ 1 := by
      have := (lob_et h hw).2.2.1; nlinarith [norm_nonneg w]
    have hin : |(innerSL ℝ w) v| ≤ ‖v‖ := by
      calc _ ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hw1
    have e5 : (-(2*t) / (2 * Real.sqrt (1 - t^2))) • ((2 • (innerSL ℝ w)) : ℂ →L[ℝ] ℝ) v
        = -(t * (2 * (innerSL ℝ w) v)) / Real.sqrt (1 - t^2) := by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
      field_simp; push_cast; ring
    change |(-(2*t) / (2 * Real.sqrt (1 - t^2))) • ((2 • (innerSL ℝ w)) : ℂ →L[ℝ] ℝ) v| ≤ _
    rw [e5, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 - t^2)),
      div_le_iff₀ (by linarith)]
    have : (0:ℝ) ≤ |t| := abs_nonneg _
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]
    have : 0 ≤ |t| * ‖v‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hin (abs_nonneg t)]

lemma lob_norm {s0 : ℝ} (h : lob s0) {q : E3} (hw : |‖(LL q).2‖^2 - s0| < 1/12) (v : E3) :
    (1 - (‖(LL q).2‖^2 - s0)^2) * ‖v‖ ≤ ‖((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) v‖ ∧
    ‖((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) v‖ ≤ (1 + 9 * (‖(LL q).2‖^2 - s0)^2) * ‖v‖ := by
  have hle := lob_et h hw
  have h74 : ‖(LL q).2‖^2 < 7/4 := by linarith [hle.2.2.1]
  obtain ⟨d1, d2⟩ := lob_fd h hw (LL v).2
  set t := ‖(LL q).2‖^2 - s0 with ht
  set u := ((fderiv ℝ ph (LL q)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) v with hu
  have e1 : u 1 = (LL v).2 := ph_fd1 h74 _
  have e0 : u 0 = _ := ph_fd0 h74 (LL v)
  rw [d1, zero_add] at e0
  set a := fderiv ℝ Rw (LL q).2 (LL v).2 with ha
  have hR2 := Rw_sq h74
  rw [hle.1] at hR2
  have n0 : ‖u 0‖^2 = a^2 + Rw (LL q).2 ^2 * (LL v).1^2 := by
    have : u 0 = ((a:ℂ) + (Rw (LL q).2 * (LL v).1 : ℝ) * Complex.I) * ez (LL q).1 := by
      rw [e0]; push_cast; ring
    rw [this, norm_mul, norm_ez, mul_one, Complex.sq_norm, Complex.normSq_add_mul_I]; ring
  have hun : ‖u‖^2 = a^2 + (1 - t^2) * (LL v).1^2 + ‖(LL v).2‖^2 := by
    rw [sp_norm, n0, e1, hR2]
  have hvn := E3_norm v
  have hq : t^2 ≤ 1/144 := by have := abs_lt.1 hw; nlinarith
  have ha2 : a^2 ≤ 9 * t^2 * ‖(LL v).2‖^2 := by
    have : a^2 ≤ (3 * |t| * ‖(LL v).2‖)^2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans d2)
    calc _ ≤ _ := this
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  have ht0 := sq_nonneg t
  have hv1 := sq_nonneg (LL v).1
  have hv2 := sq_nonneg ‖(LL v).2‖
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg u)
    rw [mul_pow, hvn, hun]
    have : (1 - t^2)^2 ≤ 1 - t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hv1, mul_le_mul_of_nonneg_right this hv2, mul_nonneg ht0 hv2, sq_nonneg a]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hvn, hun]
    have : 1 + 9*t^2 ≤ (1 + 9 * t^2)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hv1, mul_le_mul_of_nonneg_right this hv2, mul_nonneg ht0 hv1]

lemma TT_meas (s0 : ℝ) : MeasurableSet (TT s0) := measurableSet_Ico.prod (lob_open s0).measurableSet
lemma TT_74 {s0 : ℝ} (h : lob s0) : ∀ q ∈ TT s0, q.1 ∈ Ico (-Real.pi) (-Real.pi + 2*Real.pi) ∧ ‖q.2‖^2 < 7/4 :=
  fun q hq => ⟨hq.1, by linarith [(lob_et h hq.2).2.2.1]⟩
lemma TT_fin {s0 : ℝ} (h : lob s0) : volume (TT s0) < ⊤ := by
  have : TT s0 ⊆ Ico (-Real.pi) (-Real.pi + 2*Real.pi) ×ˢ Metric.closedBall 0 1 := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    have := (lob_et h hq.2).2.2.1
    rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg q.2]
  refine (measure_mono this).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) measure_closedBall_lt_top

/-- lobe pieces: surface integral versus flat integral with quadratic error -/
lemma lobe_int : ∃ κ : ℝ, 0 < κ ∧ ∀ s0, lob s0 → MeasurableSet (ph '' TT s0) ∧ ∀ g : Space 2 → ℂ,
    IntegrableOn (fun q => g (ph q)) (TT s0) → Measurable g →
    IntegrableOn g (ph '' TT s0) (surface Om) ∧
    ‖∫ p in ph '' TT s0, g p ∂(surface Om) - κ * ∫ q in TT s0, g (ph q)‖ ≤
      200 * κ * ∫ q in TT s0, ‖g (ph q)‖ * (‖q.2‖^2 - s0)^2 := by
  obtain ⟨κ, hκ, hk⟩ := kap
  refine ⟨κ, hκ, fun s0 h => ?_⟩
  haveI := sigma_fin
  have hT := TT_meas s0
  have hinj := PH_injOn (TT_74 h)
  have hTim : MeasurableSet (ph '' TT s0) := by
    have := (LL.continuous.measurable hT).image_of_continuousOn_injOn (f := PH)
      (ph_cont.comp LL.continuous).continuousOn hinj
    have e := img_eq (TT s0) univ
    simp only [preimage_univ, inter_univ] at e
    rwa [e] at this
  refine ⟨hTim, fun g hg hgm => ?_⟩
  haveI : IsFiniteMeasure (volume.restrict (TT s0)) := ⟨by simpa using TT_fin h⟩
  haveI : IsFiniteMeasure ((volume.restrict (TT s0)).map ph) := Measure.isFiniteMeasure_map _ _
  let μ : Measure (Space 2) := κ • (volume.restrict (TT s0)).map ph
  let τ : Space 2 → ℝ := fun p => min ((‖p 1‖^2 - s0)^2) (1/144)
  have hτc : Continuous τ := by unfold τ; fun_prop
  have hτT : ∀ q ∈ TT s0, τ (ph q) = (‖q.2‖^2 - s0)^2 := by
    intro q hq
    have h1 : |‖q.2‖^2 - s0| < 1/12 := hq.2
    have := abs_lt.1 h1
    exact min_eq_left (by change (‖q.2‖^2 - s0)^2 ≤ _; nlinarith)
  have hcond : ∀ q, 0 < q → q ≤ (1/100 : ℝ) → ∀ B, MeasurableSet B → (∀ x ∈ B, τ x ≤ q) →
      ((surface Om).restrict (ph '' TT s0)) B ≤ ENNReal.ofReal (1 + 200*q) * μ B ∧
      μ B ≤ ENNReal.ofReal (1 + 200*q) * ((surface Om).restrict (ph '' TT s0)) B := by
    intro r hr hr1 B hB hBr
    have hA : MeasurableSet (TT s0 ∩ ph ⁻¹' B) := hT.inter (ph_cont.measurable hB)
    have hA' : MeasurableSet (LL ⁻¹' (TT s0 ∩ ph ⁻¹' B)) := LL.continuous.measurable hA
    have hder : ∀ x ∈ LL ⁻¹' (TT s0 ∩ ph ⁻¹' B), HasFDerivWithinAt PH
      ((fderiv ℝ ph (LL x)).comp (LL : E3 →L[ℝ] ℝ × ℂ)) (LL ⁻¹' (TT s0 ∩ ph ⁻¹' B)) x :=
      fun x hx => (PH_hasFDerivAt (TT_74 h _ hx.1).2).hasFDerivWithinAt
    have ht : ∀ x ∈ LL ⁻¹' (TT s0 ∩ ph ⁻¹' B), (‖(LL x).2‖^2 - s0)^2 ≤ r := fun x hx => by
      rw [← hτT _ hx.1]; exact hBr _ hx.2
    let r' : ℝ≥0 := ⟨r, hr.le⟩
    have hr' : 0 < r' := hr
    let m : ℝ≥0 := ⟨1 - r, by linarith⟩
    have hrm : r' < m := by change r < 1 - r; linarith
    have low := haus_low 3 hA' hder (hinj.mono (preimage_mono inter_subset_left)) m (fun x hx v => by
      refine le_trans ?_ (lob_norm h hx.1.2 v).1
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (ht x hx) 1) (norm_nonneg v)) r' hr' hrm
    have up := haus_up 3 hA' hder (1 + 9 * r') (fun x hx => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine (lob_norm h hx.1.2 v).2.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
      have := ht x hx
      change 1 + 9 * (‖(LL x).2‖^2 - s0)^2 ≤ 1 + 9 * r
      linarith) r' hr'
    rw [img_eq, hk, Measure.smul_apply, vol_LL _ hA] at low up
    have hsub : ph '' TT s0 ⊆ frontier Om := by
      rintro _ ⟨q, hq, rfl⟩; exact ph_frontier (TT_74 h q hq).2
    have eσ : ((surface Om).restrict (ph '' TT s0)) B = μH[((3:ℕ):ℝ)] (ph '' TT s0 ∩ B) := by
      rw [Measure.restrict_apply hB, surf_eq, Measure.restrict_apply (hB.inter hTim), inter_assoc,
        inter_eq_left.2 hsub, inter_comm]
    have eμ : μ B = κ • volume (TT s0 ∩ ph ⁻¹' B) := by
      simp only [μ]
      rw [Measure.smul_apply, Measure.map_apply ph_cont.measurable hB,
        Measure.restrict_apply (ph_cont.measurable hB), inter_comm]
    rw [eσ, eμ]
    constructor
    · refine up.trans ?_
      gcongr
      rw [← ENNReal.coe_pow, ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      change (1 + 9 * r + r)^3 ≤ 1 + 200 * r
      nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]
    · have h3 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1 + 200*r) * ((m - r' : ℝ≥0):ℝ≥0∞)^3 := by
        rw [← ENNReal.coe_pow, ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_pow, NNReal.coe_sub hrm.le]
        change (1:ℝ) ≤ (1 + 200*r) * (1 - r - r)^3
        have : 1 - 6*r ≤ (1 - r - r)^3 := by nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]
        nlinarith [mul_pos hr hr]
      calc κ • volume (TT s0 ∩ ph ⁻¹' B) = 1 * (κ • volume (TT s0 ∩ ph ⁻¹' B)) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (1 + 200*r) * ((m - r' : ℝ≥0):ℝ≥0∞)^3) * (κ • volume (TT s0 ∩ ph ⁻¹' B)) := by gcongr
        _ ≤ _ := by rw [mul_assoc]; gcongr
  have hgμ : Integrable g μ := by
    refine Integrable.smul_measure_nnreal ?_
    exact (integrable_map_measure hgm.aestronglyMeasurable ph_cont.measurable.aemeasurable).2 hg
  obtain ⟨r1, r2⟩ := den μ ((surface Om).restrict (ph '' TT s0)) τ hτc.measurable
    (fun x => le_min (sq_nonneg _) (by norm_num)) 200 (1/100) (by norm_num) (by norm_num)
    (fun x => (min_le_right _ _).trans_lt (by norm_num)) hcond g hgμ
  refine ⟨r1, ?_⟩
  have i1 : ∫ x, g x ∂μ = κ * ∫ q in TT s0, g (ph q) := by
    simp only [μ]
    rw [integral_smul_nnreal_measure, integral_map ph_cont.measurable.aemeasurable hgm.aestronglyMeasurable]; rfl
  have i2 : ∫ x, ‖g x‖ * τ x ∂μ = κ * ∫ q in TT s0, ‖g (ph q)‖ * (‖q.2‖^2 - s0)^2 := by
    simp only [μ]
    have hmm : Measurable fun x => ‖g x‖ * τ x := hgm.norm.mul hτc.measurable
    rw [integral_smul_nnreal_measure, integral_map ph_cont.measurable.aemeasurable
      hmm.aestronglyMeasurable]
    change (κ:ℝ) * _ = _
    congr 1
    refine setIntegral_congr_fun hT fun q hq => ?_
    simp only [hτT q hq]
  rw [i1, i2] at r2
  refine r2.trans (le_of_eq (by ring))
end SK

namespace SK
open scoped ENNReal NNReal Topology

section planar
variable {H g : ℂ → ℂ} {r1 r2 ta tb : ℝ}

noncomputable def Pn (H g : ℂ → ℂ) (r1 : ℝ) (r θ : ℝ) : ℂ :=
  ez (-(6/5) * θ) * (((1 - r/r1) * Real.sqrt r : ℝ) : ℂ) * (conj (H (r * ez θ)) * g (r * ez θ))
noncomputable def Er (H g : ℂ → ℂ) (r1 : ℝ) (r θ : ℝ) : ℂ :=
  Complex.I * ez (-(6/5) * θ) * (Real.sqrt r : ℂ) * g (r * ez θ) *
    (2 * (1 - r/r1 : ℝ) * conj ((27/20 : ℂ) * H (r * ez θ) + r * ez θ * deriv H (r * ez θ)) - (r / r1 : ℝ) * conj (H (r * ez θ)))

lemma pn_dr (h1 : 0 < r1) {r θ : ℝ} (hr : 0 < r) (hH : DifferentiableAt ℂ H (r * ez θ)) (hg : DifferentiableAt ℂ g (r * ez θ)) :
    ∃ L M : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun x : ℝ × ℝ => Complex.I * x.1 * Pn H g r1 x.1 x.2) L (r, θ) ∧
      HasFDerivAt (fun x : ℝ × ℝ => - Pn H g r1 x.1 x.2) M (r, θ) ∧
      L (1, 0) + M (0, 1) = Er H g r1 r θ := by
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have f1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) := hasFDerivAt_fst
  have f2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := hasFDerivAt_snd
  have c1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1 : ℂ)) _ (r, θ) := Complex.ofRealCLM.hasFDerivAt.comp (r, θ) f1
  have e2 : HasFDerivAt (fun x : ℝ × ℝ => ez x.2) _ (r, θ) := HasFDerivAt.comp (g := ez) (f := fun x : ℝ × ℝ => x.2) (r, θ) (ez_deriv θ).hasFDerivAt f2
  have mm := c1.mul e2
  have G := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (r, θ) (f := fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) mm
  have H0 := (hH.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (r, θ) (f := fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) mm
  have H1 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (r, θ) H0
  have a0 : HasDerivAt (fun t : ℝ => ez (-(6/5) * t)) (-(6/5) * (ez (-(6/5) * θ) * Complex.I)) θ := by
    have := (ez_deriv (-(6/5) * θ)).scomp θ ((hasDerivAt_id θ).const_mul (-(6/5) : ℝ))
    refine this.congr_deriv ?_
    simp
  have A := HasFDerivAt.comp (g := fun t : ℝ => ez (-(6/5) * t)) (f := fun x : ℝ × ℝ => x.2) (r, θ) a0.hasFDerivAt f2
  have b0 : HasDerivAt (fun t : ℝ => (((1 - t/r1) * Real.sqrt t : ℝ) : ℂ))
      ((-(1/r1) * Real.sqrt r + (1 - r/r1) * (1 / (2 * Real.sqrt r)) : ℝ) : ℂ) r := by
    have := (((hasDerivAt_id r).div_const r1).const_sub 1).mul (Real.hasDerivAt_sqrt hr.ne')
    exact this.ofReal_comp
  have B := HasFDerivAt.comp (g := fun t : ℝ => (((1 - t/r1) * Real.sqrt t : ℝ) : ℂ)) (f := fun x : ℝ × ℝ => x.1) (r, θ) b0.hasFDerivAt f1
  have P := (A.mul B).mul (H1.mul G)
  have N := (c1.const_mul Complex.I).mul P
  refine ⟨_, _, N, P.neg, ?_⟩
  have hr1 : (r1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hs2 : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hrs : (r : ℂ) = (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  simp [Er]
  generalize ez (-(6/5) * θ) = E
  generalize g (↑r * ez θ) = gg
  generalize deriv g (↑r * ez θ) = gd
  generalize conj (H (↑r * ez θ)) = hh
  generalize conj (deriv H (↑r * ez θ)) = hd
  generalize conj (ez θ) = ezc
  generalize ez θ = ezz
  rw [hrs]
  generalize (Real.sqrt r : ℂ) = s at *
  field_simp
  ring_nf
  simp only [show (starRingEnd ℂ) 20 = 20 from map_ofNat _ 20, show (starRingEnd ℂ) 27 = 27 from map_ofNat _ 27]
  ring


lemma planar (h1 : 0 < r1) (h12 : r1 < r2) (hH : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → DifferentiableAt ℂ H (r * ez θ))
    (hH' : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (deriv H) (r * ez θ))
    (hg : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → DifferentiableAt ℂ g (r * ez θ))
    (M : ℝ) (hM : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ‖H (r * ez θ)‖ ≤ M ∧ ‖g (r * ez θ)‖ ≤ M)
    {t1 t2 : ℝ} (ht1 : ta < t1) (ht : t1 ≤ t2) (ht2 : t2 < tb) :
    ‖(∫ r in (0:ℝ)..r1, Pn H g r1 r t2) - ∫ r in (0:ℝ)..r1, Pn H g r1 r t1‖ₑ ≤
      ∫⁻ r in Ioo 0 r1, ∫⁻ θ in Ioo t1 t2, ‖Er H g r1 r θ‖ₑ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM r1 t1 h1 h12 ht1 (ht.trans_lt ht2)).1
  have hmap : ∀ x : ℝ × ℝ, ContinuousAt (fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) x := by
    have := ez_cont
    intro x; exact (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2).continuousAt
  have cH : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (fun x : ℝ × ℝ => H (x.1 * ez x.2)) (r, θ) :=
    fun r θ a b c d => ContinuousAt.comp (g := H) (f := fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) (hH r θ a b c d).continuousAt (hmap _)
  have cH' : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (fun x : ℝ × ℝ => deriv H (x.1 * ez x.2)) (r, θ) :=
    fun r θ a b c d => ContinuousAt.comp (g := deriv H) (f := fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) (hH' r θ a b c d) (hmap _)
  have cg : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (fun x : ℝ × ℝ => g (x.1 * ez x.2)) (r, θ) :=
    fun r θ a b c d => ContinuousAt.comp (g := g) (f := fun x : ℝ × ℝ => (x.1 : ℂ) * ez x.2) (hg r θ a b c d).continuousAt (hmap _)
  have hezc := ez_cont
  have cP : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (fun x : ℝ × ℝ => Pn H g r1 x.1 x.2) (r, θ) := by
    intro r θ a b c d
    have := cH r θ a b c d
    have := cg r θ a b c d
    unfold Pn
    have e1 : ContinuousAt (fun x : ℝ × ℝ => ez (-(6/5) * x.2) * (((1 - x.1/r1) * Real.sqrt x.1 : ℝ) : ℂ)) (r, θ) :=
      (by fun_prop : Continuous fun x : ℝ × ℝ => ez (-(6/5) * x.2) * (((1 - x.1/r1) * Real.sqrt x.1 : ℝ) : ℂ)).continuousAt
    exact e1.mul ((Complex.continuous_conj.continuousAt.comp (cH r θ a b c d)).mul (cg r θ a b c d))
  have cE : ∀ r θ, 0 < r → r < r2 → ta < θ → θ < tb → ContinuousAt (fun x : ℝ × ℝ => Er H g r1 x.1 x.2) (r, θ) := by
    intro r θ a b c d
    unfold Er
    have e1 : ContinuousAt (fun x : ℝ × ℝ => Complex.I * ez (-(6/5) * x.2) * (Real.sqrt x.1 : ℂ)) (r, θ) :=
      (by fun_prop : Continuous fun x : ℝ × ℝ => Complex.I * ez (-(6/5) * x.2) * (Real.sqrt x.1 : ℂ)).continuousAt
    have e2 : ContinuousAt (fun x : ℝ × ℝ => 2 * ((1 - x.1/r1 : ℝ) : ℂ)) (r, θ) :=
      (by fun_prop : Continuous fun x : ℝ × ℝ => 2 * ((1 - x.1/r1 : ℝ) : ℂ)).continuousAt
    have e3 : ContinuousAt (fun x : ℝ × ℝ => ((x.1/r1 : ℝ) : ℂ)) (r, θ) :=
      (by fun_prop : Continuous fun x : ℝ × ℝ => ((x.1/r1 : ℝ) : ℂ)).continuousAt
    have e4 := (((cH r θ a b c d).const_mul (27/20 : ℂ)).add ((hmap (r,θ)).mul (cH' r θ a b c d)))
    exact (e1.mul (cg r θ a b c d)).mul ((e2.mul (Complex.continuous_conj.continuousAt.comp e4)).sub
      (e3.mul (Complex.continuous_conj.continuousAt.comp (cH r θ a b c d))))
  have bP : ∀ r θ, 0 < r → r ≤ r1 → ta < θ → θ < tb → ‖Pn H g r1 r θ‖ ≤ Real.sqrt r1 * M^2 := by
    intro r θ a b c d
    obtain ⟨m1, m2⟩ := hM r θ a (b.trans_lt h12) c d
    unfold Pn
    rw [norm_mul, norm_mul, norm_ez, one_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have b1 : |1 - r/r1| ≤ 1 := by
      have h3 : r / r1 ≤ 1 := (div_le_one h1).2 b
      have h4 : 0 ≤ r/r1 := div_nonneg a.le h1.le
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (1 * Real.sqrt r1) * (M * M) := by gcongr
      _ = _ := by ring
  have iP : ∀ θ, ta < θ → θ < tb → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ r1 → IntervalIntegrable (fun r => Pn H g r1 r θ) volume a b := by
    intro θ c d a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
    refine Integrable.of_bound (μ := volume.restrict (Ioc a b)) ?_ (Real.sqrt r1 * M^2) ?_
    · suffices hco : ContinuousOn (fun r => Pn H g r1 r θ) (Ioc a b) from hco.aestronglyMeasurable measurableSet_Ioc
      intro r hr
      have h0 := cP r θ (ha.trans_lt hr.1) (hr.2.trans_lt (hb.trans_lt h12)) c d
      exact (ContinuousAt.comp (g := fun x : ℝ × ℝ => Pn H g r1 x.1 x.2) (f := fun r : ℝ => (r, θ)) h0
        (by fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact bP r θ (ha.trans_lt hr.1) (hr.2.trans hb) c d
  set E := ∫⁻ r in Ioo 0 r1, ∫⁻ θ in Ioo t1 t2, ‖Er H g r1 r θ‖ₑ with hE
  rcases eq_or_ne E ⊤ with h | hEt
  · rw [h]; exact le_top
  have ht1' : t1 < tb := ht.trans_lt ht2
  have ht2' : ta < t2 := ht1.trans_le ht
  have key : ∀ δ ∈ Ioo 0 r1, ‖(∫ r in (0:ℝ)..r1, Pn H g r1 r t2) - ∫ r in (0:ℝ)..r1, Pn H g r1 r t1‖ ≤
      E.toReal + δ * (Real.sqrt r1 * M^2 * (2 + (t2 - t1))) := by
    intro δ hδ
    have hex : ∀ x ∈ Icc δ r1 ×ˢ Icc t1 t2, ∃ L M : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun x : ℝ × ℝ => Complex.I * x.1 * Pn H g r1 x.1 x.2) L x ∧
      HasFDerivAt (fun x : ℝ × ℝ => - Pn H g r1 x.1 x.2) M x ∧
      L (1, 0) + M (0, 1) = Er H g r1 x.1 x.2 := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      have a := hδ.1.trans_le hr.1
      have b := hr.2.trans_lt h12
      have c := ht1.trans_le hθ.1
      have d := hθ.2.trans_lt ht2
      exact pn_dr h1 a (hH r θ a b c d) (hg r θ a b c d)
    choose! L N hL hN hLN using hex
    have cEo : ContinuousOn (fun x : ℝ × ℝ => Er H g r1 x.1 x.2) (Icc δ r1 ×ˢ Icc t1 t2) := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact (cE r θ (hδ.1.trans_le hr.1) (hr.2.trans_lt h12) (ht1.trans_le hθ.1) (hθ.2.trans_lt ht2)).continuousWithinAt
    have hcomp : IsCompact (Icc δ r1 ×ˢ Icc t1 t2) := isCompact_Icc.prod isCompact_Icc
    have hdiv := integral2_divergence_prod_of_hasFDerivAt_off_countable
      (fun x : ℝ × ℝ => Complex.I * x.1 * Pn H g r1 x.1 x.2) (fun x : ℝ × ℝ => - Pn H g r1 x.1 x.2) L N δ t1 r1 t2 ∅ (by simp)
      (by rw [uIcc_of_le hδ.2.le, uIcc_of_le ht]; exact fun x hx => (hL x hx).continuousAt.continuousWithinAt)
      (by rw [uIcc_of_le hδ.2.le, uIcc_of_le ht]; exact fun x hx => (hN x hx).continuousAt.continuousWithinAt)
      (by
        rw [min_eq_left hδ.2.le, max_eq_right hδ.2.le, min_eq_left ht, max_eq_right ht]
        exact fun x hx => hL x ⟨Ioo_subset_Icc_self hx.1.1, Ioo_subset_Icc_self hx.1.2⟩)
      (by
        rw [min_eq_left hδ.2.le, max_eq_right hδ.2.le, min_eq_left ht, max_eq_right ht]
        exact fun x hx => hN x ⟨Ioo_subset_Icc_self hx.1.1, Ioo_subset_Icc_self hx.1.2⟩)
      (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le ht]
        exact (cEo.integrableOn_compact hcomp).congr_fun (fun x hx => (hLN x hx).symm) hcomp.measurableSet)
    have hz : ∀ θ, Pn H g r1 r1 θ = 0 := by intro θ; simp [Pn, div_self h1.ne']
    simp only [hz, mul_zero, intervalIntegral.integral_zero, intervalIntegral.integral_neg, add_zero] at hdiv
    set X := ∫ x in δ..r1, ∫ y in t1..t2, (L (x, y)) (1, 0) + (N (x, y)) (0, 1) with hX
    have bX : ‖X‖ ≤ E.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hEt, ofReal_norm]
      rw [hX, intervalIntegral.integral_of_le hδ.2.le, integral_Ioc_eq_integral_Ioo]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_left hδ.1.le))
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      rw [hLN (r, θ) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hθ⟩]
    have bY : ‖∫ y in t1..t2, Complex.I * (δ:ℂ) * Pn H g r1 δ y‖ ≤ (δ * (Real.sqrt r1 * M^2)) * |t2 - t1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [uIoc_of_le ht] at hθ
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ.1]
      gcongr
      · exact hδ.1.le
      · exact bP δ θ hδ.1 hδ.2.le (ht1.trans hθ.1) (hθ.2.trans_lt ht2)
    have bZ : ∀ θ, ta < θ → θ < tb → ‖∫ r in (0:ℝ)..δ, Pn H g r1 r θ‖ ≤ (Real.sqrt r1 * M^2) * |δ - 0| := by
      intro θ c d
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le hδ.1.le] at hr
      exact bP r θ hr.1 (hr.2.trans hδ.2.le) c d
    have s1 := intervalIntegral.integral_add_adjacent_intervals (iP t1 ht1 ht1' 0 δ le_rfl hδ.1.le hδ.2.le) (iP t1 ht1 ht1' δ r1 hδ.1.le hδ.2.le le_rfl)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (iP t2 ht2' ht2 0 δ le_rfl hδ.1.le hδ.2.le) (iP t2 ht2' ht2 δ r1 hδ.1.le hδ.2.le le_rfl)
    have b1 := bZ t1 ht1 ht1'
    have b2 := bZ t2 ht2' ht2
    rw [← s1, ← s2]
    set I1 := ∫ r in (0:ℝ)..δ, Pn H g r1 r t1
    set I2 := ∫ r in (0:ℝ)..δ, Pn H g r1 r t2
    set Y := ∫ y in t1..t2, Complex.I * (δ:ℂ) * Pn H g r1 δ y
    set J1 := ∫ r in δ..r1, Pn H g r1 r t1
    set J2 := ∫ r in δ..r1, Pn H g r1 r t2
    have e : I2 + J2 - (I1 + J1) = I2 - I1 - X - Y := by rw [hdiv]; ring
    rw [e]
    rw [sub_zero, abs_of_pos hδ.1] at b1 b2
    rw [abs_of_nonneg (by linarith)] at bY
    calc _ ≤ ‖I2‖ + ‖I1‖ + ‖X‖ + ‖Y‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have lim : ‖(∫ r in (0:ℝ)..r1, Pn H g r1 r t2) - ∫ r in (0:ℝ)..r1, Pn H g r1 r t1‖ ≤ E.toReal := by
    have t : Filter.Tendsto (fun δ : ℝ => E.toReal + δ * (Real.sqrt r1 * M^2 * (2 + (t2 - t1)))) (𝓝[>] 0) (𝓝 (E.toReal)) := by
      have : Filter.Tendsto (fun δ : ℝ => E.toReal + δ * (Real.sqrt r1 * M^2 * (2 + (t2 - t1)))) (𝓝 0) (𝓝 (E.toReal + 0 * (Real.sqrt r1 * M^2 * (2 + (t2 - t1))))) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto t (Filter.eventually_of_mem (Ioo_mem_nhdsGT h1) key)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_of_le_toReal lim
end planar
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def zq (q : ℝ × ℂ) : ℂ := cw q.2 + (Rw q.2 : ℂ) * ez q.1
noncomputable def kq : ℝ := 2 * Real.cos (5 * Real.pi / 12)
noncomputable def zz (m : ℂ) : ℂ := kq * m / (1 + m)

lemma pol_lint (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F p = ∫⁻ r in Ioi (0:ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * F (r * ez θ) := by
  have e2 : (polarCoord.target : Set (ℝ × ℝ)) = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have e3 : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = p.1 * ez p.2 := by
    intro p; rw [Complex.polarCoord_symm_apply]; unfold ez; rw [Complex.exp_mul_I]; push_cast; rfl
  have hez := ez_cont
  rw [← Complex.lintegral_comp_polarCoord_symm, e2, Measure.volume_eq_prod]
  simp only [e3, smul_eq_mul]
  rw [setLIntegral_prod _ (by
    apply Measurable.aemeasurable
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1:ℂ) * ez p.2).measurable))]

lemma ann {h : ℝ → ℝ≥0∞} (hh : Measurable h) {s0 : ℝ} (hs : 1/12 < s0) :
    ∫⁻ w in {w : ℂ | |‖w‖^2 - s0| < 1/12}, h (‖w‖^2 - s0) = ENNReal.ofReal Real.pi * ∫⁻ t in Ioo (-(1/12):ℝ) (1/12), h t := by
  set j : ℝ → ℝ≥0∞ := (Ioo (-(1/12):ℝ) (1/12)).indicator h with hj
  have hjm : Measurable j := hh.indicator measurableSet_Ioo
  have e1 : ∫⁻ w in {w : ℂ | |‖w‖^2 - s0| < 1/12}, h (‖w‖^2 - s0) = ∫⁻ w : ℂ, j (‖w‖^2 - s0) := by
    rw [← lintegral_indicator (lob_open s0).measurableSet]
    congr 1; ext w
    simp only [hj, indicator, mem_setOf_eq, mem_Ioo, abs_lt]
  rw [e1, pol_lint _ (by fun_prop)]
  have e2 : ∀ r ∈ Ioi (0:ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * j (‖(r:ℂ) * ez θ‖^2 - s0) =
      ENNReal.ofReal Real.pi * (ENNReal.ofReal |2 * r| * j (r^2 - s0)) := by
    intro r hr
    have hr : 0 < r := hr
    have : ∀ θ, ‖(r:ℂ) * ez θ‖ = r := by
      intro θ; rw [norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simp only [this]
    rw [setLIntegral_const, Real.volume_Ioo, abs_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.ofReal_mul (by norm_num)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have e3 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ)) (f := fun r => r^2 - s0) (f' := fun r => 2 * r)
    measurableSet_Ioi (fun x _ => by
      have := ((hasDerivAt_id x).pow 2).sub_const s0
      exact (this.congr_deriv (by simp)).hasDerivWithinAt) (fun x hx y hy hxy => by
      have hx : 0 < x := hx
      have hy : 0 < y := hy
      have : x^2 = y^2 := by simpa using hxy
      exact (sq_eq_sq₀ hx.le hy.le).1 this) j
  rw [← e3, ← lintegral_indicator measurableSet_Ioo]
  have e4 : (fun r : ℝ => r^2 - s0) '' Ioi 0 = Ioi (-s0) := by
    ext t; constructor
    · rintro ⟨r, hr, rfl⟩
      have hr : 0 < r := hr
      change -s0 < r^2 - s0
      have : 0 < r^2 := by positivity
      linarith
    · intro ht
      have ht : -s0 < t := ht
      exact ⟨Real.sqrt (t + s0), Real.sqrt_pos.2 (by linarith), by change (Real.sqrt (t + s0))^2 - s0 = t; rw [Real.sq_sqrt (by linarith)]; ring⟩
  rw [e4, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases h1 : t ∈ Ioo (-(1/12):ℝ) (1/12)
  · have : t ∈ Ioi (-s0) := by change -s0 < t; linarith [h1.1]
    rw [indicator_of_mem this]
  · have : j t = 0 := indicator_of_notMem h1 _
    rw [show (Ioo (-(1/12):ℝ) (1/12)).indicator h t = j t from rfl, this]
    simp [indicator, this]

noncomputable def R0 : ℝ := Real.sqrt (143/144)

lemma sq34 {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ t in Ioo (-(1/12):ℝ) (1/12), k (Real.sqrt (1 - t^2)) =
      2 * ∫⁻ R in Ioo R0 1, ENNReal.ofReal (R / Real.sqrt (1 - R^2)) * k R := by
  have hR0 : 0 < R0 := Real.sqrt_pos.2 (by norm_num)
  have hR0s : R0^2 = 143/144 := Real.sq_sqrt (by norm_num)
  have hpos : ∫⁻ t in Ioo (0:ℝ) (1/12), k (Real.sqrt (1 - t^2)) =
      ∫⁻ R in Ioo R0 1, ENNReal.ofReal (R / Real.sqrt (1 - R^2)) * k R := by
    have im : (fun R : ℝ => Real.sqrt (1 - R^2)) '' Ioo R0 1 = Ioo 0 (1/12) := by
      ext t; constructor
      · rintro ⟨R, hR, rfl⟩
        have h1 := hR.1
        have h2 := hR.2
        refine ⟨Real.sqrt_pos.2 (by nlinarith), ?_⟩
        change Real.sqrt (1 - R^2) < _
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith
      · intro ht
        have h1 := ht.1
        have h2 := ht.2
        refine ⟨Real.sqrt (1 - t^2), ⟨?_, ?_⟩, ?_⟩
        · exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
        · rw [Real.sqrt_lt' one_pos]; nlinarith
        · change Real.sqrt (1 - (Real.sqrt (1 - t^2))^2) = t; rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq h1.le]
    rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun R => -(R / Real.sqrt (1 - R^2))) measurableSet_Ioo]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun R hR => ?_
      have h1 := hR0.trans hR.1
      have h2 := hR.2
      rw [abs_neg, abs_of_nonneg (by positivity), Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq h1.le]
    · intro R hR
      have h1 := hR0.trans hR.1
      have h2 := hR.2
      have h3 : 0 < 1 - R^2 := by nlinarith
      have := (((hasDerivAt_id R).pow 2).const_sub 1).sqrt h3.ne'
      refine (this.congr_deriv ?_).hasDerivWithinAt
      have : Real.sqrt (1 - R^2) ≠ 0 := (Real.sqrt_pos.2 h3).ne'
      simp; field_simp
    · intro x hx y hy hxy
      have a1 := hR0.trans hx.1
      have a2 := hx.2
      have b1 := hR0.trans hy.1
      have b2 := hy.2
      have : 1 - x^2 = 1 - y^2 := (Real.sqrt_inj (by nlinarith) (by nlinarith)).1 hxy
      exact (sq_eq_sq₀ a1.le b1.le).1 (by linarith)
  have hneg : ∫⁻ t in Ioo (-(1/12):ℝ) 0, k (Real.sqrt (1 - t^2)) = ∫⁻ t in Ioo (0:ℝ) (1/12), k (Real.sqrt (1 - t^2)) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => k (Real.sqrt (1 - t^2))) (Ioo (0:ℝ) (1/12))
    rw [← this]
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' (Ioo (0:ℝ) (1/12)) = Ioo (-(1/12):ℝ) 0 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e]
    refine lintegral_congr fun x => ?_
    simp only [neg_sq]
  have hsplit : ∫⁻ t in Ioo (-(1/12):ℝ) (1/12), k (Real.sqrt (1 - t^2)) =
      (∫⁻ t in Ioo (-(1/12):ℝ) 0, k (Real.sqrt (1 - t^2))) + ∫⁻ t in Ioo (0:ℝ) (1/12), k (Real.sqrt (1 - t^2)) := by
    rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (-(1/12):ℝ) ≤ 0) (by norm_num : (0:ℝ) < 1/12),
      lintegral_union measurableSet_Ioo (by
        rw [Set.disjoint_left]; intro x hx hy; exact absurd hx.2 (not_le.2 hy.1))]
    rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := (-(1/12):ℝ)) (b := 0)).symm]
  rw [hsplit, hneg, hpos, two_mul]

lemma c_lob {s0 : ℝ} (h : lob s0) : 1/12 < s0 := by rcases h with rfl | rfl <;> norm_num

/-- push-forward of the flat lobe measure to the z-plane -/
lemma push1 {s0 : ℝ} (h : lob s0) {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q in TT s0, G (zq q) = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ z in {z : ℂ | R0 < ‖z - ce s0‖ ∧ ‖z - ce s0‖ < 1}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z := by
  have hR0 : 0 < R0 := Real.sqrt_pos.2 (by norm_num)
  have hez := ez_cont
  have hzq : Continuous zq := by
    have := cw_cont
    have := Rw_cont
    unfold zq; fun_prop
  have e1 : ∫⁻ q in TT s0, G (zq q) = ∫⁻ ψ in Ico (-Real.pi) (-Real.pi + 2*Real.pi), ∫⁻ w in {w : ℂ | |‖w‖^2 - s0| < 1/12},
      G (ce s0 + (Real.sqrt (1 - (‖w‖^2 - s0)^2) : ℝ) * ez ψ) := by
    unfold TT
    rw [Measure.volume_eq_prod, setLIntegral_prod (fun q => G (zq q)) (hG.comp hzq.measurable).aemeasurable]
    refine lintegral_congr fun ψ => ?_
    refine setLIntegral_congr_fun (lob_open s0).measurableSet fun w hw => ?_
    simp only [zq, cw, Rw]
    rw [(lob_et h hw).1, (lob_et h hw).2.1]
  have e2 : ∀ ψ, ∫⁻ w in {w : ℂ | |‖w‖^2 - s0| < 1/12}, G (ce s0 + (Real.sqrt (1 - (‖w‖^2 - s0)^2) : ℝ) * ez ψ) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ R in Ioo R0 1, ENNReal.ofReal (R / Real.sqrt (1 - R^2)) * G (ce s0 + R * ez ψ) := by
    intro ψ
    have m1 : Measurable fun R : ℝ => G (ce s0 + R * ez ψ) := hG.comp (by fun_prop)
    have := ann (h := fun t => G (ce s0 + (Real.sqrt (1 - t^2) : ℝ) * ez ψ)) (hG.comp (by fun_prop)) (c_lob h)
    rw [this, sq34 (k := fun R => G (ce s0 + R * ez ψ)) m1, ENNReal.ofReal_mul (by norm_num)]
    simp; ring
  rw [e1]
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  set S : Set ℂ := {z : ℂ | R0 < ‖z - ce s0‖ ∧ ‖z - ce s0‖ < 1} with hS
  have hnc : Continuous fun z : ℂ => ‖z - ce s0‖ := by fun_prop
  have hSm : MeasurableSet S := ((isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)).measurableSet
  have m2 : Measurable fun z : ℂ => ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z := by fun_prop
  rw [← lintegral_indicator hSm, ← lintegral_add_left_eq_self (μ := volume) _ (ce s0),
    pol_lint (fun x => S.indicator (fun z => ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z) (ce s0 + x)) ((m2.indicator hSm).comp (by fun_prop))]
  have m3 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 / Real.sqrt (1 - p.2^2)) * G (ce s0 + p.2 * ez p.1) := by
    refine Measurable.mul (by fun_prop) (hG.comp (by fun_prop))
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, ← restrict_Ioo_eq_restrict_Ico,
    lintegral_lintegral_swap m3.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext R
  by_cases hR : R ∈ Ioo R0 1
  · have hR' : R ∈ Ioi (0:ℝ) := hR0.trans hR.1
    have hRp : 0 < R := hR'
    rw [indicator_of_mem hR, indicator_of_mem hR']
    refine lintegral_congr fun ψ => ?_
    have n : ‖ce s0 + R * ez ψ - ce s0‖ = R := by
      rw [add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRp]
    have : ce s0 + R * ez ψ ∈ S := by change (R0 < ‖ce s0 + R * ez ψ - ce s0‖ ∧ ‖ce s0 + R * ez ψ - ce s0‖ < 1); rw [n]; exact hR
    rw [indicator_of_mem this, n, ← mul_assoc, ← ENNReal.ofReal_mul hRp.le]
    congr 2; ring
  · rw [indicator_of_notMem hR]
    by_cases hR' : R ∈ Ioi (0:ℝ)
    · have hRp : 0 < R := hR'
      rw [indicator_of_mem hR']
      symm
      rw [lintegral_eq_zero_iff' (by
        refine AEMeasurable.mul (by fun_prop) (((m2.indicator hSm).comp (by fun_prop)).aemeasurable))]
      refine Filter.Eventually.of_forall fun ψ => ?_
      have n : ‖ce s0 + R * ez ψ - ce s0‖ = R := by
        rw [add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRp]
      have : ce s0 + R * ez ψ ∉ S := by change ¬ (R0 < ‖ce s0 + R * ez ψ - ce s0‖ ∧ ‖ce s0 + R * ez ψ - ce s0‖ < 1); rw [n]; exact hR
      simp only [indicator_of_notMem this, mul_zero, Pi.zero_apply]
    · rw [indicator_of_notMem hR']
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def rr1 : ℝ := 1/1000
noncomputable def Rct (s0 : ℝ) : Set (ℝ × ℝ) := Ioo 0 rr1 ×ˢ Ioo (al s0 - Real.pi/2) (al s0 + Real.pi/2)
noncomputable def pm (x : ℝ × ℝ) : ℂ := x.1 * ez x.2
noncomputable def Mm (s0 : ℝ) : Set ℂ := pm '' Rct s0
noncomputable def Zz (s0 : ℝ) : Set ℂ := zz '' Mm s0
noncomputable def wt (s0 : ℝ) (x : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * kq^2 / Real.sqrt (2 * kq)) * (Real.sqrt x.1 / (‖1 + pm x‖^3 * Real.sqrt (Real.cos (x.2 - al s0))))

lemma al_lob {s0 : ℝ} (h : lob s0) : al s0 = -(5*Real.pi/12) ∨ al s0 = 5*Real.pi/12 := by
  rcases h with rfl | rfl
  · left; unfold al dl; rw [ch_zero (by norm_num)]; ring
  · right; unfold al dl; rw [ch_one (by norm_num)]; ring

lemma kq_pos : 0 < kq := by
  unfold kq
  have : 0 < Real.cos (5 * Real.pi / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

lemma al_cos {s0 : ℝ} (h : lob s0) : 2 * Real.cos (al s0) = kq := by
  unfold kq
  rcases al_lob h with e | e <;> rw [e]
  rw [Real.cos_neg]

lemma pm_norm {x : ℝ × ℝ} (hx : 0 < x.1) : ‖pm x‖ = x.1 := by
  unfold pm; rw [norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

lemma one_add_ne {m : ℂ} (hm : ‖m‖ < 1) : 1 + m ≠ 0 := by
  intro h
  have : m = -1 := by linear_combination h
  rw [this] at hm; simp at hm

lemma ce_ez (s0 : ℝ) : ce s0 = ez (al s0) := rfl

lemma disc_id {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : 0 < x.1) (hx1 : x.1 < 1) :
    1 - ‖zz (pm x) - ce s0‖^2 = 2 * kq * x.1 * Real.cos (x.2 - al s0) / ‖1 + pm x‖^2 := by
  have h1 : 1 + pm x ≠ 0 := one_add_ne (by rwa [pm_norm hx])
  have h2 : 0 < ‖1 + pm x‖^2 := by have := norm_pos_iff.2 h1; positivity
  have e : zz (pm x) - ce s0 = (kq * pm x - ce s0 * (1 + pm x)) / (1 + pm x) := by
    unfold zz; field_simp
  rw [e, norm_div, div_pow, eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne', one_mul]
  have hk := al_cos h
  rw [ce_ez]
  have ez' : ∀ t : ℝ, ez t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    intro t; unfold ez; rw [Complex.exp_mul_I]; push_cast; rfl
  unfold pm
  rw [ez', ez', Real.cos_sub, ← hk]
  have s1 := Real.sin_sq_add_cos_sq (al s0)
  have s2 := Real.sin_sq_add_cos_sq x.2
  generalize Real.cos (al s0) = a at *
  generalize Real.sin (al s0) = b at *
  generalize Real.cos x.2 = c at *
  generalize Real.sin x.2 = d at *
  generalize x.1 = r at *
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  have hb : b^2 = 1 - a^2 := by linarith
  have hd : d^2 = 1 - c^2 := by linarith
  ring_nf
  simp only [show b^2 = 1 - a^2 from hb, show d^2 = 1 - c^2 from hd]
  ring

lemma Rct_sub {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) :
    0 < x.1 ∧ x.1 < rr1 ∧ -Real.pi < x.2 ∧ x.2 < Real.pi ∧ 0 < Real.cos (x.2 - al s0) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have := Real.pi_pos
  refine ⟨h1, h2, ?_, ?_, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  · rcases al_lob h with e | e <;> rw [e] at h3 <;> linarith
  · rcases al_lob h with e | e <;> rw [e] at h4 <;> linarith

lemma pm_inj {x y : ℝ × ℝ} (hx : 0 < x.1) (hy : 0 < y.1) (hx2 : x.2 ∈ Ioo (-Real.pi) Real.pi)
    (hy2 : y.2 ∈ Ioo (-Real.pi) Real.pi) (h : pm x = pm y) : x = y := by
  have a1 : (pm x).arg = x.2 := by
    unfold pm ez; rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hx ⟨hx2.1, hx2.2.le⟩
  have a2 : (pm y).arg = y.2 := by
    unfold pm ez; rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hy ⟨hy2.1, hy2.2.le⟩
  refine Prod.ext ?_ ?_
  · rw [← pm_norm hx, ← pm_norm hy, h]
  · rw [← a1, ← a2, h]

lemma pm_cont : Continuous pm := by
  have := ez_cont
  unfold pm; fun_prop

lemma Mm_meas {s0 : ℝ} (h : lob s0) : MeasurableSet (Mm s0) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn pm_cont.continuousOn
    (fun x hx y hy hxy => pm_inj (Rct_sub h hx).1 (Rct_sub h hy).1 ⟨(Rct_sub h hx).2.2.1, (Rct_sub h hx).2.2.2.1⟩
      ⟨(Rct_sub h hy).2.2.1, (Rct_sub h hy).2.2.2.1⟩ hxy)

lemma Mm_norm {s0 : ℝ} (h : lob s0) {m : ℂ} (hm : m ∈ Mm s0) : 0 < ‖m‖ ∧ ‖m‖ < rr1 := by
  obtain ⟨x, hx, rfl⟩ := hm
  rw [pm_norm (Rct_sub h hx).1]; exact ⟨(Rct_sub h hx).1, (Rct_sub h hx).2.1⟩

lemma zz_deriv {m : ℂ} (hm : 1 + m ≠ 0) : HasDerivAt zz (kq / (1 + m)^2) m := by
  unfold zz
  have := ((hasDerivAt_id m).const_mul (kq:ℂ)).div ((hasDerivAt_id m).const_add 1) hm
  refine this.congr_deriv ?_
  simp; field_simp; ring

lemma zz_inj {s0 : ℝ} (h : lob s0) : InjOn zz (Mm s0) := by
  intro a ha b hb hab
  have ha1 := one_add_ne ((Mm_norm h ha).2.trans (by norm_num [rr1]))
  have hb1 := one_add_ne ((Mm_norm h hb).2.trans (by norm_num [rr1]))
  have hk : (kq : ℂ) ≠ 0 := by exact_mod_cast kq_pos.ne'
  unfold zz at hab
  rw [div_eq_div_iff ha1 hb1] at hab
  have : (kq:ℂ) * (a - b) = 0 := by linear_combination hab
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hk
  · exact sub_eq_zero.1 h

lemma det_mul (d : ℂ) : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖d‖^2 := by
  have : (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ d := by
    refine LinearMap.ext fun x => ?_
    simp [mul_comm]
  rw [ContinuousLinearMap.det, this, Complex.sq_norm, ← Algebra.norm_complex_apply, Algebra.norm_apply]
  rfl

lemma Zz_meas {s0 : ℝ} (h : lob s0) : MeasurableSet (Zz s0) :=
  (Mm_meas h).image_of_continuousOn_injOn (fun m hm => (zz_deriv (one_add_ne ((Mm_norm h hm).2.trans (by norm_num [rr1])))).continuousAt.continuousWithinAt) (zz_inj h)

lemma Zz_sub {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : z ∈ Zz s0) : R0 < ‖z - ce s0‖ ∧ ‖z - ce s0‖ < 1 := by
  obtain ⟨m, ⟨x, hx, rfl⟩, rfl⟩ := hz
  obtain ⟨a, b, _, _, c⟩ := Rct_sub h hx
  have hb : x.1 < 1/1000 := b
  have e := disc_id h a (by linarith)
  have h1 : 1 + pm x ≠ 0 := one_add_ne (by rw [pm_norm a]; linarith)
  have h3 : (999/1000 : ℝ) ≤ ‖1 + pm x‖ := by
    have := norm_sub_norm_le (1:ℂ) (-pm x)
    rw [sub_neg_eq_add, norm_neg, norm_one, pm_norm a] at this; linarith
  have h2 : 0 < 2 * kq * x.1 * Real.cos (x.2 - al s0) / ‖1 + pm x‖^2 := by have := kq_pos; positivity
  have h4 : 2 * kq * x.1 * Real.cos (x.2 - al s0) / ‖1 + pm x‖^2 < 1/144 := by
    rw [div_lt_iff₀ (by positivity)]
    have k2 : kq ≤ 2 := by unfold kq; linarith [Real.cos_le_one (5 * Real.pi/12)]
    have k3 := Real.cos_le_one (x.2 - al s0)
    have k4 : kq * x.1 ≤ 2 * (1/1000) := mul_le_mul k2 hb.le a.le (by norm_num)
    have k5 : kq * x.1 * Real.cos (x.2 - al s0) ≤ 2 * (1/1000) * 1 :=
      mul_le_mul k4 k3 c.le (by norm_num)
    nlinarith
  have n := norm_nonneg (zz (pm x) - ce s0)
  constructor
  · unfold R0; rw [Real.sqrt_lt' (by
      rcases n.lt_or_eq with h | h
      · exact h
      · rw [← h] at e; norm_num at e; linarith)]
    linarith
  · nlinarith

lemma push2 {s0 : ℝ} (h : lob s0) {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q in TT s0, (Zz s0).indicator G (zq q) = ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * G (zz (pm x)) := by
  have hk := kq_pos
  rw [push1 h (hG.indicator (Zz_meas h))]
  have e1 : ∫⁻ z in {z : ℂ | R0 < ‖z - ce s0‖ ∧ ‖z - ce s0‖ < 1}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * (Zz s0).indicator G z
      = ∫⁻ z in Zz s0, ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z := by
    have : ∀ z, ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * (Zz s0).indicator G z =
        (Zz s0).indicator (fun z => ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z) z := by
      intro z; by_cases hz : z ∈ Zz s0 <;> simp [hz]
    simp only [this]
    rw [lintegral_indicator (Zz_meas h), Measure.restrict_restrict (Zz_meas h),
      inter_eq_left.2 (show Zz s0 ⊆ {z : ℂ | R0 < ‖z - ce s0‖ ∧ ‖z - ce s0‖ < 1} from fun z hz => Zz_sub h hz)]
  rw [e1]
  have e2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) (Mm_meas h)
    (f := zz) (f' := fun m => (ContinuousLinearMap.toSpanSingleton ℂ ((kq:ℂ) / (1 + m)^2)).restrictScalars ℝ)
    (fun m hm => ((zz_deriv (one_add_ne ((Mm_norm h hm).2.trans (by norm_num [rr1])))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (zz_inj h) (fun z => ENNReal.ofReal (1 / Real.sqrt (1 - ‖z - ce s0‖^2)) * G z)
  change ENNReal.ofReal (2 * Real.pi) * ∫⁻ z in zz '' Mm s0, _ = _
  rw [e2]
  simp only [det_mul]
  have hzm : Measurable zz := by unfold zz; fun_prop
  have m1 : Measurable fun m : ℂ => ENNReal.ofReal |‖(kq:ℂ) / (1 + m)^2‖^2| * (ENNReal.ofReal (1 / Real.sqrt (1 - ‖zz m - ce s0‖^2)) * G (zz m)) := by
    have := hG.comp hzm
    have h2 : Measurable fun m => G (zz m) := this
    fun_prop
  rw [← lintegral_indicator (Mm_meas h), pol_lint _ (m1.indicator (Mm_meas h))]
  have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Mm s0).indicator (fun m : ℂ => ENNReal.ofReal |‖(kq:ℂ) / (1 + m)^2‖^2| * (ENNReal.ofReal (1 / Real.sqrt (1 - ‖zz m - ce s0‖^2)) * G (zz m))) (p.1 * ez p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((m1.indicator (Mm_meas h)).comp pm_cont.measurable)
  rw [← setLIntegral_prod _ m2.aemeasurable, ← Measure.volume_eq_prod]
  have hRm : MeasurableSet (Rct s0) := measurableSet_Ioo.prod measurableSet_Ioo
  have hRsub : Rct s0 ⊆ Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := fun x hx =>
    ⟨(Rct_sub h hx).1, (Rct_sub h hx).2.2.1, (Rct_sub h hx).2.2.2.1⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← inter_eq_left.2 hRsub, ← Measure.restrict_restrict hRm,
    ← lintegral_indicator hRm]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx => ?_
  have hx1 : 0 < x.1 := hx.1
  by_cases hxR : x ∈ Rct s0
  · obtain ⟨a, b, _, _, c⟩ := Rct_sub h hxR
    have hb : x.1 < 1/1000 := b
    have hm : (x.1:ℂ) * ez x.2 ∈ Mm s0 := ⟨x, hxR, rfl⟩
    simp only [indicator_of_mem hm, indicator_of_mem hxR]
    change ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal x.1 * (ENNReal.ofReal |‖(kq:ℂ) / (1 + pm x)^2‖^2| *
      (ENNReal.ofReal (1 / Real.sqrt (1 - ‖zz (pm x) - ce s0‖^2)) * G (zz (pm x))))) = _
    have hu : 0 < ‖1 + pm x‖ := norm_pos_iff.2 (one_add_ne (by rw [pm_norm a]; linarith))
    rw [disc_id h a (by linarith), ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [abs_of_nonneg (by positivity), norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hu.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    unfold wt
    have s1 : 0 < Real.sqrt x.1 := Real.sqrt_pos.2 a
    have s2 : 0 < Real.sqrt (Real.cos (x.2 - al s0)) := Real.sqrt_pos.2 c
    have s3 : 0 < Real.sqrt (2 * kq) := Real.sqrt_pos.2 (by positivity)
    have s4 : x.1 = Real.sqrt x.1 * Real.sqrt x.1 := (Real.mul_self_sqrt a.le).symm
    generalize Real.sqrt x.1 = s at *
    rw [s4]
    field_simp
  · have hm : (x.1:ℂ) * ez x.2 ∉ Mm s0 := by
      rintro ⟨y, hy, hyx⟩
      have := pm_inj (Rct_sub h hy).1 hx1 ⟨(Rct_sub h hy).2.2.1, (Rct_sub h hy).2.2.2.1⟩ hx.2 hyx
      exact hxR (this ▸ hy)
    simp only [indicator_of_notMem hm, indicator_of_notMem hxR, mul_zero]
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def Av (f : Space 2 → ℂ) (ρ : ℝ) (z : ℂ) : ℂ := Real.circleAverage (fun w => f (em z w)) 0 ρ

lemma Av_eq (f : Space 2 → ℂ) (ρ : ℝ) (z : ℂ) :
    Av f ρ z = (2 * Real.pi)⁻¹ • ∫ β in (0:ℝ)..2*Real.pi, f (em z (ρ * ez β)) := by
  unfold Av; rw [Real.circleAverage_def]
  simp [circleMap, ez]

lemma Av_const {f : Space 2 → ℂ} (hf : testFunction Om f) {ρ1 ρ2 : ℝ} (h1 : 0 < ρ1) (h12 : ρ1 ≤ ρ2) {z : ℂ}
    (hc : ∀ w : ℂ, ρ1 ≤ ‖w‖ → ‖w‖ ≤ ρ2 → em z w ∈ closure Om)
    (ho : ∀ w : ℂ, ρ1 < ‖w‖ → ‖w‖ < ρ2 → em z w ∈ Om) : Av f ρ2 z = Av f ρ1 z := by
  unfold Av
  rw [Real.circleAverage_eq_circleIntegral (h1.trans_le h12).ne', Real.circleAverage_eq_circleIntegral h1.ne']
  congr 1
  refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable h1 h12 countable_empty ?_ ?_
  · refine hf.2.comp (em_diff2 z).continuous.continuousOn fun w hw => hc w ?_ ?_
    · simpa using hw.2
    · simpa using hw.1
  · intro w hw
    have hw1 : ‖w‖ < ρ2 := by simpa using hw.1.1
    have hw2 : ρ1 < ‖w‖ := by simpa using hw.1.2
    exact (hf.1.differentiableAt (Om_open.mem_nhds (ho w hw2 hw1))).comp w (em_diff2 z w)

lemma Av_diff {f : Space 2 → ℂ} (hf : testFunction Om f) {ρ : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ z ∈ V, ∀ β : ℝ, em z (ρ * ez β) ∈ Om) : DifferentiableOn ℂ (Av f ρ) V := by
  intro z0 hz0
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz0)
  have hez := ez_cont
  have hg : Continuous fun p : ℂ × ℝ => em p.1 (ρ * ez p.2) :=
    em_cont.comp (f := fun p : ℂ × ℝ => (p.1, (ρ:ℂ) * ez p.2)) (by fun_prop)
  have hK : IsCompact (Metric.closedBall z0 r ×ˢ Icc 0 (2*Real.pi)) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℂ × ℝ => f (em p.1 (ρ * ez p.2)))
    (hf.2.comp hg.continuousOn fun p hp => subset_closure (h _ (hrV hp.1) _))
  have hd : ∀ z ∈ V, ∀ β : ℝ, DifferentiableAt ℂ (fun z => f (em z (ρ * ez β))) z := fun z hz β =>
    (hf.1.differentiableAt (Om_open.mem_nhds (h z hz β))).comp z (em_diff1 _ z)
  have hcβ : ∀ z ∈ V, Continuous fun β : ℝ => f (em z (ρ * ez β)) := fun z hz => by
    rw [← continuousOn_univ]
    exact hf.2.comp (hg.comp (by fun_prop : Continuous fun β : ℝ => (z, β))).continuousOn fun β _ => subset_closure (h z hz β)
  have hr2 : 0 < r/2 := half_pos hr
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 2*Real.pi)
    (F := fun z β => f (em z (ρ * ez β))) (F' := fun z β => deriv (fun z => f (em z (ρ * ez β))) z) (x₀ := z0)
    (bound := fun _ => C / (r/2)) (s := Metric.ball z0 (r/2)) (Metric.ball_mem_nhds _ hr2)
    (by
      filter_upwards [hV.mem_nhds hz0] with z hz
      exact (hcβ z hz).aestronglyMeasurable)
    ((hcβ z0 hz0).intervalIntegrable _ _)
    (by
      let u : ℕ → ℂ := fun n => ((r / (n + 1 : ℝ) : ℝ) : ℂ)
      have hu0 : ∀ n, u n ≠ 0 := fun n => by
        simp only [u]; exact_mod_cast (by positivity : r / (n + 1 : ℝ) ≠ 0)
      have hur : ∀ n, ‖u n‖ ≤ r := fun n => by
        simp only [u]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_self hr.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have hut : Filter.Tendsto u Filter.atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hu0⟩
        have : Filter.Tendsto (fun n : ℕ => r / (n + 1 : ℝ)) Filter.atTop (𝓝 0) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (Filter.tendsto_add_atTop_nat 1)
          simpa [Function.comp_def] using this
        have := (Complex.continuous_ofReal.tendsto 0).comp this
        simpa [u, Function.comp_def] using this
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := fun n β => (u n)⁻¹ • (f (em (z0 + u n) (ρ * ez β)) - f (em z0 (ρ * ez β)))) (fun n => ?_) ?_
      · have c1 := hcβ (z0 + u n) (hrV (by simpa using hur n))
        have c2 := hcβ z0 hz0
        have c3 : Continuous (fun β => (u n)⁻¹ • (f (em (z0 + u n) (ρ * ez β)) - f (em z0 (ρ * ez β)))) := by
          have c4 : Continuous (fun β => f (em (z0 + u n) (ρ * ez β)) - f (em z0 (ρ * ez β))) := c1.sub c2
          exact Continuous.const_smul c4 ((u n)⁻¹)
        exact c3.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun β => ?_
        exact ((hasDerivAt_iff_tendsto_slope_zero.1 (hd z0 hz0 β).hasDerivAt)).comp hut)
    (by
      refine Filter.Eventually.of_forall fun β hβ z hz => ?_
      rw [uIoc_of_le (by positivity)] at hβ
      have hsub : Metric.closedBall z (r/2) ⊆ Metric.closedBall z0 r := by
        refine Metric.closedBall_subset_closedBall' ?_
        have : dist z z0 < r/2 := hz
        linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 ?_ ?_
      · refine DifferentiableOn.diffContOnCl fun y hy => ?_
        rw [closure_ball _ hr2.ne'] at hy
        exact (hd y (hrV (hsub hy)) β).differentiableWithinAt
      · intro y hy
        exact hC (y, β) ⟨hsub (Metric.sphere_subset_closedBall hy), Ioc_subset_Icc_self hβ⟩)
    (by simp)
    (by
      refine Filter.Eventually.of_forall fun β _ z hz => ?_
      refine (hd z (hrV ?_) β).hasDerivAt
      exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))
  have e : Av f ρ = fun z => (2 * Real.pi)⁻¹ • ∫ β in (0:ℝ)..2*Real.pi, f (em z (ρ * ez β)) := funext (Av_eq f ρ)
  rw [e]
  exact (key.2.differentiableAt.fun_const_smul _).differentiableWithinAt

noncomputable def Fg (f : Space 2 → ℂ) (z : ℂ) : ℂ :=
  if ‖z - ce (1/2)‖ < 1 then Av f (Real.sqrt (1/2)) z else Av f (Real.sqrt (3/4)) z

lemma lob_circle {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) (β : ℝ) : em z ((Real.sqrt s0 : ℝ) * ez β) ∈ Om := by
  have h0 : 0 < s0 := by linarith [c_lob h]
  have n : ‖((Real.sqrt s0 : ℝ) : ℂ) * ez β‖^2 = s0 := by
    rw [norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0.le]
  have e := lob_et h (s := s0) (by simp)
  change rh _ < 0
  unfold rh; rw [em0, em1, n, e.1]
  have := norm_nonneg (z - ce s0)
  nlinarith

lemma kq_sq : (1:ℝ)/36 < (kq/2)^2 := by
  have h : Real.cos (5 * Real.pi / 6) = 2 * Real.cos (5 * Real.pi/12)^2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h2 : Real.cos (5 * Real.pi / 6) = - (Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi/6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold kq
  have : (2 * Real.cos (5 * Real.pi/12) / 2)^2 = Real.cos (5 * Real.pi/12)^2 := by ring
  rw [this]
  norm_num at h3
  nlinarith

lemma join_mem {w : ℂ} (h1 : 1/2 ≤ ‖w‖^2) (h2 : ‖w‖^2 ≤ 3/4) : em ((kq/2 : ℝ) : ℂ) w ∈ Om := by
  change rh _ < 0
  unfold rh; rw [em0, em1]
  set s := ‖w‖^2
  have he : et s ≤ 1/36 := by
    rcases le_total s (7/12) with h | h
    · rw [et_small h]; nlinarith
    rcases le_total (2/3) s with h' | h'
    · rw [et_big h']; nlinarith
    · have c1 := ch_nonneg s
      have c2 := ch_le s
      unfold et
      have a : (s-1/2)^2 ≤ 1/36 := by nlinarith
      have b : (s-3/4)^2 ≤ 1/36 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 c2), mul_le_mul_of_nonneg_left b c1]
  have hk := kq_pos
  have hcos : kq/2 ≤ Real.cos (al s) := by
    have c1 := ch_nonneg s
    have c2 := ch_le s
    have p := Real.pi_pos
    have : |al s| ≤ 5*Real.pi/12 := by
      unfold al dl; rw [abs_le]; constructor <;> nlinarith
    rw [← Real.cos_abs (al s)]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (al s)) (by linarith) this
    unfold kq; linarith
  have n : ‖((kq/2 : ℝ) : ℂ) - ce s‖^2 = (kq/2)^2 - 2 * (kq/2) * Real.cos (al s) + 1 := by
    have : ce s = (Real.cos (al s) : ℂ) + (Real.sin (al s) : ℂ) * Complex.I := by
      unfold ce; rw [Complex.exp_mul_I]; push_cast; rfl
    rw [this, Complex.sq_norm, Complex.normSq_apply]
    have := Real.sin_sq_add_cos_sq (al s)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [n]
  have := kq_sq
  nlinarith

lemma lens {f : Space 2 → ℂ} (hf : testFunction Om f) :
    EqOn (Av f (Real.sqrt (1/2))) (Av f (Real.sqrt (3/4))) (Metric.ball (ce (1/2)) 1 ∩ Metric.ball (ce (3/4)) 1) := by
  have hU : IsOpen (Metric.ball (ce (1/2)) 1 ∩ Metric.ball (ce (3/4)) 1) := Metric.isOpen_ball.inter Metric.isOpen_ball
  have a1 := (Av_diff hf (ρ := Real.sqrt (1/2)) hU fun z hz β => lob_circle (Or.inl rfl) (mem_ball_iff_norm.1 hz.1) β).analyticOnNhd hU
  have a2 := (Av_diff hf (ρ := Real.sqrt (3/4)) hU fun z hz β => lob_circle (Or.inr rfl) (mem_ball_iff_norm.1 hz.2) β).analyticOnNhd hU
  have s1 : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have s2 : Real.sqrt (3/4) ^ 2 = 3/4 := Real.sq_sqrt (by norm_num)
  have p1 : 0 < Real.sqrt (1/2) := Real.sqrt_pos.2 (by norm_num)
  have p2 : 0 < Real.sqrt (3/4) := Real.sqrt_pos.2 (by norm_num)
  have hm : ∀ s0, lob s0 → ((kq/2 : ℝ) : ℂ) ∈ Metric.ball (ce s0) 1 := by
    intro s0 h
    have hs : 1/2 ≤ s0 ∧ s0 ≤ 3/4 := by rcases h with rfl | rfl <;> norm_num
    have n : ‖((Real.sqrt s0 : ℝ) : ℂ)‖^2 = s0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
    have := em_mem' (join_mem (w := (Real.sqrt s0 : ℝ)) (by rw [n]; exact hs.1) (by rw [n]; exact hs.2))
    have h2 := this.2
    unfold cw at h2; rw [n] at h2
    exact mem_ball_iff_norm.2 (h2.trans_le (Rw_le _))
  refine a1.eqOn_of_preconnected_of_eventuallyEq a2 ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (z₀ := ((kq/2 : ℝ) : ℂ)) ⟨hm _ (Or.inl rfl), hm _ (Or.inr rfl)⟩ ?_
  have hKc : IsCompact {w : ℂ | 1/2 ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 3/4} := by
    have hnc : Continuous fun w : ℂ => ‖w‖^2 := by fun_prop
    refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset ((isClosed_le continuous_const hnc).inter (isClosed_le hnc continuous_const)) ?_
    rintro w ⟨_, h2⟩
    rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg w]
  have ev := hKc.eventually_forall_of_forall_eventually (x₀ := ((kq/2 : ℝ) : ℂ)) (P := fun z w => em z w ∈ Om)
    (fun w hw => (em_cont.continuousAt (x := (((kq/2 : ℝ) : ℂ), w))).eventually (Om_open.mem_nhds (join_mem hw.1 hw.2)))
  filter_upwards [ev] with z hz
  have hin : ∀ w : ℂ, Real.sqrt (1/2) ≤ ‖w‖ → ‖w‖ ≤ Real.sqrt (3/4) → em z w ∈ Om := fun w h1 h2 =>
    hz w ⟨by rw [← s1]; gcongr, by rw [← s2]; gcongr⟩
  exact (Av_const hf p1 (Real.sqrt_le_sqrt (by norm_num)) (fun w h1 h2 => subset_closure (hin w h1 h2))
    (fun w h1 h2 => hin w h1.le h2.le)).symm

lemma Fg_eq {f : Space 2 → ℂ} (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) :
    Fg f z = Av f (Real.sqrt s0) z := by
  unfold Fg
  rcases h with rfl | rfl
  · rw [if_pos hz]
  · split_ifs with h1
    · exact lens hf ⟨mem_ball_iff_norm.2 h1, mem_ball_iff_norm.2 hz⟩
    · rfl

lemma Fg_diff {f : Space 2 → ℂ} (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) :
    DifferentiableAt ℂ (Fg f) z := by
  have hn : Metric.ball (ce s0) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hz)
  have d := (Av_diff hf (ρ := Real.sqrt s0) Metric.isOpen_ball fun z hz β => lob_circle h (mem_ball_iff_norm.1 hz) β).differentiableAt hn
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy using Fg_eq hf h (mem_ball_iff_norm.1 hy)

lemma Fg_lobe {f : Space 2 → ℂ} (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {q : ℝ × ℂ} (hq : q ∈ TT s0)
    (hne : ‖q.2‖^2 ≠ s0) : Av f ‖q.2‖ (zq q) = Fg f (zq q) := by
  have h0 : 0 < s0 := by linarith [c_lob h]
  have hw := hq.2
  have e := lob_et h hw
  set t := ‖q.2‖^2 - s0 with ht
  have ht0 : t ≠ 0 := sub_ne_zero.2 hne
  have ht2 : 0 < t^2 := by positivity
  have hzn : ‖zq q - ce s0‖^2 = 1 - t^2 := by
    unfold zq cw; rw [e.2.1, add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Rw_sq (by linarith [e.2.2.1]), e.1]
  have hz1 : ‖zq q - ce s0‖ < 1 := by nlinarith [norm_nonneg (zq q - ce s0)]
  have hs : Real.sqrt s0 ^2 = s0 := Real.sq_sqrt h0.le
  have hsp : 0 < Real.sqrt s0 := Real.sqrt_pos.2 h0
  have hqp : 0 < ‖q.2‖ := by
    rcases (norm_nonneg q.2).lt_or_eq with h | h
    · exact h
    · rw [← h] at e; norm_num at e
  have hrh : ∀ w : ℂ, |‖w‖^2 - s0| < 1/12 → rh (em (zq q) w) = (‖w‖^2 - s0)^2 - t^2 := by
    intro w hw'
    have e' := lob_et h hw'
    unfold rh; rw [em0, em1, e'.1, e'.2.1, hzn]; ring
  have hcl : ∀ w : ℂ, |‖w‖^2 - s0| ≤ |t| → em (zq q) w ∈ closure Om := by
    intro w hw'
    have h3 := hw'.trans_lt hw
    have e' := lob_et h h3
    refine em_cl (by linarith [e'.2.2.1]) ?_
    have : ‖zq q - cw w‖^2 ≤ Rw w^2 := by
      unfold cw; rw [Rw_sq (by linarith [e'.2.2.1]), e'.1, e'.2.1, hzn]
      have := sq_le_sq.2 hw'; linarith
    exact le_of_sq_le_sq this (Real.sqrt_nonneg _)
  have hop : ∀ w : ℂ, |‖w‖^2 - s0| < |t| → em (zq q) w ∈ Om := by
    intro w hw'
    change rh _ < 0
    rw [hrh w (hw'.trans hw)]
    have := sq_lt_sq.2 hw'; linarith
  rw [Fg_eq hf h hz1]
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hle : ‖q.2‖ ≤ Real.sqrt s0 := Real.le_sqrt_of_sq_le (by linarith)
    refine (Av_const hf hqp hle (fun w h1 h2 => hcl w ?_) (fun w h1 h2 => hop w ?_)).symm
    · have a : ‖q.2‖^2 ≤ ‖w‖^2 := by gcongr
      have b : ‖w‖^2 ≤ Real.sqrt s0^2 := by gcongr
      rw [abs_of_neg hneg, abs_le]; constructor <;> linarith
    · have a : ‖q.2‖^2 < ‖w‖^2 := by gcongr
      have b : ‖w‖^2 < Real.sqrt s0^2 := by gcongr
      rw [abs_of_neg hneg, abs_lt]; constructor <;> linarith
  · have hle : Real.sqrt s0 ≤ ‖q.2‖ := Real.sqrt_le_iff.2 ⟨hqp.le, by linarith⟩
    refine (Av_const hf hsp hle (fun w h1 h2 => hcl w ?_) (fun w h1 h2 => hop w ?_))
    · have a : Real.sqrt s0^2 ≤ ‖w‖^2 := by gcongr
      have b : ‖w‖^2 ≤ ‖q.2‖^2 := by gcongr
      rw [abs_of_pos hpos, abs_le]; constructor <;> linarith
    · have a : Real.sqrt s0^2 < ‖w‖^2 := by gcongr
      have b : ‖w‖^2 < ‖q.2‖^2 := by gcongr
      rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def ee (ε : ℝ) (z : ℂ) : ℂ := z ^ (((13/20 : ℝ)) : ℂ) / (z + ε)^2

def good (z : ℂ) : Prop := 0 ≤ z.re ∨ |z.re| ≤ 6 * |z.im|

lemma good_of {z : ℂ} {s : ℝ} (h : ‖z - ce s‖ ≤ 1) : good z := by
  have hk := kq_pos
  have c1 := ch_nonneg s
  have c2 := ch_le s
  have p := Real.pi_pos
  have hal : |al s| ≤ 5*Real.pi/12 := by
    unfold al dl; rw [abs_le]; constructor <;> nlinarith
  have hcos : 1/6 ≤ Real.cos (al s) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (al s)) (by linarith) hal
    rw [Real.cos_abs] at h1
    have h2 := kq_sq
    have h3 : kq / 2 = Real.cos (5 * Real.pi/12) := by unfold kq; ring
    nlinarith
  have hsin := Real.abs_sin_le_one (al s)
  have e : ce s = (Real.cos (al s) : ℂ) + (Real.sin (al s) : ℂ) * Complex.I := by
    unfold ce; rw [Complex.exp_mul_I]; push_cast; rfl
  have h2 : ‖z - ce s‖^2 ≤ 1 := by have := norm_nonneg (z - ce s); nlinarith
  rw [e, Complex.sq_norm, Complex.normSq_apply] at h2
  have s1 := Real.sin_sq_add_cos_sq (al s)
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h2
  by_cases hx : 0 ≤ z.re
  · exact Or.inl hx
  right
  push Not at hx
  have h3 : 0 ≤ z.re * Real.cos (al s) + z.im * Real.sin (al s) := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h4 : z.im * Real.sin (al s) ≤ |z.im| := by
    calc _ ≤ |z.im * Real.sin (al s)| := le_abs_self _
      _ = |z.im| * |Real.sin (al s)| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hsin
  rw [abs_of_neg hx]
  nlinarith

lemma good_add {z : ℂ} (h : good z) {ε : ℝ} (hε : 0 ≤ ε) : (‖z‖^2 + ε^2) / 288 ≤ ‖z + ε‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  rcases h with h | h
  · nlinarith [mul_nonneg h hε, sq_nonneg z.re, sq_nonneg z.im, sq_nonneg ε]
  · have : z.re^2 ≤ 36 * z.im^2 := by
      have := mul_self_le_mul_self (abs_nonneg _) h
      nlinarith [sq_abs z.re, sq_abs z.im]
    nlinarith [sq_nonneg (z.re + ε), sq_nonneg (2 * z.re + ε), sq_nonneg z.im, sq_nonneg ε]

lemma good_slit {z : ℂ} (h : good z) (h0 : z ≠ 0) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases h with h | h
  · rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · right; intro hi; exact h0 (Complex.ext h.symm hi)
  · right; intro hi; rw [hi] at h; simp at h; exact h0 (Complex.ext h hi)

lemma good_ne {z : ℂ} (h : good z) {ε : ℝ} (hε : 0 < ε) : z + ε ≠ 0 := by
  intro h0
  have := good_add h hε.le
  rw [h0, norm_zero] at this
  have : 0 < (‖z‖^2 + ε^2)/288 := by positivity
  linarith

lemma ee_norm {z : ℂ} (h : good z) {ε : ℝ} (hε : 0 < ε) :
    ‖ee ε z‖ ≤ 288 * ‖z‖^(13/20 : ℝ) / (‖z‖^2 + ε^2) := by
  have h1 := good_add h hε.le
  have h2 : 0 < ‖z‖^2 + ε^2 := by positivity
  unfold ee
  rw [norm_div, norm_pow, Complex.norm_cpow_real, div_le_div_iff₀ (by
    have := norm_pos_iff.2 (good_ne h hε); positivity) h2]
  have : 0 ≤ ‖z‖^(13/20 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 this]

lemma ee_deriv {z : ℂ} (h : good z) (h0 : z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (ee ε) (ee ε z / z * (13/20 - 2 * z / (z + ε))) z := by
  have hs := good_slit h h0
  have hn := good_ne h hε
  unfold ee
  have h1 := (hasDerivAt_id z).cpow_const (c := (((13/20 : ℝ)) : ℂ)) hs
  have h2 := (((hasDerivAt_id z).add_const (ε:ℂ)).pow 2)
  refine (h1.div h2 (pow_ne_zero 2 hn)).congr_deriv ?_
  have e : z ^ ((((13/20 : ℝ)) : ℂ) - 1) = z ^ (((13/20 : ℝ)) : ℂ) / z := by
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  simp only [id]
  rw [e]
  push_cast
  simp only [Pi.pow_apply]
  field_simp
  try ring

lemma cl_good {p : Space 2} (hp : p ∈ closure Om) : good (p 0) := by
  have h : rh p ≤ 0 := by
    have : closure Om ⊆ {p | rh p ≤ 0} := closure_minimal (fun p (hp : rh p < 0) => show rh p ≤ 0 from hp.le) (isClosed_le rh_contDiff.continuous continuous_const)
    exact this hp
  unfold rh at h
  have := et_nonneg (‖p 1‖^2)
  exact good_of (s := ‖p 1‖^2) (by nlinarith [norm_nonneg (p 0 - ce (‖p 1‖^2))])

lemma Om_ne {p : Space 2} (hp : p ∈ Om) : p 0 ≠ 0 := by
  intro h
  have hp : rh p < 0 := hp
  unfold rh at hp
  rw [h, zero_sub, norm_neg, norm_ce] at hp
  have := et_nonneg (‖p 1‖^2); linarith

lemma ee_test {ε : ℝ} (hε : 0 < ε) : testFunction Om (fun p => ee ε (p 0)) := by
  have hp0 : Differentiable ℂ fun p : Space 2 => p 0 := by fun_prop
  constructor
  · intro p hp
    exact ((ee_deriv (cl_good (subset_closure hp)) (Om_ne hp) hε).differentiableAt.comp p (hp0 p)).differentiableWithinAt
  · intro p hp
    have hg := cl_good hp
    have hc : ContinuousAt (ee ε) (p 0) := by
      by_cases h0 : p 0 = 0
      · unfold ee
        refine ContinuousAt.div ?_ (by fun_prop) (pow_ne_zero 2 (good_ne hg hε))
        rw [h0]
        exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by rw [Complex.ofReal_re]; norm_num)
      · exact (ee_deriv hg h0 hε).continuousAt
    exact (ContinuousAt.comp (g := ee ε) (f := fun p : Space 2 => p 0) hc (hp0 p).continuousAt).continuousWithinAt
end SK

namespace SK
open scoped ENNReal NNReal Topology

lemma cs2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ)^2 ≤ (∫⁻ x, a x ^2 ∂μ) * ∫⁻ x, b x ^2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc _ ≤ ((∫⁻ x, a x ^2 ∂μ)^((1:ℝ)/2) * (∫⁻ x, b x ^2 ∂μ)^((1:ℝ)/2))^2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num

noncomputable def rot (β : ℝ) (q : ℝ × ℂ) : ℝ × ℂ := (q.1, ez β * q.2)

lemma rot_mp (β s0 : ℝ) : MeasurePreserving (rot β) (volume.restrict (TT s0)) (volume.restrict (TT s0)) := by
  have h1 : MeasurePreserving (fun w : ℂ => ez β * w) volume volume := by
    have h0 : MeasurePreserving (rotation (Circle.exp β)) (volume : Measure ℂ) volume := LinearIsometryEquiv.measurePreserving _
    have e : (fun w : ℂ => ez β * w) = ⇑(rotation (Circle.exp β)) := by
      funext w
      rw [rotation_apply, Circle.coe_exp]; rfl
    rw [e]; exact h0
  have h2 : MeasurePreserving (rot β) (volume : Measure (ℝ × ℂ)) volume := (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 := h2.restrict_preimage (TT_meas s0)
  have : rot β ⁻¹' TT s0 = TT s0 := by
    ext q
    simp only [TT, rot, mem_preimage, mem_prod, mem_setOf_eq, norm_mul, norm_ez, one_mul]
  rwa [this] at h3

lemma rot_zq (β : ℝ) (q : ℝ × ℂ) : zq (rot β q) = zq q ∧ ph (rot β q) = em (zq q) (ez β * q.2) := by
  have h : ‖ez β * q.2‖ = ‖q.2‖ := by rw [norm_mul, norm_ez, one_mul]
  have h1 : zq (rot β q) = zq q := by unfold zq rot cw Rw; simp only [h]
  refine ⟨h1, ?_⟩
  rw [← h1]; rfl

lemma Av_rot (f : Space 2 → ℂ) (w z : ℂ) :
    Av f ‖w‖ z = (2 * Real.pi)⁻¹ • ∫ β in (0:ℝ)..2*Real.pi, f (em z (ez β * w)) := by
  rw [Av_eq]
  congr 1
  have hw : w = ‖w‖ * ez w.arg := (Complex.norm_mul_exp_arg_mul_I w).symm
  have e : ∀ β, f (em z (ez β * w)) = (fun β => f (em z (‖w‖ * ez β))) (β + w.arg) := by
    intro β
    have : ez β * w = ‖w‖ * ez (β + w.arg) := by
      conv_lhs => rw [hw]
      unfold ez; push_cast; rw [add_mul, Complex.exp_add]; ring
    simp only [this]
  simp only [e]
  rw [intervalIntegral.integral_comp_add_right (fun β => f (em z (‖w‖ * ez β)))]
  have hper : Function.Periodic (fun β => f (em z (‖w‖ * ez β))) (2 * Real.pi) := by
    intro β
    have : ez (β + 2 * Real.pi) = ez β := by
      unfold ez; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [this]
  have := hper.intervalIntegral_add_eq 0 w.arg
  rw [zero_add] at this ⊢
  rw [this, add_comm]

variable {f : Space 2 → ℂ}

noncomputable def ft (f : Space 2 → ℂ) : Space 2 → ℂ := (closure Om).indicator f
lemma ft_ph {s0 : ℝ} (h : lob s0) {q : ℝ × ℂ} (hq : q ∈ TT s0) (β : ℝ) :
    ft f (ph (rot β q)) = f (em (zq q) (ez β * q.2)) := by
  rw [← (rot_zq β q).2]
  refine indicator_of_mem (frontier_subset_closure (ph_frontier ?_)) _
  change ‖ez β * q.2‖^2 < 7/4
  rw [norm_mul, norm_ez, one_mul]; exact (TT_74 h q hq).2

lemma rot_cont : Continuous fun p : ℝ × (ℝ × ℂ) => rot p.1 p.2 := by
  have := ez_cont
  unfold rot; fun_prop
lemma zq_cont : Continuous zq := by
    have := cw_cont
    have := Rw_cont
    have := ez_cont
    unfold zq; fun_prop

lemma TT_ne (s0 : ℝ) (h : lob s0) : ∀ᵐ q ∂(volume.restrict (TT s0)), ‖q.2‖^2 ≠ s0 := by
  have hs : 0 < s0 := by linarith [c_lob h]
  refine ae_restrict_of_ae ?_
  have h1 : ∀ᵐ w : ℂ, ‖w‖^2 ≠ s0 := by
    rw [ae_iff]
    have : {w : ℂ | ¬ ‖w‖^2 ≠ s0} ⊆ Metric.sphere 0 (Real.sqrt s0) := by
      intro w hw
      have hw : ‖w‖^2 = s0 := not_not.1 hw
      rw [mem_sphere_zero_iff_norm, ← hw, Real.sqrt_sq (norm_nonneg _)]
    exact measure_mono_null this (Measure.addHaar_sphere _ _ _)
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))).ae h1

/-- fibre averages: L² bound -/
lemma N1 (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) :
    ∫⁻ q in TT s0, ‖Fg f (zq q)‖ₑ^2 ≤ ∫⁻ q in TT s0, ‖ft f (ph q)‖ₑ^2 := by
  have hF : Measurable (ft f) := ind_meas2 hf
  have hm : Measurable fun p : ℝ × (ℝ × ℂ) => ‖ft f (ph (rot p.1 p.2))‖ₑ^2 :=
    (hF.comp (ph_cont.comp rot_cont).measurable).enorm.pow_const 2
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) with hc
  have c0 : c ≠ 0 := by simpa [hc] using Real.pi_pos
  have ct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : ∀ᵐ q ∂(volume.restrict (TT s0)), c * ‖Fg f (zq q)‖ₑ^2 ≤ ∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ^2 := by
    filter_upwards [TT_ne s0 h, ae_restrict_mem (TT_meas s0)] with q hq1 hq
    rw [← Fg_lobe hf h hq hq1, Av_rot, enorm_smul]
    have m1 : Measurable fun β : ℝ => ‖ft f (ph (rot β q))‖ₑ := (hF.comp (ph_cont.comp (rot_cont.comp (by fun_prop : Continuous fun β : ℝ => (β, q)))).measurable).enorm
    have e1 : ‖∫ β in (0:ℝ)..2*Real.pi, f (em (zq q) (ez β * q.2))‖ₑ ≤ ∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ * 1 := by
      rw [intervalIntegral.integral_of_le hpi.le]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun β => ?_
      rw [ft_ph h hq, mul_one]
    have e2 := cs2 (μ := volume.restrict (Ioc 0 (2*Real.pi))) m1.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
    have e3 : ∫⁻ _ in Ioc 0 (2*Real.pi), (1:ℝ≥0∞)^2 = c := by simp [hc]
    rw [e3] at e2
    have e4 : ‖(2 * Real.pi)⁻¹‖ₑ = c⁻¹ := by
      rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hpi]
    rw [e4]
    calc c * (c⁻¹ * ‖∫ β in (0:ℝ)..2*Real.pi, f (em (zq q) (ez β * q.2))‖ₑ)^2
        ≤ c * (c⁻¹ * ∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ * 1)^2 := by gcongr
      _ = c⁻¹ * (∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ * 1)^2 := by
          rw [mul_pow, ← mul_assoc, sq c⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]
      _ ≤ c⁻¹ * ((∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ^2) * c) := by gcongr
      _ = _ := by rw [mul_comm _ c, ← mul_assoc, ENNReal.inv_mul_cancel c0 ct, one_mul]
  have h2 : c * ∫⁻ q in TT s0, ‖Fg f (zq q)‖ₑ^2 ≤ c * ∫⁻ q in TT s0, ‖ft f (ph q)‖ₑ^2 := by
    calc _ = ∫⁻ q in TT s0, c * ‖Fg f (zq q)‖ₑ^2 := (lintegral_const_mul' _ _ ct).symm
      _ ≤ ∫⁻ q in TT s0, ∫⁻ β in Ioc 0 (2*Real.pi), ‖ft f (ph (rot β q))‖ₑ^2 := lintegral_mono_ae h1
      _ = ∫⁻ β in Ioc 0 (2*Real.pi), ∫⁻ q in TT s0, ‖ft f (ph (rot β q))‖ₑ^2 :=
          lintegral_lintegral_swap (f := fun (q : ℝ × ℂ) (β : ℝ) => ‖ft f (ph (rot β q))‖ₑ^2) (hm.comp measurable_swap).aemeasurable
      _ = ∫⁻ β in Ioc 0 (2*Real.pi), ∫⁻ q in TT s0, ‖ft f (ph q)‖ₑ^2 := by
          refine lintegral_congr fun β => ?_
          exact (rot_mp β s0).lintegral_comp ((hF.comp ph_cont.measurable).enorm.pow_const 2)
      _ = _ := by rw [setLIntegral_const, mul_comm]; simp [hc]
  exact (ENNReal.mul_le_mul_iff_right c0 ct).1 h2

/-- fibre averages: integral identity -/
lemma D1 (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {Φ : ℂ → ℂ} (hΦ : Measurable Φ) (B : ℝ) (hB : ∀ z, ‖Φ z‖ ≤ B)
    (M : ℝ) (hM : ∀ p, ‖ft f p‖ ≤ M) :
    ∫ q in TT s0, Φ (zq q) * ft f (ph q) = ∫ q in TT s0, Φ (zq q) * Fg f (zq q) := by
  have hF : Measurable (ft f) := ind_meas2 hf
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  haveI : IsFiniteMeasure (volume.restrict (TT s0)) := ⟨by simpa using TT_fin h⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 (2*Real.pi))) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable fun p : ℝ × (ℝ × ℂ) => Φ (zq p.2) * ft f (ph (rot p.1 p.2)) :=
    (hΦ.comp (zq_cont.measurable.comp measurable_snd)).mul (hF.comp (ph_cont.comp rot_cont).measurable)
  have hbd : ∀ p : ℝ × (ℝ × ℂ), ‖Φ (zq p.2) * ft f (ph (rot p.1 p.2))‖ ≤ B * M := fun p => by
    rw [norm_mul]; exact mul_le_mul (hB _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  have hint : Integrable (fun p : ℝ × (ℝ × ℂ) => Φ (zq p.2) * ft f (ph (rot p.1 p.2)))
      ((volume.restrict (Ioc 0 (2*Real.pi))).prod (volume.restrict (TT s0))) :=
    Integrable.of_bound hm.aestronglyMeasurable (B * M) (Filter.Eventually.of_forall hbd)
  have e1 : ∀ β, ∫ q in TT s0, Φ (zq q) * ft f (ph (rot β q)) = ∫ q in TT s0, Φ (zq q) * ft f (ph q) := by
    intro β
    have m2 : Measurable fun q => Φ (zq q) * ft f (ph q) := (hΦ.comp zq_cont.measurable).mul (hF.comp ph_cont.measurable)
    have h3 := integral_map (μ := volume.restrict (TT s0)) (rot_mp β s0).measurable.aemeasurable (f := fun q => Φ (zq q) * ft f (ph q)) (by
      rw [(rot_mp β s0).map_eq]; exact m2.aestronglyMeasurable)
    rw [(rot_mp β s0).map_eq] at h3
    rw [h3]
    simp only [(rot_zq β _).1]
  have e2 := integral_integral_swap (f := fun (β : ℝ) (q : ℝ × ℂ) => Φ (zq q) * ft f (ph (rot β q))) hint
  simp only [e1] at e2
  rw [setIntegral_const] at e2
  have e3 : ∫ q in TT s0, ∫ β in Ioc 0 (2*Real.pi), Φ (zq q) * ft f (ph (rot β q)) = (2*Real.pi) • ∫ q in TT s0, Φ (zq q) * Fg f (zq q) := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [TT_ne s0 h, ae_restrict_mem (TT_meas s0)] with q hq1 hq
    rw [← Fg_lobe hf h hq hq1, Av_rot, integral_const_mul, intervalIntegral.integral_of_le hpi.le]
    simp only [ft_ph h hq, Complex.real_smul]
    have h9 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [Complex.ofReal_inv]
    generalize (∫ β in Ioc 0 (2*Real.pi), f (em (zq q) (ez β * q.2))) = I0
    rw [mul_left_comm (Φ (zq q)), ← mul_assoc, mul_inv_cancel₀ h9, one_mul]
  rw [e3] at e2
  have e4 : (volume.real (Ioc 0 (2*Real.pi))) = 2 * Real.pi := by simp [Measure.real, hpi.le, Real.pi_pos.le]
  rw [e4] at e2
  exact smul_right_injective ℂ hpi.ne' e2
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def pc (u : ℝ) : ℝ := (Real.sqrt (Real.cos u))⁻¹

lemma pc_int : IntegrableOn pc (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
  have hp := Real.pi_pos
  have i1 : IntegrableOn (fun u : ℝ => (u + Real.pi/2)^(-(1/2):ℝ)) (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (r := -(1/2)) (by norm_num)).comp_add_right (Real.pi/2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at this
    have e : (0:ℝ) - Real.pi/2 = -(Real.pi/2) ∧ Real.pi - Real.pi/2 = Real.pi/2 := ⟨by ring, by ring⟩
    rwa [e.1, e.2] at this
  have i2 : IntegrableOn (fun u : ℝ => (Real.pi/2 - u)^(-(1/2):ℝ)) (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := Real.pi) (b := 0) (r := -(1/2)) (by norm_num)).comp_sub_left (Real.pi/2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at this
    have e : Real.pi/2 - Real.pi = -(Real.pi/2) ∧ Real.pi/2 - 0 = Real.pi/2 := ⟨by ring, by ring⟩
    rwa [e.1, e.2] at this
  refine Integrable.mono' ((i1.add i2).const_mul (Real.sqrt (Real.pi/2))) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold pc; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨h1, h2⟩ := hu
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have hj := Real.one_sub_mul_le_cos (x := |u|) (abs_nonneg u) (abs_le.2 ⟨h1.le, h2.le⟩)
    rw [Real.cos_abs] at hj
    have key : ∀ y : ℝ, 0 < y → 2/Real.pi * y ≤ Real.cos u → pc u ≤ Real.sqrt (Real.pi/2) * y^(-(1/2):ℝ) := by
      intro y hy hyc
      unfold pc
      rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hy), one_mul, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc y = Real.pi/2 * (2/Real.pi * y) := by field_simp
        _ ≤ _ := by gcongr
    have p0 : 0 ≤ pc u := by unfold pc; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg p0]
    have q1 : 0 ≤ (u + Real.pi/2)^(-(1/2):ℝ) := Real.rpow_nonneg (by linarith) _
    have q2 : 0 ≤ (Real.pi/2 - u)^(-(1/2):ℝ) := Real.rpow_nonneg (by linarith) _
    have q3 : 0 ≤ Real.sqrt (Real.pi/2) := Real.sqrt_nonneg _
    simp only [Pi.add_apply]
    rcases le_total 0 u with hu | hu
    · have := key (Real.pi/2 - u) (by linarith) (by
        refine le_trans (le_of_eq ?_) hj; rw [abs_of_nonneg hu]; field_simp)
      nlinarith [mul_nonneg q3 q1]
    · have := key (u + Real.pi/2) (by linarith) (by
        refine le_trans (le_of_eq ?_) hj; rw [abs_of_nonpos hu]; field_simp; ring)
      nlinarith [mul_nonneg q3 q2]

lemma shift_int {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (c : ℝ) (hg : IntegrableOn g (Ioo (-(Real.pi/2)) (Real.pi/2))) :
    IntegrableOn (fun θ => g (θ - c)) (Ioo (c - Real.pi/2) (c + Real.pi/2)) := by
  have := (measurePreserving_sub_right (volume : Measure ℝ) c).integrableOn_comp_preimage (MeasurableEquiv.subRight c).measurableEmbedding (f := g) (s := Ioo (-(Real.pi/2)) (Real.pi/2))
  have h := this.2 hg
  have e : (fun x => x - c) ⁻¹' Ioo (-(Real.pi/2)) (Real.pi/2) = Ioo (c - Real.pi/2) (c + Real.pi/2) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [e] at h; exact h

noncomputable def Zi (s0 : ℝ) : ℂ := ∫ θ in Ioo (al s0 - Real.pi/2) (al s0 + Real.pi/2), (pc (θ - al s0) : ℂ) * ez (6/5 * θ)

lemma Zi_sum : Zi (1/2) + Zi (3/4) = 0 := by
  have h : ∀ s0, Zi s0 = ez (6/5 * al s0) * ∫ u in Ioo (-(Real.pi/2)) (Real.pi/2), (pc u : ℂ) * ez (6/5 * u) := by
    intro s0
    unfold Zi
    have := (measurePreserving_sub_right (volume : Measure ℝ) (al s0)).setIntegral_preimage_emb (MeasurableEquiv.subRight (al s0)).measurableEmbedding
      (fun u => ez (6/5 * al s0) * ((pc u : ℂ) * ez (6/5 * u))) (Ioo (-(Real.pi/2)) (Real.pi/2))
    have e : (fun x => x - al s0) ⁻¹' Ioo (-(Real.pi/2)) (Real.pi/2) = Ioo (al s0 - Real.pi/2) (al s0 + Real.pi/2) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e, integral_const_mul (ez (6/5 * al s0)) (fun u => (pc u : ℂ) * ez (6/5 * u))] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have : ez (6/5 * θ) = ez (6/5 * al s0) * ez (6/5 * (θ - al s0)) := by
      unfold ez; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [this]; ring
  rw [h, h, ← add_mul]
  have a1 : al (1/2) = -(5*Real.pi/12) := by unfold al dl; rw [ch_zero (by norm_num)]; ring
  have a2 : al (3/4) = 5*Real.pi/12 := by unfold al dl; rw [ch_one (by norm_num)]; ring
  have b1 : ez (6/5 * al (1/2)) = -Complex.I := by
    rw [a1, show 6/5 * -(5*Real.pi/12) = -(Real.pi/2) by ring]
    unfold ez; rw [Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  have b2 : ez (6/5 * al (3/4)) = Complex.I := by
    rw [a2, show 6/5 * (5*Real.pi/12) = Real.pi/2 by ring]
    unfold ez; rw [Complex.exp_mul_I]; push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  rw [b1, b2]; simp

lemma ez_neg_mul (θ : ℝ) : ez (6/5 * θ) * ez (-(6/5) * θ) = 1 := by
  unfold ez; rw [← Complex.exp_add]; push_cast
  rw [show (6/5 * (θ:ℂ) * Complex.I + -(6/5) * θ * Complex.I) = 0 by ring, Complex.exp_zero]

/-- main term of one lobe -/
lemma main_term {H g : ℂ → ℂ} {s0 : ℝ} (h : lob s0) (B : ℝ)
    (hHm : ContinuousOn (fun x : ℝ × ℝ => Pn H g rr1 x.1 x.2) (Rct s0))
    (hB : ∀ x ∈ Rct s0, ‖Pn H g rr1 x.1 x.2‖ ≤ B)
    (hpl : ∀ t1 t2, al s0 - Real.pi/2 < t1 → t1 ≤ t2 → t2 < al s0 + Real.pi/2 →
      ‖(∫ r in (0:ℝ)..rr1, Pn H g rr1 r t2) - ∫ r in (0:ℝ)..rr1, Pn H g rr1 r t1‖ₑ ≤
      ∫⁻ r in Ioo 0 rr1, ∫⁻ θ in Ioo t1 t2, ‖Er H g rr1 r θ‖ₑ)
    (hEm : AEMeasurable (fun x : ℝ × ℝ => ‖Er H g rr1 x.1 x.2‖ₑ) (volume.restrict (Rct s0))) :
    ‖(∫ x in Rct s0, (pc (x.2 - al s0) : ℂ) * ez (6/5 * x.2) * Pn H g rr1 x.1 x.2) - Zi s0 * ∫ r in (0:ℝ)..rr1, Pn H g rr1 r 0‖ₑ ≤
      (∫⁻ u in Ioo (-(Real.pi/2)) (Real.pi/2), ‖pc u‖ₑ) * ∫⁻ x in Rct s0, ‖Er H g rr1 x.1 x.2‖ₑ := by
  have hAm : MeasurableSet (Ioo (0:ℝ) rr1) := measurableSet_Ioo
  set α := al s0 with hα
  set A := Ioo (0:ℝ) rr1 with hA
  set T := Ioo (α - Real.pi/2) (α + Real.pi/2) with hT
  have hS : Rct s0 = A ×ˢ T := rfl
  have hSm : MeasurableSet (Rct s0) := measurableSet_Ioo.prod measurableSet_Ioo
  have hr1 : (0:ℝ) < rr1 := by norm_num [rr1]
  have hp := Real.pi_pos
  have h0T : (0:ℝ) ∈ T := by
    rcases al_lob h with e | e <;> rw [← hα] at e <;> constructor <;> rw [e] <;> linarith
  have hB0 : 0 ≤ B := by
    refine (norm_nonneg _).trans (hB (rr1/2, 0) ⟨⟨by linarith, by linarith⟩, h0T⟩)
  have hfinA : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ, hA, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hpT : IntegrableOn (fun θ => pc (θ - α)) T := shift_int pc α pc_int
  have hpm : Measurable pc := by unfold pc; fun_prop
  have hez := ez_cont
  have hvol : volume.restrict (Rct s0) = (volume.restrict A).prod (volume.restrict T) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_restrict]
  let I : ℝ × ℝ → ℂ := fun x => (pc (x.2 - α) : ℂ) * ez (6/5 * x.2) * Pn H g rr1 x.1 x.2
  have hI : Integrable I ((volume.restrict A).prod (volume.restrict T)) := by
    have h1 : Integrable (fun x : ℝ × ℝ => ‖pc (x.2 - α)‖ * B) ((volume.restrict A).prod (volume.restrict T)) :=
      (hpT.norm.mul_const B).comp_snd (volume.restrict A)
    refine h1.mono' ?_ ?_
    · rw [← hvol]
      refine AEStronglyMeasurable.mul ?_ (hHm.aestronglyMeasurable hSm)
      have : Measurable fun x : ℝ × ℝ => ((pc (x.2 - α) : ℝ) : ℂ) * ez (6/5 * x.2) := by fun_prop
      exact this.aestronglyMeasurable
    · rw [← hvol]
      filter_upwards [ae_restrict_mem hSm] with x hx
      simp only [I]
      rw [norm_mul, norm_mul, norm_ez, mul_one, Complex.norm_real]
      gcongr; exact hB x hx
  set J : ℝ → ℂ := fun θ => ∫ r in (0:ℝ)..rr1, Pn H g rr1 r θ with hJ
  have e1 : ∫ x in Rct s0, I x = ∫ θ in T, (pc (θ - α) : ℂ) * ez (6/5 * θ) * J θ := by
    rw [hvol, integral_prod_symm _ hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [I, hJ]
    rw [integral_const_mul, intervalIntegral.integral_of_le hr1.le, integral_Ioc_eq_integral_Ioo]
  have hI2 : IntegrableOn (fun θ => (pc (θ - α) : ℂ) * ez (6/5 * θ) * J θ) T := by
    have := hI.integral_prod_right
    refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only [I, hJ]
    rw [integral_const_mul, intervalIntegral.integral_of_le hr1.le, integral_Ioc_eq_integral_Ioo]
  have hI3 : IntegrableOn (fun θ => (pc (θ - α) : ℂ) * ez (6/5 * θ) * J 0) T := by
    refine Integrable.mul_const ?_ _
    refine hpT.norm.mono' ?_ (Filter.Eventually.of_forall fun θ => ?_)
    · have : Measurable fun θ : ℝ => ((pc (θ - α) : ℝ) : ℂ) * ez (6/5 * θ) := by fun_prop
      exact this.aestronglyMeasurable
    · rw [norm_mul, norm_ez, mul_one, Complex.norm_real]
  have e2 : Zi s0 * J 0 = ∫ θ in T, (pc (θ - α) : ℂ) * ez (6/5 * θ) * J 0 := by
    unfold Zi; rw [integral_mul_const]
  set E := ∫⁻ x in Rct s0, ‖Er H g rr1 x.1 x.2‖ₑ with hE
  have hEp : E = ∫⁻ r in A, ∫⁻ θ in T, ‖Er H g rr1 r θ‖ₑ := by
    rw [hE, hvol, lintegral_prod _ (by rw [← hvol]; exact hEm)]
  have hE1 : ∀ t1 t2, t1 ∈ T → t2 ∈ T → ∫⁻ r in A, ∫⁻ θ in Ioo t1 t2, ‖Er H g rr1 r θ‖ₑ ≤ E := by
    intro t1 t2 h1 h2
    rw [hEp]
    refine lintegral_mono fun r => ?_
    exact lintegral_mono_set fun y hy => ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩
  have hE2 : ∀ θ ∈ T, ‖J θ - J 0‖ₑ ≤ E := by
    intro θ hθ
    rcases le_total 0 θ with h' | h'
    · exact (hpl 0 θ h0T.1 h' hθ.2).trans (hE1 _ _ h0T hθ)
    · rw [← enorm_neg, neg_sub]
      exact (hpl θ 0 hθ.1 h' h0T.2).trans (hE1 _ _ hθ h0T)
  have e4 : (∫ x in Rct s0, I x) - Zi s0 * J 0 = ∫ θ in T, ((pc (θ - α) : ℂ) * ez (6/5 * θ) * J θ - (pc (θ - α) : ℂ) * ez (6/5 * θ) * J 0) := by
    rw [e1, e2, integral_sub hI2 hI3]
  change ‖(∫ x in Rct s0, I x) - Zi s0 * J 0‖ₑ ≤ _
  rw [e4]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hTm : MeasurableSet T := measurableSet_Ioo
  calc _ ≤ ∫⁻ θ in T, ‖pc (θ - α)‖ₑ * E := by
        refine setLIntegral_mono' hTm fun θ hθ => ?_
        rw [← mul_sub, enorm_mul, enorm_mul]
        have n1 : ‖ez (6/5 * θ)‖ₑ = 1 := by rw [← ofReal_norm, norm_ez, ENNReal.ofReal_one]
        have n2 : ‖((pc (θ - α) : ℝ) : ℂ)‖ₑ = ‖pc (θ - α)‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
        rw [n1, n2, mul_one]
        gcongr; exact hE2 θ hθ
    _ = (∫⁻ θ in T, ‖pc (θ - α)‖ₑ) * E := lintegral_mul_const _ (by fun_prop)
    _ = _ := by
      congr 1
      have := (measurePreserving_sub_right (volume : Measure ℝ) α).setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight α).measurableEmbedding
        (fun u => ‖pc u‖ₑ) (Ioo (-(Real.pi/2)) (Real.pi/2))
      have e : (fun x => x - α) ⁻¹' Ioo (-(Real.pi/2)) (Real.pi/2) = T := by
        ext x; simp only [mem_preimage, mem_Ioo, hT]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
      rw [e] at this
      exact this
end SK

namespace SK
open scoped ENNReal NNReal Topology

noncomputable def VV (ε r : ℝ) : ℝ := min (ε^(1/10:ℝ) * r^(-(29/20):ℝ)) (1/ε^2)
noncomputable def HH (ε : ℝ) (m : ℂ) : ℂ := ee ε (zz m)

lemma kq_bd : 1/3 < kq ∧ kq ≤ 2 := by
  constructor
  · have := kq_sq; have := kq_pos; nlinarith
  · unfold kq; linarith [Real.cos_le_one (5 * Real.pi/12)]

lemma geo {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) :
    0 < x.1 ∧ x.1 < 1/1000 ∧ |‖1 + pm x‖ - 1| ≤ x.1 ∧ x.1/4 ≤ ‖zz (pm x)‖ ∧ ‖zz (pm x)‖ ≤ 3 * x.1 ∧ good (zz (pm x)) ∧
      1 + pm x ≠ 0 ∧ zz (pm x) ≠ 0 := by
  obtain ⟨a, b, _, _, c⟩ := Rct_sub h hx
  have hb : x.1 < 1/1000 := b
  have h1 : 1 + pm x ≠ 0 := one_add_ne (by rw [pm_norm a]; linarith)
  have h2 : |‖1 + pm x‖ - 1| ≤ x.1 := by
    have := abs_norm_sub_norm_le (1 + pm x) 1
    rwa [norm_one, add_sub_cancel_left, pm_norm a] at this
  have h3 := abs_le.1 h2
  obtain ⟨k1, k2⟩ := kq_bd
  have h4 : ‖zz (pm x)‖ = kq * x.1 / ‖1 + pm x‖ := by
    unfold zz; rw [norm_div, norm_mul, pm_norm a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos kq_pos]
  have h5 : 0 < ‖1 + pm x‖ := norm_pos_iff.2 h1
  have h6 : x.1/4 ≤ ‖zz (pm x)‖ := by
    rw [h4, le_div_iff₀ h5]; nlinarith
  refine ⟨a, hb, h2, h6, ?_, ?_, h1, ?_⟩
  · rw [h4, div_le_iff₀ h5]; nlinarith
  · exact good_of (Zz_sub h ⟨pm x, ⟨x, hx, rfl⟩, rfl⟩).2.le
  · intro h0; rw [h0, norm_zero] at h6; linarith

lemma H_bd {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) {ε : ℝ} (hε : 0 < ε) :
    ‖HH ε (pm x)‖ ≤ 13824 * x.1^(-(27/20):ℝ) ∧ ‖HH ε (pm x)‖ ≤ 864 / ε^2 := by
  obtain ⟨a, b, _, z1, z2, g, _, _⟩ := geo h hx
  have e := ee_norm g hε
  have p1 : ‖zz (pm x)‖^(13/20:ℝ) ≤ 3 * x.1^(13/20:ℝ) := by
    calc _ ≤ (3 * x.1)^(13/20:ℝ) := Real.rpow_le_rpow (norm_nonneg _) z2 (by norm_num)
      _ = 3^(13/20:ℝ) * x.1^(13/20:ℝ) := Real.mul_rpow (by norm_num) a.le
      _ ≤ 3 * x.1^(13/20:ℝ) := by
        gcongr
        calc (3:ℝ)^(13/20:ℝ) ≤ 3^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one _
  have p2 : 0 ≤ x.1^(13/20:ℝ) := by positivity
  have p3 : x.1^(13/20:ℝ) ≤ 1 := Real.rpow_le_one a.le (by linarith) (by norm_num)
  have p4 : x.1^(-(27/20):ℝ) = x.1^(13/20:ℝ) / x.1^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub a]; norm_num
  unfold HH
  constructor
  · refine e.trans ?_
    rw [p4, div_le_iff₀ (by positivity)]
    have : x.1^2/16 ≤ ‖zz (pm x)‖^2 + ε^2 := by nlinarith [sq_nonneg ε]
    calc 288 * ‖zz (pm x)‖^(13/20:ℝ) ≤ 288 * (3 * x.1^(13/20:ℝ)) := by gcongr
      _ = 13824 * (x.1^(13/20:ℝ) / x.1^2) * (x.1^2/16) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  · refine e.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 288 * ‖zz (pm x)‖^(13/20:ℝ) * ε^2 ≤ 288 * (3 * 1) * ε^2 := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg ‖zz (pm x)‖]

lemma Q_bd {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (HH ε) (deriv (HH ε) (pm x)) (pm x) ∧
    ‖(27/20 : ℂ) * HH ε (pm x) + pm x * deriv (HH ε) (pm x)‖ ≤ 60000 * x.1^(-(7/20):ℝ) + 4000000 * VV ε x.1 := by
  obtain ⟨a, b, u, z1, z2, g, n1, n0⟩ := geo h hx
  obtain ⟨b1, b2⟩ := H_bd h hx hε
  have hu := abs_le.1 u
  have d := (ee_deriv g n0 hε).comp (pm x) (zz_deriv n1)
  have d' : HasDerivAt (HH ε) _ (pm x) := d
  refine ⟨d'.differentiableAt.hasDerivAt, ?_⟩
  have hn := good_ne g hε
  have hk : (kq:ℂ) ≠ 0 := by exact_mod_cast kq_pos.ne'
  have hm0 : pm x ≠ 0 := by rw [← norm_pos_iff, pm_norm a]; exact a
  rw [d'.deriv]
  have e : (27/20 : ℂ) * HH ε (pm x) + pm x * (ee ε (zz (pm x)) / zz (pm x) * (13/20 - 2 * zz (pm x) / (zz (pm x) + ε)) * (kq / (1 + pm x)^2))
      = HH ε (pm x) * (((27/20 : ℂ) * pm x + 2 * ε / (zz (pm x) + ε)) / (1 + pm x)) := by
    have e1 : pm x * (kq / (1 + pm x)^2) = zz (pm x) / (1 + pm x) := by unfold zz; field_simp
    have e2 : pm x * (ee ε (zz (pm x)) / zz (pm x) * (13/20 - 2 * zz (pm x) / (zz (pm x) + ε)) * (kq / (1 + pm x)^2))
      = ee ε (zz (pm x)) / zz (pm x) * (13/20 - 2 * zz (pm x) / (zz (pm x) + ε)) * (pm x * (kq / (1 + pm x)^2)) := by ring
    rw [e2, e1]
    unfold HH
    generalize zz (pm x) = z at *
    field_simp
    ring
  rw [e, norm_mul, norm_div]
  set X := ‖zz (pm x)‖^2 + ε^2 with hX
  have X0 : 0 < X := by positivity
  have s0' : 0 < Real.sqrt X := Real.sqrt_pos.2 X0
  have ga := good_add g hε.le
  have zl : Real.sqrt X / 17 ≤ ‖zz (pm x) + ε‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow, Real.sq_sqrt X0.le]
    refine le_trans ?_ ga
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num; linarith
  have q1 : ε ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖zz (pm x)‖])
  have q2 : x.1/4 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  set y := ε / Real.sqrt X with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := (div_le_one s0').2 q1
  have t1 : ‖(2:ℂ) * ε / (zz (pm x) + ε)‖ ≤ 34 * y := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, div_le_iff₀ (norm_pos_iff.2 hn)]
    have : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [this]
    calc 2 * ε = 34 * y * (Real.sqrt X / 17) := by rw [hy]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have t2 : y ≤ 4 * (ε^(1/10:ℝ) * x.1^(-(1/10):ℝ)) := by
    calc y ≤ y^(1/10:ℝ) := by
          conv_lhs => rw [← Real.rpow_one y]
          exact Real.rpow_le_rpow_of_exponent_ge y0 y1 (by norm_num)
      _ ≤ (ε / (x.1/4))^(1/10:ℝ) := by
          apply Real.rpow_le_rpow y0.le _ (by norm_num)
          rw [hy]; gcongr
      _ = 4^(1/10:ℝ) * (ε^(1/10:ℝ) * x.1^(-(1/10):ℝ)) := by
          rw [show ε / (x.1/4) = 4 * (ε * x.1⁻¹) by field_simp, Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow hε.le (by positivity), Real.inv_rpow a.le, Real.rpow_neg a.le]
      _ ≤ _ := by
          gcongr
          calc (4:ℝ)^(1/10:ℝ) ≤ 4^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one _
  have hv : ‖HH ε (pm x)‖ * y ≤ 55296 * VV ε x.1 := by
    unfold VV
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · calc _ ≤ (13824 * x.1^(-(27/20):ℝ)) * (4 * (ε^(1/10:ℝ) * x.1^(-(1/10):ℝ))) := by gcongr
        _ = 55296 * (ε^(1/10:ℝ) * (x.1^(-(27/20):ℝ) * x.1^(-(1/10):ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add a]; norm_num
    · calc _ ≤ (864/ε^2) * 1 := by gcongr
        _ ≤ _ := by rw [mul_one, mul_one_div]; gcongr; norm_num
  have hr : ‖HH ε (pm x)‖ * x.1 ≤ 13824 * x.1^(-(7/20):ℝ) := by
    calc _ ≤ (13824 * x.1^(-(27/20):ℝ)) * x.1 := by gcongr
      _ = 13824 * (x.1^(-(27/20):ℝ) * x.1^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add a]; norm_num
  have nm : ‖(27/20 : ℂ) * pm x + 2 * ε / (zz (pm x) + ε)‖ ≤ 27/20 * x.1 + 34 * y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ t1)
    rw [norm_mul, pm_norm a]; norm_num
  have hH0 := norm_nonneg (HH ε (pm x))
  have nq : ‖(27/20 : ℂ) * pm x + 2 * ε / (zz (pm x) + ε)‖ / ‖1 + pm x‖ ≤ 2 * (27/20 * x.1 + 34 * y) := by
    rw [div_le_iff₀ (norm_pos_iff.2 n1)]
    have : 0 ≤ 27/20 * x.1 + 34 * y := by positivity
    nlinarith
  have v0 : 0 ≤ VV ε x.1 := by unfold VV; positivity
  have r0 : 0 ≤ x.1^(-(7/20):ℝ) := by positivity
  calc _ ≤ ‖HH ε (pm x)‖ * (2 * (27/20 * x.1 + 34 * y)) := by gcongr
    _ = 27/10 * (‖HH ε (pm x)‖ * x.1) + 68 * (‖HH ε (pm x)‖ * y) := by ring
    _ ≤ 27/10 * (13824 * x.1^(-(7/20):ℝ)) + 68 * (55296 * VV ε x.1) := by gcongr
    _ ≤ _ := by nlinarith
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

noncomputable def KK : ℝ := 2 * Real.pi * kq^2 / Real.sqrt (2 * kq)

lemma KK_pos : 0 < KK := by unfold KK; have := kq_pos; positivity

lemma wt_eq (s0 : ℝ) (x : ℝ × ℝ) : wt s0 x = KK * Real.sqrt x.1 * pc (x.2 - al s0) / ‖1 + pm x‖^3 := by
  unfold wt KK pc; rw [mul_div_assoc, mul_div_assoc]; field_simp

lemma wt_meas (s0 : ℝ) : Measurable (wt s0) := by
  have := pm_cont
  have h1 : Measurable pm := pm_cont.measurable
  unfold wt; fun_prop

lemma Rct_meas (s0 : ℝ) : MeasurableSet (Rct s0) := measurableSet_Ioo.prod measurableSet_Ioo

lemma wt_nonneg (s0 : ℝ) (x : ℝ × ℝ) : 0 ≤ wt s0 x := by
  have := KK_pos
  have : 0 ≤ pc (x.2 - al s0) := by unfold pc; positivity
  rw [wt_eq]; positivity

lemma zzm : Measurable zz := by unfold zz; fun_prop

noncomputable def Gm (f : Space 2 → ℂ) (s0 : ℝ) : ℂ → ℂ := (Metric.ball (ce s0) 1).indicator (Fg f)
lemma Gm_meas (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) : Measurable (Gm f s0) :=
  ind_meas measurableSet_ball fun z hz => (Fg_diff hf h (mem_ball_iff_norm.1 hz)).continuousAt.continuousWithinAt
lemma Gm_eq {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) : Gm f s0 (zz (pm x)) = Fg f (zz (pm x)) :=
  indicator_of_mem (mem_ball_iff_norm.2 (Zz_sub h ⟨pm x, ⟨x, hx, rfl⟩, rfl⟩).2) _

lemma TT_sub (s0 : ℝ) (h : lob s0) : TT s0 ⊆ (Ico (-Real.pi) (-Real.pi + 2*Real.pi)) ×ˢ {w : ℂ | ‖w‖^2 ≤ 7/8} :=
  fun q hq => ⟨hq.1, (lob_et h hq.2).2.2.1.le⟩

lemma L2TT : ∃ C : ℝ≥0, ∀ f, testFunction Om f → ∀ s0, lob s0 →
    ∫⁻ q in TT s0, ‖ft f (ph q)‖ₑ^2 ≤ C * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om) := by
  obtain ⟨C, hC⟩ := lower_meas (7/8) (by norm_num) (-Real.pi)
  refine ⟨C, fun f hf s0 h => ?_⟩
  refine (lintegral_mono_set (TT_sub s0 h)).trans ((hC _ ((ind_meas2 hf).enorm.pow_const 2)).trans ?_)
  gcongr with p
  by_cases hp : p ∈ closure Om <;> simp [ft, hp]

lemma L2R : ∃ C : ℝ≥0, ∀ f, testFunction Om f → ∀ s0, lob s0 →
    ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * ‖Gm f s0 (zz (pm x))‖ₑ^2 ≤ C * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om) := by
  obtain ⟨C, hC⟩ := L2TT
  refine ⟨C, fun f hf s0 h => ?_⟩
  rw [← push2 h ((Gm_meas hf h).enorm.pow_const 2)]
  refine le_trans ?_ ((N1 hf h).trans (hC f hf s0 h))
  refine lintegral_mono fun q => ?_
  by_cases h1 : zq q ∈ Zz s0
  · rw [indicator_of_mem h1]
    simp only [Gm]; rw [indicator_of_mem (mem_ball_iff_norm.2 (Zz_sub h h1).2)]
  · rw [indicator_of_notMem h1]; exact bot_le

lemma wt_int0 (s0 : ℝ) (h : lob s0) :
    ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ)) < ⊤ := by
  have hK := KK_pos
  have hpm : Measurable pc := by unfold pc; fun_prop
  have h1 : ∀ x ∈ Rct s0, ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ)) ≤
      ENNReal.ofReal (2 * KK * x.1^(-(19/20):ℝ)) * ENNReal.ofReal (pc (x.2 - al s0)) := by
    intro x hx
    obtain ⟨a, b, u, _, _, _, n1, _⟩ := geo h hx
    have hu := abs_le.1 u
    have p0 : 0 ≤ pc (x.2 - al s0) := by unfold pc; positivity
    rw [← ENNReal.ofReal_mul (wt_nonneg _ _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hu3 : 1/2 ≤ ‖1 + pm x‖^3 := by
      have : (9/10:ℝ)^3 ≤ ‖1 + pm x‖^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at this ⊢; linarith
    have e : x.1^(-(19/20):ℝ) = Real.sqrt x.1 * x.1^(-(29/20):ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add a]; norm_num
    rw [wt_eq, e]
    have q0 : 0 ≤ KK * Real.sqrt x.1 * pc (x.2 - al s0) := by positivity
    have : KK * Real.sqrt x.1 * pc (x.2 - al s0) / ‖1 + pm x‖^3 ≤ 2 * (KK * Real.sqrt x.1 * pc (x.2 - al s0)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ 2 * (KK * Real.sqrt x.1 * pc (x.2 - al s0)) * x.1^(-(29/20):ℝ) := by gcongr
      _ = _ := by ring
  refine (setLIntegral_mono' (Rct_meas s0) h1).trans_lt ?_
  have m1 : AEMeasurable (fun r : ℝ => ENNReal.ofReal (2 * KK * r^(-(19/20):ℝ))) (volume.restrict (Ioo 0 rr1)) := by fun_prop
  have m2 : AEMeasurable (fun θ : ℝ => ENNReal.ofReal (pc (θ - al s0))) (volume.restrict (Ioo (al s0 - Real.pi/2) (al s0 + Real.pi/2))) := by fun_prop
  unfold Rct
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul m1 m2]
  refine ENNReal.mul_lt_top ?_ ?_
  · have i1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := rr1) (r := -(19/20)) (by norm_num)).const_mul (2 * KK)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num [rr1])] at i1
    exact i1.lintegral_lt_top
  · exact (shift_int pc (al s0) pc_int).lintegral_lt_top

lemma wt_int : ∃ C : ℝ≥0, ∀ s0, lob s0 →
    ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ)) ≤ C := by
  have a := wt_int0 _ (Or.inl rfl : lob (1/2))
  have b := wt_int0 _ (Or.inr rfl : lob (3/4))
  refine ⟨(∫⁻ x in Rct (1/2), ENNReal.ofReal (wt (1/2) x) * ENNReal.ofReal (x.1^(-(29/20):ℝ))).toNNReal +
    (∫⁻ x in Rct (3/4), ENNReal.ofReal (wt (3/4) x) * ENNReal.ofReal (x.1^(-(29/20):ℝ))).toNNReal, fun s0 h => ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal a.ne, ENNReal.coe_toNNReal b.ne]
  rcases h with rfl | rfl
  · exact le_self_add
  · exact le_add_self

/-- Bochner form of the change of variables -/
lemma pushB {s0 : ℝ} (h : lob s0) {K : ℂ → ℂ} (hK : Measurable K) :
    ∫ q in TT s0, (Zz s0).indicator K (zq q) = ∫ x in Rct s0, (wt s0 x : ℂ) * K (zz (pm x)) := by
  have hm : Measurable fun x => zz (pm x) := zzm.comp pm_cont.measurable
  have e : ((volume.restrict (TT s0)).map zq).restrict (Zz s0) =
      ((volume.restrict (Rct s0)).withDensity (fun x => ENNReal.ofReal (wt s0 x))).map (fun x => zz (pm x)) := by
    ext B hB
    have := push2 h (G := B.indicator 1) (measurable_one.indicator hB)
    rw [Measure.restrict_apply hB, Measure.map_apply zq_cont.measurable (hB.inter (Zz_meas h)), Measure.map_apply hm hB,
      withDensity_apply _ (hm hB), ← lintegral_indicator_one (zq_cont.measurable (hB.inter (Zz_meas h))),
      ← lintegral_indicator (hm hB)]
    refine Eq.trans ?_ (this.trans ?_)
    · refine lintegral_congr fun q => ?_
      by_cases h1 : zq q ∈ Zz s0 <;> by_cases h2 : zq q ∈ B <;> simp [indicator, h1, h2]
    · refine lintegral_congr fun q => ?_
      by_cases h2 : zz (pm q) ∈ B <;> simp [indicator, h2]
  have e1 : ∫ q in TT s0, (Zz s0).indicator K (zq q) = ∫ z in Zz s0, K z ∂((volume.restrict (TT s0)).map zq) := by
    rw [← integral_indicator (Zz_meas h), integral_map zq_cont.measurable.aemeasurable (hK.indicator (Zz_meas h)).aestronglyMeasurable]
  rw [e1, e, integral_map hm.aemeasurable hK.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (wt_meas s0).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (wt_nonneg s0 x), Complex.real_smul]
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

noncomputable def NN (f : Space 2 → ℂ) : ℝ≥0∞ := (∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om))^(1/2:ℝ)
lemma NN_sq (f : Space 2 → ℂ) : NN f ^2 = ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om) := by
  unfold NN; rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

lemma le_of_sq {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

noncomputable def T2 (f : Space 2 → ℂ) (ε s0 : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (VV ε x.1) * ‖Gm f s0 (zz (pm x))‖ₑ)

lemma GG_meas (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) : Measurable fun x => ‖Gm f s0 (zz (pm x))‖ₑ :=
  ((Gm_meas hf h).comp (zzm.comp pm_cont.measurable)).enorm

/-- Cauchy–Schwarz for the regular error terms -/
lemma CSR : ∃ C : ℝ≥0, ∀ f, testFunction Om f → ∀ s0, lob s0 →
    ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ) ≤ C * NN f := by
  obtain ⟨C1, h1⟩ := L2R
  obtain ⟨C2, h2⟩ := wt_int
  refine ⟨C1 + C2, fun f hf s0 h => le_of_sq ?_⟩
  have mw := (wt_meas s0).ennreal_ofReal
  have hsq : ∀ x, (ENNReal.ofReal (Real.sqrt (wt s0 x)))^2 = ENNReal.ofReal (wt s0 x) := fun x => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (wt_nonneg _ _)]
  have ms : Measurable fun x => ENNReal.ofReal (Real.sqrt (wt s0 x)) := ((wt_meas s0).sqrt).ennreal_ofReal
  have c := cs2 (μ := volume.restrict (Rct s0)) (a := fun x => ENNReal.ofReal (Real.sqrt (wt s0 x)) * ‖Gm f s0 (zz (pm x))‖ₑ)
    (b := fun x => ENNReal.ofReal (Real.sqrt (wt s0 x)) * ENNReal.ofReal (x.1^(-(7/20):ℝ)))
    (ms.mul (GG_meas hf h)).aemeasurable (ms.mul (by fun_prop)).aemeasurable
  simp only [mul_pow, hsq] at c
  have e : ∀ x, ENNReal.ofReal (Real.sqrt (wt s0 x)) * ‖Gm f s0 (zz (pm x))‖ₑ * (ENNReal.ofReal (Real.sqrt (wt s0 x)) * ENNReal.ofReal (x.1^(-(7/20):ℝ)))
      = ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ) := by
    intro x; rw [← hsq]; ring
  simp only [e] at c
  refine c.trans ?_
  have b2 : ∫⁻ x in Rct s0, ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(7/20):ℝ))^2 ≤ C2 := by
    refine le_trans (setLIntegral_mono' (Rct_meas s0) fun x hx => ?_) (h2 s0 h)
    obtain ⟨a, b, _⟩ := geo h hx
    gcongr
    rw [← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast, ← Real.rpow_mul a.le]
    exact Real.rpow_le_rpow_of_exponent_ge a (by linarith) (by norm_num)
  rw [mul_pow, NN_sq]
  calc _ ≤ (C1 * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om)) * C2 := by gcongr; exact h1 f hf s0 h
    _ = ((C1 * C2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om) := by push_cast; ring
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      nlinarith [C1.coe_nonneg, C2.coe_nonneg, mul_nonneg C1.coe_nonneg C2.coe_nonneg]

lemma ee_meas (ε : ℝ) : Measurable (ee ε) := by unfold ee; fun_prop

/-- pointwise bounds for the two planar error terms -/
lemma Er_pt {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) {ε : ℝ} (hε : 0 < ε) :
    ‖Er (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2‖ₑ ≤ ENNReal.ofReal (10^9) *
      (ENNReal.ofReal (wt s0 x) * ((ENNReal.ofReal (x.1^(-(7/20):ℝ)) + ENNReal.ofReal (VV ε x.1)) * ‖Gm f s0 (zz (pm x))‖ₑ)) := by
  obtain ⟨a, b, u, _, _, _, n1, _⟩ := geo h hx
  obtain ⟨_, q⟩ := Q_bd h hx hε
  obtain ⟨b1, _⟩ := H_bd h hx hε
  have hu := abs_le.1 u
  have hc := (Rct_sub h hx).2.2.2.2
  have v0 : 0 ≤ VV ε x.1 := by unfold VV; positivity
  have r0 : 0 ≤ x.1^(-(7/20):ℝ) := by positivity
  have hw : Real.sqrt x.1 ≤ 10 * wt s0 x := by
    obtain ⟨k1, k2⟩ := kq_bd
    have hK : 1/4 ≤ KK := by
      unfold KK
      have s2 : Real.sqrt (2 * kq) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      have s3 : 0 < Real.sqrt (2 * kq) := Real.sqrt_pos.2 (by linarith)
      rw [le_div_iff₀ s3]
      have : 1/9 ≤ kq^2 := by nlinarith
      nlinarith [Real.pi_gt_three]
    have hp : 1 ≤ pc (x.2 - al s0) := by
      unfold pc
      exact (one_le_inv₀ (Real.sqrt_pos.2 hc)).2 (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.cos_le_one (x.2 - al s0)]⟩)
    have hu3 : ‖1 + pm x‖^3 ≤ 2 := by
      have : ‖1 + pm x‖^3 ≤ (11/10:ℝ)^3 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3
      norm_num at this ⊢; linarith
    have hu4 : 0 < ‖1 + pm x‖^3 := by have := norm_pos_iff.2 n1; positivity
    rw [wt_eq, ← mul_div_assoc, le_div_iff₀ hu4]
    have hs := Real.sqrt_nonneg x.1
    have : 1/4 * 1 ≤ KK * pc (x.2 - al s0) := mul_le_mul hK hp (by norm_num) KK_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hu3 hs, mul_le_mul_of_nonneg_left this hs]
  have main : ‖Er (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2‖ ≤ 10^9 * (wt s0 x * ((x.1^(-(7/20):ℝ) + VV ε x.1) * ‖Fg f (zz (pm x))‖)) := by
    unfold Er
    change ‖Complex.I * ez (-(6/5) * x.2) * (Real.sqrt x.1 : ℂ) * Fg f (zz (pm x)) *
      (2 * (1 - x.1/rr1 : ℝ) * conj ((27/20 : ℂ) * HH ε (pm x) + pm x * deriv (HH ε) (pm x)) - (x.1 / rr1 : ℝ) * conj (HH ε (pm x)))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_ez, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hr : ‖HH ε (pm x)‖ * x.1 ≤ 13824 * x.1^(-(7/20):ℝ) := by
      calc _ ≤ (13824 * x.1^(-(27/20):ℝ)) * x.1 := by gcongr
        _ = 13824 * (x.1^(-(27/20):ℝ) * x.1^(1:ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add a]; norm_num
    have hrr : x.1 / rr1 = 1000 * x.1 := by unfold rr1; ring
    have p1 : ‖(2 * (1 - x.1/rr1 : ℝ) * conj ((27/20 : ℂ) * HH ε (pm x) + pm x * deriv (HH ε) (pm x)) - (x.1 / rr1 : ℝ) * conj (HH ε (pm x)) : ℂ)‖
        ≤ 10^8 * (x.1^(-(7/20):ℝ) + VV ε x.1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hrr]
      have w1 : |1 - 1000 * x.1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have w2 : |1000 * x.1| = 1000 * x.1 := abs_of_pos (by linarith)
      have w3 : ‖(2:ℂ)‖ = 2 := by norm_num
      rw [w2, w3]
      calc _ ≤ 2 * 1 * (60000 * x.1^(-(7/20):ℝ) + 4000000 * VV ε x.1) + 1000 * (‖HH ε (pm x)‖ * x.1) := by
            have : 1000 * x.1 * ‖HH ε (pm x)‖ = 1000 * (‖HH ε (pm x)‖ * x.1) := by ring
            rw [this]; gcongr
        _ ≤ 2 * 1 * (60000 * x.1^(-(7/20):ℝ) + 4000000 * VV ε x.1) + 1000 * (13824 * x.1^(-(7/20):ℝ)) := by gcongr
        _ ≤ _ := by linarith
    have w0 := wt_nonneg s0 x
    calc _ ≤ (10 * wt s0 x) * ‖Fg f (zz (pm x))‖ * (10^8 * (x.1^(-(7/20):ℝ) + VV ε x.1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) p1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) w0) (norm_nonneg _))
      _ = _ := by ring
  rw [Gm_eq h hx, ← ENNReal.ofReal_add r0 v0, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (wt_nonneg _ _), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal main
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

noncomputable def Ph (ε s0 : ℝ) : ℂ → ℂ := (Zz s0).indicator (fun z => conj (ee ε z))
noncomputable def J0 (f : Space 2 → ℂ) (ε : ℝ) : ℂ := ∫ r in (0:ℝ)..rr1, Pn (HH ε) (fun m => Fg f (zz m)) rr1 r 0

lemma Ph_meas {s0 : ℝ} (h : lob s0) (ε : ℝ) : Measurable (Ph ε s0) :=
  (Complex.continuous_conj.measurable.comp (ee_meas ε)).indicator (Zz_meas h)

lemma Ph_bd {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖Ph ε s0 z‖ ≤ 864/ε^2 := by
  unfold Ph
  by_cases hz : z ∈ Zz s0
  · rw [indicator_of_mem hz, Complex.norm_conj]
    obtain ⟨m, ⟨x, hx, rfl⟩, rfl⟩ := hz
    exact (H_bd h hx hε).2
  · rw [indicator_of_notMem hz, norm_zero]; positivity

lemma cl_compact : IsCompact (closure Om) := Metric.isCompact_of_isClosed_isBounded isClosed_closure Om_bdd.closure

lemma ft_bd (hf : testFunction Om f) : ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖ft f p‖ ≤ M) ∧ ∀ p ∈ closure Om, ‖f p‖ ≤ M := by
  obtain ⟨M, hM⟩ := cl_compact.exists_bound_of_continuousOn hf.2
  refine ⟨|M|, abs_nonneg _, fun p => ?_, fun p hp => (hM p hp).trans (le_abs_self _)⟩
  by_cases hp : p ∈ closure Om
  · rw [ft, indicator_of_mem hp]; exact (hM p hp).trans (le_abs_self _)
  · rw [ft, indicator_of_notMem hp, norm_zero]; exact abs_nonneg _

lemma TT_t {s0 : ℝ} (h : lob s0) {q : ℝ × ℂ} (hq : q ∈ TT s0) : (‖q.2‖^2 - s0)^2 = 1 - ‖zq q - ce s0‖^2 := by
  have e := lob_et h hq.2
  unfold zq cw; rw [e.2.1, add_sub_cancel_left, norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Rw_sq (by linarith [e.2.2.1]), e.1]; ring

/-- quadratic error term -/
lemma errA : ∃ C : ℝ≥0, ∀ s0, lob s0 → ∀ ε, 0 < ε → ∀ f, testFunction Om f →
    ∫⁻ q in TT s0, ‖ft f (ph q)‖ₑ * (‖Ph ε s0 (zq q)‖ₑ * ENNReal.ofReal ((‖q.2‖^2 - s0)^2)) ≤ C * NN f := by
  obtain ⟨C1, h1⟩ := L2TT
  obtain ⟨C2, h2⟩ := wt_int
  refine ⟨C1 + 10^12 * C2, fun s0 h ε hε f hf => le_of_sq ?_⟩
  have hm : Measurable fun q : ℝ × ℂ => ‖Ph ε s0 (zq q)‖ₑ * ENNReal.ofReal ((‖q.2‖^2 - s0)^2) :=
    (((Ph_meas h ε).comp zq_cont.measurable).enorm).mul (by fun_prop)
  refine (cs2 (((ind_meas2 hf).comp ph_cont.measurable).enorm).aemeasurable hm.aemeasurable).trans ?_
  let G : ℂ → ℝ≥0∞ := fun z => (‖ee ε z‖ₑ * ENNReal.ofReal (1 - ‖z - ce s0‖^2))^2
  have hG : Measurable G := ((ee_meas ε).enorm.mul (by fun_prop)).pow_const 2
  have e1 : ∫⁻ q in TT s0, (‖Ph ε s0 (zq q)‖ₑ * ENNReal.ofReal ((‖q.2‖^2 - s0)^2))^2 = ∫⁻ q in TT s0, (Zz s0).indicator G (zq q) := by
    refine setLIntegral_congr_fun (TT_meas s0) fun q hq => ?_
    simp only [TT_t h hq, Ph]
    by_cases hz : zq q ∈ Zz s0
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      simp only [G]; rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  have e2 : ∫⁻ q in TT s0, (Zz s0).indicator G (zq q) ≤ ((10^12 * C2 : ℝ≥0) : ℝ≥0∞) := by
    rw [push2 h hG]
    calc _ ≤ ∫⁻ x in Rct s0, ENNReal.ofReal (10^12) * (ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ))) := by
          refine setLIntegral_mono' (Rct_meas s0) fun x hx => ?_
          obtain ⟨a, b, u, _, _, _, n1, _⟩ := geo h hx
          have hu := abs_le.1 u
          obtain ⟨b1, _⟩ := H_bd h hx hε
          have hc := (Rct_sub h hx).2.2.2.2
          have hD : 1 - ‖zz (pm x) - ce s0‖^2 ≤ 5 * x.1 := by
            rw [disc_id h a (by linarith), div_le_iff₀ (by have := norm_pos_iff.2 n1; positivity)]
            have k := kq_bd.2
            have k0 := kq_pos
            have c1 := Real.cos_le_one (x.2 - al s0)
            have k3 : kq * x.1 * Real.cos (x.2 - al s0) ≤ 2 * x.1 * 1 := by gcongr
            have k4 : 9/10 ≤ ‖1 + pm x‖^2 := by nlinarith
            have k5 : 5 * x.1 * (9/10) ≤ 5 * x.1 * ‖1 + pm x‖^2 := by gcongr
            linarith
          have hD0 : 0 ≤ 1 - ‖zz (pm x) - ce s0‖^2 := by
            have := Zz_sub h ⟨pm x, ⟨x, hx, rfl⟩, rfl⟩
            nlinarith [norm_nonneg (zz (pm x) - ce s0), this.2]
          have k1 : ‖HH ε (pm x)‖ * (1 - ‖zz (pm x) - ce s0‖^2) ≤ 10^5 * x.1^(-(7/20):ℝ) := by
            calc _ ≤ (13824 * x.1^(-(27/20):ℝ)) * (5 * x.1) := by gcongr
              _ = 69120 * (x.1^(-(27/20):ℝ) * x.1^(1:ℝ)) := by rw [Real.rpow_one]; ring
              _ = 69120 * x.1^(-(7/20):ℝ) := by rw [← Real.rpow_add a]; norm_num
              _ ≤ _ := by gcongr; norm_num
          have k2 : (‖HH ε (pm x)‖ * (1 - ‖zz (pm x) - ce s0‖^2))^2 ≤ 10^12 * x.1^(-(29/20):ℝ) := by
            calc _ ≤ (10^5 * x.1^(-(7/20):ℝ))^2 := by gcongr
              _ = 10^10 * x.1^(-(7/10):ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast (x.1^(-(7/20):ℝ)), ← Real.rpow_mul a.le]; norm_num
              _ ≤ 10^12 * x.1^(-(29/20):ℝ) := by
                have := Real.rpow_le_rpow_of_exponent_ge a (by linarith : x.1 ≤ 1) (by norm_num : (-(29/20):ℝ) ≤ -(7/10))
                have p : 0 ≤ x.1^(-(29/20):ℝ) := by positivity
                nlinarith
          rw [mul_left_comm]
          gcongr
          simp only [G]
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) hD0),
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal k2
      _ = ENNReal.ofReal (10^12) * ∫⁻ x in Rct s0, (ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (10^12) * C2 := by gcongr; exact h2 s0 h
      _ = _ := by push_cast; congr 1; norm_num
  rw [e1, mul_pow, NN_sq]
  calc _ ≤ (C1 * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om)) * ((10^12 * C2 : ℝ≥0) : ℝ≥0∞) := by gcongr; exact h1 f hf s0 h
    _ = ((C1 * (10^12 * C2) : ℝ≥0) : ℝ≥0∞) * ∫⁻ p, ‖f p‖ₑ^2 ∂(surface Om) := by push_cast; ring
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
      generalize 10^12 * C2 = D
      rw [← NNReal.coe_le_coe]; push_cast
      nlinarith [C1.coe_nonneg, D.coe_nonneg, mul_nonneg C1.coe_nonneg D.coe_nonneg]
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

/-- facts on a slightly larger sector, needed for the divergence identity -/
lemma big {s0 : ℝ} (h : lob s0) {r θ : ℝ} (h1 : 0 < r) (h2 : r < 1/500) (h3 : al s0 - Real.pi/2 < θ) (h4 : θ < al s0 + Real.pi/2) :
    ‖zz (r * ez θ) - ce s0‖ < 1 ∧ 1 + (r:ℂ) * ez θ ≠ 0 ∧ zz (r * ez θ) ≠ 0 := by
  have e := disc_id h (x := (r, θ)) h1 (by change r < 1; linarith)
  have hc : 0 < Real.cos (θ - al s0) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have n : ‖pm (r, θ)‖ = r := pm_norm (x := (r, θ)) h1
  have n1 : 1 + pm (r, θ) ≠ 0 := one_add_ne (by rw [n]; linarith)
  have hk := kq_pos
  have p : 0 < ‖1 + pm (r, θ)‖ := norm_pos_iff.2 n1
  have q : 0 < 2 * kq * r * Real.cos (θ - al s0) / ‖1 + pm (r, θ)‖^2 := by positivity
  change ‖zz (pm (r, θ)) - ce s0‖ < 1 ∧ 1 + pm (r, θ) ≠ 0 ∧ zz (pm (r, θ)) ≠ 0
  refine ⟨?_, n1, ?_⟩
  · have e' : 1 - ‖zz (pm (r, θ)) - ce s0‖^2 = 2 * kq * r * Real.cos (θ - al s0) / ‖1 + pm (r, θ)‖^2 := e
    nlinarith [norm_nonneg (zz (pm (r, θ)) - ce s0)]
  · unfold zz
    refine div_ne_zero (mul_ne_zero (by exact_mod_cast hk.ne') ?_) n1
    rw [← norm_pos_iff, n]; exact h1

lemma HH_an {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) : AnalyticOnNhd ℂ (HH ε) {m | ‖zz m - ce s0‖ < 1 ∧ ‖m‖ < 1 ∧ m ≠ 0} := by
  have hU : IsOpen {m : ℂ | ‖zz m - ce s0‖ < 1 ∧ ‖m‖ < 1 ∧ m ≠ 0} := by
    have hc : ContinuousOn (fun m => ‖zz m - ce s0‖) {m : ℂ | ‖m‖ < 1 ∧ m ≠ 0} := fun m hm =>
      (((zz_deriv (one_add_ne hm.1)).continuousAt.sub continuousAt_const).norm).continuousWithinAt
    have hO : IsOpen {m : ℂ | ‖m‖ < 1 ∧ m ≠ 0} := (isOpen_lt continuous_norm continuous_const).inter isOpen_ne
    have := hc.isOpen_inter_preimage hO (isOpen_Iio (a := (1:ℝ)))
    convert this using 1
    ext m; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨b, c⟩, a⟩
    · rintro ⟨⟨b, c⟩, a⟩; exact ⟨a, b, c⟩
  refine DifferentiableOn.analyticOnNhd (fun m hm => ?_) hU
  have n1 := one_add_ne hm.2.1
  have z0 : zz m ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast kq_pos.ne') hm.2.2) n1
  exact ((ee_deriv (good_of (s := s0) hm.1.le) z0 hε).comp m (zz_deriv n1)).differentiableAt.differentiableWithinAt

lemma planar_app (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) {t1 t2 : ℝ}
    (ht1 : al s0 - Real.pi/2 < t1) (ht : t1 ≤ t2) (ht2 : t2 < al s0 + Real.pi/2) :
    ‖(∫ r in (0:ℝ)..rr1, Pn (HH ε) (fun m => Fg f (zz m)) rr1 r t2) - ∫ r in (0:ℝ)..rr1, Pn (HH ε) (fun m => Fg f (zz m)) rr1 r t1‖ₑ ≤
      ∫⁻ r in Ioo 0 rr1, ∫⁻ θ in Ioo t1 t2, ‖Er (HH ε) (fun m => Fg f (zz m)) rr1 r θ‖ₑ := by
  obtain ⟨M, hM0, _, hM⟩ := ft_bd hf
  have mem : ∀ r θ : ℝ, 0 < r → r < 1/500 → al s0 - Real.pi/2 < θ → θ < al s0 + Real.pi/2 →
      (r:ℂ) * ez θ ∈ {m : ℂ | ‖zz m - ce s0‖ < 1 ∧ ‖m‖ < 1 ∧ m ≠ 0} := by
    intro r θ a b c d
    have n : ‖(r:ℂ) * ez θ‖ = r := pm_norm (x := (r, θ)) a
    exact ⟨(big h a b c d).1, by rw [n]; linarith, by rw [← norm_pos_iff, n]; exact a⟩
  have an := HH_an h hε
  refine planar (r2 := 1/500) (ta := al s0 - Real.pi/2) (tb := al s0 + Real.pi/2) (M := 288 * 3 / ε^2 + M) (by norm_num [rr1]) (by norm_num [rr1])
    (fun r θ a b c d => (an _ (mem r θ a b c d)).differentiableAt)
    (fun r θ a b c d => (an.deriv _ (mem r θ a b c d)).continuousAt)
    (fun r θ a b c d => ?_) (fun r θ a b c d => ⟨?_, ?_⟩) ht1 ht ht2
  · obtain ⟨b1, b2, _⟩ := big h a b c d
    exact (Fg_diff hf h b1).comp _ (zz_deriv b2).differentiableAt
  · obtain ⟨b1, b2, _⟩ := big h a b c d
    have e := ee_norm (good_of (s := s0) b1.le) hε
    have z2 : ‖zz (r * ez θ)‖ ≤ 2 := by
      have := norm_sub_norm_le (zz (r * ez θ)) (ce s0)
      rw [norm_ce] at this; linarith
    have p1 : ‖zz (r * ez θ)‖^(13/20:ℝ) ≤ 3 := by
      calc _ ≤ (2:ℝ)^(13/20:ℝ) := Real.rpow_le_rpow (norm_nonneg _) z2 (by norm_num)
        _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 3 := by rw [Real.rpow_one]; norm_num
    refine (e.trans ?_).trans (le_add_of_nonneg_right hM0)
    gcongr
    nlinarith [sq_nonneg ‖zz (r * ez θ)‖]
  · obtain ⟨b1, _⟩ := big h a b c d
    have hb : ‖Fg f (zz (r * ez θ))‖ ≤ M := by
      rw [Fg_eq hf h b1, Av_eq, norm_smul]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun β => f (em (zz (r * ez θ)) ((Real.sqrt s0 : ℝ) * ez β))) (fun β _ => hM _ (subset_closure (lob_circle h b1 β)))
      have hp := Real.pi_pos
      rw [sub_zero, abs_of_pos (by positivity)] at this
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact this.trans (le_of_eq (mul_comm _ _))
    exact hb.trans (le_add_of_nonneg_left (by positivity))
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

lemma wt_L1 {s0 : ℝ} (h : lob s0) : IntegrableOn (wt s0) (Rct s0) := by
  refine ⟨(wt_meas s0).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (setLIntegral_mono' (Rct_meas s0) fun x hx => ?_) (wt_int0 s0 h)
  obtain ⟨a, b, _⟩ := geo h hx
  rw [Real.enorm_eq_ofReal (wt_nonneg _ _)]
  refine le_mul_of_one_le_right' ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos a (by linarith) (by norm_num))

/-- the flat model integrand -/
noncomputable def Fl (f : Space 2 → ℂ) (ε s0 : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((pc (x.2 - al s0) * ((1 - x.1/rr1) * Real.sqrt x.1) : ℝ) : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x)))

lemma Fl_eq {s0 : ℝ} (h : lob s0) (ε : ℝ) {x : ℝ × ℝ} (hx : x ∈ Rct s0) :
    (pc (x.2 - al s0) : ℂ) * ez (6/5 * x.2) * Pn (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2 = Fl f ε s0 x := by
  unfold Fl Pn
  rw [Gm_eq h hx]
  change (pc (x.2 - al s0) : ℂ) * ez (6/5 * x.2) * (ez (-(6/5) * x.2) * (((1 - x.1/rr1) * Real.sqrt x.1 : ℝ) : ℂ) * (conj (HH ε (pm x)) * Fg f (zz (pm x)))) = _
  calc _ = (ez (6/5 * x.2) * ez (-(6/5) * x.2)) * ((pc (x.2 - al s0) : ℂ) * (((1 - x.1/rr1) * Real.sqrt x.1 : ℝ) : ℂ) * (conj (HH ε (pm x)) * Fg f (zz (pm x)))) := by ring
    _ = _ := by rw [ez_neg_mul]; push_cast; ring

lemma HH_meas (ε : ℝ) : Measurable fun x => HH ε (pm x) := (ee_meas ε).comp (zzm.comp pm_cont.measurable)

lemma Fl_meas (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) (ε : ℝ) : Measurable (Fl f ε s0) := by
  have h1 := HH_meas ε
  have h2 : Measurable fun x => Gm f s0 (zz (pm x)) := (Gm_meas hf h).comp (zzm.comp pm_cont.measurable)
  have hpm : Measurable pc := by unfold pc; fun_prop
  unfold Fl
  refine Measurable.mul (by fun_prop) ((Complex.continuous_conj.measurable.comp h1).mul h2)

/-- weight comparison -/
lemma wt_cmp {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) :
    |wt s0 x - KK * (pc (x.2 - al s0) * ((1 - x.1/rr1) * Real.sqrt x.1))| ≤ 2000 * x.1 * wt s0 x := by
  obtain ⟨a, b, u, _, _, _, n1, _⟩ := geo h hx
  have w0 := wt_nonneg s0 x
  have hu := abs_le.1 u
  set v := ‖1 + pm x‖ with hv
  have v0 : 0 < v := norm_pos_iff.2 n1
  have e : KK * Real.sqrt x.1 * pc (x.2 - al s0) = wt s0 x * v^3 := by
    rw [wt_eq, div_mul_cancel₀]; positivity
  have e2 : wt s0 x - KK * (pc (x.2 - al s0) * ((1 - x.1/rr1) * Real.sqrt x.1)) = wt s0 x * (1 - v^3 * (1 - 1000 * x.1)) := by
    have : x.1/rr1 = 1000 * x.1 := by unfold rr1; ring
    rw [this]
    linear_combination -(1 - 1000 * x.1) * e
  rw [e2, abs_mul, abs_of_nonneg w0, mul_comm]
  gcongr
  have l1 : (1 - x.1)^3 ≤ v^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have l2 : v^3 ≤ (1 + x.1)^3 := pow_le_pow_left₀ v0.le (by linarith) 3
  have l3 : 1 - 3 * x.1 ≤ (1 - x.1)^3 := by nlinarith [sq_nonneg x.1]
  have l4 : (1 + x.1)^3 ≤ 1 + 4 * x.1 := by nlinarith [sq_nonneg x.1, mul_pos a a]
  have l5 : v^3 ≤ 1 + 4 * x.1 := l2.trans l4
  have l6 : 1 - 3 * x.1 ≤ v^3 := l3.trans l1
  rw [abs_le]; constructor <;> nlinarith

/-- each lobe contributes the common singular coefficient times `Zi`, up to controlled errors -/
lemma flat_est : ∃ C : ℝ≥0, ∀ s0, lob s0 → ∀ ε, 0 < ε → ∀ f, testFunction Om f →
    ‖(∫ x in Rct s0, (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x)))) - (KK : ℂ) * ∫ x in Rct s0, Fl f ε s0 x‖ₑ ≤ C * NN f := by
  obtain ⟨CR, hR⟩ := CSR
  refine ⟨10^9 * CR, fun s0 h ε hε f hf => ?_⟩
  obtain ⟨M, hM0, _, hM⟩ := ft_bd hf
  have hG : ∀ x ∈ Rct s0, ‖Gm f s0 (zz (pm x))‖ ≤ M := by
    intro x hx
    have hz := (Zz_sub h ⟨pm x, ⟨x, hx, rfl⟩, rfl⟩).2
    rw [Gm_eq h hx, Fg_eq hf h hz, Av_eq, norm_smul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun β => f (em (zz (pm x)) ((Real.sqrt s0 : ℝ) * ez β))) (fun β _ => hM _ (subset_closure (lob_circle h hz β)))
    have hp := Real.pi_pos
    rw [sub_zero, abs_of_pos (by positivity)] at this
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact this.trans (le_of_eq (mul_comm _ _))
  have mG : Measurable fun x => Gm f s0 (zz (pm x)) := (Gm_meas hf h).comp (zzm.comp pm_cont.measurable)
  have mA : Measurable fun x => (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) :=
    (Complex.measurable_ofReal.comp (wt_meas s0)).mul ((Complex.continuous_conj.measurable.comp (HH_meas ε)).mul mG)
  have bA : ∀ x ∈ Rct s0, ‖(wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x)))‖ ≤ wt s0 x * (864/ε^2 * M) := by
    intro x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (H_bd h hx hε).2 (hG x hx) (norm_nonneg _) (by positivity)) (wt_nonneg _ _)
  have iA : IntegrableOn (fun x => (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x)))) (Rct s0) := by
    refine ((wt_L1 h).mul_const (864/ε^2 * M)).mono' mA.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (Rct_meas s0)] with x hx using bA x hx
  have dB : ∀ x ∈ Rct s0, ‖(wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) - (KK:ℂ) * Fl f ε s0 x‖ ≤
      2000 * x.1 * wt s0 x * (‖HH ε (pm x)‖ * ‖Gm f s0 (zz (pm x))‖) := by
    intro x hx
    have e : (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) - (KK:ℂ) * Fl f ε s0 x =
        ((wt s0 x - KK * (pc (x.2 - al s0) * ((1 - x.1/rr1) * Real.sqrt x.1)) : ℝ) : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) := by
      unfold Fl; push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (wt_cmp h hx) (by positivity)
  have iD : IntegrableOn (fun x => (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) - (KK:ℂ) * Fl f ε s0 x) (Rct s0) := by
    refine ((wt_L1 h).mul_const (2 * (864/ε^2 * M))).mono' (mA.sub ((Fl_meas hf h ε).const_mul _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (Rct_meas s0)] with x hx
    refine (dB x hx).trans ?_
    obtain ⟨a, b, _⟩ := geo h hx
    have := wt_nonneg s0 x
    calc _ ≤ 2 * wt s0 x * (864/ε^2 * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) this)
            (mul_le_mul (H_bd h hx hε).2 (hG x hx) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have iB : IntegrableOn (fun x => (KK:ℂ) * Fl f ε s0 x) (Rct s0) := by
    have := iA.sub iD
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  rw [← integral_const_mul, ← integral_sub iA iB]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc _ ≤ ∫⁻ x in Rct s0, ENNReal.ofReal (10^9) * (ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ)) := by
        refine setLIntegral_mono' (Rct_meas s0) fun x hx => ?_
        obtain ⟨a, b, _⟩ := geo h hx
        have w0 := wt_nonneg s0 x
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul w0, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        refine (dB x hx).trans ?_
        have hr : ‖HH ε (pm x)‖ * x.1 ≤ 13824 * x.1^(-(7/20):ℝ) := by
          calc _ ≤ (13824 * x.1^(-(27/20):ℝ)) * x.1 := mul_le_mul_of_nonneg_right (H_bd h hx hε).1 a.le
            _ = 13824 * (x.1^(-(27/20):ℝ) * x.1^(1:ℝ)) := by rw [Real.rpow_one]; ring
            _ = _ := by rw [← Real.rpow_add a]; norm_num
        have q : 0 ≤ wt s0 x * ‖Gm f s0 (zz (pm x))‖ := mul_nonneg w0 (norm_nonneg _)
        have p : 0 ≤ x.1^(-(7/20):ℝ) := by positivity
        calc _ = 2000 * (‖HH ε (pm x)‖ * x.1) * (wt s0 x * ‖Gm f s0 (zz (pm x))‖) := by ring
          _ ≤ (10^9 * x.1^(-(7/20):ℝ)) * (wt s0 x * ‖Gm f s0 (zz (pm x))‖) := mul_le_mul_of_nonneg_right (by linarith) q
          _ = _ := by ring
    _ = ENNReal.ofReal (10^9) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (10^9) * (CR * NN f) := by gcongr; exact hR f hf s0 h
    _ = _ := by rw [← mul_assoc]; push_cast; congr 2; norm_num
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

lemma ph0 (q : ℝ × ℂ) : (ph q) 0 = zq q := rfl
lemma ph1 (q : ℝ × ℂ) : (ph q) 1 = q.2 := rfl

lemma Rct_mem {s0 : ℝ} (h : lob s0) {x : ℝ × ℝ} (hx : x ∈ Rct s0) :
    ‖zz (pm x) - ce s0‖ < 1 ∧ pm x ∈ {m : ℂ | ‖zz m - ce s0‖ < 1 ∧ ‖m‖ < 1 ∧ m ≠ 0} := by
  obtain ⟨a, b, _, _, _, _, _, _⟩ := geo h hx
  have h1 := (Zz_sub h ⟨pm x, ⟨x, hx, rfl⟩, rfl⟩).2
  refine ⟨h1, h1, by rw [pm_norm a]; linarith, ?_⟩
  rw [← norm_pos_iff, pm_norm a]; exact a

lemma cont_HH {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ × ℝ => HH ε (x.1 * ez x.2)) (Rct s0) := fun x hx =>
  (ContinuousAt.comp (g := HH ε) (f := pm) (HH_an h hε _ (Rct_mem h hx).2).continuousAt pm_cont.continuousAt).continuousWithinAt

lemma cont_dHH {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ × ℝ => deriv (HH ε) (x.1 * ez x.2)) (Rct s0) := fun x hx =>
  (ContinuousAt.comp (g := deriv (HH ε)) (f := pm) ((HH_an h hε).deriv _ (Rct_mem h hx).2).continuousAt pm_cont.continuousAt).continuousWithinAt

lemma cont_G (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) :
    ContinuousOn (fun x : ℝ × ℝ => Fg f (zz (x.1 * ez x.2))) (Rct s0) := fun x hx => by
  have h1 : ContinuousAt (fun m => Fg f (zz m)) (pm x) :=
    ContinuousAt.comp (g := Fg f) (f := zz) (Fg_diff hf h (Rct_mem h hx).1).continuousAt (zz_deriv (geo h hx).2.2.2.2.2.2.1).continuousAt
  exact (ContinuousAt.comp (g := fun m => Fg f (zz m)) (f := pm) h1 pm_cont.continuousAt).continuousWithinAt

lemma cont_Pn (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ × ℝ => Pn (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2) (Rct s0) := by
  have h1 := cont_HH h hε
  have h2 := cont_G hf h
  have h3 := ez_cont
  unfold Pn
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (ContinuousOn.mul (Complex.continuous_conj.comp_continuousOn h1) h2)

lemma cont_Er (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ × ℝ => Er (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2) (Rct s0) := by
  have h1 := cont_HH h hε
  have h2 := cont_G hf h
  have h3 := ez_cont
  have h4 := cont_dHH h hε
  unfold Er
  refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) h2) (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (Complex.continuous_conj.comp_continuousOn ?_)
    exact (continuousOn_const.mul h1).add (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) h4)
  · exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (Complex.continuous_conj.comp_continuousOn h1)

lemma Fg_bd (hf : testFunction Om f) {M : ℝ} (hM : ∀ p ∈ closure Om, ‖f p‖ ≤ M) {s0 : ℝ} (h : lob s0) {z : ℂ}
    (hz : ‖z - ce s0‖ < 1) : ‖Fg f z‖ ≤ M := by
  rw [Fg_eq hf h hz, Av_eq, norm_smul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
    (f := fun β => f (em z ((Real.sqrt s0 : ℝ) * ez β))) (fun β _ => hM _ (subset_closure (lob_circle h hz β)))
  have hp := Real.pi_pos
  rw [sub_zero, abs_of_pos (by positivity)] at this
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact this.trans (le_of_eq (mul_comm _ _))

lemma Pn_bd (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ x ∈ Rct s0, ‖Pn (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2‖ ≤ B := by
  obtain ⟨M, hM0, _, hM⟩ := ft_bd hf
  refine ⟨1 * 1 * (864/ε^2 * M), fun x hx => ?_⟩
  obtain ⟨a, b, _⟩ := geo h hx
  have hrr : x.1 / rr1 = 1000 * x.1 := by unfold rr1; ring
  unfold Pn
  change ‖ez (-(6/5) * x.2) * (((1 - x.1/rr1) * Real.sqrt x.1 : ℝ) : ℂ) * (conj (HH ε (pm x)) * Fg f (zz (pm x)))‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_ez, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, hrr]
  have s1 : Real.sqrt x.1 ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s0' := Real.sqrt_nonneg x.1
  have w : |(1 - 1000 * x.1) * Real.sqrt x.1| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg s0', abs_of_nonneg (by linarith)]
    nlinarith
  gcongr
  · exact (H_bd h hx hε).2
  · exact Fg_bd hf hM h (Rct_mem h hx).1

lemma Er_int : ∃ C : ℝ≥0, ∀ s0, lob s0 → ∀ ε, 0 < ε → ∀ f, testFunction Om f →
    ∫⁻ x in Rct s0, ‖Er (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2‖ₑ ≤ C * (NN f + T2 f ε s0) := by
  obtain ⟨CR, hR⟩ := CSR
  refine ⟨10^9 * (CR + 1), fun s0 h ε hε f hf => ?_⟩
  have mw := (wt_meas s0).ennreal_ofReal
  have mG := GG_meas hf h
  have m1 : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ) :=
    mw.mul ((by fun_prop : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (x.1^(-(7/20):ℝ))).mul mG)
  calc _ ≤ ∫⁻ x in Rct s0, ENNReal.ofReal (10^9) * (ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ) +
        ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (VV ε x.1) * ‖Gm f s0 (zz (pm x))‖ₑ)) := by
        refine setLIntegral_mono' (Rct_meas s0) fun x hx => (Er_pt h hx hε).trans (le_of_eq ?_)
        ring
    _ = ENNReal.ofReal (10^9) * (_ + T2 f ε s0) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]; rfl
    _ ≤ ENNReal.ofReal (10^9) * (CR * NN f + T2 f ε s0) := by gcongr; exact hR f hf s0 h
    _ ≤ ENNReal.ofReal (10^9) * ((CR + 1) * (NN f + T2 f ε s0)) := by
        gcongr
        calc (CR:ℝ≥0∞) * NN f + T2 f ε s0 ≤ (CR * NN f + T2 f ε s0) + (NN f + CR * T2 f ε s0) := le_self_add
          _ = _ := by ring
    _ = _ := by rw [← mul_assoc]; push_cast; congr 2; norm_num

/-- the complete estimate on one lobe -/
lemma lobe_est : ∃ C : ℝ≥0, ∃ κ : ℝ, ∀ s0, lob s0 → ∀ ε, 0 < ε → ∀ f, testFunction Om f →
    MeasurableSet (ph '' TT s0) ∧ IntegrableOn (fun p => ft f p * Ph ε s0 (p 0)) (ph '' TT s0) (surface Om) ∧
    ‖(∫ p in ph '' TT s0, ft f p * Ph ε s0 (p 0) ∂(surface Om)) - (κ * KK : ℂ) * (Zi s0 * J0 f ε)‖ₑ ≤ C * (NN f + T2 f ε s0) := by
  obtain ⟨κ, hκ, hL⟩ := lobe_int
  obtain ⟨CA, hA⟩ := errA
  obtain ⟨CF, hF⟩ := flat_est
  obtain ⟨CE, hE⟩ := Er_int
  set Cp : ℝ≥0 := (∫⁻ u in Ioo (-(Real.pi/2)) (Real.pi/2), ‖pc u‖ₑ).toNNReal with hCp
  have hCp' : (∫⁻ u in Ioo (-(Real.pi/2)) (Real.pi/2), ‖pc u‖ₑ) = Cp := (ENNReal.coe_toNNReal pc_int.2.ne).symm
  refine ⟨‖200 * κ‖₊ * CA + ‖κ‖₊ * CF + ‖κ * KK‖₊ * (Cp * CE), κ, fun s0 h ε hε f hf => ?_⟩
  obtain ⟨hm, hL⟩ := hL s0 h
  obtain ⟨M, hM0, hM, hM'⟩ := ft_bd hf
  have mf : Measurable (ft f) := ind_meas2 hf
  have mP := Ph_meas h ε
  have m0 : Measurable fun p : Space 2 => p 0 := (by fun_prop : Continuous fun p : Space 2 => p 0).measurable
  have mg : Measurable fun p : Space 2 => ft f p * Ph ε s0 (p 0) := mf.mul (mP.comp m0)
  haveI : IsFiniteMeasure (volume.restrict (TT s0)) := ⟨by simpa using TT_fin h⟩
  have ig : IntegrableOn (fun q => ft f (ph q) * Ph ε s0 ((ph q) 0)) (TT s0) := by
    refine Integrable.of_bound (mg.comp ph_cont.measurable).aestronglyMeasurable (M * (864/ε^2)) (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul]; exact mul_le_mul (hM _) (Ph_bd h hε _) (norm_nonneg _) hM0
  obtain ⟨i1, i2⟩ := hL (fun p => ft f p * Ph ε s0 (p 0)) ig mg
  refine ⟨hm, i1, ?_⟩
  -- step 1
  have a1 : ‖(∫ p in ph '' TT s0, ft f p * Ph ε s0 (p 0) ∂(surface Om)) - κ * ∫ q in TT s0, ft f (ph q) * Ph ε s0 (zq q)‖ₑ ≤
      ‖200 * κ‖₊ * (CA * NN f) := by
    have k := ENNReal.ofReal_le_ofReal i2
    rw [ofReal_norm] at k
    refine k.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ ?_
    · rw [← Real.enorm_eq_ofReal (by positivity)]; rfl
    · refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans (le_trans (le_of_eq ?_) (hA s0 h ε hε f hf)))
      refine lintegral_congr fun q => ?_
      rw [enorm_mul, enorm_norm, enorm_mul, Real.enorm_eq_ofReal (sq_nonneg _), mul_assoc]; rfl
  -- step 2
  have a2 : ∫ q in TT s0, ft f (ph q) * Ph ε s0 (zq q) = ∫ x in Rct s0, (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x))) := by
    have d := D1 hf h mP _ (Ph_bd h hε) M hM
    have e : ∫ q in TT s0, ft f (ph q) * Ph ε s0 (zq q) = ∫ q in TT s0, Ph ε s0 (zq q) * ft f (ph q) :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
    have b := pushB h (K := fun z => conj (ee ε z) * Gm f s0 z)
      ((Complex.continuous_conj.measurable.comp (ee_meas ε)).mul (Gm_meas hf h))
    rw [e, d]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) b
    simp only [Ph]
    by_cases hz : zq q ∈ Zz s0
    · rw [indicator_of_mem hz, indicator_of_mem hz, Gm, indicator_of_mem (mem_ball_iff_norm.2 (Zz_sub h hz).2)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  have a3 := hF s0 h ε hε f hf
  -- step 3
  have a4 : ‖(∫ x in Rct s0, Fl f ε s0 x) - Zi s0 * J0 f ε‖ₑ ≤ Cp * (CE * (NN f + T2 f ε s0)) := by
    obtain ⟨B, hB⟩ := Pn_bd hf h hε
    have mt := main_term h B (cont_Pn hf h hε) hB (fun t1 t2 a b c => planar_app hf h hε a b c)
      ((cont_Er hf h hε).aemeasurable (Rct_meas s0)).enorm
    have e : ∫ x in Rct s0, Fl f ε s0 x = ∫ x in Rct s0, (pc (x.2 - al s0) : ℂ) * ez (6/5 * x.2) * Pn (HH ε) (fun m => Fg f (zz m)) rr1 x.1 x.2 :=
      setIntegral_congr_fun (Rct_meas s0) fun x hx => (Fl_eq h ε hx).symm
    rw [e]
    refine mt.trans ?_
    rw [hCp']
    gcongr
    exact hE s0 h ε hε f hf
  rw [a2] at a1
  set A := ∫ p in ph '' TT s0, ft f p * Ph ε s0 (p 0) ∂(surface Om)
  set W := ∫ x in Rct s0, (wt s0 x : ℂ) * (conj (HH ε (pm x)) * Gm f s0 (zz (pm x)))
  set L := ∫ x in Rct s0, Fl f ε s0 x
  have e : A - (κ * KK : ℂ) * (Zi s0 * J0 f ε) = (A - κ * W) + ((κ:ℂ) * (W - KK * L) + ((κ * KK : ℝ) : ℂ) * (L - Zi s0 * J0 f ε)) := by
    push_cast; ring
  rw [e]
  refine (enorm_add_le _ _).trans ((add_le_add le_rfl (enorm_add_le _ _)).trans ?_)
  rw [enorm_mul, enorm_mul]
  have n1 : ‖(κ:ℂ)‖ₑ = (‖κ‖₊ : ℝ≥0∞) := by rw [← ofReal_norm, Complex.norm_real, ofReal_norm]; rfl
  have n2 : ‖((κ * KK : ℝ):ℂ)‖ₑ = (‖κ * KK‖₊ : ℝ≥0∞) := by rw [← ofReal_norm, Complex.norm_real, ofReal_norm]; rfl
  rw [n1, n2]
  have t : NN f ≤ NN f + T2 f ε s0 := le_self_add
  calc _ ≤ (‖200 * κ‖₊ : ℝ≥0∞) * (CA * (NN f + T2 f ε s0)) + (‖κ‖₊ * (CF * (NN f + T2 f ε s0)) + ‖κ * KK‖₊ * (Cp * (CE * (NN f + T2 f ε s0)))) := by
        gcongr
        · exact a1.trans (by gcongr)
        · exact a3.trans (by gcongr)
    _ = _ := by push_cast; ring
end SK

namespace SK
open scoped ENNReal NNReal Topology
variable {f : Space 2 → ℂ}

lemma et_near {s : ℝ} (h : et s < 1/144) : ∃ s0, lob s0 ∧ |s - s0| < 1/12 := by
  have c0 := ch_nonneg s
  have c1 := ch_le s
  rcases le_total s (7/12) with h1 | h1
  · refine ⟨1/2, Or.inl rfl, ?_⟩
    rw [et_small h1] at h
    exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  · rcases le_total (2/3) s with h2 | h2
    · refine ⟨3/4, Or.inr rfl, ?_⟩
      rw [et_big h2] at h
      exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    · exfalso
      unfold et at h
      have a1 : 1/144 ≤ (s - 1/2)^2 := by nlinarith
      have a2 : 1/144 ≤ (s - 3/4)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - ch s), mul_le_mul_of_nonneg_left a2 c0]

lemma mem_Zz {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) (h0 : z ≠ 0) (hs : ‖z‖ < 1/5000) : z ∈ Zz s0 := by
  obtain ⟨k1, k2⟩ := kq_bd
  have hp := Real.pi_pos
  have hk0 : (kq:ℂ) ≠ 0 := by exact_mod_cast kq_pos.ne'
  have hd : 1/4 ≤ ‖(kq:ℂ) - z‖ := by
    have := norm_sub_norm_le (kq:ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos kq_pos] at this
    linarith
  have hd0 : (kq:ℂ) - z ≠ 0 := by rw [← norm_pos_iff]; linarith
  set m := z / (kq - z) with hm
  have m0 : m ≠ 0 := div_ne_zero h0 hd0
  have mn : ‖m‖ < 1/1000 := by
    rw [hm, norm_div, div_lt_iff₀ (by linarith)]; linarith
  have e1 : pm (‖m‖, m.arg) = m := Complex.norm_mul_exp_arg_mul_I m
  have e2 : zz m = z := by
    have : 1 + m = kq / (kq - z) := by rw [hm]; field_simp; ring
    unfold zz; rw [this, hm]; field_simp
  have mp : 0 < ‖m‖ := norm_pos_iff.2 m0
  refine ⟨m, ⟨(‖m‖, m.arg), ⟨⟨mp, mn⟩, ?_⟩, e1⟩, e2⟩
  have d := disc_id h (x := (‖m‖, m.arg)) mp (by change ‖m‖ < 1; linarith)
  rw [e1, e2] at d
  have hc : 0 < Real.cos (m.arg - al s0) := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 + m ≠ 0 := one_add_ne (by linarith)
    have h2 : 0 < ‖1 + m‖^2 := by have := norm_pos_iff.2 h1; positivity
    have h3 : 0 < 1 - ‖z - ce s0‖^2 := by nlinarith [norm_nonneg (z - ce s0)]
    rw [d] at h3
    have h4 := (div_pos_iff_of_pos_right h2).1 h3
    have h5 : 0 < 2 * kq * ‖m‖ := by have := kq_pos; positivity
    exact absurd h4 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h5.le hcon))
  have g1 := Complex.neg_pi_lt_arg m
  have g2 := Complex.arg_le_pi m
  change m.arg ∈ Ioo _ _
  constructor
  · by_contra hcon
    push Not at hcon
    have : Real.cos (-(m.arg - al s0)) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by
      rcases al_lob h with e | e <;> rw [e] <;> linarith)
    rw [Real.cos_neg] at this; linarith
  · by_contra hcon
    push Not at hcon
    have : Real.cos (m.arg - al s0) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by
      rcases al_lob h with e | e <;> rw [e] <;> linarith)
    linarith

lemma mem_img {s0 : ℝ} (h : lob s0) {p : Space 2} (hp : p ∈ frontier Om) (hs : |‖p 1‖^2 - s0| < 1/12) : p ∈ ph '' TT s0 := by
  have hr := frontier_eq hp
  have e := lob_et h hs
  unfold rh at hr
  have h74 : ‖p 1‖^2 < 7/4 := by linarith [e.2.2.1]
  have hR := Rw_pos h74
  have hR2 := Rw_sq h74
  have hn : ‖p 0 - cw (p 1)‖ = Rw (p 1) := by
    have : ‖p 0 - cw (p 1)‖^2 = Rw (p 1)^2 := by rw [hR2]; unfold cw; linarith
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  have hR0 : ((Rw (p 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hu : ‖(p 0 - cw (p 1)) / (Rw (p 1) : ℂ)‖ = 1 := by
    rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne']
  obtain ⟨θ, hθ, he⟩ := exists_ez hu
  have key : ∀ x, ez x = (p 0 - cw (p 1)) / (Rw (p 1) : ℂ) → ph (x, p 1) = p := by
    intro x hx
    ext i; fin_cases i
    · change cw (p 1) + (Rw (p 1) : ℂ) * ez x = p 0
      rw [hx]; field_simp; ring
    · rfl
  have hpi := Real.pi_pos
  rcases hθ.2.lt_or_eq with h1 | h1
  · exact ⟨(θ, p 1), ⟨⟨hθ.1, by change θ < _; linarith⟩, hs⟩, key θ he⟩
  · refine ⟨(-Real.pi, p 1), ⟨⟨le_refl _, by change -Real.pi < _; linarith⟩, hs⟩, key _ ?_⟩
    rw [← he, h1]; unfold ez
    rw [Complex.exp_pi_mul_I]; push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma img_s {s0 : ℝ} {p : Space 2} (hp : p ∈ ph '' TT s0) : |‖p 1‖^2 - s0| < 1/12 := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact hq.2

/-- the boundary torus/sphere fibre at the centre of a lobe is null -/
lemma null_mid : ∀ᵐ p ∂(surface Om), ∀ s0, lob s0 → p ∈ ph '' TT s0 → ‖p 1‖^2 ≠ s0 := by
  haveI := sigma_fin
  obtain ⟨κ, hκ, hL⟩ := lobe_int
  have main : ∀ s0, lob s0 → ∀ᵐ p ∂(surface Om), p ∈ ph '' TT s0 → ‖p 1‖^2 ≠ s0 := by
    intro s0 h
    obtain ⟨hm, hL⟩ := hL s0 h
    set S : Set (Space 2) := {p | ‖p 1‖^2 = s0} with hS
    have mS : MeasurableSet S := (isClosed_eq (by fun_prop) continuous_const).measurableSet
    let g : Space 2 → ℂ := S.indicator (fun _ => (1:ℂ))
    have mg : Measurable g := measurable_const.indicator mS
    have gz : (fun q => g (ph q)) =ᵐ[volume.restrict (TT s0)] 0 := by
      filter_upwards [TT_ne s0 h] with q hq
      change S.indicator (fun _ => (1:ℂ)) (ph q) = 0
      have hn : ph q ∉ S := fun h => hq h
      exact indicator_of_notMem hn (fun _ => (1:ℂ))
    obtain ⟨i1, i2⟩ := hL g ((integrable_zero _ _ _).congr gz.symm) mg
    have z1 : ∫ q in TT s0, g (ph q) = 0 := by rw [integral_congr_ae gz]; simp
    have z2 : ∫ q in TT s0, ‖g (ph q)‖ * (‖q.2‖^2 - s0)^2 = 0 := by
      have : (fun q => ‖g (ph q)‖ * (‖q.2‖^2 - s0)^2) =ᵐ[volume.restrict (TT s0)] 0 := by
        filter_upwards [gz] with q hq
        rw [hq]; simp
      rw [integral_congr_ae this]; simp
    rw [z1, z2, mul_zero, mul_zero, sub_zero] at i2
    have i3 : ∫ p in ph '' TT s0, g p ∂(surface Om) = 0 := norm_le_zero_iff.1 i2
    have i4 : (surface Om).real (S ∩ ph '' TT s0) = 0 := by
      have : ∫ p in ph '' TT s0, g p ∂(surface Om) = (((surface Om).real (S ∩ ph '' TT s0) : ℝ) : ℂ) := by
        have e := integral_indicator_const (μ := (surface Om).restrict (ph '' TT s0)) (1:ℂ) mS
        change ∫ p in ph '' TT s0, S.indicator (fun _ => (1:ℂ)) p ∂(surface Om) = _
        rw [e, measureReal_restrict_apply mS]; simp
      rw [this] at i3; exact_mod_cast i3
    have i5 : (surface Om) (S ∩ ph '' TT s0) = 0 := (measureReal_eq_zero_iff).1 i4
    have := compl_mem_ae_iff.2 i5
    filter_upwards [this] with p hp h1 h2
    exact hp ⟨h2, h1⟩
  filter_upwards [main _ (Or.inl rfl), main _ (Or.inr rfl)] with p h1 h2 s0 h
  rcases h with rfl | rfl
  · exact h1
  · exact h2

noncomputable def Rs (ε : ℝ) (p : Space 2) : ℂ :=
  conj (ee ε (p 0)) - ((ph '' TT (1/2)).indicator (fun p => Ph ε (1/2) (p 0)) p + (ph '' TT (3/4)).indicator (fun p => Ph ε (3/4) (p 0)) p)

lemma Ph_le (ε s0 : ℝ) (z : ℂ) : ‖Ph ε s0 z‖ ≤ ‖ee ε z‖ := by
  unfold Ph
  by_cases hz : z ∈ Zz s0
  · rw [indicator_of_mem hz, Complex.norm_conj]
  · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _

lemma Rs_bd : ∃ C : ℝ≥0, ∀ ε, 0 < ε → ∀ᵐ p ∂(surface Om), ‖Rs ε p‖ ≤ C := by
  refine ⟨3 * (288 * 3 * 5000^2), fun ε hε => ?_⟩
  have hfr : ∀ᵐ p ∂(surface Om), p ∈ frontier Om := ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hfr, null_mid] with p hp hn
  have hr := frontier_eq hp
  unfold rh at hr
  have hg := cl_good (frontier_subset_closure hp)
  have he0 := et_nonneg (‖p 1‖^2)
  have hle : ‖p 0 - ce (‖p 1‖^2)‖ ≤ 1 := by nlinarith [norm_nonneg (p 0 - ce (‖p 1‖^2))]
  have z2 : ‖p 0‖ ≤ 2 := by
    have := norm_sub_norm_le (p 0) (ce (‖p 1‖^2))
    rw [norm_ce] at this; linarith
  by_cases hs : ‖p 0‖ < 1/5000
  · suffices Rs ε p = 0 by rw [this, norm_zero]; positivity
    unfold Rs
    by_cases h0 : p 0 = 0
    · have e0 : ee ε (p 0) = 0 := by
        rw [h0]; unfold ee
        rw [Complex.zero_cpow (by rw [Ne, Complex.ofReal_eq_zero]; norm_num), zero_div]
      have P0 : ∀ s0, Ph ε s0 (p 0) = 0 := fun s0 => norm_le_zero_iff.1 ((Ph_le ε s0 (p 0)).trans (by rw [e0, norm_zero]))
      rw [e0]
      simp [indicator, P0]
    · have h1 : 1 - ‖p 0‖ ≤ ‖p 0 - ce (‖p 1‖^2)‖ := by
        have := norm_sub_norm_le (ce (‖p 1‖^2)) (p 0)
        rw [norm_ce, norm_sub_rev] at this; exact this
      have h2 : et (‖p 1‖^2) < 1/144 := by nlinarith [norm_nonneg (p 0)]
      obtain ⟨s0, h, hs0⟩ := et_near h2
      have hi := mem_img h hp hs0
      have hne := hn s0 h hi
      have e := lob_et h hs0
      have hz : ‖p 0 - ce s0‖ < 1 := by
        rw [e.1, e.2.1] at hr
        have : 0 < (‖p 1‖^2 - s0)^2 := by have := sub_ne_zero.2 hne; positivity
        nlinarith [norm_nonneg (p 0 - ce s0)]
      have hZ := mem_Zz h hz h0 hs
      have hP : Ph ε s0 (p 0) = conj (ee ε (p 0)) := indicator_of_mem hZ _
      have a := abs_lt.1 hs0
      rcases h with rfl | rfl
      · have n : p ∉ ph '' TT (3/4) := fun hc => by have := abs_lt.1 (img_s hc); linarith
        rw [indicator_of_mem hi, indicator_of_notMem n, hP]; ring
      · have n : p ∉ ph '' TT (1/2) := fun hc => by have := abs_lt.1 (img_s hc); linarith
        rw [indicator_of_mem hi, indicator_of_notMem n, hP]; ring
  · push Not at hs
    have hE : ‖ee ε (p 0)‖ ≤ 288 * 3 * 5000^2 := by
      refine (ee_norm hg hε).trans ?_
      have q : ‖p 0‖^(13/20:ℝ) ≤ 3 := by
        calc _ ≤ (2:ℝ)^(13/20:ℝ) := Real.rpow_le_rpow (norm_nonneg _) z2 (by norm_num)
          _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ 3 := by rw [Real.rpow_one]; norm_num
      have q2 : (1/5000:ℝ)^2 ≤ ‖p 0‖^2 := pow_le_pow_left₀ (by norm_num) hs 2
      have q3 : 0 < ‖p 0‖^2 + ε^2 := by positivity
      rw [div_le_iff₀ q3]
      nlinarith [sq_nonneg ε]
    have hI : ∀ s0, ‖(ph '' TT s0).indicator (fun p => Ph ε s0 (p 0)) p‖ ≤ 288 * 3 * 5000^2 := by
      intro s0
      by_cases hp : p ∈ ph '' TT s0
      · rw [indicator_of_mem hp]; exact (Ph_le _ _ _).trans hE
      · rw [indicator_of_notMem hp, norm_zero]; norm_num
    unfold Rs
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    have := (norm_add_le _ _).trans (add_le_add (hI (1/2)) (hI (3/4)))
    push_cast
    linarith

lemma L1L2 : ∃ C : ℝ≥0, ∀ f, testFunction Om f → ∫⁻ p, ‖ft f p‖ₑ ∂(surface Om) ≤ C * NN f := by
  haveI := sigma_fin
  refine ⟨1 + ((surface Om) univ).toNNReal, fun f hf => le_of_sq ?_⟩
  have c := cs2 (μ := surface Om) (a := fun p => ‖ft f p‖ₑ) (b := fun _ => 1) (ind_meas2 hf).enorm.aemeasurable aemeasurable_const
  simp only [mul_one, one_pow, lintegral_const, one_mul] at c
  refine c.trans ?_
  have hN : ∫⁻ p, ‖ft f p‖ₑ^2 ∂(surface Om) ≤ NN f^2 := by
    rw [NN_sq]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ closure Om <;> simp [ft, hp]
  have hU : (surface Om) univ = (((surface Om) univ).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  have hu : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ((1 + u : ℝ≥0) : ℝ≥0∞)^2 := fun u => by
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    nlinarith [u.coe_nonneg]
  rw [mul_pow, mul_comm]
  exact mul_le_mul' (hU.le.trans (hu _)) hN

/-- the global estimate: the singular terms of the two lobes cancel -/
lemma ME : ∃ C : ℝ≥0, ∀ ε, 0 < ε → ∀ f, testFunction Om f →
    ‖∫ p, f p * conj (ee ε (p 0)) ∂(surface Om)‖ₑ ≤ C * (NN f + T2 f ε (1/2) + T2 f ε (3/4)) := by
  haveI := sigma_fin
  obtain ⟨C1, κ, h1⟩ := lobe_est
  obtain ⟨CR, hR⟩ := Rs_bd
  obtain ⟨CL, hL⟩ := L1L2
  refine ⟨C1 + C1 + CR * CL, fun ε hε f hf => ?_⟩
  obtain ⟨mA, iA, eA⟩ := h1 _ (Or.inl rfl) ε hε f hf
  obtain ⟨mB, iB, eB⟩ := h1 _ (Or.inr rfl) ε hε f hf
  have mf : Measurable (ft f) := ind_meas2 hf
  have m0 : Measurable fun p : Space 2 => p 0 := (by fun_prop : Continuous fun p : Space 2 => p 0).measurable
  have mR : Measurable (Rs ε) := by
    unfold Rs
    exact (Complex.continuous_conj.measurable.comp ((ee_meas ε).comp m0)).sub
      ((((Ph_meas (Or.inl rfl) ε).comp m0).indicator mA).add (((Ph_meas (Or.inr rfl) ε).comp m0).indicator mB))
  obtain ⟨M, hM0, hM, _⟩ := ft_bd hf
  have iR : Integrable (fun p => ft f p * Rs ε p) (surface Om) := by
    refine Integrable.of_bound (mf.mul mR).aestronglyMeasurable (M * CR) ?_
    filter_upwards [hR ε hε] with p hp
    rw [norm_mul]; exact mul_le_mul (hM _) hp (norm_nonneg _) hM0
  have hfr : ∀ᵐ p ∂(surface Om), p ∈ frontier Om := ae_restrict_mem isClosed_frontier.measurableSet
  have e1 : ∫ p, f p * conj (ee ε (p 0)) ∂(surface Om) =
      (∫ p in ph '' TT (1/2), ft f p * Ph ε (1/2) (p 0) ∂(surface Om)) + (∫ p in ph '' TT (3/4), ft f p * Ph ε (3/4) (p 0) ∂(surface Om))
        + ∫ p, ft f p * Rs ε p ∂(surface Om) := by
    have k := integral_add ((iA.integrable_indicator mA).add (iB.integrable_indicator mB)) iR
    simp only [Pi.add_apply] at k
    rw [← integral_indicator mA, ← integral_indicator mB, ← integral_add (iA.integrable_indicator mA) (iB.integrable_indicator mB), ← k]
    refine integral_congr_ae ?_
    filter_upwards [hfr] with p hp
    have : ft f p = f p := indicator_of_mem (frontier_subset_closure hp) _
    simp only [indicator_mul_right, Rs, this]
    ring
  have z := Zi_sum
  have eR : ‖∫ p, ft f p * Rs ε p ∂(surface Om)‖ₑ ≤ CR * (CL * NN f) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc _ ≤ ∫⁻ p, CR * ‖ft f p‖ₑ ∂(surface Om) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hR ε hε] with p hp
          rw [enorm_mul, mul_comm]
          gcongr
          rw [enorm_eq_nnnorm]; exact_mod_cast hp
      _ = CR * ∫⁻ p, ‖ft f p‖ₑ ∂(surface Om) := lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ _ := by gcongr; exact hL f hf
  set A := ∫ p in ph '' TT (1/2), ft f p * Ph ε (1/2) (p 0) ∂(surface Om)
  set B := ∫ p in ph '' TT (3/4), ft f p * Ph ε (3/4) (p 0) ∂(surface Om)
  set R := ∫ p, ft f p * Rs ε p ∂(surface Om)
  have e2 : A + B + R = ((A - (κ * KK : ℂ) * (Zi (1/2) * J0 f ε)) + (B - (κ * KK : ℂ) * (Zi (3/4) * J0 f ε))) + R := by
    linear_combination (κ * KK : ℂ) * J0 f ε * z
  rw [e1, e2]
  refine (enorm_add_le _ _).trans ((add_le_add (enorm_add_le _ _) le_rfl).trans ?_)
  set S := NN f + T2 f ε (1/2) + T2 f ε (3/4) with hS
  have t1 : NN f + T2 f ε (1/2) ≤ S := le_self_add
  have t2 : NN f + T2 f ε (3/4) ≤ S := by rw [hS]; gcongr; exact le_self_add
  have t3 : NN f ≤ S := le_self_add.trans t1
  calc _ ≤ C1 * S + C1 * S + CR * (CL * S) := by
        gcongr
        · exact eA.trans (by gcongr)
        · exact eB.trans (by gcongr)
        · exact eR.trans (by gcongr)
    _ = _ := by push_cast; ring
end SK

namespace SK
open scoped ENNReal NNReal Topology InnerProductSpace
variable {f : Space 2 → ℂ}

noncomputable abbrev HL := Lp ℂ 2 (surface Om)

lemma test_mul {f g : Space 2 → ℂ} (hf : testFunction Om f) (hg : testFunction Om g) : testFunction Om (fun p => f p * g p) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
lemma test_sub {f g : Space 2 → ℂ} (hf : testFunction Om f) (hg : testFunction Om g) : testFunction Om (fun p => f p - g p) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma ae_ft (f : Space 2 → ℂ) : ft f =ᵐ[surface Om] f := by
  have hfr : ∀ᵐ p ∂(surface Om), p ∈ frontier Om := ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hfr] with p hp using indicator_of_mem (frontier_subset_closure hp) _

lemma memT (hf : testFunction Om f) : MemLp f 2 (surface Om) := by
  haveI := sigma_fin
  obtain ⟨M, _, hM, _⟩ := ft_bd hf
  exact (memLp_congr_ae (ae_ft f)).1 (MemLp.of_bound (ind_meas2 hf).aestronglyMeasurable M (Filter.Eventually.of_forall hM))

lemma NN_toLp (hf : MemLp f 2 (surface Om)) : ‖hf.toLp f‖ₑ = NN f := by
  rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  unfold NN
  simp

lemma inn (a b : HL) : ⟪a, b⟫_ℂ = ∫ x, b x * conj (a x) ∂(surface Om) := by
  rw [L2.inner_def]; rfl

lemma inn_toLp (a : HL) (hf : MemLp f 2 (surface Om)) : ⟪a, hf.toLp f⟫_ℂ = ∫ x, f x * conj (a x) ∂(surface Om) := by
  rw [inn]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma en_cancel {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {C : ℝ≥0} {X Y : ℝ≥0∞}
    (h : ENNReal.ofReal a * X ≤ ENNReal.ofReal b * (C * Y)) : X ≤ ENNReal.ofReal (b * C / a) * Y := by
  have e : X = ENNReal.ofReal (1/a) * (ENNReal.ofReal a * X) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel ha.ne', ENNReal.ofReal_one, one_mul]
  rw [e]
  calc _ ≤ ENNReal.ofReal (1/a) * (ENNReal.ofReal b * (C * Y)) := by gcongr
    _ = (ENNReal.ofReal (1/a) * ENNReal.ofReal b * ENNReal.ofReal (C:ℝ)) * Y := by rw [ENNReal.ofReal_coe_nnreal]; ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring

lemma sq_cancel {K : ℝ} (hK : 0 ≤ K) {X Y : ℝ≥0∞} (h : X^2 ≤ ENNReal.ofReal (K^2) * Y^2) : X ≤ ENNReal.ofReal K * Y := by
  refine le_of_sq (h.trans (le_of_eq ?_))
  rw [mul_pow, ENNReal.ofReal_pow hK]

lemma sq_test (hf : testFunction Om f) : ∫⁻ p, ‖f p * f p‖ₑ ∂(surface Om) = NN f^2 := by
  rw [NN_sq]
  refine lintegral_congr fun p => ?_
  rw [enorm_mul, sq]

/-- point evaluation inside a lobe, with the sharp loss in the distance to the boundary -/
lemma PE_lob : ∃ C : ℝ, 0 < C ∧ ∀ s0, lob s0 → ∀ z : ℂ, ∀ d : ℝ, 0 < d → ‖z - ce s0‖ ≤ 1 - d → ∀ f, testFunction Om f → ∀ β : ℝ,
    ‖f (em z ((Real.sqrt s0 : ℝ) * ez β))‖ₑ ≤ ENNReal.ofReal (C / d) * NN f := by
  obtain ⟨C, hC⟩ := PE (7/8) (by norm_num)
  refine ⟨80 * (1 + C), by positivity, fun s0 h z d hd hz f hf β => sq_cancel (by positivity) ?_⟩
  have d1 : d ≤ 1 := by have := norm_nonneg (z - ce s0); linarith
  have hs0 : 0 < s0 ∧ s0 ≤ 3/4 := by rcases h with rfl | rfl <;> norm_num
  have sq0 : Real.sqrt s0 ^ 2 = s0 := Real.sq_sqrt hs0.1.le
  have sq1 : Real.sqrt s0 ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have sq2 := Real.sqrt_nonneg s0
  have sd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have sd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have sd1 : Real.sqrt d ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hw0 : ‖((Real.sqrt s0 : ℝ) : ℂ) * ez β‖ = Real.sqrt s0 := by
    rw [norm_mul, norm_ez, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg sq2]
  have key := hC (fun p => f p * f p) (test_mul hf hf) z ((Real.sqrt s0 : ℝ) * ez β) (Real.sqrt d / 40) (d/2) (by positivity) (by positivity) (by
    intro w hw
    have hw' : |‖w‖ - Real.sqrt s0| < Real.sqrt d / 40 := by
      rw [← hw0]
      exact (abs_norm_sub_norm_le _ _).trans_lt (mem_ball_iff_norm.1 hw)
    obtain ⟨u1, u2⟩ := abs_lt.1 hw'
    have hs : |‖w‖^2 - s0| ≤ 3 * (Real.sqrt d / 40) := by
      have e : ‖w‖^2 - s0 = (‖w‖ - Real.sqrt s0) * (‖w‖ + Real.sqrt s0) := by linear_combination sq0
      rw [e, abs_mul, mul_comm (3:ℝ)]
      have : |‖w‖ + Real.sqrt s0| ≤ 3 := by rw [abs_of_nonneg (by positivity)]; linarith
      gcongr
    have hs' : |‖w‖^2 - s0| < 1/12 := by linarith
    have e := lob_et h hs'
    refine ⟨e.2.2.1.le, ?_⟩
    have hx : (‖w‖^2 - s0)^2 ≤ d/2 := by
      rw [← sq_abs]
      calc |‖w‖^2 - s0|^2 ≤ (3 * (Real.sqrt d / 40))^2 := by gcongr
        _ = 9 * d / 1600 := by rw [mul_pow, div_pow, sd]; ring
        _ ≤ _ := by linarith
    have hR : 1 - d/2 ≤ Rw w := by
      unfold Rw
      apply Real.le_sqrt_of_sq_le
      rw [e.1]; nlinarith
    unfold cw; rw [e.2.1]; linarith)
  rw [sq_test hf, enorm_mul, ← sq] at key
  refine (en_cancel (by positivity) (by positivity) key).trans ?_
  gcongr
  rw [div_pow, sd]
  have hp := Real.pi_gt_three
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hC0 := C.coe_nonneg
  have e : 2 / (d/2) * (C:ℝ) * d^2 = 4 * C * d := by field_simp; ring
  rw [e]
  have : 4 * (C:ℝ) ≤ (80 * (1 + C))^2 * (Real.pi / 40^2) := by
    have h1 : (C:ℝ) ≤ (1+C)^2 := by nlinarith
    have h2 : (80 * (1 + (C:ℝ)))^2 * (Real.pi / 40^2) = 4 * ((1+C)^2 * Real.pi) := by ring
    rw [h2]; nlinarith [sq_nonneg (1 + (C:ℝ))]
  calc 4 * (C:ℝ) * d ≤ ((80 * (1 + C))^2 * (Real.pi / 40^2)) * d := by gcongr
    _ = _ := by ring

lemma PE_all {p : Space 2} (hp : p ∈ Om) : ∃ K : ℝ≥0, ∀ f, testFunction Om f → ‖f p‖ₑ ≤ K * NN f := by
  have hpe : p = em (p 0) (p 1) := by ext i; fin_cases i <;> rfl
  have hp' := hp
  rw [hpe] at hp'
  obtain ⟨h1, h2⟩ := em_mem' hp'
  set z0 := p 0
  set w0 := p 1
  obtain ⟨C, hC⟩ := PE ((‖w0‖^2 + 7/4)/2) (by linarith)
  set b := (Rw w0 - ‖z0 - cw w0‖)/2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have c1 := cw_cont
  have c2 := Rw_cont
  have ev : ∀ᶠ w in 𝓝 w0, ‖w‖^2 < (‖w0‖^2 + 7/4)/2 ∧ ‖z0 - cw w‖ < Rw w - b := by
    refine Filter.Eventually.and ?_ ?_
    · exact (by fun_prop : Continuous fun w : ℂ => ‖w‖^2).continuousAt.eventually_lt continuousAt_const (by linarith)
    · exact (by fun_prop : Continuous fun w : ℂ => ‖z0 - cw w‖).continuousAt.eventually_lt
        (by fun_prop : Continuous fun w : ℂ => Rw w - b).continuousAt (by rw [hb]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set K : ℝ := 2/b * C / (Real.pi * δ^2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(Real.sqrt K).toNNReal, fun f hf => ?_⟩
  have key := hC (fun p => f p * f p) (test_mul hf hf) z0 w0 δ b hδ hb0 (fun w hw => ⟨(hball w hw).1.le, (hball w hw).2.le⟩)
  rw [sq_test hf, enorm_mul, ← sq, ← hpe] at key
  refine sq_cancel (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt hK0]
  exact en_cancel (by positivity) (by positivity) key

/-- existence of the evaluation vectors (Riesz representation) -/
lemma riesz {p : Space 2} (hp : p ∈ Om) : ∃ k : HL, evaluatesAt Om p k := by
  obtain ⟨K, hK⟩ := PE_all hp
  let V : Submodule ℂ HL :=
    { carrier := {v | ∃ f : Space 2 → ℂ, testFunction Om f ∧ ∃ hf : MemLp f 2 (surface Om), v = hf.toLp f}
      add_mem' := by
        rintro a b ⟨f, hf, mf, rfl⟩ ⟨g, hg, mg, rfl⟩
        exact ⟨f + g, ⟨hf.1.add hg.1, hf.2.add hg.2⟩, mf.add mg, (MemLp.toLp_add mf mg).symm⟩
      zero_mem' := ⟨0, ⟨differentiableOn_const 0, continuousOn_const⟩, MemLp.zero, (MemLp.toLp_zero _).symm⟩
      smul_mem' := by
        rintro c a ⟨f, hf, mf, rfl⟩
        exact ⟨c • f, ⟨hf.1.const_smul c, hf.2.const_smul c⟩, mf.const_smul c, (MemLp.toLp_const_smul c mf).symm⟩ }
  have hV : ∀ v : V, ∃ f : Space 2 → ℂ, testFunction Om f ∧ ∃ hf : MemLp f 2 (surface Om), (v : HL) = hf.toLp f := fun v => v.2
  choose F hF hm hv using hV
  have uniq : ∀ (f g : Space 2 → ℂ) (hf : testFunction Om f) (hg : testFunction Om g), (memT hf).toLp f = (memT hg).toLp g → f p = g p := by
    intro f g hf hg h
    have h1 := hK _ (test_sub hf hg)
    have h2 : NN (fun p => f p - g p) = 0 := by
      rw [← NN_toLp (memT (test_sub hf hg))]
      have : (memT (test_sub hf hg)).toLp (fun p => f p - g p) = (memT hf).toLp f - (memT hg).toLp g := MemLp.toLp_sub (memT hf) (memT hg)
      rw [this, h, sub_self, enorm_zero]
    rw [h2, mul_zero] at h1
    exact sub_eq_zero.1 (enorm_eq_zero.1 (le_antisymm h1 bot_le))
  let φ : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => F v p
      map_add' := fun a b => by
        refine uniq (F (a+b)) (F a + F b) (hF _) ⟨(hF a).1.add (hF b).1, (hF a).2.add (hF b).2⟩ ?_
        rw [← hv (a+b)]
        rw [Submodule.coe_add]
        rw [hv a, hv b]
        exact (MemLp.toLp_add _ _).symm
      map_smul' := fun c a => by
        refine uniq (F (c • a)) (c • F a) (hF _) ⟨(hF a).1.const_smul c, (hF a).2.const_smul c⟩ ?_
        rw [← hv (c • a)]
        rw [Submodule.coe_smul]
        rw [hv a]
        exact (MemLp.toLp_const_smul c _).symm }
  have hφ : ∀ v : V, ‖φ v‖ ≤ K * ‖v‖ := by
    intro v
    have h1 := hK _ (hF v)
    rw [← NN_toLp (hm v), ← hv v] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) h1
    rw [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h2
    exact h2
  obtain ⟨ψ, hψ, _⟩ := exists_extension_norm_eq V (φ.mkContinuous K hφ)
  set k0 : HL := (InnerProductSpace.toDual ℂ HL).symm ψ with hk0
  have hVc : (V.topologicalClosure : Set HL) = hardy Om := V.topologicalClosure_coe
  haveI : CompleteSpace V.topologicalClosure := V.isClosed_topologicalClosure.completeSpace_coe
  refine ⟨(V.topologicalClosure.orthogonalProjection k0 : HL), ?_, fun f hf => ?_⟩
  · rw [← hVc]; exact Subtype.coe_prop _
  · rw [← inn_toLp _ (memT hf)]
    have hfV : (memT hf).toLp f ∈ V := ⟨f, hf, memT hf, rfl⟩
    have e1 : ⟪(V.topologicalClosure.orthogonalProjection k0 : HL), (memT hf).toLp f⟫_ℂ = ⟪k0, (memT hf).toLp f⟫_ℂ := by
      have := V.topologicalClosure.inner_orthogonalProjection_eq_of_mem_right ⟨_, V.le_topologicalClosure hfV⟩ k0
      exact this
    rw [e1, hk0, InnerProductSpace.toDual_symm_apply]
    have e2 := hψ ⟨_, hfV⟩
    rw [e2]
    change F ⟨_, hfV⟩ p = f p
    refine uniq _ _ (hF _) hf ?_
    rw [← hv]

lemma ev_inn {p : Space 2} {k : HL} (hk : evaluatesAt Om p k) (hf : testFunction Om f) (mf : MemLp f 2 (surface Om)) : ⟪k, mf.toLp f⟫_ℂ = f p := by
  rw [inn_toLp]; exact hk.2 f hf

lemma norm_k {p : Space 2} {k : HL} (hk : evaluatesAt Om p k) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f, testFunction Om f → ‖f p‖ₑ ≤ ENNReal.ofReal K * NN f) : ‖k‖ ≤ K := by
  have hc : IsClosed {v : HL | ‖⟪k, v⟫_ℂ‖ ≤ K * ‖v‖} := isClosed_le (by fun_prop) (by fun_prop)
  have hsub : hardy Om ⊆ {v : HL | ‖⟪k, v⟫_ℂ‖ ≤ K * ‖v‖} := by
    refine closure_minimal ?_ hc
    rintro v ⟨f, hf, mf, rfl⟩
    change ‖⟪k, mf.toLp f⟫_ℂ‖ ≤ K * ‖mf.toLp f‖
    rw [ev_inn hk hf]
    have h1 := h f hf
    rw [← NN_toLp mf] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) h1
    rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm, ENNReal.toReal_ofReal hK] at h2
  have h3 : ‖⟪k, k⟫_ℂ‖ ≤ K * ‖k‖ := hsub hk.1
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h3
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h3
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg k]
end SK

namespace SK
open scoped ENNReal NNReal Topology InnerProductSpace
open Filter
variable {f : Space 2 → ℂ}

lemma Fg_bd2 (hf : testFunction Om f) {M : ℝ} {s0 : ℝ} (h : lob s0) {z : ℂ}
    (hz : ‖z - ce s0‖ < 1) (hM : ∀ β : ℝ, ‖f (em z ((Real.sqrt s0 : ℝ) * ez β))‖ ≤ M) : ‖Fg f z‖ ≤ M := by
  rw [Fg_eq hf h hz, Av_eq, norm_smul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
    (f := fun β => f (em z ((Real.sqrt s0 : ℝ) * ez β))) (fun β _ => hM β)
  have hp := Real.pi_pos
  rw [sub_zero, abs_of_pos (by positivity)] at this
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact this.trans (le_of_eq (mul_comm _ _))

lemma circ_cont (hf : testFunction Om f) {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) :
    Continuous fun β : ℝ => f (em z ((Real.sqrt s0 : ℝ) * ez β)) := by
  have hez := ez_cont
  have hg : Continuous fun β : ℝ => em z ((Real.sqrt s0 : ℝ) * ez β) :=
    em_cont.comp (f := fun β : ℝ => (z, ((Real.sqrt s0 : ℝ) : ℂ) * ez β)) (by fun_prop)
  exact hf.2.comp_continuous hg fun β => subset_closure (lob_circle h hz β)

lemma Fg_sub {g : Space 2 → ℂ} (hf : testFunction Om f) (hg : testFunction Om g) {s0 : ℝ} (h : lob s0) {z : ℂ} (hz : ‖z - ce s0‖ < 1) :
    Fg (fun p => f p - g p) z = Fg f z - Fg g z := by
  rw [Fg_eq (test_sub hf hg) h hz, Fg_eq hf h hz, Fg_eq hg h hz, Av_eq, Av_eq, Av_eq, ← smul_sub]
  congr 1
  exact intervalIntegral.integral_sub ((circ_cont hf h hz).intervalIntegrable _ _) ((circ_cont hg h hz).intervalIntegrable _ _)

lemma VV_nn (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) : 0 ≤ VV ε r := by unfold VV; positivity

lemma T2_fix {ε : ℝ} (hε : 0 < ε) : ∃ D : ℝ≥0, ∀ s0, lob s0 → ∀ f, testFunction Om f → T2 f ε s0 ≤ D * NN f := by
  obtain ⟨C, hC⟩ := CSR
  refine ⟨(1/ε^2).toNNReal * C, fun s0 h f hf => ?_⟩
  calc T2 f ε s0 ≤ ∫⁻ x in Rct s0, ENNReal.ofReal (1/ε^2) * (ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (x.1^(-(7/20):ℝ)) * ‖Gm f s0 (zz (pm x))‖ₑ)) := by
        refine setLIntegral_mono' (Rct_meas s0) fun x hx => ?_
        obtain ⟨a, b, _⟩ := geo h hx
        have h1 : ENNReal.ofReal (VV ε x.1) ≤ ENNReal.ofReal (1/ε^2) * ENNReal.ofReal (x.1^(-(7/20):ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : 1 ≤ x.1^(-(7/20):ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos a (by linarith) (by norm_num)
          calc VV ε x.1 ≤ 1/ε^2 := min_le_right _ _
            _ ≤ _ := le_mul_of_one_le_right (by positivity) this
        calc _ ≤ ENNReal.ofReal (wt s0 x) * ((ENNReal.ofReal (1/ε^2) * ENNReal.ofReal (x.1^(-(7/20):ℝ))) * ‖Gm f s0 (zz (pm x))‖ₑ) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (1/ε^2) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1/ε^2) * (C * NN f) := by gcongr; exact hC f hf s0 h
    _ = _ := by rw [← mul_assoc]; push_cast; rfl

lemma VV_meas (ε : ℝ) : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (VV ε x.1) := by
  unfold VV; fun_prop

lemma T2_lim : ∃ C : ℝ≥0, ∀ s0, lob s0 → ∀ ε, 0 < ε → ∀ B : ℝ≥0, ∀ F : ℕ → Space 2 → ℂ, (∀ n, testFunction Om (F n)) →
    (∀ δ : ℝ≥0∞, 0 < δ → ∃ N, ∀ n ≥ N, ∀ m ≥ N, NN (fun p => F n p - F m p) ≤ δ) →
    (∀ z, ‖z - ce s0‖ < 1 → ∀ᶠ m in atTop, ‖Fg (F m) z‖ₑ ≤ B) →
    ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ n in atTop, T2 (F n) ε s0 ≤ C * B * ENNReal.ofReal (ε^(1/10:ℝ)) + δ := by
  obtain ⟨C, hC⟩ := wt_int
  refine ⟨C, fun s0 h ε hε B F hF hc hB δ hδ => ?_⟩
  obtain ⟨D, hD⟩ := T2_fix hε
  obtain ⟨N, hN⟩ := hc ((δ / (D + 1) : ℝ≥0) : ℝ≥0∞) (by exact_mod_cast (by positivity : 0 < δ / (D+1)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have mw := (wt_meas s0).ennreal_ofReal
  have mV := VV_meas ε
  let W : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (VV ε x.1)
  have mW : Measurable W := mw.mul mV
  let H : ℕ → ℝ × ℝ → ℝ≥0∞ := fun m x => ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (VV ε x.1) * ‖Gm (fun p => F n p - F m p) s0 (zz (pm x))‖ₑ)
  have mH : ∀ m, Measurable (H m) := fun m => mw.mul (mV.mul (GG_meas (test_sub (hF n) (hF m)) h))
  have pt : ∀ x ∈ Rct s0, ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (VV ε x.1) * ‖Gm (F n) s0 (zz (pm x))‖ₑ) ≤
      W x * B + liminf (fun m => H m x) atTop := by
    intro x hx
    have hz := (Rct_mem h hx).1
    rw [← tsub_le_iff_left]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hB _ hz] with m hm
    rw [tsub_le_iff_left]
    simp only [H, W]
    rw [Gm_eq h hx, Gm_eq h hx, Fg_sub (hF n) (hF m) h hz]
    have : ‖Fg (F n) (zz (pm x))‖ₑ ≤ B + ‖Fg (F n) (zz (pm x)) - Fg (F m) (zz (pm x))‖ₑ := by
      calc _ = ‖Fg (F m) (zz (pm x)) + (Fg (F n) (zz (pm x)) - Fg (F m) (zz (pm x)))‖ₑ := by rw [add_sub_cancel]
        _ ≤ _ := (enorm_add_le _ _).trans (by gcongr)
    calc _ ≤ ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (VV ε x.1) * (B + ‖Fg (F n) (zz (pm x)) - Fg (F m) (zz (pm x))‖ₑ)) := by gcongr
      _ = _ := by ring
  have hWi : ∫⁻ x in Rct s0, W x ≤ ENNReal.ofReal (ε^(1/10:ℝ)) * C := by
    calc _ ≤ ∫⁻ x in Rct s0, ENNReal.ofReal (ε^(1/10:ℝ)) * (ENNReal.ofReal (wt s0 x) * ENNReal.ofReal (x.1^(-(29/20):ℝ))) := by
          refine setLIntegral_mono' (Rct_meas s0) fun x hx => ?_
          obtain ⟨a, b, _⟩ := geo h hx
          have : ENNReal.ofReal (VV ε x.1) ≤ ENNReal.ofReal (ε^(1/10:ℝ)) * ENNReal.ofReal (x.1^(-(29/20):ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
          calc _ ≤ ENNReal.ofReal (wt s0 x) * (ENNReal.ofReal (ε^(1/10:ℝ)) * ENNReal.ofReal (x.1^(-(29/20):ℝ))) := by simp only [W]; gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (ε^(1/10:ℝ)) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact hC s0 h
  have hlim : ∫⁻ x in Rct s0, liminf (fun m => H m x) atTop ≤ δ := by
    refine (lintegral_liminf_le mH).trans ?_
    refine (liminf_le_liminf (v := fun _ => (δ : ℝ≥0∞)) ?_ (by isBoundedDefault) (by isBoundedDefault)).trans (le_of_eq (liminf_const _))
    filter_upwards [eventually_ge_atTop N] with m hm
    refine (hD s0 h _ (test_sub (hF n) (hF m))).trans ?_
    refine (mul_le_mul' le_rfl (hN n hn m hm)).trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    have := D.coe_nonneg
    have := δ.coe_nonneg
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc T2 (F n) ε s0 ≤ ∫⁻ x in Rct s0, (W x * B + liminf (fun m => H m x) atTop) := setLIntegral_mono' (Rct_meas s0) pt
    _ = (∫⁻ x in Rct s0, W x * B) + ∫⁻ x in Rct s0, liminf (fun m => H m x) atTop := lintegral_add_left (mW.mul_const _) _
    _ = (∫⁻ x in Rct s0, W x) * B + ∫⁻ x in Rct s0, liminf (fun m => H m x) atTop := by rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    _ ≤ (ENNReal.ofReal (ε^(1/10:ℝ)) * C) * B + δ := by gcongr
    _ = _ := by ring

/-- lower bound for the evaluation vector at `w`, if its kernel column is bounded -/
lemma KEY : ∃ C : ℝ, 0 < C ∧ ∀ k : Space 2 → HL, (∀ w ∈ Om, evaluatesAt Om w (k w)) → ∀ w ∈ Om,
    (∃ B : ℝ, ∀ z ∈ Om, ‖∫ x, k w x * conj (k z x) ∂(surface Om)‖ ≤ B) →
    ‖w 0‖^(13/20:ℝ) / ‖w 0‖^2 ≤ C * ‖k w‖ := by
  obtain ⟨C, hC⟩ := ME
  obtain ⟨C0, hC0⟩ := T2_lim
  obtain ⟨CP, hCP0, hCP⟩ := PE_lob
  refine ⟨C + 1, by positivity, fun k hk w hw => ?_⟩
  rintro ⟨B0, hB0⟩
  obtain ⟨v, hv, hvt⟩ := mem_closure_iff_seq_limit.1 (hk w hw).1
  choose F hF mF hvF using hv
  -- pointwise bound for the averages
  have hBev : ∀ s0, lob s0 → ∀ z, ‖z - ce s0‖ < 1 → ∀ᶠ m in atTop, ‖Fg (F m) z‖ₑ ≤ ((|B0| + 1).toNNReal : ℝ≥0) := by
    intro s0 h z hz
    set d := 1 - ‖z - ce s0‖ with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hK : ∀ β : ℝ, ‖k (em z ((Real.sqrt s0 : ℝ) * ez β))‖ ≤ CP / d := fun β =>
      norm_k (hk _ (lob_circle h hz β)) (by positivity) fun f hf => hCP s0 h z d hd0 (by rw [hd]; linarith) f hf β
    have ht : Tendsto (fun m => ‖v m - k w‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hvt
    have he := ht.eventually_lt_const (u := d / CP) (by positivity)
    filter_upwards [he] with m hm
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine Fg_bd2 (hF m) h hz fun β => ?_
    set p := em z ((Real.sqrt s0 : ℝ) * ez β)
    have hp : p ∈ Om := lob_circle h hz β
    have e1 : F m p = ⟪k p, k w⟫_ℂ + ⟪k p, v m - k w⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel, hvF m, ev_inn (hk p hp) (hF m)]
    have e2 : ‖⟪k p, k w⟫_ℂ‖ ≤ |B0| := by
      rw [inn]; exact (hB0 p hp).trans (le_abs_self _)
    have e3 : ‖⟪k p, v m - k w⟫_ℂ‖ ≤ 1 := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ (CP / d) * (d / CP) := by gcongr; exact hK β
        _ = 1 := by field_simp
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add e2 e3)
  have nnF : ∀ n, NN (F n) = ‖v n‖ₑ := fun n => by rw [hvF n, NN_toLp]
  have hcau : ∀ δ : ℝ≥0∞, 0 < δ → ∃ N, ∀ n ≥ N, ∀ m ≥ N, NN (fun p => F n p - F m p) ≤ δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hvt.cauchySeq δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    have h1 := (hN n hn m hm).le
    rw [edist_eq_enorm_sub, hvF n, hvF m, ← MemLp.toLp_sub, NN_toLp] at h1
    exact h1
  set B : ℝ≥0 := (|B0| + 1).toNNReal with hB
  -- estimate at fixed ε
  have fixed : ∀ ε : ℝ, 0 < ε → ‖ee ε (w 0)‖ ≤ C * (‖k w‖ + (C0 * B * ε^(1/10:ℝ) + ε) + (C0 * B * ε^(1/10:ℝ) + ε)) := by
    intro ε hε
    have tE := ee_test hε
    set E : HL := (memT tE).toLp _ with hE
    have i1 : ∀ n, ⟪E, v n⟫_ℂ = ∫ p, F n p * conj (ee ε (p 0)) ∂(surface Om) := by
      intro n
      rw [hvF n, inn_toLp]
      refine integral_congr_ae ?_
      filter_upwards [(memT tE).coeFn_toLp] with x hx
      rw [hE, hx]
    have i2 : ‖⟪E, k w⟫_ℂ‖ = ‖ee ε (w 0)‖ := by
      rw [norm_inner_symm, ev_inn (hk w hw) tE]
    have l1 : Tendsto (fun n => ‖⟪E, v n⟫_ℂ‖ₑ) atTop (𝓝 ‖⟪E, k w⟫_ℂ‖ₑ) := (tendsto_const_nhds.inner hvt).enorm
    have hεn : 0 < ε.toNNReal := Real.toNNReal_pos.2 hε
    set X : ℝ≥0∞ := C0 * B * ENNReal.ofReal (ε^(1/10:ℝ)) + (ε.toNNReal : ℝ≥0) with hX
    have l2 : Tendsto (fun n => (C:ℝ≥0∞) * (‖v n‖ₑ + X + X)) atTop (𝓝 (C * (‖k w‖ₑ + X + X))) :=
      ENNReal.Tendsto.const_mul ((hvt.enorm.add tendsto_const_nhds).add tendsto_const_nhds) (Or.inr ENNReal.coe_ne_top)
    have l3 : ‖⟪E, k w⟫_ℂ‖ₑ ≤ C * (‖k w‖ₑ + X + X) := by
      refine le_of_tendsto_of_tendsto l1 l2 ?_
      filter_upwards [hC0 _ (Or.inl rfl) ε hε B F hF hcau (hBev _ (Or.inl rfl)) _ hεn,
        hC0 _ (Or.inr rfl) ε hε B F hF hcau (hBev _ (Or.inr rfl)) _ hεn] with n h1 h2
      rw [i1 n, ← nnF n]
      refine (hC ε hε _ (hF n)).trans ?_
      gcongr
    have hXr : X = ENNReal.ofReal (C0 * B * ε^(1/10:ℝ) + ε) := by
      rw [hX, ENNReal.ofReal_add (by positivity) hε.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]; rfl
    have hr : (C:ℝ≥0∞) * (‖k w‖ₑ + X + X) = ENNReal.ofReal (C * (‖k w‖ + (C0 * B * ε^(1/10:ℝ) + ε) + (C0 * B * ε^(1/10:ℝ) + ε))) := by
      have hY : 0 ≤ C0 * B * ε^(1/10:ℝ) + ε := by positivity
      rw [hXr]
      generalize (C0 * B * ε^(1/10:ℝ) + ε : ℝ) = y at hY ⊢
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_add (add_nonneg (norm_nonneg _) hY) hY, ENNReal.ofReal_add (norm_nonneg _) hY,
        ENNReal.ofReal_coe_nnreal, ofReal_norm]
    rw [hr, ← ofReal_norm, i2] at l3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 l3
  -- ε → 0
  have hw0 := Om_ne hw
  have hn0 : 0 < ‖w 0‖ := norm_pos_iff.2 hw0
  have t1 : Tendsto (fun ε : ℝ => ‖ee ε (w 0)‖) (𝓝[>] 0) (𝓝 (‖w 0‖^(13/20:ℝ) / ‖w 0‖^2)) := by
    have c : ContinuousAt (fun ε : ℝ => ‖ee ε (w 0)‖) 0 := by
      unfold ee
      refine ContinuousAt.norm (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
      simpa using hw0
    have e : ‖ee ((0:ℝ)) (w 0)‖ = ‖w 0‖^(13/20:ℝ) / ‖w 0‖^2 := by
      unfold ee
      rw [norm_div, Complex.norm_cpow_real, norm_pow, Complex.ofReal_zero, add_zero]
    rw [← e]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun ε : ℝ => (C:ℝ) * (‖k w‖ + (C0 * B * ε^(1/10:ℝ) + ε) + (C0 * B * ε^(1/10:ℝ) + ε))) (𝓝[>] 0) (𝓝 (C * ‖k w‖)) := by
    have c : ContinuousAt (fun ε : ℝ => (C:ℝ) * (‖k w‖ + (C0 * B * ε^(1/10:ℝ) + ε) + (C0 * B * ε^(1/10:ℝ) + ε))) 0 := by
      have := (Real.continuous_rpow_const (q := (1/10:ℝ)) (by norm_num))
      exact (by fun_prop : Continuous fun ε : ℝ => (C:ℝ) * (‖k w‖ + (C0 * B * ε^(1/10:ℝ) + ε) + (C0 * B * ε^(1/10:ℝ) + ε))).continuousAt
    have e := c.tendsto
    simp only [Real.zero_rpow (by norm_num : (1/10:ℝ) ≠ 0), mul_zero, add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto t1 t2 (by filter_upwards [self_mem_nhdsWithin] with ε hε using fixed ε hε)
  refine this.trans ?_
  gcongr; linarith

lemma final : ∃ k : Space 2 → HL, (∀ w ∈ Om, evaluatesAt Om w (k w)) ∧
    ∃ w ∈ Om, ¬ ∃ B : ℝ, ∀ z ∈ Om, ‖∫ x, k w x * conj (k z x) ∂(surface Om)‖ ≤ B := by
  classical
  have hr : ∀ w : Space 2, ∃ k : HL, w ∈ Om → evaluatesAt Om w k := fun w => by
    by_cases hw : w ∈ Om
    · obtain ⟨k, hk⟩ := riesz hw; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose k hk using hr
  refine ⟨k, hk, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC, hK⟩ := KEY
  obtain ⟨CP, hCP0, hCP⟩ := PE_lob
  have h : lob (1/2) := Or.inl rfl
  have main : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ C * CP * t^(7/20:ℝ) := by
    intro t ht ht1
    set z : ℂ := t * ce (1/2) with hz
    have hzn : ‖z‖ = t := by rw [hz, norm_mul, norm_ce, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hzc : ‖z - ce (1/2)‖ = 1 - t := by
      have : z - ce (1/2) = -(((1 - t : ℝ) : ℂ) * ce (1/2)) := by rw [hz]; push_cast; ring
      rw [this, norm_neg, norm_mul, norm_ce, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hw := lob_circle h (z := z) (by rw [hzc]; linarith) 0
    set w := em z ((Real.sqrt (1/2) : ℝ) * ez 0)
    have n := norm_k (hk w hw) (K := CP / t) (by positivity) fun f hf => hCP _ h z t ht hzc.le f hf 0
    have a := hK k hk w hw (hcon w hw)
    have hw0 : w 0 = z := rfl
    rw [hw0, hzn] at a
    have b : t^(13/20:ℝ) / t^2 ≤ C * (CP / t) := a.trans (by gcongr)
    have c1 : t^(13/20:ℝ) * t^(7/20:ℝ) = t := by rw [← Real.rpow_add ht]; norm_num
    have p : 0 < t^(7/20:ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)] at b
    have b2 : t^(13/20:ℝ) ≤ C * CP * t := by
      calc _ ≤ _ := b
        _ = _ := by field_simp
    have b3 : t ≤ C * CP * t * t^(7/20:ℝ) := by
      calc t = t^(13/20:ℝ) * t^(7/20:ℝ) := c1.symm
        _ ≤ _ := by gcongr
    have b4 : t * 1 ≤ t * (C * CP * t^(7/20:ℝ)) := by linarith
    exact le_of_mul_le_mul_left b4 ht
  have lim : Tendsto (fun t : ℝ => C * CP * t^(7/20:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have c := ((Real.continuous_rpow_const (q := (7/20:ℝ)) (by norm_num)).const_mul (C * CP)).tendsto 0
    rw [Real.zero_rpow (by norm_num), mul_zero] at c
    exact c.mono_left nhdsWithin_le_nhds
  have : (1:ℝ) ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using main t ht.1 ht.2)
  linarith
end SK

/-- Negative answer: the fixed interior column of the Szego kernel need not be bounded. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424812.main) := by
  intro H
  obtain ⟨k, hk, w, hw, hn⟩ := SK.final
  exact hn (H 2 (by norm_num) SK.Om SK.Om_smooth k hk w hw)
