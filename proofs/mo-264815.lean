import OMAStatements.S_mo_264815

noncomputable section
namespace SquareFreeFormula

open Filter Complex Metric
open scoped Topology

def F (x : ℝ) (s : ℂ) := riemannZeta s * (x : ℂ) ^ s / (s * riemannZeta (2 * s))

lemma zeta_meromorphic (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases hs : s = 1
  · subst s
    refine ⟨2, analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((differentiableAt_id.sub_const _).pow _).smul (differentiableAt_riemannZeta hz)
    · apply continuousAt_iff_punctured_nhds.mpr
      have h : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 (1 - 1 : ℂ)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _
      simpa only [smul_eq_mul, sq, mul_assoc, sub_self, zero_mul] using
        h.mul riemannZeta_residue_one
  · exact (analyticOn_riemannZeta s hs).meromorphicAt

lemma power_diff {x : ℝ} (hx : 0 < x) : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) :=
  differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))

lemma F_meromorphic {x : ℝ} (hx : 0 < x) (s : ℂ) : MeromorphicAt (F x) s := by
  have hp := ((power_diff hx).analyticAt s).meromorphicAt
  have hd : AnalyticAt ℂ (fun z : ℂ => 2 * z) s := analyticAt_const.mul analyticAt_id
  exact ((zeta_meromorphic s).mul hp).div
    ((MeromorphicAt.id s).mul ((zeta_meromorphic (2 * s)).comp_analyticAt hd))

lemma F_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) (h1 : s ≠ 1)
    (h2 : 2 * s ≠ 1) (hz : 2 * s ∉ riemannZetaZeros) : DifferentiableAt ℂ (F x) s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (2 * z)) s :=
    (differentiableAt_riemannZeta h2).comp s (differentiableAt_const _ |>.mul differentiableAt_id)
  exact ((differentiableAt_riemannZeta h1).mul (power_diff hx s)).div
    (differentiableAt_id.mul hd) (mul_ne_zero hs hz)

lemma zero_classification {z : ℂ} (hz : z ∈ riemannZetaZeros) :
    (0 < z.re ∧ z.re < 1) ∨ ∃ k : ℕ, z = -(2 * ((k : ℂ) + 1)) := by
  rw [mem_riemannZetaZeros] at hz
  by_cases h : 0 < z.re
  · exact .inl ⟨h, lt_of_not_ge (fun h' => riemannZeta_ne_zero_of_one_le_re h' hz)⟩
  right
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have h1 : 1 ≤ (1 - z).re := by simp; linarith
  have hn (n : ℕ) : 1 - z ≠ -(n : ℂ) := by
    intro he
    rw [he, neg_re, natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht := riemannZeta_one_sub hn (by simpa using hz0)
  rw [sub_sub_cancel, hz] at ht
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : cos (Real.pi * (1 - z) / 2) = 0 := by
    by_contra he
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (cpow_ne_zero_iff.mpr (.inl (mul_ne_zero two_ne_zero hpi))))
      (Gamma_ne_zero_of_re_pos (by linarith))) he)
      (riemannZeta_ne_zero_of_one_le_re h1)) ht.symm
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hc
  have he : z = -2 * (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination -2 * hk
  have hk0 : 0 < k := by
    have hr := congrArg re he
    norm_num at hr
    have hn0 : k ≠ 0 := by
      intro hk0
      simp [hk0] at he
      exact hz0 he
    have : 0 ≤ (k : ℝ) := by linarith
    exact lt_of_le_of_ne (by exact_mod_cast this) (Ne.symm hn0)
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show k.toNat ≠ 0 by omega)
  have hn'' : k = (n : ℤ) + 1 := by omega
  exact ⟨n, by rw [he, hn'']; push_cast; ring⟩

def stripSet (t : ℝ) : Set ℂ :=
  {ρ | ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < t}

lemma strip_finite (t : ℝ) : (stripSet t).Finite := by
  refine (isCompact_closedBall (0 : ℂ) (1 + t)).inter_riemannZetaZeros_finite.subset ?_
  rintro z ⟨hz, ha, hb, hc⟩
  refine ⟨?_, hz⟩
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_pos ha]; exact hb.le) hc.le)

def zeros (t : ℝ) := (strip_finite t).toFinset

lemma mem_zeros (t : ℝ) (ρ : ℂ) : ρ ∈ zeros t ↔
    ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < t :=
  Set.Finite.mem_toFinset _

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula

open Filter Complex Metric OMA.S_mo_264815
open scoped Topology

def tau : ℂ := 2 * Real.pi * I

lemma tau_ne : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

def residue (f : ℂ → ℂ) (c : ℂ) :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => circleIntegral f c r / tau

lemma residue_eq_circle {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : ∀ z ∈ closedBall c R \ {c}, DifferentiableAt ℂ f z) :
    residue f c = circleIntegral f c R / tau ∧
    Tendsto (fun r => circleIntegral f c r / tau) (𝓝[>] (0 : ℝ))
      (𝓝 (circleIntegral f c R / tau)) := by
  suffices h : Tendsto (fun r => circleIntegral f c r / tau) (𝓝[>] (0 : ℝ))
      (𝓝 (circleIntegral f c R / tau)) from ⟨h.limUnder_eq, h⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with r hr hrR
  have hr0 : 0 < r := hr
  have hs : closedBall c R \ ball c r ⊆ closedBall c R \ {c} := by
    rintro z ⟨hz, hn⟩
    exact ⟨hz, fun h => hn (by rw [Set.mem_singleton_iff.mp h]; exact mem_ball_self hr0)⟩
  congr 1
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0
    (le_of_lt hrR) Set.countable_empty (fun z hz =>
      (hd z (hs hz)).continuousAt.continuousWithinAt) ?_
  exact fun z hz => hd z (hs ⟨ball_subset_closedBall hz.1.1,
    fun h => hz.1.2 (ball_subset_closedBall h)⟩)

lemma punctured_ball {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) :
    ∃ R > 0, ∀ z ∈ closedBall c R \ {c}, DifferentiableAt ℂ f z := by
  obtain ⟨R, hR, he⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).mem_iff.mp
    hf.eventually_analyticAt
  exact ⟨R, hR, fun z hz => (he hz).differentiableAt⟩

lemma residue_tendsto {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) :
    Tendsto (fun r => circleIntegral f c r / tau) (𝓝[>] (0 : ℝ)) (𝓝 (residue f c)) := by
  obtain ⟨R, hR, he⟩ := punctured_ball hf
  rw [(residue_eq_circle hR he).1]
  exact (residue_eq_circle hR he).2

lemma simple_residue {f : ℂ → ℂ} {c a : ℂ} (hf : MeromorphicAt f c)
    (ha : Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 a)) : residue f c = a := by
  obtain ⟨R, hR, he⟩ := punctured_ball hf
  have hd (z) (hz : z ∈ closedBall c R \ {c}) :
      DifferentiableAt ℂ (fun w => (w - c) • f w) z :=
    (differentiableAt_id.sub_const c).smul (he z hz)
  have eq := circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
    hR Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z ⟨ball_subset_closedBall hz.1.1, hz.1.2⟩) ha
  rw [circleIntegral.integral_sub_inv_smul_sub_smul, smul_eq_mul] at eq
  rw [(residue_eq_circle hR he).1, eq]
  exact mul_div_cancel_left₀ _ tau_ne

def R (x : ℝ) (ρ : ℂ) := residue (F x) (ρ / 2)

lemma has_zero_residue {x : ℝ} (hx : 0 < x) (ρ : ℂ) : HasZeroResidue x ρ (R x ρ) :=
  residue_tendsto (F_meromorphic hx (ρ / 2))

lemma residue_zero {x : ℝ} (hx : 0 < x) : residue (F x) 0 = 1 := by
  have hz : riemannZeta 0 ≠ 0 := by norm_num [riemannZeta_zero]
  have h2 : ContinuousAt (fun z : ℂ => riemannZeta (2 * z)) 0 :=
    (differentiableAt_riemannZeta (s := 2 * 0) (by norm_num)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)
  have hc := (((differentiableAt_riemannZeta zero_ne_one).continuousAt.mul
    (power_diff hx 0).continuousAt).div h2 (by simpa using hz)).tendsto
  change Tendsto (fun z : ℂ => riemannZeta z * (x : ℂ) ^ z / riemannZeta (2 * z))
    (𝓝 0) (𝓝 (riemannZeta 0 * (x : ℂ) ^ (0 : ℂ) / riemannZeta (2 * 0))) at hc
  simp only [cpow_zero, mul_one, mul_zero, div_self hz] at hc
  apply simple_residue (F_meromorphic hx 0)
  apply (hc.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z h
  have hn : z ≠ 0 := h
  rw [F, sub_zero, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn]

lemma residue_one {x : ℝ} (hx : 0 < x) :
    residue (F x) 1 = (x : ℂ) / riemannZeta 2 := by
  have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h2 : ContinuousAt (fun z : ℂ => riemannZeta (2 * z)) 1 :=
    (differentiableAt_riemannZeta (s := 2 * 1) (by norm_num)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)
  have hc := ((power_diff hx 1).continuousAt.div
    (continuousAt_id.mul h2) (by simpa using hz)).tendsto
  change Tendsto (fun z : ℂ => (x : ℂ) ^ z / (z * riemannZeta (2 * z)))
    (𝓝 1) (𝓝 ((x : ℂ) ^ (1 : ℂ) / (1 * riemannZeta (2 * 1)))) at hc
  simp only [cpow_one, mul_one, one_mul] at hc
  apply simple_residue (F_meromorphic hx 1)
  have ht := riemannZeta_residue_one.mul (hc.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards with z
  unfold F
  ring

lemma F_half_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (F x) (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
  have hm : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] (1 / 2 : ℂ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun z : ℂ => 2 * z) (1 / 2) := by fun_prop
      simpa using hc.continuousWithinAt (s := {(1 / 2 : ℂ)}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro he
      change 2 * z = 1 at he
      exact hz (show z = 1 / 2 by linear_combination he / 2)
  have hn : ContinuousAt (fun z : ℂ => riemannZeta z * (x : ℂ) ^ z * (2 * z - 1) / z) (1 / 2) :=
    (((differentiableAt_riemannZeta (s := 1 / 2) (by norm_num)).continuousAt.mul
      (power_diff hx _).continuousAt).mul (by fun_prop)).div continuousAt_id (by norm_num)
  have ht := (hn.continuousWithinAt (s := {(1 / 2 : ℂ)}ᶜ)).tendsto.div
    (riemannZeta_residue_one.comp hm) one_ne_zero
  norm_num [Function.comp_def] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : 2 * z - 1 ≠ 0 := fun he =>
    hz (show z = 1 / 2 by linear_combination he / 2)
  unfold F
  simp only [Pi.div_apply]
  rw [div_div, show z * ((2 * z - 1) * riemannZeta (2 * z)) =
    z * riemannZeta (2 * z) * (2 * z - 1) by ring, mul_div_mul_right _ _ hne]

lemma residue_half {x : ℝ} (hx : 0 < x) : residue (F x) (1 / 2) = 0 := by
  apply simple_residue (F_meromorphic hx _)
  have hd : Tendsto (fun z : ℂ => z - 1 / 2) (𝓝[≠] (1 / 2 : ℂ)) (𝓝 (1 / 2 - 1 / 2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _
  simpa using hd.mul (F_half_limit hx)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex ArithmeticFunction

def coeff (n : ℕ) : ℂ := (moebius n : ℂ) ^ 2

lemma coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [coeff, h]

lemma coeff_mul {m n : ℕ} (h : Nat.Coprime m n) :
    coeff (m * n) = coeff m * coeff n := by
  simp only [coeff, isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul, mul_pow]

def term (s : ℂ) (n : ℕ) := coeff n * (n : ℂ) ^ (-s)

lemma term_one (s : ℂ) : term s 1 = 1 := by simp [term, coeff]

lemma term_zero (s : ℂ) : term s 0 = 0 := by simp [term, coeff]

lemma term_mul (s : ℂ) {m n : ℕ} (h : Nat.Coprime m n) :
    term s (m * n) = term s m * term s n := by
  simp only [term, coeff_mul h, Nat.cast_mul]
  have hpow : ((m : ℂ) * n) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    simpa only [ofReal_natCast] using
      mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
  rw [hpow, mul_mul_mul_comm]

lemma sum_norm_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖term s n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [term, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le n)

lemma localFactor (s : ℂ) (p : Nat.Primes) :
    ∑' e : ℕ, term s (p.val ^ e) = 1 + (p.val : ℂ) ^ (-s) := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, term, coeff, moebius_apply_prime p.property]
  · intro e he
    rw [Finset.mem_range] at he
    simp [term, coeff, moebius_apply_prime_pow p.property (show e ≠ 0 by omega),
      show e ≠ 1 by omega]

lemma local_eq {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    (1 - (p.val : ℂ) ^ (-s))⁻¹ / (1 - (p.val : ℂ) ^ (-(2 * s)))⁻¹ =
      1 + (p.val : ℂ) ^ (-s) := by
  have hp : ‖(p.val : ℂ) ^ (-s)‖ < 1 :=
    by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.property.pos), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have hne : 1 - (p.val : ℂ) ^ (-s) ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hp
    exact lt_irrefl _ hp
  have hpow : (p.val : ℂ) ^ (-(2 * s)) = ((p.val : ℂ) ^ (-s)) ^ 2 := by
    simpa only [Nat.cast_ofNat, mul_neg] using cpow_nat_mul (p.val : ℂ) 2 (-s)
  rw [hpow, div_eq_mul_inv, inv_inv, show (1 : ℂ) - ((p.val : ℂ) ^ (-s)) ^ 2 =
    (1 - (p.val : ℂ) ^ (-s)) * (1 + (p.val : ℂ) ^ (-s)) by ring, inv_mul_cancel_left₀ hne]

lemma squarefree_dirichlet {s : ℂ} (hs : 1 < s.re) :
    HasSum (term s) (riemannZeta s / riemannZeta (2 * s)) := by
  have h2 : 1 < (2 * s).re := by norm_num; linarith
  have hp := (riemannZeta_eulerProduct_hasProd hs).div₀
    (riemannZeta_eulerProduct_hasProd h2) (riemannZeta_ne_zero_of_one_lt_re h2)
  have hq := EulerProduct.eulerProduct_hasProd (term_one s) (term_mul s)
    (sum_norm_term hs) (term_zero s)
  simp only [localFactor] at hq
  simp only [local_eq hs] at hp
  rw [hp.unique hq]
  exact (sum_norm_term hs).of_norm.hasSum

lemma norm_L_term {s : ℂ} (hs : 2 ≤ s.re) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (n : ℕ) : ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
  refine (LSeries.norm_term_le_of_re_le_re f (s := 2) (by simpa using hs) n).trans ?_
  rw [LSeries.norm_term_eq]
  split
  · positivity
  · rw [show (2 : ℂ).re = 2 by norm_num, Real.rpow_two]
    exact div_le_div_of_nonneg_right (hf n) (sq_nonneg _)

lemma norm_L_bound {s a : ℂ} (hs : 2 ≤ s.re) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (h : LSeriesHasSum f s a) : ‖a‖ ≤ 2 := by
  unfold LSeriesHasSum at h
  refine (h.norm_le_of_bounded hasSum_zeta_two (norm_L_term hs hf)).trans ?_
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma zeta_bound {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 :=
  norm_L_bound hs (fun n => by simp) (LSeriesHasSum_one (by linarith))

lemma inv_zeta_bound {s : ℂ} (hs : 2 ≤ s.re) : ‖(riemannZeta s)⁻¹‖ ≤ 2 := by
  have h : 1 < s.re := by linarith
  have hm := LSeries_one_mul_Lseries_moebius h
  rw [LSeries_one_eq_riemannZeta h] at hm
  rw [inv_eq_of_mul_eq_one_right hm]
  refine norm_L_bound hs ?_ (LSeriesSummable_moebius_iff.mpr h).LSeriesHasSum
  intro n
  rcases moebius_eq_or n with hn | hn | hn <;> simp [hn]

lemma zeta_lower {s : ℂ} (hs : 2 ≤ s.re) : 1 / 2 ≤ ‖riemannZeta s‖ := by
  have h := inv_zeta_bound hs
  rw [norm_inv, ← one_div] at h
  rwa [div_le_iff₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by linarith))),
    mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h

lemma zeta_ratio_bound {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s / riemannZeta (2 * s)‖ ≤ 4 := by
  rw [div_eq_mul_inv, norm_mul]
  have ht : 2 ≤ (2 * s).re := by norm_num; linarith
  exact (mul_le_mul (zeta_bound hs) (inv_zeta_bound ht) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex

def chi (s : ℂ) := 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) *
  cos (Real.pi * (1 - s) / 2)

lemma chi_formula {s : ℂ} (hs : s.re < 0) :
    riemannZeta s = chi s * riemannZeta (1 - s) := by
  have hn (n : ℕ) : 1 - s ≠ -(n : ℂ) := by
    intro h
    have ht := congrArg re h
    simp at ht
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : 1 - s ≠ 1 := by
    intro h
    have ht := congrArg re h
    simp at ht
    linarith
  simpa only [sub_sub_cancel, chi] using riemannZeta_one_sub hn he

lemma chi_shift {s : ℂ} (hs : s.re < 0) :
    chi (s - 2) = -(1 - s) * (2 - s) / (2 * (Real.pi : ℂ)) ^ 2 * chi s := by
  have h1 : 1 - s ≠ 0 := by
    intro he
    have ht := congrArg re he
    simp at ht
    linarith
  have h2 : 1 - s + 1 ≠ 0 := by
    intro he
    have ht := congrArg re he
    norm_num at ht
    linarith
  have hp := mul_ne_zero (two_ne_zero (α := ℂ)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold chi
  rw [show -(1 - (s - 2)) = -(1 - s) - 2 by ring, cpow_sub _ _ hp, cpow_two,
    show (Real.pi : ℂ) * (1 - (s - 2)) / 2 = Real.pi * (1 - s) / 2 + Real.pi by ring,
    cos_add_pi, show 1 - (s - 2) = 1 - s + 1 + 1 by ring,
    Gamma_add_one _ h2, Gamma_add_one _ h1]
  ring

def ratio (s : ℂ) := chi s / chi (2 * s)

lemma ratio_shift {s : ℂ} (hs : s.re < 0) :
    ratio (s - 2) = ratio s * (-(Real.pi : ℂ) ^ 2 / ((1 - 2 * s) * (3 - 2 * s))) := by
  have ht : (2 * s).re < 0 := by norm_num; linarith
  have hu : (2 * s - 2).re < 0 := by norm_num; linarith
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn (a : ℂ) (ha : 0 < a.re) : a - 2 * s ≠ 0 := by
    intro he
    have hw := congrArg re he
    rw [sub_re, zero_re] at hw
    linarith
  have h1 := hn 1 (by norm_num)
  have h2 := hn 2 (by norm_num)
  have h3 := hn 3 (by norm_num)
  have h4 := hn 4 (by norm_num)
  unfold ratio
  rw [chi_shift hs, show 2 * (s - 2) = 2 * s - 2 - 2 by ring, chi_shift hu, chi_shift ht,
    show 1 - (2 * s - 2) = 3 - 2 * s by ring, show 2 - (2 * s - 2) = 4 - 2 * s by ring]
  by_cases h : chi (2 * s) = 0
  · simp [h]
  rw [div_mul_div_comm, div_eq_div_iff]
  · field_simp [hp]
    ring
  · exact mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3) h4)
      (pow_ne_zero _ (mul_ne_zero two_ne_zero hp)))
      (mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2)
        (pow_ne_zero _ (mul_ne_zero two_ne_zero hp))) h)
  · exact mul_ne_zero h (mul_ne_zero h1 h3)

def dual (s : ℂ) := riemannZeta (1 - s) / riemannZeta (1 - 2 * s)

lemma left_factor (x : ℝ) {s : ℂ} (hs : s.re < 0) :
    F x s = ratio s * ((x : ℂ) ^ s / s) * dual s := by
  have ht : (2 * s).re < 0 := by norm_num; linarith
  rw [F, chi_formula hs, chi_formula ht, ratio, dual]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma dual_bound {s : ℂ} (hs : s.re ≤ -1) : ‖dual s‖ ≤ 4 ∧ ‖(dual s)⁻¹‖ ≤ 4 := by
  have h1 : 2 ≤ (1 - s).re := by simp; linarith
  have h2 : 2 ≤ (1 - 2 * s).re := by norm_num; linarith
  unfold dual
  constructor
  · rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_mul (zeta_bound h1) (inv_zeta_bound h2) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  · rw [inv_div, div_eq_mul_inv, norm_mul]
    exact (mul_le_mul (zeta_bound h2) (inv_zeta_bound h1) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)

lemma F_shift {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s.re ≤ -1) :
    F x (s - 2) = F x s *
      (-(Real.pi : ℂ) ^ 2 / ((1 - 2 * s) * (3 - 2 * s))) *
      ((x : ℂ) ^ 2)⁻¹ * (s / (s - 2)) * (dual s)⁻¹ * dual (s - 2) := by
  have hs0 : s.re < 0 := by linarith
  have hn : s ≠ 0 := by rintro rfl; simp at hs0
  have hd : dual s ≠ 0 := div_ne_zero
    (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    (riemannZeta_ne_zero_of_one_le_re (by norm_num; linarith))
  rw [left_factor x (by norm_num; linarith : (s - 2).re < 0), left_factor x hs0,
    ratio_shift hs0, cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_two]
  simp only [div_eq_mul_inv]
  generalize ratio s = a
  generalize (x : ℂ) ^ s = b
  generalize dual (s - 2) = c
  generalize (-(Real.pi : ℂ) ^ 2 * ((1 - 2 * s) * (3 - 2 * s))⁻¹) = d
  field_simp [hn, hd]

lemma contract_far {x : ℝ} (hx : 1 / 2 ≤ x) {s : ℂ} (hs' : s.re ≤ -1)
    (hs : s.re ≤ -32 ∨ 32 ≤ |s.im|) :
    ‖F x (s - 2)‖ ≤ (1 / 2 : ℝ) * ‖F x s‖ := by
  have ht : (s - 2).re ≤ -1 := by norm_num; linarith
  have hden (a : ℝ) (ha : 0 ≤ a) : 64 ≤ ‖(a : ℂ) - 2 * s‖ := by
    rcases hs with hs | hs
    · refine le_trans ?_ (re_le_norm _)
      norm_num
      linarith
    · refine le_trans ?_ (abs_im_le_norm _)
      norm_num [abs_mul]
      linarith
  have hq : ‖-(Real.pi : ℂ) ^ 2 / ((1 - 2 * s) * (3 - 2 * s))‖ ≤ (1 / 256 : ℝ) := by
    rw [norm_div, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_mul]
    have hb := mul_le_mul (hden 1 (by norm_num)) (hden 3 (by norm_num))
      (by norm_num) (norm_nonneg _)
    push_cast at hb
    rw [div_le_iff₀ (by linarith : 0 < ‖1 - 2 * s‖ * ‖3 - 2 * s‖)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hx0 : 0 < x := by linarith
  have hx' : ‖((x : ℂ) ^ 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hx0, ← one_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hr : ‖s / (s - 2)‖ ≤ 1 := by
    have hp : 0 < ‖s - 2‖ := by
      have ha := (neg_le_abs (s - 2).re).trans (abs_re_le_norm (s - 2))
      norm_num at ha
      linarith
    rw [norm_div, div_le_iff₀ hp, one_mul, ← sq_le_sq₀ (norm_nonneg _) hp.le,
      Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  rw [F_shift hx0 hs', norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ ‖F x s‖ * (1 / 256) * 4 * 1 * 4 * 4 := by
      have hi := (dual_bound hs').2
      have hj := (dual_bound ht).1
      gcongr
    _ ≤ _ := by linarith [norm_nonneg (F x s)]

lemma contraction {x : ℝ} (hx : 1 / 2 ≤ x) {s : ℂ} (hs : s.re ≤ -32) :
    ‖F x (s - 2)‖ ≤ (1 / 2 : ℝ) * ‖F x s‖ :=
  contract_far hx (by linarith) (.inl hs)

lemma iterate_shift {x : ℝ} (hx : 1 / 2 ≤ x) {s : ℂ} (hs : s.re ≤ -32) (n : ℕ) :
    ‖F x (s - 2 * n)‖ ≤ (1 / 2 : ℝ) ^ n * ‖F x s‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (s - 2 * n).re ≤ -32 := by norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, show s - 2 * (n + 1 : ℂ) = s - 2 * n - 2 by ring, pow_succ']
    exact (contraction hx ht).trans (by rw [mul_assoc]; gcongr)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Set
open scoped Topology

def point (a t : ℝ) : ℂ := a + t * I

@[simp] lemma re_point (a t : ℝ) : (point a t).re = a := by simp [point]
@[simp] lemma im_point (a t : ℝ) : (point a t).im = t := by simp [point]

lemma point_ne {a : ℝ} (ha : a ≠ 0) (t : ℝ) : point a t ≠ 0 :=
  fun he => ha (by simpa using congrArg re he)

def V (f : ℂ → ℂ) (a u : ℝ) := ∫ t in -u..u, f (point a t)
def B (f : ℂ → ℂ) (a b t : ℝ) := ∫ s in a..b, f (point s t)
def kernel (y : ℝ) (z : ℂ) := (y : ℂ) ^ z / z

lemma rect {f : ℂ → ℂ} {a b u : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ f z) :
    B f a b (-u) - B f a b u + I * V f b u - I * V f a u = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (point a (-u)) (point b u)
    (fun z hz => (hd z (by simpa only [re_point] using! hz.1)).differentiableWithinAt)
  simpa only [im_point, re_point, smul_eq_mul, B, V] using! h

lemma kernel_norm {y : ℝ} (hy : 0 < y) (a t : ℝ) :
    ‖kernel y (point a t)‖ = y ^ a / ‖point a t‖ := by
  rw [kernel, norm_div, norm_cpow_eq_rpow_re_of_pos hy, re_point]

lemma B_bound {y : ℝ} (hy : 0 < y) (h : y ≤ 1) (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖B (kernel y) a (a + 1) t‖ ≤ y ^ a / |t| := by
  have hb (s : ℝ) (hs : s ∈ uIoc a (a + 1)) :
      ‖kernel y (point s t)‖ ≤ y ^ a / |t| := by
    rw [uIoc_of_le (by linarith : a ≤ a + 1)] at hs
    rw [kernel_norm hy]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_ge hy h hs.1.le)
      (abs_pos.mpr ht) (by simpa using abs_im_le_norm (point s t))
  simpa [B] using intervalIntegral.norm_integral_le_of_norm_le_const hb

lemma V_bound {y : ℝ} (hy : 0 < y) {a : ℝ} (ha : 1 ≤ a) (u : ℝ) :
    ‖V (kernel y) a u‖ ≤ y ^ a * |u - -u| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [kernel_norm hy]
  exact div_le_self (by positivity) (ha.trans ((le_abs_self a).trans
    (by simpa using abs_re_le_norm (point a t))))

lemma V_step {y : ℝ} (hy : 0 < y) (h : y < 1) {a : ℝ} (ha : 1 ≤ a)
    {u : ℝ} (hu : 0 < u) :
    ‖V (kernel y) a u‖ ≤ ‖V (kernel y) (a + 1) u‖ + 2 * y ^ a / u := by
  have hd (z : ℂ) (hz : z.re ∈ uIcc a (a + 1)) : DifferentiableAt ℂ (kernel y) z := by
    rw [uIcc_of_le (by linarith : a ≤ a + 1)] at hz
    refine (power_diff hy z).div differentiableAt_id ?_
    rintro rfl
    have := hz.1
    simp at this
    linarith
  have he := rect (u := u) hd
  rw [show ‖V (kernel y) a u‖ = ‖I * V (kernel y) a u‖ by simp, ← sub_eq_zero.mp he, add_comm]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sub_le ..).trans ?_))
  · simp
  · have hm := B_bound hy h.le a (neg_ne_zero.mpr hu.ne')
    have hp := B_bound hy h.le a hu.ne'
    rw [abs_neg, abs_of_pos hu] at hm
    rw [abs_of_pos hu] at hp
    rw [mul_div_assoc]
    linarith

lemma V_small {y : ℝ} (hy : 0 < y) (h : y < 1) {u : ℝ} (hu : 0 < u) :
    ‖V (kernel y) 2 u‖ ≤ (2 * y ^ 2 / (1 - y)) / u := by
  let C := 2 / u / (1 - y)
  have hstep (n : ℕ) :
      ‖V (kernel y) 2 u‖ ≤ ‖V (kernel y) (2 + n) u‖ +
        C * (y ^ 2 - y ^ (2 + (n : ℝ))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, Real.rpow_add_one hy.ne']
      refine ih.trans ?_
      have he : 2 * y ^ (2 + (n : ℝ)) / u =
          C * (y ^ (2 + (n : ℝ)) - y ^ (2 + (n : ℝ)) * y) := by
        unfold C
        field_simp [sub_ne_zero.mpr h.ne']
      have hs := V_step hy h (a := 2 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu
      rw [he] at hs
      linarith
  have hp : Tendsto (fun n : ℕ => y ^ (2 + (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one y (by linarith) h).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have ht := (hp.mul_const |u - -u|).add ((hp.const_sub (y ^ 2)).const_mul C)
  have hl := ge_of_tendsto ht (Eventually.of_forall fun n =>
    (hstep n).trans (add_le_add (V_bound hy (a := 2 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) u) le_rfl))
  simp only [zero_mul, zero_add, sub_zero] at hl
  refine hl.trans_eq ?_
  unfold C
  ring

lemma V_small_tendsto {y : ℝ} (hy : 0 < y) (h : y < 1) :
    Tendsto (V (kernel y) 2) atTop (𝓝 0) :=
  squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu => V_small hy h hu) (tendsto_const_nhds.div_atTop tendsto_id)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Filter Complex Metric Set
open scoped Topology

def center (k : ℕ) : ℂ := -((k : ℂ) + 1)
def trivial (x : ℝ) (k : ℕ) := R x (-(2 * ((k : ℂ) + 1)))

lemma trivial_eq (x : ℝ) (k : ℕ) : trivial x k = residue (F x) (center k) := by
  unfold trivial R center
  congr 1
  ring

lemma left_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s.re < 0)
    (hne : ∀ k, s ≠ center k) : DifferentiableAt ℂ (F x) s := by
  apply F_diff hx
  · rintro rfl; norm_num at hs
  · rintro rfl; norm_num at hs
  · intro he
    have := congrArg re he
    norm_num at this
    linarith
  · intro h
    rcases zero_classification h with ⟨h1, _⟩ | ⟨k, hk⟩
    · norm_num at h1
      linarith
    · exact hne k (by unfold center; linear_combination hk / 2)

lemma center_re {k : ℕ} {z : ℂ} (hz : z ∈ closedBall (center k) (1 / 4)) :
    z.re ≤ -(k : ℝ) - 3 / 4 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have := (re_le_norm (z - center k)).trans hz
  simp [center] at this
  linarith

lemma center_diff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∀ z ∈ closedBall (center k) (1 / 4) \ {center k}, DifferentiableAt ℂ (F x) z := by
  rintro z ⟨hz, hn⟩
  refine left_diff hx (by linarith [center_re hz, Nat.cast_nonneg (α := ℝ) k]) ?_
  rintro j rfl
  have hne : j ≠ k := by rintro rfl; exact hn rfl
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (abs_re_le_norm _).trans hz
  rw [abs_le] at h
  simp [center] at h
  rcases lt_or_gt_of_ne hne with hl | hl
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hl
    linarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hl
    linarith

lemma trivial_bound {x : ℝ} (hx : 0 < x) (k : ℕ) {C : ℝ}
    (h : ∀ z ∈ sphere (center k) (1 / 4), ‖F x z‖ ≤ C) :
    ‖trivial x k‖ ≤ (1 / 4) * C := by
  rw [trivial_eq, (residue_eq_circle (by norm_num) (center_diff hx k)).1, div_eq_inv_mul]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num) h

lemma summable_stride {x : ℝ} (hx : 1 / 2 ≤ x) (k : ℕ) (hk : 32 ≤ k) :
    Summable (fun n : ℕ => trivial x (2 * n + k)) := by
  have hx0 : 0 < x := by linarith
  have hc : ContinuousOn (F x) (sphere (center k) (1 / 4)) := by
    intro z hz
    exact (center_diff hx0 k z ⟨sphere_subset_closedBall hz,
      fun he => by rw [mem_singleton_iff.mp he, mem_sphere, dist_self] at hz; norm_num at hz⟩
      ).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  have hsum := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_right C
  refine .of_norm_bounded (g := fun n => 1 / 4 * ((1 / 2 : ℝ) ^ n * C))
    (hsum.mul_left _) ?_
  intro n
  apply trivial_bound hx0
  intro z hz
  have hz' : z + 2 * (n : ℂ) ∈ sphere (center k) (1 / 4) := by
    rw [mem_sphere, dist_eq_norm] at hz ⊢
    rwa [show z + 2 * (n : ℂ) - center k = z - center (2 * n + k) by
      unfold center; push_cast; ring]
  have hre := center_re (sphere_subset_closedBall hz')
  have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have ht := iterate_shift hx (s := z + 2 * n) (by linarith) n
  rw [add_sub_cancel_right] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hC _ hz') (by positivity))

lemma trivial_summable {x : ℝ} (hx : 1 / 2 ≤ x) : Summable (trivial x) := by
  rw [← summable_nat_add_iff 32]
  apply Summable.even_add_odd
  · exact summable_stride hx 32 le_rfl
  · simpa only [Nat.add_assoc, show 1 + 32 = (33 : ℕ) from rfl] using
      summable_stride hx 33 (by decide)

def left (n : ℕ) : ℝ := -(32 + 1 / 2) - 2 * n

lemma left_ne (n : ℕ) (t : ℝ) (k : ℕ) : point (left n) t ≠ center k := by
  intro he
  have hr := congrArg re he
  simp only [re_point, left, center, neg_re, add_re, natCast_re, one_re] at hr
  by_cases hk : k < 32 + 2 * n
  · have : (k : ℝ) + 1 ≤ 32 + 2 * n := by exact_mod_cast hk
    linarith
  · have : (32 : ℝ) + 2 * n ≤ k := by exact_mod_cast le_of_not_gt hk
    linarith

lemma left_tendsto {x : ℝ} (hx : 1 / 2 ≤ x) (u : ℝ) :
    Tendsto (fun n => V (F x) (left n) u) atTop (𝓝 0) := by
  have hc : Continuous (fun t => F x (point (left 0) t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := left_diff (by linarith : 0 < x) (s := point (left 0) t)
      (by rw [re_point]; norm_num [left]) (left_ne 0 t)
    exact hd.continuousAt.comp (show ContinuousAt (point (left 0)) t by unfold point; fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := -u) (b := u)).exists_bound_of_continuousOn
    hc.continuousOn
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine squeeze_zero_norm (a := fun n => ((1 / 2 : ℝ) ^ n * C) * |u - -u|) ?_
    (by simpa using (hp.mul_const C).mul_const |u - -u|)
  intro n
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have he : point (left n) t = point (left 0) t - 2 * (n : ℂ) := by
    unfold point left
    push_cast
    ring
  rw [he]
  refine (iterate_shift hx (by rw [re_point]; norm_num [left]) n).trans ?_
  exact mul_le_mul_of_nonneg_left (hC t (uIoc_subset_uIcc ht)) (by positivity)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Set MeasureTheory
open scoped Topology

lemma kernel_cont {y : ℝ} (hy : 0 < y) {a : ℝ} (ha : a ≠ 0) :
    Continuous (fun t => kernel y (point a t)) := by
  have hc : Continuous (point a) := by unfold point; fun_prop
  exact ((power_diff hy).continuous.comp hc).div hc (point_ne ha)

lemma V_neg {y : ℝ} (hy : 0 < y) (u : ℝ) :
    V (kernel y) (-2) u = -V (kernel y⁻¹) 2 u := by
  have h (t : ℝ) : kernel y (point (-2) t) = -kernel y⁻¹ (point 2 (-t)) := by
    rw [show point (-2) t = -point 2 (-t) by simp [point, add_comm], kernel, kernel,
      cpow_neg, ofReal_inv, inv_cpow_ofReal_nonneg hy.le, div_neg]
  unfold V
  simp_rw [h]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg
    (fun t => kernel y⁻¹ (point 2 t)), neg_neg]

lemma kernel_one_diff (t : ℝ) :
    kernel 1 (point 2 t) - kernel 1 (point (-2) t) =
      ((↑((1 + (t / 2) ^ 2)⁻¹ : ℝ)) : ℂ) := by
  have h1 := point_ne (a := 2) (by norm_num) t
  have h2 := point_ne (a := -2) (by norm_num) t
  have h3 : (1 : ℂ) + (t / (2 : ℂ)) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + (t / 2) ^ 2 ≠ 0 by positivity)
  simp only [kernel, ofReal_one, one_cpow, ofReal_inv, ofReal_add, ofReal_pow,
    ofReal_div, ofReal_ofNat]
  rw [← one_div, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  unfold point
  push_cast
  ring_nf
  simp [I_sq, sub_eq_add_neg]

lemma V_jump (u : ℝ) :
    V (kernel 1) 2 u - V (kernel 1) (-2) u = (4 : ℂ) * Real.arctan (u / 2) := by
  unfold V
  rw [← intervalIntegral.integral_sub
    ((kernel_cont one_pos (by norm_num : (2 : ℝ) ≠ 0)).intervalIntegrable ..)
    ((kernel_cont one_pos (by norm_num : (-2 : ℝ) ≠ 0)).intervalIntegrable ..)]
  simp_rw [kernel_one_diff]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_div
    (fun t : ℝ => (1 + t ^ 2)⁻¹) (by norm_num : (2 : ℝ) ≠ 0),
    integral_inv_one_add_sq, neg_div, Real.arctan_neg, smul_eq_mul]
  push_cast
  ring

def regular (y : ℝ) := dslope (fun z : ℂ => (y : ℂ) ^ z) 0

lemma regular_eq {z : ℂ} (hz : z ≠ 0) (y : ℝ) :
    regular y z = kernel y z - kernel 1 z := by
  simp only [regular, dslope_of_ne _ hz, slope, vsub_eq_sub, smul_eq_mul,
    cpow_zero, sub_zero, kernel, ofReal_one, one_cpow]
  ring

lemma V_regular {y : ℝ} (hy : 0 < y) {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    V (regular y) a u = V (kernel y) a u - V (kernel 1) a u := by
  unfold V
  simp_rw [fun t => regular_eq (point_ne ha t) y]
  exact intervalIntegral.integral_sub ((kernel_cont hy ha).intervalIntegrable ..)
    ((kernel_cont one_pos ha).intervalIntegrable ..)

lemma B_regular {y : ℝ} (hy : 1 < y) {t : ℝ} (ht : t ≠ 0) :
    ‖B (regular y) (-2) 2 t‖ ≤ (y ^ 2 + 1) / |t| * 4 := by
  have h (s : ℝ) (hs : s ∈ uIoc (-2) 2) :
      ‖regular y (point s t)‖ ≤ (y ^ 2 + 1) / |t| := by
    rw [uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hs
    have hn : point s t ≠ 0 := fun he => ht (by simpa using congrArg im he)
    rw [regular_eq hn]
    refine (norm_sub_le ..).trans ?_
    rw [kernel_norm (by linarith : 0 < y), kernel_norm one_pos, Real.one_rpow, ← add_div]
    apply div_le_div₀ (by positivity) _ (abs_pos.mpr ht) (by simpa using abs_im_le_norm (point s t))
    rw [← Real.rpow_two]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le hy.le hs.2) le_rfl
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const h
  norm_num at hb
  exact hb

lemma V_large_tendsto {y : ℝ} (hy : 1 < y) :
    Tendsto (V (kernel y) 2) atTop (𝓝 (2 * (Real.pi : ℂ))) := by
  have hp : 0 < y := by linarith
  have hd : DifferentiableOn ℂ (regular y) univ :=
    (differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)).mpr
      (power_diff hp).differentiableOn
  have hv : Tendsto (V (kernel y) (-2)) atTop (𝓝 0) := by
    simp_rw [show V (kernel y) (-2) = fun u => -V (kernel y⁻¹) 2 u from funext (V_neg hp)]
    simpa using (V_small_tendsto (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hy)).neg
  have ht : Tendsto (fun u : ℝ => (y ^ 2 + 1) / u * 4) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := y ^ 2 + 1)).div_atTop
      (tendsto_id (α := ℝ))).mul_const 4
  have hb : Tendsto (B (regular y) (-2) 2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop 0] with u hu
    simpa [abs_of_pos hu] using B_regular hy hu.ne'
  have ha : Tendsto (fun u => B (regular y) (-2) 2 (-u)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop 0] with u hu
    simpa [abs_of_pos hu] using B_regular hy (neg_ne_zero.mpr hu.ne')
  have hj : Tendsto (fun u : ℝ => (4 : ℂ) * Real.arctan (u / 2)) atTop (𝓝 (2 * (Real.pi : ℂ))) := by
    have hdv : Tendsto (fun u : ℝ => u / 2) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
    convert! ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      hdv).ofReal.const_mul (4 : ℂ) using 2
    push_cast
    ring
  have hlim := (hv.add hj).add ((ha.sub hb).const_mul I)
  rw [zero_add, sub_self, mul_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards with u
  have he := rect (f := regular y) (a := -2) (b := 2) (u := u)
    (fun z _ => hd.differentiableAt univ_mem)
  rw [V_regular hp (by norm_num : (2 : ℝ) ≠ 0),
    V_regular hp (by norm_num : (-2 : ℝ) ≠ 0)] at he
  change V (kernel y) (-2) u + 4 * (Real.arctan (u / 2) : ℂ) +
    I * (B (regular y) (-2) 2 (-u) - B (regular y) (-2) 2 u) = _
  rw [← V_jump]
  have he' := congrArg (fun z : ℂ => I * z) he
  simp only [mul_add, mul_sub, ← mul_assoc, I_mul_I, neg_one_mul, mul_zero] at he'
  linear_combination he'

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Filter Complex MeasureTheory
open scoped Topology

def half (m : ℕ) : ℝ := m + 1 / 2
lemma half_pos (m : ℕ) : 0 < half m := by unfold half; positivity

def part (x : ℝ) (n : ℕ) (t : ℝ) :=
  coeff n * kernel (x / n) (point 2 t)

lemma part_sum {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n => part x n t) (F x (point 2 t)) := by
  let s := point 2 t
  have hs : 1 < s.re := by simp [s]
  have h := (squarefree_dirichlet hs).mul_right ((x : ℂ) ^ s / s)
  have he (n : ℕ) : part x n t = term s n * ((x : ℂ) ^ s / s) := by
    unfold part kernel term
    rw [ofReal_div, div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n),
      ofReal_natCast, cpow_neg]
    change coeff n * ((x : ℂ) ^ s / (n : ℂ) ^ s / s) = _
    ring
  simp_rw [he]
  convert! h using 1
  change riemannZeta s * (x : ℂ) ^ s / (s * riemannZeta (2 * s)) = _
  ring

lemma part_cont {x : ℝ} (hx : 0 < x) (n : ℕ) : Continuous (part x n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · unfold part
    simp [coeff, continuous_const]
  exact continuous_const.mul (kernel_cont (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    (by norm_num : (2 : ℝ) ≠ 0))

lemma part_bound {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖part x n t‖ ≤ x ^ 2 * (1 / (n : ℝ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [part, coeff]
  have hy := div_pos hx (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hn))
  unfold part
  rw [norm_mul, kernel_norm hy, Real.rpow_two, div_pow, ← mul_div_assoc (x ^ 2) 1, mul_one]
  refine (mul_le_of_le_one_left (by positivity) (coeff_le n)).trans (div_le_self (by positivity) ?_)
  have := abs_re_le_norm (point 2 t)
  norm_num at this
  linarith

def piece (x : ℝ) (u : ℝ) (n : ℕ) := coeff n * V (kernel (x / n)) 2 u

lemma piece_sum {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasSum (piece x u) (V (F x) 2 u) := by
  have h : HasSum (fun n => ∫ t in -u..u, part x n t) (V (F x) 2 u) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => x ^ 2 * (1 / (n : ℝ) ^ 2))
      (fun n => (part_cont hx n).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun t _ => part_bound hx n t)
      (Eventually.of_forall fun _ _ => hasSum_zeta_two.summable.mul_left _)
      intervalIntegrable_const (Eventually.of_forall fun t _ => part_sum hx t)
  simpa only [part, intervalIntegral.integral_const_mul, piece, V] using! h

def weight (m n : ℕ) : ℂ :=
  if n ∈ Finset.Icc 1 m then coeff n * (2 * Real.pi) else 0

lemma ratio_lt (m n : ℕ) (h : m < n) : half m / n < 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_lt_one hn]
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  unfold half
  linarith

lemma piece_limit (m n : ℕ) :
    Tendsto (fun u => piece (half m) u n) atTop (𝓝 (weight m n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [piece, coeff, weight]
  have hp : 0 < (n : ℝ) := by positivity
  unfold piece weight
  split
  · next h =>
      have hmn : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp h).2
      have hy : 1 < half m / n := by rw [one_lt_div hp]; unfold half; linarith
      exact (V_large_tendsto hy).const_mul _
  · next h =>
      have hmn : m < n := by rw [Finset.mem_Icc] at h; omega
      simpa using (V_small_tendsto (div_pos (half_pos m) hp) (ratio_lt m n hmn)).const_mul (coeff n)

def tailC (m : ℕ) := 2 * half m ^ 2 / (1 - half m / (↑(m + 1 : ℕ) : ℝ))

lemma tail_pos (m : ℕ) : 0 < tailC m :=
  div_pos (by have := half_pos m; positivity) (sub_pos.mpr (ratio_lt m (m + 1) (by omega)))

lemma tail_bound {m n : ℕ} (hmn : m < n) {u : ℝ} (hu : 1 ≤ u) :
    ‖piece (half m) u n‖ ≤ tailC m * (1 / (n : ℝ) ^ 2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : half m / n ≤ half m / (↑(m + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (half_pos m).le (by positivity) (by exact_mod_cast hmn)
  rw [piece, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (coeff_le n)).trans
    ((V_small (div_pos (half_pos m) hn) (ratio_lt m n hmn) (by linarith : 0 < u)).trans ?_)
  have hd := sub_pos.mpr (ratio_lt m n hmn)
  refine (div_le_self (by positivity) hu).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr (ratio_lt m (m + 1) (by omega))) (sub_le_sub_left hle 1)).trans_eq ?_
  unfold tailC
  ring

lemma perron (m : ℕ) :
    Tendsto (fun u => V (F (half m)) 2 u / (2 * Real.pi : ℂ)) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 m, coeff n)) := by
  let A (n : ℕ) : ℝ := if n ≤ m then ‖weight m n‖ + 1 else 0
  have hA : Summable A := summable_of_ne_finset_zero (s := Finset.range (m + 1))
    (fun n hn => by simp only [Finset.mem_range] at hn; simp [A, show ¬ n ≤ m by omega])
  have hb := hA.add (hasSum_zeta_two.summable.mul_left (tailC m))
  have hlim : Tendsto (fun u => ∑' n, piece (half m) u n) atTop (𝓝 (∑' n, weight m n)) := by
    refine tendsto_tsum_of_dominated_convergence hb (piece_limit m) ?_
    have hf : ∀ᶠ u in atTop, ∀ n ∈ Finset.range (m + 1),
        ‖piece (half m) u n‖ < ‖weight m n‖ + 1 :=
      (eventually_all_finset _).mpr fun n _ =>
        (piece_limit m n).norm.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hf, eventually_ge_atTop 1] with u hu hu1 n
    change ‖piece (half m) u n‖ ≤ A n + tailC m * (1 / (n : ℝ) ^ 2)
    unfold A
    split
    · next hn =>
        exact (hu n (Finset.mem_range.mpr (by omega))).le.trans
          (le_add_of_nonneg_right (by have := tail_pos m; positivity))
    · next hn => rw [zero_add]; exact tail_bound (lt_of_not_ge hn) hu1
  have he : ∑' n, weight m n = (∑ n ∈ Finset.Icc 1 m, coeff n) * (2 * Real.pi : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 m) (fun n hn => by simp [weight, hn]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by simp [weight, hn]
  simp_rw [fun u => (piece_sum (half_pos m) u).tsum_eq, he] at hlim
  simpa only [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
    using hlim.div_const (2 * Real.pi : ℂ)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Set
open scoped Topology

def Avoid (t : ℝ) := 0 < t ∧ ∀ ρ ∈ riemannZetaZeros, |ρ.im| ≠ t

def Small (x t C : ℝ) :=
  ∀ a ∈ Icc (left 1) 2, ‖F x (point a t)‖ ≤ C

lemma horiz_cont {x T t : ℝ} (hx : 0 < x) (h : Avoid T) (ht : |t| = T / 2) :
    Continuous (fun a => F x (point a t)) := by
  have hn : t ≠ 0 := by
    intro he
    rw [he, abs_zero] at ht
    linarith [h.1]
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd : DifferentiableAt ℂ (F x) (point a t) := by
    apply F_diff hx
    · intro he
      exact hn (by simpa using congrArg im he)
    · intro he
      exact hn (by simpa using congrArg im he)
    · intro he
      have := congrArg im he
      norm_num at this
      exact hn (by linarith)
    · intro he
      apply h.2 _ he
      rw [mul_im]
      norm_num [abs_mul, ht]
      linarith
  exact hd.continuousAt.comp (f := fun b => point b t) (show ContinuousAt (fun b => point b t) a by unfold point; fun_prop)

lemma horiz_unit {x t C : ℝ} (hx : 1 / 2 ≤ x) (hc : Small x t C) (n : ℕ) :
    ‖B (F x) (left (n + 1)) (left n) t‖ ≤ (1 / 2 : ℝ) ^ n * C * 2 := by
  have hl : left (n + 1) = left n - 2 := by unfold left; push_cast; ring
  have hd : |left n - left (n + 1)| = 2 := by rw [hl]; norm_num
  nth_rw 2 [← hd]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro a ha
  rw [uIoc_of_le (by linarith : left (n + 1) ≤ left n)] at ha
  have hi : a + 2 * n ∈ Icc (left 1) (left 0) := by
    unfold left at ha ⊢
    push_cast at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  have hs : (point (a + 2 * n) t).re ≤ -32 := by
    rw [re_point]
    exact hi.2.trans (by norm_num [left])
  have he : point a t = point (a + 2 * n) t - 2 * n := by unfold point; push_cast; ring
  rw [he]
  exact (iterate_shift hx hs n).trans (mul_le_mul_of_nonneg_left
    (hc _ ⟨hi.1, hi.2.trans (by norm_num [left])⟩) (by positivity))

lemma horiz_bound {x T t C : ℝ} (hx : 1 / 2 ≤ x) (h : Avoid T)
    (ht : |t| = T / 2) (hc : Small x t C) (n : ℕ) :
    ‖B (F x) (left n) 2 t‖ ≤ 39 * C := by
  have hC := (norm_nonneg _).trans (hc 2 (by norm_num [left]))
  have hv := horiz_cont (by linarith : 0 < x) h ht
  suffices hb : ‖B (F x) (left n) 2 t‖ ≤ 39 * C - 4 * ((1 / 2 : ℝ) ^ n * C) by
    exact hb.trans (sub_le_self _ (by positivity))
  induction n with
  | zero =>
    have hb (a : ℝ) (ha : a ∈ uIoc (left 0) 2) : ‖F x (point a t)‖ ≤ C := by
      rw [uIoc_of_le (by norm_num [left] : left 0 ≤ 2)] at ha
      exact hc a ⟨lt_of_le_of_lt (by norm_num [left] : left 1 ≤ left 0) ha.1 |>.le, ha.2⟩
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    change ‖B (F x) (left 0) 2 t‖ ≤ C * |2 - left 0| at hh
    rw [show |2 - left 0| = 69 / 2 by norm_num [left]] at hh
    rw [pow_zero]
    linarith
  | succ n ih =>
    have he : B (F x) (left (n + 1)) (left n) t + B (F x) (left n) 2 t =
        B (F x) (left (n + 1)) 2 t :=
      intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable ..)
        (hv.intervalIntegrable ..)
    rw [← he, pow_succ]
    refine (norm_add_le ..).trans ?_
    linarith [horiz_unit hx hc n]

lemma avoid_between {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ T ∈ Ioo a b, Avoid T := by
  classical
  obtain ⟨T, hT, hn⟩ := (Ioo_infinite hab).exists_notMem_finset
    ((zeros b).image fun z => |z.im|)
  have ht := ha.trans hT.1
  refine ⟨T, hT, ht, ?_⟩
  intro z hz he
  rcases zero_classification hz with ⟨hp, hq⟩ | ⟨k, rfl⟩
  · exact hn (Finset.mem_image.mpr ⟨z, (mem_zeros b z).mpr
      ⟨hz, hp, hq, he.trans_lt hT.2⟩, he⟩)
  · norm_num at he
    linarith

lemma avoid_dyadic (H : ℝ) (hH : 0 < H) :
    ∃ T : ℕ → ℝ, ∀ j, (2 ^ j * H ≤ T j ∧ T j ≤ 2 ^ (j + 1) * H) ∧ Avoid (T j) := by
  have he (j : ℕ) := avoid_between (a := 2 ^ j * H) (b := 2 ^ (j + 1) * H)
    (by positivity) (by rw [pow_succ]; nlinarith [show 0 < 2 ^ j * H by positivity])
  choose T hT h using he
  exact ⟨T, fun j => ⟨⟨(hT j).1.le, (hT j).2.le⟩, h j⟩⟩

lemma dyadic_tendsto {H : ℝ} {T : ℕ → ℝ} (hH : 0 < H)
    (hT : ∀ j, 2 ^ j * H ≤ T j) : Tendsto (fun j => T j / 2) atTop atTop :=
  (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
    (tendsto_atTop_mono hT ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hH))

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter OMA.S_mo_264815
open scoped Topology

def stripSum (x T : ℝ) := ∑ ρ ∈ zeros T, R x ρ
def poleSum (x : ℝ) : ℂ := 1 + (x : ℂ) / riemannZeta 2
def rightSide (x T : ℝ) := V (F x) 2 (T / 2) / (2 * Real.pi : ℂ)

def RectFormula : Prop :=
  ∀ (x T : ℝ), 1 / 2 ≤ x → Avoid T → ∀ n : ℕ,
    rightSide x T - V (F x) (left n) (T / 2) / (2 * Real.pi : ℂ) +
      (B (F x) (left n) 2 (-(T / 2)) - B (F x) (left n) 2 (T / 2)) / tau =
      poleSum x + stripSum x T + ∑ k ∈ Finset.range (32 + 2 * n), trivial x k

def GoodHeights : Prop :=
  ∃ (H : ℝ) (T : ℕ → ℝ), 0 < H ∧
    (∀ j, 2 ^ j * H ≤ T j ∧ T j ≤ 2 ^ (j + 1) * H) ∧
    (∀ j, Avoid (T j)) ∧
    ∀ m, ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, Small (half m) (-(T j / 2)) (C j) ∧ Small (half m) (T j / 2) (C j)

lemma rect_error (hrect : RectFormula) {x T C : ℝ}
    (hx : 1 / 2 ≤ x) (h : Avoid T)
    (ha : Small x (-(T / 2)) C) (hb : Small x (T / 2) C) :
    ‖poleSum x + stripSum x T + (∑' k, trivial x k) - rightSide x T‖ ≤ 78 * C / ‖tau‖ := by
  have ht : Tendsto (fun n : ℕ => 32 + 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 32 + 2 * n; omega) tendsto_id
  have hs := (trivial_summable hx).hasSum.tendsto_sum_nat.comp ht
  have hl := (left_tendsto hx (T / 2)).div_const (2 * Real.pi : ℂ)
  have hd := ((hs.const_add (poleSum x + stripSum x T)).sub
    (hl.const_sub (rightSide x T))).norm
  rw [zero_div, sub_zero] at hd
  apply le_of_tendsto hd
  filter_upwards with n
  change ‖poleSum x + stripSum x T + (∑ k ∈ Finset.range (32 + 2 * n), trivial x k) -
    (rightSide x T - V (F x) (left n) (T / 2) / (2 * Real.pi : ℂ))‖ ≤ _
  rw [← hrect x T hx h n, add_sub_cancel_left, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le ..).trans ?_
  have hp : 0 < T / 2 := div_pos h.1 two_pos
  linarith [horiz_bound hx h (by rw [abs_neg, abs_of_pos hp]) ha n,
    horiz_bound hx h (abs_of_pos hp) hb n]

def count (m : ℕ) := ∑ n ∈ Finset.Icc 1 m, coeff n

lemma strip_limit (hrect : RectFormula) (m : ℕ) {T C : ℕ → ℝ}
    (ht : Tendsto (fun j => T j / 2) atTop atTop) (h : ∀ j, Avoid (T j))
    (hc : Tendsto C atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, Small (half m) (-(T j / 2)) (C j) ∧ Small (half m) (T j / 2) (C j)) :
    Tendsto (fun j => stripSum (half m) (T j)) atTop
      (𝓝 (count m - poleSum (half m) - ∑' k, trivial (half m) k)) := by
  let x := half m
  have hx : 1 / 2 ≤ x := by unfold x half; linarith [Nat.cast_nonneg (α := ℝ) m]
  have herr : Tendsto (fun j => poleSum x + stripSum x (T j) +
      (∑' k, trivial x k) - rightSide x (T j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hb.mono fun j hj => rect_error hrect hx (h j) hj.1 hj.2) ?_
    simpa using (hc.const_mul 78).div_const ‖tau‖
  have hr : Tendsto (fun j => rightSide x (T j)) atTop (𝓝 (count m)) := (perron m).comp ht
  have hs := (((herr.add hr).sub_const (poleSum x)).sub_const (∑' k, trivial x k))
  rw [zero_add] at hs
  apply hs.congr'
  filter_upwards with j
  change poleSum x + stripSum x (T j) + (∑' k, trivial x k) - rightSide x (T j) +
      rightSide x (T j) - poleSum x - (∑' k, trivial x k) = stripSum x (T j)
  ring

theorem finish (hrect : RectFormula) (hgood : GoodHeights) :
    ∃ (H : ℝ) (T : ℕ → ℝ) (zeros : ℕ → Finset ℂ),
      0 < H ∧
      (∀ j : ℕ, 2 ^ j * H ≤ T j ∧ T j ≤ 2 ^ (j + 1) * H) ∧
      (∀ (j : ℕ) (ρ : ℂ), ρ ∈ zeros j ↔
        ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T j) ∧
      ∀ m : ℕ,
        let x : ℝ := (m : ℝ) + 1 / 2
        ∃ (R : ℂ → ℂ) (strip trivialZeros : ℂ),
          (∀ ρ ∈ riemannZetaZeros, HasZeroResidue x ρ (R ρ)) ∧
          Tendsto (fun j => ∑ ρ ∈ zeros j, R ρ) atTop (𝓝 strip) ∧
          HasSum (fun k : ℕ => R (-(2 * ((k : ℂ) + 1)))) trivialZeros ∧
          (∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius n : ℂ) ^ 2) =
            1 + (x : ℂ) / riemannZeta 2 + strip + trivialZeros := by
  obtain ⟨H, T, hH, ht, ha, hb⟩ := hgood
  refine ⟨H, T, fun j => zeros (T j), hH, ht, fun j => mem_zeros (T j), ?_⟩
  intro m
  obtain ⟨C, hc, h⟩ := hb m
  have hx : 1 / 2 ≤ half m := by unfold half; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨R (half m), count m - poleSum (half m) - (∑' k, trivial (half m) k),
    ∑' k, trivial (half m) k, fun ρ _ => has_zero_residue (half_pos m) ρ,
    strip_limit hrect m (dyadic_tendsto hH (fun j => (ht j).1)) ha hc h,
    (trivial_summable hx).hasSum, ?_⟩
  change count m = poleSum (half m) + (count m - poleSum (half m) -
    (∑' k, trivial (half m) k)) + (∑' k, trivial (half m) k)
  ring

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Set MeasureTheory Filter
open scoped Topology

def inside (a u : ℝ) (z : ℂ) := a < z.re ∧ z.re < 2 ∧ -u < z.im ∧ z.im < u

def boundary (a u : ℝ) (f : ℂ → ℂ) :=
  B f a 2 (-u) - B f a 2 u + I * V f 2 u - I * V f a u

def edge (a u : ℝ) (z : ℂ) := z.re = a ∨ z.re = 2 ∨ z.im = -u ∨ z.im = u

lemma inside_off {a u : ℝ} {c z : ℂ} (hc : inside a u c) (hz : edge a u z) : z ≠ c := by
  rintro rfl
  unfold inside at hc
  unfold edge at hz
  rcases hz with h | h | h | h <;> linarith

lemma B_prim {a b t : ℝ} {f p : ℂ → ℂ}
    (hd : ∀ s, HasDerivAt p (f (point s t)) (point s t))
    (hc : ∀ s, ContinuousAt f (point s t)) :
    B f a b t = p (point b t) - p (point a t) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => p (point s t)) ?_ ?_
  · intro s _
    have h : HasDerivAt (fun z : ℂ => z + t * I) 1 (s : ℂ) :=
      (hasDerivAt_id' _).add_const _
    simpa only [mul_one] using! ((hd s).comp (h := fun z : ℂ => z + t * I) (s : ℂ) h).comp_ofReal
  · apply Continuous.intervalIntegrable
    exact continuous_iff_continuousAt.mpr fun s => (hc s).comp
      (f := fun x => point x t) (by unfold point; fun_prop)

lemma V_prim {a u : ℝ} {f p : ℂ → ℂ}
    (hd : ∀ t, HasDerivAt p (f (point a t)) (point a t))
    (hc : ∀ t, ContinuousAt f (point a t)) :
    I * V f a u = p (point a u) - p (point a (-u)) := by
  unfold V
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => p (point a t)) ?_ ?_
  · intro t _
    have h : HasDerivAt (fun z : ℂ => a + z * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (a : ℂ)
    rw [mul_comm]
    exact ((hd t).comp (h := fun z : ℂ => a + z * I) (t : ℂ) h).comp_ofReal
  · have hv : Continuous (fun t => f (point a t)) :=
      continuous_iff_continuousAt.mpr fun t => (hc t).comp (by unfold point; fun_prop)
    exact (continuous_const.mul hv).intervalIntegrable ..

lemma boundary_prim {a u : ℝ} {f p q : ℂ → ℂ}
    (hd : ∀ z : ℂ, z.re = 2 ∨ z.im = -u ∨ z.im = u → HasDerivAt p (f z) z)
    (hl : ∀ z : ℂ, z.re = a → HasDerivAt q (f z) z)
    (hc : ∀ z, edge a u z → ContinuousAt f z) :
    boundary a u f = (q (point a (-u)) - p (point a (-u))) -
      (q (point a u) - p (point a u)) := by
  unfold boundary
  rw [B_prim (p := p) (fun s => hd _ (.inr (.inl (im_point s _))))
      (fun s => hc _ (.inr (.inr (.inl (im_point s _))))),
    B_prim (p := p) (fun s => hd _ (.inr (.inr (im_point s _))))
      (fun s => hc _ (.inr (.inr (.inr (im_point s _))))),
    V_prim (p := p) (fun t => hd _ (.inl (re_point _ t)))
      (fun t => hc _ (.inr (.inl (re_point _ t)))),
    V_prim (p := q) (fun t => hl _ (re_point _ t))
      (fun t => hc _ (.inl (re_point _ t)))]
  ring

lemma log_turn {z : ℂ} (hz : z.im < 0) : log (-z) - log z = Real.pi * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hz, ofReal_add]
  ring

lemma boundary_simple {a u : ℝ} {c : ℂ} (hc : inside a u c) :
    boundary a u (fun z => (z - c)⁻¹) = tau := by
  have hi := hc
  unfold inside at hi
  rw [boundary_prim (p := fun z => log (z - c)) (q := fun z => log (-(z - c)))]
  · have hb : (point a (-u) - c).im < 0 := by rw [sub_im, im_point]; linarith
    have ht : (-(point a u - c)).im < 0 := by rw [neg_im, sub_im, im_point]; linarith
    have ht' := log_turn ht
    rw [neg_neg] at ht'
    rw [log_turn hb]
    unfold tau
    linear_combination ht'
  · intro z hz
    have hs : z - c ∈ slitPlane := by
      rw [mem_slitPlane_iff, sub_im, sub_re]
      rcases hz with h | h | h
      · left; linarith
      · right; linarith
      · right; linarith
    simpa only [one_div] using ((hasDerivAt_id' z).sub_const c).clog hs
  · intro z hz
    have hs : -(z - c) ∈ slitPlane := by
      rw [mem_slitPlane_iff, neg_re, sub_re]
      left; linarith
    simpa only [Pi.neg_apply, neg_div_neg_eq, one_div] using ((hasDerivAt_id' z).sub_const c).neg.clog hs
  · intro z hz
    exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (inside_off hc hz))

def powerPole (c : ℂ) (n : ℕ) (z : ℂ) := ((z - c) ^ (n + 1))⁻¹

lemma pole_diff {c z : ℂ} (n : ℕ) (h : z ≠ c) : DifferentiableAt ℂ (powerPole c n) z :=
  ((differentiableAt_id.sub_const c).pow _).inv (pow_ne_zero _ (sub_ne_zero.mpr h))

lemma boundary_higher {a u : ℝ} {c : ℂ} (hc : inside a u c) (n : ℕ) :
    boundary a u (powerPole c (n + 1)) = 0 := by
  let k : ℤ := -(n + 1 : ℤ)
  let p (z : ℂ) := (z - c) ^ k / (k : ℂ)
  have hk : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by unfold k; omega)
  have hd (z : ℂ) (hz : edge a u z) : HasDerivAt p (powerPole c (n + 1) z) z := by
    have h := ((hasDerivAt_zpow k (z - c) (.inl (sub_ne_zero.mpr (inside_off hc hz)))).comp z
      ((hasDerivAt_id' z).sub_const c)).div_const (k : ℂ)
    rw [mul_one, mul_div_cancel_left₀ _ hk,
      show k - 1 = -((↑(n + 1 + 1 : ℕ)) : ℤ) by unfold k; omega, zpow_neg, zpow_natCast] at h
    exact h
  rw [boundary_prim (p := p) (q := p) (fun z hz => hd z (.inr hz))
    (fun z hz => hd z (.inl hz)) (fun z hz => (pole_diff _ (inside_off hc hz)).continuousAt)]
  ring

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Set Metric MeasureTheory Filter
open scoped Topology

def Edges (a u : ℝ) (f : ℂ → ℂ) := ∀ z, edge a u z → ContinuousAt f z

lemma Edges.horiz {a u : ℝ} {f : ℂ → ℂ} (h : Edges a u f) {t : ℝ}
    (ht : t = -u ∨ t = u) : Continuous (fun s => f (point s t)) :=
  continuous_iff_continuousAt.mpr fun s =>
    (h (point s t) (.inr (.inr (by rw [im_point]; exact ht)))).comp
      (f := fun b => point b t) (by unfold point; fun_prop)

lemma Edges.vert {a u : ℝ} {f : ℂ → ℂ} (h : Edges a u f) {b : ℝ}
    (hb : b = a ∨ b = 2) : Continuous (fun t => f (point b t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h _ (show edge a u (point b t) by unfold edge; rw [re_point]; tauto)).comp
      (by unfold point; fun_prop)

lemma boundary_add {a u : ℝ} {f g : ℂ → ℂ} (hf : Edges a u f) (hg : Edges a u g) :
    boundary a u (f + g) = boundary a u f + boundary a u g := by
  have hb (t : ℝ) (ht : t = -u ∨ t = u) :
      B (f + g) a 2 t = B f a 2 t + B g a 2 t :=
    intervalIntegral.integral_add ((hf.horiz ht).intervalIntegrable ..)
      ((hg.horiz ht).intervalIntegrable ..)
  have hv (b : ℝ) (h : b = a ∨ b = 2) :
      V (f + g) b u = V f b u + V g b u :=
    intervalIntegral.integral_add ((hf.vert h).intervalIntegrable ..)
      ((hg.vert h).intervalIntegrable ..)
  unfold boundary
  rw [hb _ (.inl rfl), hb _ (.inr rfl), hv _ (.inr rfl), hv _ (.inl rfl)]
  ring

lemma boundary_congr {a u : ℝ} {f g : ℂ → ℂ}
    (h : ∀ z, edge a u z → f z = g z) : boundary a u f = boundary a u g := by
  have hb (t : ℝ) (ht : t = -u ∨ t = u) : B f a 2 t = B g a 2 t :=
    intervalIntegral.integral_congr fun s _ => h (point s t)
      (.inr (.inr (by rw [im_point]; exact ht)))
  have hv (b : ℝ) (h' : b = a ∨ b = 2) : V f b u = V g b u :=
    intervalIntegral.integral_congr fun t _ => h (point b t)
      (by unfold edge; rw [re_point]; tauto)
  unfold boundary
  rw [hb _ (.inl rfl), hb _ (.inr rfl), hv _ (.inr rfl), hv _ (.inl rfl)]

lemma boundary_mul (a u : ℝ) (b : ℂ) (f : ℂ → ℂ) :
    boundary a u (fun z => b * f z) = b * boundary a u f := by
  simp only [boundary, V, B, intervalIntegral.integral_const_mul]
  ring

lemma small_circles {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] c, P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ sphere c r, P z := by
  obtain ⟨R, hR, he⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).mem_iff.mp h
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with r hr hrR z hz
  refine he ⟨mem_closedBall.mpr ((mem_sphere.mp hz).le.trans (le_of_lt hrR)), ?_⟩
  rintro rfl
  rw [mem_sphere, dist_self] at hz
  exact (ne_of_lt (show 0 < r from hr)) hz

lemma residue_add {c : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f c)
    (hg : MeromorphicAt g c) : residue (f + g) c = residue f c + residue g c := by
  apply Tendsto.limUnder_eq
  apply ((residue_tendsto hf).add (residue_tendsto hg)).congr'
  filter_upwards [self_mem_nhdsWithin, small_circles hf.eventually_analyticAt,
    small_circles hg.eventually_analyticAt] with r hr h1 h2
  have hpos : 0 < r := hr
  have cf : ContinuousOn f (sphere c r) :=
    fun z hz => (h1 z hz).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (sphere c r) :=
    fun z hz => (h2 z hz).continuousAt.continuousWithinAt
  change circleIntegral f c r / tau + circleIntegral g c r / tau =
    circleIntegral (fun z => f z + g z) c r / tau
  rw [circleIntegral.integral_add (cf.circleIntegrable hpos.le)
    (cg.circleIntegrable hpos.le), add_div]

lemma residue_mul {c : ℂ} (b : ℂ) {f : ℂ → ℂ} (hf : MeromorphicAt f c) :
    residue (fun z => b * f z) c = b * residue f c := by
  apply Tendsto.limUnder_eq
  apply ((residue_tendsto hf).const_mul b).congr'
  filter_upwards with r
  rw [circleIntegral.integral_const_mul, mul_div_assoc]

lemma residue_germ {c : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f c)
    (h : f =ᶠ[𝓝[≠] c] g) : residue f c = residue g c := by
  symm
  apply Tendsto.limUnder_eq
  apply (residue_tendsto hf).congr'
  filter_upwards [self_mem_nhdsWithin, small_circles h] with r hr he
  rw [circleIntegral.integral_congr (le_of_lt (show 0 < r from hr)) (show EqOn f g _ from
    fun _ hz => he _ hz)]

lemma residue_regular {c : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f c) (hc : ContinuousAt f c) :
    residue f c = 0 := by
  apply simple_residue hf
  have hd : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 (c - c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _
  simpa using hd.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Metric Set
open scoped Topology

structure Principal (a u : ℝ) (c : ℂ) (p : ℂ → ℂ) : Prop where
  mer : ∀ z, MeromorphicAt p z
  diff : ∀ z, z ≠ c → DifferentiableAt ℂ p z
  integral : boundary a u p = tau * residue p c

variable {a u : ℝ} {c : ℂ}

lemma Principal.edges {p} (h : Principal a u c p) (hc : inside a u c) : Edges a u p :=
  fun z hz => (h.diff z (inside_off hc hz)).continuousAt

lemma Principal.add {p q} (hp : Principal a u c p) (hq : Principal a u c q)
    (hc : inside a u c) : Principal a u c (p + q) where
  mer z := (hp.mer z).add (hq.mer z)
  diff z hz := (hp.diff z hz).add (hq.diff z hz)
  integral := by rw [boundary_add (hp.edges hc) (hq.edges hc), residue_add (hp.mer c)
                       (hq.mer c), hp.integral, hq.integral, mul_add]

lemma Principal.scale {p} (hp : Principal a u c p) (b : ℂ) :
    Principal a u c (fun z => b * p z) where
  mer z := (MeromorphicAt.const b z).mul (hp.mer z)
  diff z hz := (hp.diff z hz).const_mul _
  integral := by rw [boundary_mul, residue_mul b (hp.mer c), hp.integral, mul_left_comm]

lemma principal_zero (a u : ℝ) (c : ℂ) : Principal a u c (fun _ => 0) where
  mer z := .const _ _
  diff _ _ := differentiableAt_const _
  integral := by
    rw [residue_regular (.const _ _) continuousAt_const]
    simp [boundary, B, V]

lemma pole_meromorphic (c : ℂ) (n : ℕ) (z : ℂ) : MeromorphicAt (powerPole c n) z :=
  (((MeromorphicAt.id z).sub (.const c z)).pow (n + 1)).inv

lemma principal_pole (hc : inside a u c) (n : ℕ) : Principal a u c (powerPole c n) where
  mer := pole_meromorphic c n
  diff _ hz := pole_diff n hz
  integral := by
    have he := pole_meromorphic c n c
    cases n with
    | zero =>
      have hr : residue (powerPole c 0) c = 1 := by
        apply simple_residue he
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [powerPole, sub_ne_zero.mpr (show z ≠ c from hz)]
      rw [hr, mul_one]
      unfold powerPole
      simpa using boundary_simple hc
    | succ n =>
      have hr : residue (powerPole c (n + 1)) c = 0 := by
        apply Tendsto.limUnder_eq
        apply tendsto_const_nhds.congr'
        filter_upwards with r
        have hh := circleIntegral.integral_sub_zpow_of_ne
          (n := -((n + 1 + 1 : ℕ) : ℤ)) (by omega) c c r
        simp only [zpow_neg, zpow_natCast] at hh
        unfold powerPole
        rw [hh, zero_div]
      rw [hr, mul_zero, boundary_higher hc]

lemma decompose_aux (hc : inside a u c) (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g c) :
    ∃ p r, Principal a u c p ∧ AnalyticAt ℂ r c ∧
      ∀ z : ℂ, z ≠ c → g z / (z - c) ^ n = p z + r z := by
  induction n generalizing g with
  | zero => exact ⟨_, g, principal_zero a u c, hg, fun z _ => by simp⟩
  | succ n ih =>
    have hd : AnalyticAt ℂ (dslope g c) c := by
      obtain ⟨_, hp⟩ := hg
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    obtain ⟨p, r, hp, hr, he⟩ := ih hd
    refine ⟨_, r, ((principal_pole hc n).scale (g c)).add hp hc, hr, ?_⟩
    intro z hz
    simp only [Pi.add_apply, add_assoc, ← he z hz, dslope_of_ne g hz, slope, vsub_eq_sub,
      smul_eq_mul, powerPole, pow_succ]
    field_simp [sub_ne_zero.mpr hz]
    ring

lemma decompose (hc : inside a u c) {f : ℂ → ℂ} (hf : MeromorphicAt f c) :
    ∃ p r, Principal a u c p ∧ AnalyticAt ℂ r c ∧ ∀ z : ℂ, z ≠ c → f z = p z + r z := by
  obtain ⟨n, hg⟩ := hf
  obtain ⟨p, r, hp, hr, h⟩ := decompose_aux hc n hg
  refine ⟨p, r, hp, hr, fun z hz => ?_⟩
  rw [← h z hz, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Set
open scoped Topology

def box (a u : ℝ) (z : ℂ) := z.re ∈ uIcc a 2 ∧ z.im ∈ uIcc (-u) u

lemma empty_rect {a u : ℝ} {f : ℂ → ℂ}
    (h : ∀ z, box a u z → DifferentiableAt ℂ f z) : boundary a u f = 0 := by
  have he := integral_boundary_rect_eq_zero_of_differentiableOn f (point a (-u)) (point 2 u)
    (fun z hz => (h z (by simpa only [box, re_point, im_point] using! hz)).differentiableWithinAt)
  simpa only [boundary, B, V, re_point, im_point, smul_eq_mul] using! he

lemma rect_residue {a u : ℝ} (S : Finset ℂ) (hi : ∀ c ∈ S, inside a u c)
    (f : ℂ → ℂ) (hf : ∀ z, MeromorphicAt f z) (hed : Edges a u f)
    (hd : ∀ z, box a u z → z ∉ S → DifferentiableAt ℂ f z) :
    boundary a u f = tau * ∑ c ∈ S, residue f c := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty, mul_zero]
    exact empty_rect (fun z hz => hd z hz (by simp))
  | @insert c S hcs ih =>
    have hc := hi c (Finset.mem_insert_self ..)
    obtain ⟨p, r, hp, hr, he⟩ := decompose hc (hf c)
    have he' (z : ℂ) (hz : z ≠ c) : f - p =ᶠ[𝓝 z] r := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      rw [Pi.sub_apply, he w hw, add_sub_cancel_left]
    have hm (z : ℂ) : MeromorphicAt r z := by
      rcases eq_or_ne z c with rfl | hz
      · exact hr.meromorphicAt
      exact ((hf z).sub (hp.mer z)).congr
        (eventually_nhdsWithin_of_eventually_nhds (he' z hz))
    have hpi := hp.edges hc
    have hre : Edges a u r := by
      intro z hz
      exact ((hed z hz).sub (hpi z hz)).congr (he' z (inside_off hc hz))
    have hrd (z : ℂ) (hz : box a u z) (hn : z ∉ S) : DifferentiableAt ℂ r z := by
      rcases eq_or_ne z c with rfl | hne
      · exact hr.differentiableAt
      exact ((hd z hz (by simp [hne, hn])).sub (hp.diff z hne)).congr_of_eventuallyEq
        (he' z hne).symm
    have heq (z : ℂ) : residue f z = residue p z + residue r z := by
      rw [← residue_add (hp.mer z) (hm z)]
      apply residue_germ (hf z)
      rcases eq_or_ne z c with rfl | hz
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact he w hw
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (eventually_ne_nhds hz)] with w hw
        exact he w hw
    have hsum : ∑ z ∈ S, residue f z = ∑ z ∈ S, residue r z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hn : z ≠ c := fun he => hcs (he ▸ hz)
      rw [heq, residue_regular (hp.mer z) (hp.diff z hn).continuousAt, zero_add]
    have hbc : boundary a u f = boundary a u (p + r) :=
      boundary_congr fun z hz => he z (inside_off hc hz)
    rw [hbc, boundary_add hpi hre, hp.integral,
      ih (fun z hz => hi z (Finset.mem_insert_of_mem hz)) r hm hre hrd,
      Finset.sum_insert hcs, hsum, heq, residue_regular (hm c) hr.continuousAt,
      add_zero, mul_add]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Set

def nontriv (T : ℝ) := (zeros T).image (fun z => z / 2)
def negatives (n : ℕ) := (Finset.range (32 + 2 * n)).image center
def poles (T : ℝ) (n : ℕ) := insert (0 : ℂ)
  (insert 1 (insert (1 / 2) (nontriv T ∪ negatives n)))

lemma nt_range {T : ℝ} {z : ℂ} (h : z ∈ nontriv T) :
    0 < z.re ∧ z.re < 1 / 2 ∧ |z.im| < T / 2 := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_, h1, h2, ht⟩ := (mem_zeros T w).mp hw
  rw [div_ofNat_re, div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma neg_range {n : ℕ} {z : ℂ} (h : z ∈ negatives n) :
    left n < z.re ∧ z.re < 0 ∧ z.im = 0 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
  have h' : (k : ℝ) + 1 ≤ 32 + 2 * n := by exact_mod_cast Finset.mem_range.mp hk
  simp only [center, neg_re, add_re, one_re, natCast_re, left]
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k], by simp⟩

lemma poles_inside {T : ℝ} (ht : 0 < T) (n : ℕ) :
    ∀ c ∈ poles T n, inside (left n) (T / 2) c := by
  have hL : left n < 0 := by unfold left; linarith [Nat.cast_nonneg (α := ℝ) n]
  intro z hz
  simp only [poles, Finset.mem_insert, Finset.mem_union] at hz
  unfold inside
  rcases hz with rfl | rfl | rfl | h | h
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · obtain ⟨h1, h2, h3⟩ := nt_range h
    rw [abs_lt] at h3
    exact ⟨by linarith, by linarith, h3⟩
  · obtain ⟨h1, h2, h3⟩ := neg_range h
    exact ⟨h1, by linarith, by linarith, by linarith⟩

lemma poles_sum {x : ℝ} (hx : 0 < x) (T : ℝ) (n : ℕ) :
    ∑ z ∈ poles T n, residue (F x) z =
      poleSum x + stripSum x T + ∑ k ∈ Finset.range (32 + 2 * n), trivial x k := by
  have hn (z : ℂ) (hz : z.re = 0 ∨ 1 / 2 ≤ z.re) :
      z ∉ (nontriv T ∪ negatives n) := by
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨h1, h2, _⟩ := nt_range hm
      rcases hz with he | he <;> linarith
    · have h := (neg_range hm).2.1
      rcases hz with he | he <;> linarith
  have hd : Disjoint (nontriv T) (negatives n) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (nt_range h1).1.not_gt (neg_range h2).2.1
  have h0 : (0 : ℂ) ∉ insert 1 (insert (1 / 2) (nontriv T ∪ negatives n)) := by
    simp only [Finset.mem_insert]
    exact fun h => h.elim zero_ne_one (fun h' => h'.elim (by norm_num) (hn 0 (by simp)))
  have h1 : (1 : ℂ) ∉ insert (1 / 2) (nontriv T ∪ negatives n) := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (by norm_num) (hn 1 (by norm_num))
  have hi : Function.Injective center := by
    intro i j h
    simpa [center] using h
  rw [poles, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert
    (hn _ (by norm_num)), Finset.sum_union hd, residue_zero hx, residue_one hx, residue_half hx,
    zero_add, nontriv, negatives, Finset.sum_image (fun _ _ _ _ h => div_left_inj'
      (by norm_num : (2 : ℂ) ≠ 0) |>.mp h), Finset.sum_image hi.injOn]
  simp only [poleSum, stripSum, R, trivial_eq]
  ring

lemma F_bad {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ¬DifferentiableAt ℂ (F x) z) :
    z = 0 ∨ z = 1 ∨ z = 1 / 2 ∨ 2 * z ∈ riemannZetaZeros := by
  by_contra! h
  exact hz (F_diff hx h.1 h.2.1 (fun he => h.2.2.1 (by linear_combination he / 2)) h.2.2.2)

lemma F_off {x T : ℝ} (hx : 0 < x) (ht : Avoid T) (n : ℕ) (z : ℂ)
    (hb : box (left n) (T / 2) z) (hn : z ∉ poles T n) :
    DifferentiableAt ℂ (F x) z := by
  by_contra hd
  apply hn
  simp only [poles, Finset.mem_insert, Finset.mem_union]
  rcases F_bad hx hd with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  right; right; right
  unfold box at hb
  have hl : left n < 0 := by unfold left; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [uIcc_of_le (by linarith : left n ≤ 2), uIcc_of_le (by linarith [ht.1] :
    -(T / 2) ≤ T / 2)] at hb
  rcases zero_classification h with ⟨hp, hq⟩ | ⟨k, hk⟩
  · left
    refine Finset.mem_image.mpr ⟨2 * z, (mem_zeros T _).mpr ⟨h, hp, hq, ?_⟩,
      by ring⟩
    refine lt_of_le_of_ne ?_ (ht.2 _ h)
    rw [abs_le]
    norm_num
    constructor <;> linarith [hb.2.1, hb.2.2]
  · right
    have he : center k = z := by unfold center; linear_combination -hk / 2
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, he⟩
    have hl' := hb.1.1
    rw [← he] at hl'
    simp only [center, neg_re, add_re, natCast_re, one_re, left] at hl'
    exact_mod_cast (show (k : ℝ) < 32 + 2 * n by linarith)

lemma F_edges {x T : ℝ} (hx : 0 < x) (ht : Avoid T) (n : ℕ) :
    Edges (left n) (T / 2) (F x) := by
  intro z hz
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  rcases hz with he | he | he
  · apply left_diff hx (by rw [he]; unfold left; linarith [Nat.cast_nonneg (α := ℝ) n])
    intro k hk
    apply left_ne n z.im k
    rw [← he, point, re_add_im, hk]
  · by_contra hd
    rcases F_bad hx hd with rfl | rfl | rfl | h
    · norm_num at he
    · norm_num at he
    · norm_num at he
    exact riemannZeta_ne_zero_of_one_le_re (s := 2 * z) (by norm_num [he]) h
  · have hi : |z.im| = T / 2 := by
      rcases he with he | he <;> rw [he] <;> simp [abs_of_pos (div_pos ht.1 two_pos)]
    have hn : z.im ≠ 0 := by intro h; rw [h, abs_zero] at hi; linarith [ht.1]
    by_contra hd
    rcases F_bad hx hd with rfl | rfl | rfl | h
    · simp at hn
    · simp at hn
    · norm_num at hn
    apply ht.2 _ h
    norm_num [abs_mul, hi]
    linarith

theorem rectangle_formula : RectFormula := by
  intro x T hx ht n
  have hx0 : 0 < x := by linarith
  have he := rect_residue (poles T n) (poles_inside ht.1 n) (F x)
    (F_meromorphic hx0) (F_edges hx0 ht n) (F_off hx0 ht n)
  rw [poles_sum hx0] at he
  apply mul_left_cancel₀ tau_ne
  rw [← he, boundary, rightSide, mul_add, mul_div_cancel₀ _ tau_ne, mul_sub]
  have hp := mul_ne_zero (two_ne_zero (α := ℂ)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h (z : ℂ) : tau * (z / (2 * Real.pi)) = I * z := by
    unfold tau
    rw [mul_comm _ I, mul_assoc, mul_div_cancel₀ _ hp]
  rw [h, h]
  ring

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Complex Filter Set OMA.S_mo_264815
open scoped Topology ComplexConjugate

def RatioHeights : Prop :=
  ∃ C : ℝ → ℝ, Tendsto C atTop (𝓝 0) ∧
    ∀ᶠ A in atTop, ∃ T ∈ Icc A (2 * A), Avoid T ∧
      ∀ a ∈ Icc (-3 : ℝ) 2,
        ‖riemannZeta (point a (T / 2)) / riemannZeta (2 * point a (T / 2))‖ ≤ C A * T

lemma avoid_of_line {T : ℝ} (ht : 0 < T)
    (h : ∀ σ ∈ Ioo (0 : ℝ) 1, riemannZeta (point σ T) ≠ 0) : Avoid T := by
  refine ⟨ht, fun ρ hρ he => ?_⟩
  rcases zero_classification hρ with hstrip | ⟨k, rfl⟩
  · apply h ρ.re hstrip
    rw [mem_riemannZetaZeros] at hρ
    rcases (abs_eq ht.le).mp he with hp | hn
    · rw [← hp, point, re_add_im, hρ]
    · have hc : point ρ.re T = conj ρ := by
        apply Complex.ext
        · simp
        · simp [hn]
      rw [hc, riemannZeta_conj, hρ, map_zero]
  · norm_num at he
    linarith

lemma ratio_of_product {A T d : ℝ} (hA : A ≤ T) (hT : T ≤ 2 * A) (ht : 0 < T)
    (h : ∀ σ ∈ Ioo (0 : ℝ) 1, riemannZeta (point σ T) ≠ 0)
    (hb : ∀ a ∈ Icc (-3 : ℝ) 2,
      ‖riemannZeta (point a (T / 2))‖ ≤ d * T * ‖riemannZeta (point (2 * a) T)‖)
    (hd : 0 ≤ d) :
    ∃ U ∈ Icc A (2 * A), Avoid U ∧ ∀ a ∈ Icc (-3 : ℝ) 2,
      ‖riemannZeta (point a (U / 2)) / riemannZeta (2 * point a (U / 2))‖ ≤ d * U := by
  refine ⟨T, ⟨hA, hT⟩, avoid_of_line ht h, fun a ha => ?_⟩
  rw [norm_div, show 2 * point a (T / 2) = point (2 * a) T by unfold point; push_cast; ring]
  by_cases hz : riemannZeta (point (2 * a) T) = 0
  · rw [hz, norm_zero, div_zero]
    positivity
  exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (hb a ha)

lemma norm_reflect {x : ℝ} (hx : 0 < x) (a t : ℝ) : ‖F x (point a (-t))‖ = ‖F x (point a t)‖ := by
  have h : point a (-t) = conj (point a t) := by simp [point]
  have h' : 2 * conj (point a t) = conj (2 * point a t) := by rw [map_mul, map_ofNat]
  rw [F, F, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
  have he : ‖(x : ℂ) ^ point a (-t)‖ = ‖(x : ℂ) ^ point a t‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos hx,
      norm_cpow_eq_rpow_re_of_pos hx, re_point, re_point]
  rw [he, h, h', riemannZeta_conj, riemannZeta_conj, norm_conj, norm_conj, norm_conj]

lemma extend_small {x t C : ℝ} (hx : 1 / 2 ≤ x) (ht : 32 ≤ |t|)
    (h : ∀ a ∈ Icc (-3 : ℝ) 2, ‖F x (point a t)‖ ≤ C) : Small x t C := by
  have hh (n : ℕ) : ∀ a ∈ Icc (-3 - 2 * (n : ℝ)) 2, ‖F x (point a t)‖ ≤ C := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro a ha
      by_cases h0 : -3 ≤ a
      · exact h a ⟨h0, ha.2⟩
      have h1 := ha.1
      push_cast at h1
      have hb := ih (a + 2) ⟨by linarith, by linarith⟩
      have hc := contract_far hx (s := point (a + 2) t) (by rw [re_point]; linarith)
        (.inr (by rwa [im_point]))
      rw [show point (a + 2) t - 2 = point a t by unfold point; push_cast; ring] at hc
      linarith [norm_nonneg (F x (point (a + 2) t))]
  intro a ha
  exact hh 16 a ⟨(by norm_num [left] : -3 - 2 * (↑(16 : ℕ) : ℝ) ≤ left 1).trans ha.1, ha.2⟩

lemma ratio_controls {x T d M : ℝ} (hx : 1 / 2 ≤ x) (ht : 64 ≤ T)
    (hm : ∀ a ∈ Icc (-3 : ℝ) 2, x ^ a ≤ M)
    (hr : ∀ a ∈ Icc (-3 : ℝ) 2,
      ‖riemannZeta (point a (T / 2)) / riemannZeta (2 * point a (T / 2))‖ ≤ d * T) :
    Small x (-(T / 2)) (2 * (d * M)) ∧ Small x (T / 2) (2 * (d * M)) := by
  have hx0 : 0 < x := by linarith
  have ht' : 32 ≤ |T / 2| := by linarith [le_abs_self (T / 2)]
  have h : Small x (T / 2) (2 * (d * M)) := by
    apply extend_small hx ht'
    intro a ha
    let s := point a (T / 2)
    have he : F x s = (riemannZeta s / riemannZeta (2 * s)) * (x : ℂ) ^ s / s := by
      unfold F
      ring
    have hle : T / 2 ≤ ‖s‖ := by simpa [s] using im_le_norm s
    change ‖F x s‖ ≤ _
    rw [he, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, show s.re = a from re_point ..]
    have hh := (norm_nonneg _).trans (hr a ha)
    refine (div_le_div₀ (mul_nonneg hh ((Real.rpow_pos_of_pos hx0 a).le.trans (hm a ha)))
      (mul_le_mul (hr a ha) (hm a ha) (by positivity) hh)
      (by linarith : 0 < T / 2) hle).trans_eq ?_
    field_simp [show T ≠ 0 by linarith]
  exact ⟨fun a ha => (norm_reflect hx0 a _).trans_le (h a ha), h⟩

theorem good_of_ratio (hr : RatioHeights) : GoodHeights := by
  obtain ⟨C, hc, ha⟩ := hr
  obtain ⟨H, hH⟩ := eventually_atTop.1 (ha.and (eventually_ge_atTop 64))
  have h64 := (hH H le_rfl).2
  have hp : 0 < H := by linarith
  have he (j : ℕ) := hH (2 ^ j * H) (le_mul_of_one_le_left hp.le (one_le_pow₀ one_le_two))
  choose T hT ht hb using fun j => (he j).1
  refine ⟨H, T, hp, fun j => ⟨(hT j).1, ?_⟩, ht, ?_⟩
  · rw [pow_succ', mul_assoc]
    exact (hT j).2
  intro m
  have hm : 1 / 2 ≤ half m := by unfold half; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hv : Continuous (fun a : ℝ => half m ^ a) :=
    Real.continuous_const_rpow (half_pos m).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hv.continuousOn
  have hM' (a : ℝ) (h : a ∈ Icc (-3 : ℝ) 2) : half m ^ a ≤ M :=
    (le_abs_self _).trans (hM a h)
  refine ⟨fun j => 2 * (C (2 ^ j * H) * M), ?_, Eventually.of_forall fun j =>
    ratio_controls hm ((he j).2.trans (hT j).1) hM' (hb j)⟩
  have hc' := hc.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    ).atTop_mul_const hp)
  simpa using (hc'.mul_const M).const_mul 2

theorem reduce (hr : RatioHeights) :
    ∃ (H : ℝ) (T : ℕ → ℝ) (zeros : ℕ → Finset ℂ),
      0 < H ∧
      (∀ j : ℕ, 2 ^ j * H ≤ T j ∧ T j ≤ 2 ^ (j + 1) * H) ∧
      (∀ (j : ℕ) (ρ : ℂ), ρ ∈ zeros j ↔
        ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T j) ∧
      ∀ m : ℕ,
        let x : ℝ := (m : ℝ) + 1 / 2
        ∃ (R : ℂ → ℂ) (strip trivialZeros : ℂ),
          (∀ ρ ∈ riemannZetaZeros, HasZeroResidue x ρ (R ρ)) ∧
          Tendsto (fun j => ∑ ρ ∈ zeros j, R ρ) atTop (𝓝 strip) ∧
          HasSum (fun k : ℕ => R (-(2 * ((k : ℂ) + 1)))) trivialZeros ∧
          (∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius n : ℂ) ^ 2) =
            1 + (x : ℂ) / riemannZeta 2 + strip + trivialZeros :=
  finish rectangle_formula (good_of_ratio hr)

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real Set MeasureTheory Filter Asymptotics
open scoped Topology

def saw (x : ℝ) := (Ioi (1 : ℝ)).indicator Int.fract x
def wave (x : ℝ) : ℂ := saw x

lemma saw_meas : Measurable saw :=
  measurable_fract.indicator measurableSet_Ioi

lemma saw_range (x : ℝ) : 0 ≤ saw x ∧ saw x ≤ 1 := by
  unfold saw
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem hx]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [indicator_of_notMem hx]
  exact ⟨le_rfl, zero_le_one⟩

lemma wave_norm (x : ℝ) : ‖wave x‖ = saw x := by
  rw [wave, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (saw_range _).1]

lemma wave_loc : LocallyIntegrableOn wave (Ioi 0) := by
  apply (continuous_const (y := (1 : ℝ))).continuousOn.locallyIntegrableOn
    measurableSet_Ioi |>.mono (Complex.continuous_ofReal.measurable.comp saw_meas).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖wave x‖ ≤ ‖(1 : ℝ)‖
    rw [wave_norm, norm_one]
    exact (saw_range x).2

lemma wave_top : wave =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  apply isBigO_of_le
  intro x
  simpa [wave_norm] using (saw_range x).2

lemma wave_bottom (b : ℝ) : wave =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
  have he : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt hx)
  simp [wave_norm, saw, he]

lemma wave_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent wave (-s) :=
  mellinConvergent_of_isBigO_rpow wave_loc wave_top (by simp [hs])
    (wave_bottom (-s.re - 1)) (by rw [Complex.neg_re]; linarith)

lemma wave_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin wave) (-s) :=
  mellin_differentiableAt_of_isBigO_rpow wave_loc wave_top (by simp [hs])
    (wave_bottom (-s.re - 1)) (by rw [Complex.neg_re]; linarith)

lemma wave_tail (s : ℂ) :
    mellin wave (-s) = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * wave x := by
  have hi : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one)
  have hh := setIntegral_indicator (μ := volume) measurableSet_Ioi (s := Ioi (0 : ℝ))
    (f := fun x : ℝ => (x : ℂ) ^ (-s - 1) * wave x) (t := Ioi (1 : ℝ))
  rw [hi] at hh
  rw [mellin, ← hh]
  all_goals
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    by_cases h : x ∈ Ioi (1 : ℝ) <;> simp [h, wave, saw]

lemma zeta_euler_right {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s - 1) - mellin wave (-s)) := by
  have hb : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    apply isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  have he : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have hi := integrableOn_Ioi_cpow_of_lt he zero_lt_one
  have hw : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * wave x) (Ioi 1) := by
    have hu := wave_convergent (by linarith : 0 < s.re)
    unfold MellinConvergent at hu
    simp only [smul_eq_mul] at hu
    exact hu.mono_set (Ioi_subset_Ioi zero_le_one)
  have hpow : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt he zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' _ zero_le_one hs hb,
    ← hpow, wave_tail, ← integral_sub hi hw]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  have hw' : wave x = (x : ℂ) - ⌊x⌋₊ := by
    rw [wave, saw, indicator_of_mem hx, Int.fract, ← Int.natCast_floor_eq_floor hx'.le]
    push_cast
    rfl
  have hsum : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℕ → ℂ) k) = (⌊x⌋₊ : ℂ) := by
    simp [Nat.card_Icc]
  have hmul : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
    have hu := Complex.cpow_add (-s - 1) 1 (Complex.ofReal_ne_zero.mpr hx'.ne')
    rwa [sub_add_cancel, Complex.cpow_one] at hu
  dsimp only
  rw [hsum, hw', hmul, show -(s + 1) = -s - 1 by ring]
  ring

theorem zeta_euler {s : ℂ} (hs : 0 < s.re) (hi : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) - mellin wave (-s)) := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  have hn (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    rintro rfl
    have : 0 < (1 : ℂ).im := hz.2
    simp at this
  have hf : AnalyticOnNhd ℂ riemannZeta U := fun z hz => analyticOn_riemannZeta z (hn z hz)
  have hg : AnalyticOnNhd ℂ (fun z => z * (1 / (z - 1) - mellin wave (-z))) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hd : DifferentiableAt ℂ (fun w => mellin wave (-w)) z :=
      (wave_diff hz.1).comp z differentiableAt_id.neg
    exact (differentiableAt_id.mul ((differentiableAt_const (x := z) (c := (1 : ℂ)) |>.div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr (hn z hz))).sub hd)).differentiableWithinAt
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hc (z₀ := point 2 1)
    ⟨by simp, by simp⟩ ?_ (show s ∈ U from ⟨hs, hi⟩)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by simp : 1 < (point 2 1).re))] with z hz
  exact zeta_euler_right hz

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real Set MeasureTheory Filter

lemma saw_rise {x y : ℝ} (h : x ≤ y) : saw y - saw x ≤ y - x := by
  by_cases hx : 1 < x
  · have hy := hx.trans_le h
    simp only [saw, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx),
      indicator_of_mem (show y ∈ Ioi (1 : ℝ) from hy), Int.fract]
    linarith [show (⌊x⌋ : ℝ) ≤ ⌊y⌋ by exact_mod_cast Int.floor_mono h]
  by_cases hy : 1 < y
  · have hf : (1 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.le_floor.mpr (by simpa using hy.le : (↑(1 : ℤ) : ℝ) ≤ y)
    have he : saw y = y - ⌊y⌋ := indicator_of_mem (show y ∈ Ioi (1 : ℝ) from hy) _
    linarith [(saw_range x).1]
  have he : saw y = 0 := indicator_of_notMem (show y ∉ Ioi (1 : ℝ) from hy) _
  linarith [(saw_range x).1]

lemma saw_shift {p h : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (u : ℝ) :
    (saw (exp (-u)) - saw (exp (-(u + h)))) ^ 2 ≤
      saw (exp (-(u + h))) - saw (exp (-u)) + 2 * (h * exp (-u)) ^ p := by
  let x := exp (-(u + h))
  let y := exp (-u)
  have hxy : x ≤ y := exp_le_exp.mpr (by linarith)
  have hr : y - x ≤ h * y := by
    unfold x y
    rw [neg_add, exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-h)) (exp_pos (-u)).le]
  have hu : saw y - saw x ≤ 1 := by linarith [(saw_range y).2, (saw_range x).1]
  have hl : -1 ≤ saw y - saw x := by linarith [(saw_range y).1, (saw_range x).2]
  have hy : 0 < y := exp_pos _
  have hk : saw y - saw x ≤ (h * y) ^ p := by
    rcases le_total (h * y) 1 with h1 | h1
    · refine ((saw_rise hxy).trans hr).trans ?_
      simpa using rpow_le_rpow_of_exponent_ge (mul_pos hh hy) h1 hp'
    exact hu.trans (one_le_rpow h1 hp.le)
  change (saw y - saw x) ^ 2 ≤ saw x - saw y + 2 * (h * y) ^ p
  rcases le_total (saw y) (saw x) with h0 | h0
  · nlinarith [rpow_pos_of_pos (mul_pos hh hy) p]
  nlinarith

def tilt (σ u : ℝ) := exp (σ * u) * saw (exp (-u))
def dwave (h : ℝ) (x : ℝ) := wave x - wave (exp (-h) * x)
def signal (σ h u : ℝ) := exp (σ * u) • dwave h (exp (-u))

lemma tilt_nonneg (σ u : ℝ) : 0 ≤ tilt σ u :=
  mul_nonneg (exp_pos _).le (saw_range _).1

lemma saw_zero {u : ℝ} (hu : 0 ≤ u) : saw (exp (-u)) = 0 :=
  indicator_of_notMem (show exp (-u) ∉ Ioi (1 : ℝ) from
    not_lt.mpr (exp_le_one_iff.mpr (by linarith))) _

lemma tilt_integrable {σ : ℝ} (hs : 0 < σ) : Integrable (tilt σ) := by
  have he := (integrableOn_exp_mul_Iic hs 0).integrable_indicator measurableSet_Iic
  have hm : Measurable (tilt σ) := by
    unfold tilt
    exact Measurable.mul (by fun_prop) (saw_meas.comp (by fun_prop))
  apply he.mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (tilt_nonneg _ _)]
  by_cases h : u ∈ Iic (0 : ℝ)
  · rw [indicator_of_mem h, tilt]
    exact mul_le_of_le_one_right (exp_pos _).le (saw_range _).2
  rw [indicator_of_notMem h, tilt, saw_zero (not_le.mp h).le, mul_zero]

lemma signal_norm (σ h u : ℝ) :
    ‖signal σ h u‖ = |tilt σ u - exp (-(σ * h)) * tilt σ (u + h)| := by
  have he : exp (-(σ * h)) * exp (σ * (u + h)) = exp (σ * u) := by
    rw [← exp_add]; ring_nf
  rw [signal, norm_smul, dwave, wave, wave, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, tilt, tilt, ← mul_assoc, he,
    ← exp_add, show -h + -u = -(u + h) by ring, mul_sub]

lemma signal_meas (σ h : ℝ) : Measurable (signal σ h) := by
  have hw : Measurable wave := Complex.continuous_ofReal.measurable.comp saw_meas
  have hd : Measurable (dwave h) := hw.sub (hw.comp (by fun_prop : Measurable (fun x : ℝ => exp (-h) * x)))
  unfold signal
  exact Measurable.smul (by fun_prop : Measurable (fun u : ℝ => exp (σ * u)))
    (hd.comp (by fun_prop : Measurable (fun u : ℝ => exp (-u))))

lemma signal_integrable {σ : ℝ} (hs : 0 < σ) (h : ℝ) : Integrable (signal σ h) := by
  have hi := tilt_integrable hs
  have hj : Integrable (fun u => tilt σ (u+h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hi
  refine (hi.sub (hj.const_mul (exp (-(σ*h))))).mono (signal_meas _ _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by rw [signal_norm]; exact le_rfl

def major (σ h p u : ℝ) := exp (-(2 * σ * h)) * tilt (2 * σ) (u+h) - tilt (2 * σ) u +
  (2 * h ^ p) * (Iic 0).indicator (fun v => exp ((2 * σ - p) * v)) u

lemma signal_major {p h : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (σ u : ℝ) :
    ‖signal σ h u‖ ^ 2 ≤ major σ h p u := by
  rw [signal_norm, sq_abs, major, tilt, tilt, tilt, tilt]
  by_cases hu : u ∈ Iic (0 : ℝ)
  · rw [indicator_of_mem hu]
    have he (a : ℝ) : exp (-(a * h)) * exp (a * (u + h)) = exp (a * u) := by
      rw [← exp_add]; ring_nf
    rw [← mul_assoc, he, ← mul_assoc, he, ← mul_sub, mul_pow, ← exp_nat_mul]
    have h1 := mul_le_mul_of_nonneg_left (saw_shift hp hp' hh u) (exp_pos (2 * σ * u)).le
    rw [Real.mul_rpow hh.le (exp_pos _).le, ← exp_mul] at h1
    rw [show (2 * σ - p) * u = 2 * σ * u + (-u * p) by ring, exp_add]
    push_cast
    rw [← mul_assoc (2 : ℝ) σ u]
    linarith only [h1]
  have hu' : 0 ≤ u := (lt_of_not_ge (show ¬u ≤ 0 from hu)).le
  rw [indicator_of_notMem hu, saw_zero hu', saw_zero (by linarith : 0 ≤ u + h)]
  simp

lemma major_integral {σ h p : ℝ} (hs : 0 < σ) (hh : 0 < h) (hp : p < 2 * σ) :
    Integrable (major σ h p) ∧ ∫ u, major σ h p u ≤ 2 * h ^ p / (2 * σ - p) := by
  have hi := tilt_integrable (show 0 < 2 * σ by positivity)
  have hj : Integrable (fun u => tilt (2 * σ) (u+h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hi
  have hk := (integrableOn_exp_mul_Iic (sub_pos.mpr hp) 0).integrable_indicator measurableSet_Iic
  have hb : Integrable (fun u => exp (-(2 * σ * h)) * tilt (2 * σ) (u+h) - tilt (2 * σ) u) := (hj.const_mul (exp (-(2 * σ * h)))).sub hi
  have hc := hk.const_mul (2 * h ^ p)
  refine ⟨hb.add hc, ?_⟩
  unfold major
  rw [integral_add hb hc, integral_sub (hj.const_mul _) hi, integral_const_mul,
    integral_add_right_eq_self, integral_const_mul, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic (sub_pos.mpr hp), mul_zero, exp_zero, ← mul_div_assoc, mul_one]
  apply add_le_of_nonpos_left
  exact sub_nonpos.mpr (mul_le_of_le_one_left (integral_nonneg (tilt_nonneg _))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

theorem signal_energy {σ h p : ℝ} (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : p < 2 * σ) :
    Integrable (fun x => ‖signal σ h x‖ ^ 2) ∧
      ∫ x, ‖signal σ h x‖ ^ 2 ≤ 2 * h ^ p / (2 * σ - p) := by
  have hm := major_integral (by linarith : 0 < σ) hh hs
  have hi : Integrable (fun x => ‖signal σ h x‖ ^ 2) := by
    refine hm.1.mono' ((signal_meas σ h).norm.pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact signal_major hp hp' hh σ x
  exact ⟨hi, (integral_mono hi hm.1 (signal_major hp hp' hh σ)).trans hm.2⟩

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real MeasureTheory Filter FourierTransform SchwartzMap
open scoped RealInnerProductSpace ContDiff

lemma transform_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma transform_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    ∫ x, (𝓕 g) x • f x = ∫ x, g x • 𝓕 f x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) continuous_fourierChar continuous_inner g.integrable hf

lemma transform_ae {f : ℝ → ℂ} (hf : Integrable f) (hg : MemLp f 2) :
    (fun x : ℝ => (𝓕 hg.toLp : Lp (α := ℝ) ℂ 2) x) =ᵐ[volume] 𝓕 f := by
  let F := hg.toLp
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num)) (transform_continuous hf).locallyIntegrable
  intro g hg' hc
  have h1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := h1.toSchwartzMap h2
  have he := congrArg (fun d : 𝓢'(ℝ, ℂ) => d G) (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
  have hh : (∫ x, (𝓕 G) x • F x) = ∫ x, (𝓕 G) x • f x := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [show F x = f x from hx]
  rw [hh, transform_swap hf] at he
  simpa [G, F] using he.symm

lemma integral_square_lp (f : Lp (α := ℝ) ℂ 2) :
    ∫ x : ℝ, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [MeasureTheory.L2.inner_def] at he
  simp_rw [inner_self_eq_norm_sq_to_K] at he
  norm_cast at he

lemma transform_square {f : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable (fun x => ‖f x‖ ^ 2)) :
    Integrable (fun x => ‖𝓕 f x‖ ^ 2) ∧
      ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hm := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hg
  have he := transform_ae hf hm
  have ht : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 hm.toLp)).ae_eq he
  refine ⟨(memLp_two_iff_integrable_sq_norm ht.1).mp ht, ?_⟩
  calc
    _ = ∫ x, ‖(𝓕 hm.toLp) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [he] with x hx using congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm
    _ = ‖hm.toLp‖ ^ 2 := by rw [integral_square_lp, Lp.norm_fourier_eq]
    _ = ∫ x, ‖f x‖ ^ 2 := by
      rw [← integral_square_lp]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx using congrArg (fun z : ℂ => ‖z‖ ^ 2) hx

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open MeasureTheory Real Set FourierTransform

def spectrum (σ h t : ℝ) := 𝓕 (signal σ h) (t * (-(2 * Real.pi)⁻¹))

lemma spectrum_formula {σ : ℝ} (hs : 0 < σ) (h t : ℝ) :
    spectrum σ h t = (1 - Complex.exp ((-h : ℝ) * point σ t)) * mellin wave (-point σ t) := by
  have hw := wave_convergent (s := point σ t) (by rwa [re_point])
  have hh := (hasMellin_sub hw ((MellinConvergent.comp_mul_left (exp_pos (-h))).mpr hw)).2
  rw [mellin_comp_mul_left wave _ (exp_pos (-h)), neg_neg, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),
    ← Complex.ofReal_log (exp_pos _).le, log_exp, ← one_sub_mul] at hh
  rw [← hh, mellin_eq_fourier, Complex.neg_re, neg_neg, re_point,
    Complex.neg_im, im_point, show -t / (2 * Real.pi) = t * (-(2 * Real.pi)⁻¹) by ring]
  rfl

lemma spectrum_energy {σ h p : ℝ} (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : p < 2 * σ) :
    Integrable (fun t => ‖spectrum σ h t‖ ^ 2) ∧
    ∫ t, ‖spectrum σ h t‖ ^ 2 ≤ 16 * h ^ p / (2 * σ - p) := by
  have hi := signal_energy hh hp hp' hs
  have hj := transform_square (signal_integrable (by linarith : 0 < σ) h) hi.1
  have hn : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  refine ⟨hj.1.comp_mul_right' hn, ?_⟩
  change (∫ t : ℝ, (fun u => ‖𝓕 (signal σ h) u‖ ^ 2) (t * (-(2 * Real.pi)⁻¹))) ≤ _
  rw [Measure.integral_comp_mul_right (fun u => ‖𝓕 (signal σ h) u‖ ^ 2) (-(2 * Real.pi)⁻¹), inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity),
    smul_eq_mul, hj.2]
  refine (mul_le_mul (show 2 * Real.pi ≤ 8 by linarith [pi_lt_four]) hi.2
    (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).trans_eq ?_
  ring

lemma phase_lower {h t : ℝ} (hl : 1 / 32 ≤ h * t) (hu : h * t ≤ 1 / 2) (σ : ℝ) :
    1 / 64 ≤ ‖1 - Complex.exp ((-h : ℝ) * point σ t)‖ := by
  let w := Complex.exp ((h * t : ℝ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : w * (1 - Complex.exp ((-h : ℝ) * point σ t)) =
      w - Complex.exp ((-h * σ : ℝ) : ℂ) := by
    rw [mul_sub, mul_one]
    unfold w point
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [← one_mul ‖_‖, ← hw, ← norm_mul, he]
  apply le_trans _ (Complex.im_le_norm _)
  rw [Complex.sub_im, ← Complex.ofReal_exp, Complex.ofReal_im, sub_zero]
  unfold w
  rw [Complex.exp_im]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, exp_zero, one_mul]
  refine le_trans ?_ (mul_le_sin (by linarith : 0 ≤ h*t) (by linarith [pi_gt_three]))
  have hb : (1 : ℝ) / 2 ≤ 2 / Real.pi := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  nlinarith

lemma spectrum_control {A σ t : ℝ} (ha : 8 ≤ A) (hs : 0 < σ) (hs' : σ ≤ A)
    (ht : t ∈ Icc (A / 4) (4 * A)) :
    ‖riemannZeta (point σ t)‖ ^ 2 ≤
      800 + (320 * A) ^ 2 * 2 * ‖spectrum σ (1 / (8 * A)) t‖ ^ 2 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ha0 : 0 < A := by linarith
  let h := 1 / (8 * A)
  have hl : 1 / 32 ≤ h * t := by unfold h; field_simp; linarith [ht.1]
  have hu : h * t ≤ 1 / 2 := by unfold h; field_simp; linarith [ht.2]
  have hm : ‖mellin wave (-point σ t)‖ ≤ 64 * ‖spectrum σ h t‖ := by
    rw [spectrum_formula hs, norm_mul]
    linarith [mul_le_mul_of_nonneg_right (phase_lower hl hu σ) (norm_nonneg (mellin wave (-point σ t)))]
  have hd : A / 4 ≤ ‖point σ t - 1‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    simpa using ht.1
  have hi : ‖1 / (point σ t - 1)‖ ≤ 4 / A := by
    rw [norm_div, norm_one]
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hd).trans_eq ?_
    ring
  have hb : ‖point σ t‖ ≤ 5 * A := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [re_point, im_point, abs_of_pos hs, abs_of_pos ht0]
    linarith [ht.2]
  have he : ‖riemannZeta (point σ t)‖ ≤ 20 + 320 * A * ‖spectrum σ h t‖ := by
    rw [zeta_euler (by rwa [re_point]) (by rwa [im_point]), norm_mul]
    refine (mul_le_mul hb ((norm_sub_le ..).trans (add_le_add hi hm)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  change _ ≤ 800 + (320 * A) ^ 2 * 2 * ‖spectrum σ h t‖ ^ 2
  nlinarith [sq_nonneg (20 - 320 * A * ‖spectrum σ h t‖)]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Metric Set Filter MeromorphicOn

lemma count_nodes {c : ℂ} {r R M : ℝ} {g : ℂ → ℂ} (hr : 0 < r) (hR : r < R)
    (hM : 1 ≤ M) (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hc : g c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖g z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (hz : ∀ z ∈ s, g z = 0) :
    (s.card : ℝ) ≤ Real.log (M / ‖g c‖) / Real.log (R / r) := by
  classical
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (f := g) (r := r) (R := R)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos (hr.trans hR)])
    hM (by rwa [abs_of_pos (hr.trans hR)]) hc (by rwa [abs_of_pos (hr.trans hR)])
  rw [abs_of_pos hr] at hj
  let d := divisor g (closedBall c r)
  have hf := d.finiteSupport (isCompact_closedBall ..)
  have hg' := hg.mono (closedBall_subset_closedBall hR.le)
  have h0 : 0 ≤ d := hg'.divisor_nonneg
  have hd (z : ℂ) (h : z ∈ s) : 1 ≤ d z := by
    have hc' : c ∈ closedBall c r := mem_closedBall_self hr.le
    have hn := hg'.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c r).isPreconnected hc' (hs z h)
      (by rw [(hg' c hc').analyticOrderAt_eq_zero.mpr hc]; simp)
    have hp : analyticOrderAt g z ≠ 0 :=
      fun he => (hg' z (hs z h)).analyticOrderAt_eq_zero.mp he (hz z h)
    unfold d
    rw [hg'.divisor_apply (hs z h)]
    lift analyticOrderAt g z to ℕ using hn with n he
    have hne : n ≠ 0 := by intro he'; simp [he'] at hp
    simp
    omega
  refine le_trans ?_ hj
  have ht : (s.card : ℤ) ≤ ∑ᶠ z, d z := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    calc
      _ = ∑ _z ∈ s, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ s, d z := Finset.sum_le_sum hd
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z h => by
        rw [Set.Finite.mem_toFinset, Function.mem_support]
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hd z h))) (fun z _ _ => h0 z)
  exact_mod_cast ht

open scoped Classical in
def nodeTerm (s : Finset ℂ) (f : ℂ → ℂ) (i z : ℂ) :=
  f i * ∏ w ∈ s.erase i, ((z - w) / (i - w))

def interpolant (s : Finset ℂ) (f : ℂ → ℂ) (z : ℂ) := ∑ i ∈ s, nodeTerm s f i z

lemma interpolant_eval (s : Finset ℂ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ s) :
    interpolant s f z = f z := by
  classical
  unfold interpolant
  rw [Finset.sum_eq_single_of_mem z hz]
  · unfold nodeTerm
    rw [Finset.prod_eq_one, mul_one]
    intro i hi
    exact div_self (sub_ne_zero.mpr (Finset.mem_erase.mp hi).1.symm)
  · intro i _ hi
    unfold nodeTerm
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, hz⟩) (by simp), mul_zero]

lemma interpolant_diff (s : Finset ℂ) (f : ℂ → ℂ) :
    Differentiable ℂ (interpolant s f) := by
  unfold interpolant nodeTerm
  fun_prop

lemma interpolant_norm {c : ℂ} {R : ℝ} (s : Finset ℂ) (f : ℂ → ℂ)
    (hs : ∀ z ∈ s, z ∈ closedBall c R) {z : ℂ} (hz : z ∈ closedBall c R) :
    ‖interpolant s f z‖ ≤
      ∑ i ∈ s, ‖f i‖ * ∏ w ∈ s.erase i, (2 * R / ‖i - w‖) := by
  classical
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [nodeTerm, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro w hw
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [← dist_eq_norm, two_mul]
  exact (dist_triangle z c w).trans (add_le_add (mem_closedBall.mp hz)
    (by rw [dist_comm]; exact mem_closedBall.mp (hs w (Finset.mem_erase.mp hw).2)))

lemma sample_bound {c : ℂ} {r R M b : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (h0 : 0 < b)
    (hc : 2 * b ≤ ‖f c‖) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r)
    (hsmall : ∑ i ∈ s, ‖f i‖ * ∏ w ∈ s.erase i, (2 * R / ‖i - w‖) ≤ b) :
    (s.card : ℝ) ≤ Real.log ((M + b) / b) / Real.log (R / r) := by
  have hi (z) (hz : z ∈ closedBall c R) : ‖interpolant s f z‖ ≤ b :=
    (interpolant_norm s f (fun w hw => closedBall_subset_closedBall hR.le (hs w hw)) hz).trans hsmall
  let g := f - interpolant s f
  have hg : AnalyticOnNhd ℂ g (closedBall c R) :=
    fun z hz => (hf z hz).sub ((interpolant_diff s f).analyticAt _)
  have hc' : b ≤ ‖g c‖ := by
    change b ≤ ‖f c - interpolant s f c‖
    exact le_trans (by linarith [hi c (mem_closedBall_self (hr.trans hR).le)])
      (norm_sub_norm_le (f c) (interpolant s f c))
  have hbound (z) (hz : z ∈ sphere c R) : ‖g z‖ ≤ M + b :=
    (norm_sub_le ..).trans (add_le_add (hb z hz) (hi z (sphere_subset_closedBall hz)))
  refine (count_nodes hr hR (by linarith : 1 ≤ M + b) hg (norm_pos_iff.mp (h0.trans_le hc'))
    hbound s hs (fun z hz => sub_eq_zero.mpr (interpolant_eval s f hz).symm)).trans ?_
  have hg0 := h0.trans_le hc'
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by positivity) h0 hc')) ?_
  exact Real.log_nonneg ((one_le_div hr).mpr hR.le)

lemma sample_large {c : ℂ} {r R M b L : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (h0 : 0 < b)
    (hc : 2 * b ≤ ‖f c‖) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r)
    (hL : 0 < L) (hw : ∑ i ∈ s, ∏ w ∈ s.erase i, (2 * R / ‖i - w‖) ≤ L)
    (hn : Real.log ((M + b) / b) / Real.log (R / r) < s.card) :
    ∃ z ∈ s, b / L < ‖f z‖ := by
  by_contra! he
  apply hn.not_ge
  apply sample_bound hr hR hM hf h0 hc hb s hs
  have hp := hr.trans hR
  calc
    _ ≤ ∑ i ∈ s, b / L * ∏ w ∈ s.erase i, (2 * R / ‖i - w‖) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (he i hi)
        (Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ b / L * L := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = b := div_mul_cancel₀ _ hL.ne'

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Metric Finset

lemma prod_ratio_bound {B q : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (n : ℕ) :
    ∏ j ∈ range n, B / ((j : ℝ) + 1) ≤ q ^ n * Real.exp (B / q) := by
  have hh : ∏ j ∈ range n, ((j : ℝ) + 1) = (n.factorial : ℝ) := by
    exact_mod_cast prod_range_add_one_eq_factorial n
  rw [prod_div_distrib, prod_const, card_range, hh]
  refine le_trans (b := q ^ n * ((B / q) ^ n / n.factorial)) ?_
    (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (B / q) (by positivity) n) (by positivity))
  rw [div_pow, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]

lemma prod_split (f : ℕ → ℝ) {n i : ℕ} (hi : i < n) (h : f i = 1) :
    ∏ j ∈ range n, f j =
      (∏ j ∈ range i, f (i - 1 - j)) * ∏ j ∈ range (n - (i + 1)), f (i + 1 + j) := by
  rw [prod_range_reflect, ← show (∏ j ∈ range (i + 1), f j) = ∏ j ∈ range i, f j from
    by rw [prod_range_succ, h, mul_one], ← prod_range_add, Nat.add_sub_of_le hi]

def Separated (v : ℕ → ℂ) (n : ℕ) (d : ℝ) :=
  ∀ i j : ℕ, i < j → j < n → d * ((j : ℝ) - i) ≤ ‖v j - v i‖

lemma separated_of_grid {v : ℕ → ℂ} {n : ℕ} {d t : ℝ} (hd : 0 ≤ d)
    (k : ℕ → ℕ) (hk : StrictMono k)
    (hv : ∀ i < n, (v i).im = t + d * k i) : Separated v n d := by
  intro i j hij hj
  have h : (j : ℝ) - i ≤ (k j : ℝ) - k i := by
    have he (m : ℕ) : k i + m ≤ k (i + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hs := hk (Nat.lt_succ_self (i + m))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hs)
    have hn : (j : ℝ) + k i ≤ k j + i := by
      have h' := he (j - i)
      rw [Nat.add_sub_of_le hij.le] at h'
      exact_mod_cast (by omega : j + k i ≤ k j + i)
    linarith
  refine (mul_le_mul_of_nonneg_left h hd).trans ?_
  refine le_trans ?_ (Complex.im_le_norm (v j - v i))
  rw [Complex.sub_im, hv j hj, hv i (hij.trans hj)]
  exact le_of_eq (by ring)

lemma Separated.inj {v n d} (h : Separated v n d) (hd : 0 < d) :
    Set.InjOn v (range n : Set ℕ) := by
  have hn (i j : ℕ) (hi : i < j) (hj : j < n) : v j ≠ v i := by
    have hpos : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hi)
    exact sub_ne_zero.mp (norm_pos_iff.mp ((mul_pos hd hpos).trans_le (h i j hi hj)))
  intro i hi j hj he
  rcases lt_trichotomy i j with hl | hl | hl
  · exact (hn _ _ hl (mem_range.mp hj) he.symm).elim
  · exact hl
  · exact (hn _ _ hl (mem_range.mp hi) he).elim

lemma separated_weight {v n d} (h : Separated v n d) (hd : 0 < d)
    {R q : ℝ} (hR : 0 < R) (hq : 1 ≤ q) {i : ℕ} (hi : i < n) :
    ∏ w ∈ ((range n).image v).erase (v i), (2 * R / ‖v i - w‖) ≤
      q ^ n * Real.exp (4 * R / d / q) := by
  classical
  let B := 2 * R / d
  have hq0 : 0 < q := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  let f (j : ℕ) := if j = i then (1 : ℝ) else 2 * R / ‖v i - v j‖
  have hin := h.inj hd
  have he : ((range n).image v).erase (v i) = ((range n).erase i).image v := by
    ext w
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      exact ⟨j, ⟨fun he => hne (by rw [he]), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hne, hj⟩, rfl⟩
      exact ⟨fun he => hne (hin hj (mem_range.mpr hi) he), j, hj, rfl⟩
  have hf : ∏ w ∈ ((range n).image v).erase (v i), (2 * R / ‖v i - w‖) =
      ∏ j ∈ range n, f j := by
    rw [he, prod_image (hin.mono (by exact erase_subset _ _)),
      ← mul_prod_erase _ f (mem_range.mpr hi), show f i = 1 by simp [f], one_mul]
    exact prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
  have hn (j : ℕ) : 0 ≤ f j := by unfold f; split <;> positivity
  have hdiv (j k : ℕ) (hne : k ≠ i) (hh : d * ((j : ℝ) + 1) ≤ ‖v i - v k‖) :
      f k ≤ B / ((j : ℝ) + 1) := by
    rw [show f k = 2 * R / ‖v i - v k‖ by simp [f, hne], show B = 2 * R / d from rfl, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh
  have hl : ∏ j ∈ range i, f (i - 1 - j) ≤ q ^ i * Real.exp (B / q) := by
    refine le_trans (prod_le_prod (fun _ _ => hn _) ?_) (prod_ratio_bound hB hq0 i)
    intro j hj
    rw [mem_range] at hj
    apply hdiv j _ (by omega)
    have hcast : (↑(i - 1 - j : ℕ) : ℝ) + j + 1 = i := by
      exact_mod_cast (show i - 1 - j + j + 1 = i by omega)
    rw [show (j : ℝ) + 1 = i - (↑(i - 1 - j : ℕ) : ℝ) by linarith]
    exact h _ _ (by omega) hi
  have hr : ∏ j ∈ range (n - (i + 1)), f (i + 1 + j) ≤
      q ^ (n - (i + 1)) * Real.exp (B / q) := by
    refine le_trans (prod_le_prod (fun _ _ => hn _) ?_) (prod_ratio_bound hB hq0 _)
    intro j hj
    rw [mem_range] at hj
    apply hdiv j _ (by omega)
    rw [norm_sub_rev, show (j : ℝ) + 1 = (↑(i + 1 + j : ℕ) : ℝ) - i by push_cast; ring]
    exact h _ _ (by omega) (by omega)
  rw [hf, prod_split f hi (by simp [f])]
  refine (mul_le_mul hl hr (prod_nonneg fun _ _ => hn _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← pow_add, ← Real.exp_add, show B / q + B / q = 4 * R / d / q by
    unfold B; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) (by positivity)

lemma separated_sample {c : ℂ} {r R M b d q : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (h0 : 0 < b)
    (hc : 2 * b ≤ ‖f c‖) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    {v : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hs : ∀ i < n, v i ∈ closedBall c r)
    (hsep : Separated v n d) (hd : 0 < d) (hq : 1 ≤ q)
    (hcount : Real.log ((M + b) / b) / Real.log (R / r) < n) :
    ∃ i < n, b / (n * (q ^ n * Real.exp (4 * R / d / q))) < ‖f (v i)‖ := by
  have hi := hsep.inj hd
  have he : ((range n).image v).card = n := by rw [card_image_of_injOn hi, card_range]
  have hk : ∀ z ∈ (range n).image v, z ∈ closedBall c r := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hs i (mem_range.mp hi)
  have hq0 : 0 < q := by linarith
  obtain ⟨z, hz, hh⟩ := sample_large hr hR hM hf h0 hc hb _ hk
    (L := n * (q ^ n * Real.exp (4 * R / d / q))) (by positivity)
    (by
      refine (sum_le_sum (g := fun _ => q ^ n * Real.exp (4 * R / d / q)) ?_).trans_eq ?_
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact separated_weight hsep hd (hr.trans hR) hq (mem_range.mp hi)
      · rw [sum_const, he, nsmul_eq_mul]) (by rwa [he])
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  exact ⟨i, mem_range.mp hi, hh⟩

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Finset Metric Real

def stepSize (n : ℕ) : ℝ := 1 / (32000000 * n)
def gridTime (t : ℝ) (n k : ℕ) := t + stepSize n * k

lemma grid_range {n k : ℕ} (t : ℝ) (hk : k < 2 * n) :
    t ≤ gridTime t n k ∧ gridTime t n k ≤ t + 1 / 16000000 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (k : ℝ) < 2 * n := by exact_mod_cast hk
  unfold gridTime stepSize
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · gcongr
    field_simp
    linarith

def Frequent (n : ℕ) (P : ℕ → Prop) :=
  ∀ k : ℕ → ℕ, StrictMono k → (∀ i < n, k i < 2 * n) → ∃ i < n, P (k i)

lemma Frequent.meet {n : ℕ} {P Q : ℕ → Prop} (hp : Frequent n P) (hq : Frequent n Q) :
    ∃ j < 2 * n, P j ∧ Q j := by
  classical
  have pick (s : Finset ℕ) (hs : s ⊆ range (2 * n)) (hc : n ≤ s.card)
      (p : ℕ → Prop) (h : Frequent n p) : ∃ j ∈ s, p j := by
    let k (i : ℕ) := if hi : i < n then s.orderEmbOfCardLe hc ⟨i, hi⟩ else 2 * n + i
    have hm (i) (hi : i < n) : k i ∈ s := by
      rw [show k i = _ from dif_pos hi]
      exact s.orderEmbOfCardLe_mem hc _
    have hb (i) (hi : i < n) := mem_range.mp (hs (hm i hi))
    have hk : StrictMono k := by
      intro i j hij
      by_cases hj : j < n
      · simp only [k, dif_pos hj, dif_pos (hij.trans hj)]
        exact (s.orderEmbOfCardLe hc).strictMono (show (⟨i, hij.trans hj⟩ : Fin n) < ⟨j, hj⟩ from hij)
      rw [show k j = 2 * n + j from dif_neg hj]
      by_cases hi : i < n
      · exact (hb i hi).trans_le (Nat.le_add_right _ _)
      rw [show k i = 2 * n + i from dif_neg hi]
      omega
    obtain ⟨i, hi, he⟩ := h k hk hb
    exact ⟨_, hm i hi, he⟩
  by_cases he : n ≤ ((range (2 * n)).filter P).card
  · obtain ⟨j, hj, hj'⟩ := pick _ (filter_subset _ _) he Q hq
    exact ⟨j, mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2, hj'⟩
  have hc := (range (2 * n)).card_filter_add_card_filter_not P
  rw [card_range] at hc
  obtain ⟨j, hj, hj'⟩ := pick _ (filter_subset (fun i => ¬ P i) _)
    (by omega) P hp
  exact ((mem_filter.mp hj).2 hj').elim

lemma sample_loss {n : ℕ} (hn : 0 < n) {R u : ℝ} (hR : R ≤ 2) :
    exp (-u - 76 * n) ≤ exp (-u) /
      (n * ((100000000 : ℝ) ^ n * exp (4 * R / stepSize n / 100000000))) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : log 100000000 ≤ 72 := by
    rw [show (100000000 : ℝ) = 10 ^ (8 : ℕ) by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hr : 4 * R / stepSize n / 100000000 ≤ 3 * n := by
    unfold stepSize
    rw [one_div, div_inv_eq_mul]
    nlinarith
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp,
    log_div (by positivity) (by positivity), log_exp, log_mul hp.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_exp]
  nlinarith [log_le_sub_one_of_pos hp]

lemma sample_count {m u r R : ℝ} {n : ℕ} (hr : 0 < r) (hr' : r < R)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (h : m + u + 1 < n * (1 - r / R)) :
    log ((exp m + exp (-u)) / exp (-u)) / log (R / r) < n := by
  have hR := hr.trans hr'
  have hl := one_sub_inv_le_log_of_pos (div_pos hR hr)
  rw [inv_div] at hl
  rw [div_lt_iff₀ (log_pos ((one_lt_div hr).mpr hr'))]
  have hb : exp m + exp (-u) ≤ 2 * exp m := by
    linarith [exp_le_exp.mpr (show -u ≤ m by linarith)]
  rw [log_div (by positivity) (by positivity), log_exp]
  have he := log_le_log (by positivity) hb
  rw [log_mul (by norm_num) (by positivity), log_exp] at he
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

theorem grid_slices {n : ℕ} (hn : 0 < n) {c : ℂ} {r R m u w t : ℝ}
    (hr : 0 < r) (hr' : r < R) (hR : R ≤ 2) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hc : 2 * exp (-u) ≤ ‖riemannZeta c‖)
    (hf : AnalyticOnNhd ℂ riemannZeta (closedBall c R))
    (hb : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ exp m)
    (hcount : m + u + 1 < n * (1 - r / R)) (hloss : u + 76 * n ≤ w)
    (S : Set ℝ) (hs : ∀ y ∈ S, ∀ v : ℝ, t ≤ v → v ≤ t + 1 / 16000000 →
      point y v ∈ closedBall c r) :
    Frequent n (fun j => ∀ y ∈ S, exp (-w) ≤ ‖riemannZeta (point y (gridTime t n j))‖) := by
  intro k hk hk'
  by_contra! he
  choose! y hy hy' using he
  let v (i : ℕ) := point (y i) (gridTime t n (k i))
  have hv (i) (hi : i < n) : v i ∈ closedBall c r :=
    hs _ (hy i hi) _ (grid_range t (hk' i hi)).1 (grid_range t (hk' i hi)).2
  have hd : 0 < stepSize n := by unfold stepSize; positivity
  have hsep : Separated v n (stepSize n) :=
    separated_of_grid (t := t) hd.le k hk (fun _ _ => im_point ..)
  obtain ⟨i, hi, h⟩ := separated_sample hr hr' (one_le_exp_iff.mpr hm) hf
    (exp_pos _) hc hb hn hv hsep hd (by norm_num : (1 : ℝ) ≤ 100000000)
    (sample_count hr hr' hm hu hcount)
  exact (hy' i hi).not_ge ((exp_le_exp.mpr (by linarith : -w ≤ -u - 76 * n)).trans
    ((sample_loss hn hR).trans h.le))

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Metric Real Set

def LargeWindow (L t : ℝ) : Prop :=
  ∀ z : ℂ, 1 / 2 + 1 / 2000000 ≤ z.re → z.re ≤ 4 → |z.im - t| ≤ 2 →
    ‖riemannZeta z‖ ≤ exp (L / 100000000)

def SmallWindow (L t : ℝ) : Prop :=
  ∀ z : ℂ, 1 / 2 - 3 / 1000000 ≤ z.re → z.re ≤ 1 → |z.im - t| ≤ 2 →
    ‖riemannZeta z‖ ≤ exp (5000 * L)

lemma point_mem_disk {x t y v r : ℝ} (h : |y - x| + |v - t| ≤ r) :
    point y v ∈ closedBall (point x t) r := by
  rw [mem_closedBall, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa using h

lemma disk_coords {x t r : ℝ} {z : ℂ} (h : z ∈ closedBall (point x t) r) :
    |z.re - x| ≤ r ∧ |z.im - t| ≤ r := by
  rw [mem_closedBall, dist_eq_norm] at h
  exact ⟨by simpa using (Complex.abs_re_le_norm _).trans h,
    by simpa using (Complex.abs_im_le_norm _).trans h⟩

lemma disk_analytic {x t r : ℝ} (h : r < t) :
    AnalyticOnNhd ℂ riemannZeta (closedBall (point x t) r) := by
  intro z hz
  apply analyticOn_riemannZeta
  rintro (he : z = 1)
  have hi := (abs_le.mp (disk_coords hz).2).1
  rw [he, Complex.one_im] at hi
  linarith

lemma outer_grid {L t u w : ℝ} {n : ℕ} (ht : 3 ≤ t) (hl : 1000000000 ≤ L)
    (hb : LargeWindow L t) (hu : t ≤ u) (hu' : u ≤ t + 1 / 16000000)
    (hn : L ≤ n) (hw : 2 + 76 * n ≤ w) :
    Frequent n (fun j => ∀ y ∈ Icc (1 / 2 + 1 / 1000000 : ℝ) 2,
      exp (-w) ≤ ‖riemannZeta (point y (gridTime u n j))‖) := by
  have hn' : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  apply grid_slices (c := point 2 t) (r := 3 / 2 - 3 / 4000000)
    (R := 3 / 2 - 1 / 2000000) (m := L / 100000000) (u := 2)
    hn' (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    _ (disk_analytic (by linarith)) _ _ hw
  · intro y hy v hv hv'
    apply point_mem_disk
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonneg (by linarith : 0 ≤ v - t)]
    linarith [hy.1]
  · apply le_trans _ (zeta_lower (by simp))
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have he := add_one_le_exp 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith
  · intro z hz
    obtain ⟨ha, hi⟩ := disk_coords (sphere_subset_closedBall hz)
    rw [abs_le] at ha
    exact hb z (by linarith) (by linarith) (by linarith)
  · linarith

lemma seed_time {L t : ℝ} (ht : 3 ≤ t) (hl : 1000000000 ≤ L) (hb : LargeWindow L t) :
    ∃ u ∈ Icc t (t + 1 / 16000000),
      2 * exp (-(200 * L)) ≤ ‖riemannZeta (point (1 / 2 + 1 / 1000000) u)‖ := by
  have hn := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
  have h := outer_grid ht hl hb le_rfl (by linarith) (Nat.le_ceil L)
    (by linarith : 2 + 76 * (⌈L⌉₊ : ℝ) ≤ 199 * L)
  obtain ⟨i, hi, he⟩ := h id strictMono_id (fun i hi => by simp only [id]; omega)
  refine ⟨_, grid_range t (show id i < 2 * ⌈L⌉₊ by simp only [id]; omega),
    le_trans ?_ (he _ ⟨le_rfl, by norm_num⟩)⟩
  rw [show -(199 * L) = L + -(200 * L) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp L]) (exp_pos _).le

lemma inner_grid {L t u : ℝ} (ht : 3 ≤ t) (hl : 1000000000 ≤ L) (hb : SmallWindow L t)
    (hu : u ∈ Icc t (t + 1 / 16000000))
    (hc : 2 * exp (-(200 * L)) ≤ ‖riemannZeta (point (1 / 2 + 1 / 1000000) u)‖) :
    Frequent ⌈12000 * L⌉₊ (fun j => ∀ y ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1 / 1000000),
      exp (-(2000000 * L)) ≤ ‖riemannZeta (point y (gridTime u ⌈12000 * L⌉₊ j))‖) := by
  have hn := Nat.le_ceil (12000 * L)
  have hn' := Nat.ceil_lt_add_one (by linarith : 0 ≤ 12000 * L)
  have hp : 0 < ⌈12000 * L⌉₊ := by exact_mod_cast (by linarith : (0 : ℝ) < ⌈12000 * L⌉₊)
  apply grid_slices (r := 2 / 1000000) (R := 4 / 1000000) (m := 5000 * L)
    hp (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) hc
    (disk_analytic (by linarith [hu.1])) _ (by linarith) (by linarith)
  · intro y hy v hv hv'
    apply point_mem_disk
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonneg (sub_nonneg.mpr hv)]
    linarith [hy.1]
  · intro z hz
    obtain ⟨ha, hi⟩ := disk_coords (sphere_subset_closedBall hz)
    rw [abs_le] at ha hi
    exact hb z (by linarith) (by linarith) (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)

theorem two_scale {L t : ℝ} (ht : 3 ≤ t) (hl : 1000000000 ≤ L)
    (hb : LargeWindow L t) (hs : SmallWindow L t) :
    ∃ T ∈ Icc t (t + 1), ∀ y : ℝ, 1 / 2 ≤ y →
      exp (-(2000000 * L)) ≤ ‖riemannZeta (point y T)‖ := by
  obtain ⟨u, hu, hc⟩ := seed_time ht hl hb
  have hn := Nat.le_ceil (12000 * L)
  have hn' := Nat.ceil_lt_add_one (by linarith : 0 ≤ 12000 * L)
  have hg := outer_grid ht hl hb hu.1 hu.2 (by linarith : L ≤ (⌈12000 * L⌉₊ : ℝ))
    (by linarith : 2 + 76 * (⌈12000 * L⌉₊ : ℝ) ≤ 2000000 * L)
  obtain ⟨j, hj, h1, h2⟩ := hg.meet (inner_grid ht hl hs hu hc)
  obtain ⟨h3, h4⟩ := grid_range u hj
  refine ⟨_, ⟨hu.1.trans h3, by linarith [hu.2]⟩, fun y hy => ?_⟩
  rcases le_total y (1 / 2 + 1 / 1000000) with h | h
  · exact h2 y ⟨hy, h⟩
  rcases le_total y 2 with h' | h'
  · exact h1 y ⟨h, h'⟩
  apply le_trans _ (zeta_lower (by simpa using h'))
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (2000000 * L)]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Finset Real

def ordinateLog (t x : ℝ) := log ‖point x t‖

lemma ordinate_pos {t : ℝ} (ht : 8 ≤ t) (x : ℝ) : 0 < ‖point x t‖ :=
  lt_of_lt_of_le (by linarith : 0 < t) (by simpa using Complex.im_le_norm (point x t))

lemma ordinate_sq (x t : ℝ) : ‖point x t‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_point, im_point]
  ring

lemma ordinate_double {t : ℝ} (_ht : 8 ≤ t) (x : ℝ) :
    log (x ^ 2 + t ^ 2) = 2 * ordinateLog t x := by
  rw [← ordinate_sq, log_pow]
  norm_num [ordinateLog]

set_option maxHeartbeats 800000 in
lemma ordinate_linear {t x : ℝ} (ht : 8 ≤ t) (hx : |x| ≤ 4) (a : ℝ) :
    |ordinateLog t (a + x) - ordinateLog t a - a * x / (a ^ 2 + t ^ 2)| ≤
      80 / (a ^ 2 + t ^ 2) := by
  have hx' := abs_le.mp hx
  have hxx : x ^ 2 ≤ 16 := by nlinarith
  let D := a ^ 2 + t ^ 2
  let E := (a + x) ^ 2 + t ^ 2
  have hd : 0 < D := by unfold D; nlinarith [sq_nonneg a]
  have he : 0 < E := by unfold E; nlinarith [sq_nonneg (a + x)]
  have hdif : E - D = 2 * (a * x) + x ^ 2 := by unfold E D; ring
  have hsq : (E - D) ^ 2 ≤ 160 * E := by
    have hq : (2 * a + x) ^ 2 ≤ 10 * E := by
      unfold E
      nlinarith [sq_nonneg (2 * (a + x) + x), sq_nonneg (a + x)]
    rw [show E - D = x * (2 * a + x) by unfold E D; ring, mul_pow]
    exact (mul_le_mul hxx hq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hlo := one_sub_inv_le_log_of_pos (div_pos he hd)
  have hhi := log_le_sub_one_of_pos (div_pos he hd)
  rw [inv_div, log_div he.ne' hd.ne'] at hlo
  rw [log_div he.ne' hd.ne'] at hhi
  have hlog : log E - log D = 2 * (ordinateLog t (a + x) - ordinateLog t a) := by
    unfold E D
    rw [ordinate_double ht, ordinate_double ht, mul_sub]
  rw [hlog] at hlo hhi
  have haux : E / D - 1 - (1 - D / E) ≤ 160 / D := by
    field_simp
    nlinarith
  change |ordinateLog t (a + x) - ordinateLog t a - a * x / D| ≤ 80 / D
  have hid : E / D - 1 = 2 * (a * x / D) + x ^ 2 / D := by
    field_simp
    linarith
  have hbound := div_le_div_of_nonneg_right hxx hd.le
  have hh : 160 / D = 2 * (80 / D) := by ring
  have hi : 16 / D ≤ 160 / D := div_le_div_of_nonneg_right (by norm_num) hd.le
  exact abs_le.mpr ⟨by linarith [div_nonneg (sq_nonneg x) hd.le], by linarith⟩

lemma ordinate_step {t x : ℝ} (ht : 8 ≤ t) (hx : |x| ≤ 4) (a : ℝ) (ha : 0 ≤ a) :
    |ordinateLog t (a + x) - ordinateLog t a -
      x * (ordinateLog t (a + 1) - ordinateLog t a)| ≤
      1600 * (1 / (a + 1) - 1 / (a + 2)) := by
  have h1 := ordinate_linear ht hx a
  have h2 := ordinate_linear ht (by norm_num : |(1 : ℝ)| ≤ 4) a
  have hd : 0 < a ^ 2 + t ^ 2 := by nlinarith
  rw [mul_one] at h2
  have h3 := mul_le_mul hx h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h3
  have ha' := abs_le.mp h1
  have hb' := abs_le.mp h3
  refine le_trans (b := 5 * (80 / (a ^ 2 + t ^ 2))) ?_ ?_
  · rw [show a * x / (a ^ 2 + t ^ 2) = x * (a / (a ^ 2 + t ^ 2)) by ring] at ha'
    apply abs_le.mpr
    constructor <;> linarith
  · field_simp
    nlinarith [sq_nonneg (a - 1)]

lemma ordinate_sum {t x : ℝ} (ht : 8 ≤ t) (hx : |x| ≤ 4) (n : ℕ) :
    |(∑ j ∈ range n, ordinateLog t (x + j)) - (∑ j ∈ range n, ordinateLog t j) -
      x * (ordinateLog t n - ordinateLog t 0)| ≤ 1600 := by
  let f (j : ℕ) := ordinateLog t j
  let g (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he : ordinateLog t n - ordinateLog t 0 = ∑ j ∈ range n, (f (j+1) - f j) := by
    rw [sum_range_sub]
    simp [f]
  rw [he, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b := ∑ j ∈ range n, 1600 * (g j - g (j+1)))
  · apply sum_le_sum
    intro j _
    simp only [f, g, Nat.cast_add, Nat.cast_one, add_comm x (j : ℝ),
      show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
    exact ordinate_step ht hx j (Nat.cast_nonneg _)
  · rw [← mul_sum, sum_range_sub']
    have hg : 0 ≤ g n := by unfold g; positivity
    rw [show g 0 = 1 by norm_num [g]]
    linarith

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Finset Real Filter
open scoped Topology

lemma gamma_point_ne {t : ℝ} (ht : 8 ≤ t) (x : ℝ) : Complex.Gamma (point x t) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n h
  have he := congrArg Complex.im h
  simp at he
  linarith

lemma gamma_seq_log {t : ℝ} (ht : 8 ≤ t) (x : ℝ) {n : ℕ} (hn : 0 < (n : ℝ)) :
    log ‖Complex.GammaSeq (point x t) n‖ =
      x * log n + log ‖(n.factorial : ℂ)‖ -
        ∑ j ∈ range (n + 1), ordinateLog t (x + j) := by
  have he (j : ℕ) : point x t + j = point (x + j) t := by unfold point; push_cast; ring
  have hb (j : ℕ) (_ : j ∈ range (n+1)) := (ordinate_pos ht (x + j)).ne'
  have hp : ‖(n.factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast n.factorial_ne_zero)
  rw [Complex.GammaSeq, norm_div, norm_mul, norm_prod,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn, re_point]
  simp_rw [he]
  rw [log_div (mul_ne_zero (rpow_pos_of_pos hn _).ne' hp) (prod_ne_zero_iff.mpr hb),
    log_mul (rpow_pos_of_pos hn _).ne' hp, log_rpow hn, log_prod hb]
  rfl

lemma ordinate_end {t : ℝ} (ht : 8 ≤ t) {n : ℕ} (hn : t ≤ n) :
    |ordinateLog t (↑(n + 1 : ℕ)) - log n| ≤ 2 := by
  have hp : (0 : ℝ) < n := by linarith
  have ha : (n : ℝ) ≤ ‖point (↑(n + 1 : ℕ)) t‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [re_point, Nat.cast_succ]
    linarith
  have hb : ‖point (↑(n + 1 : ℕ)) t‖ ≤ 3 * n := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [re_point, im_point, Nat.cast_succ, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
      abs_of_pos (by linarith : 0 < t)]
    linarith
  have h := log_le_log (hp.trans_le ha) hb
  rw [log_mul (by norm_num) hp.ne'] at h
  unfold ordinateLog
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp ha))]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

lemma gamma_horizontal {x t : ℝ} (ht : 8 ≤ t) (hx : |x| ≤ 4) :
    |log ‖Complex.Gamma (point x t)‖ - log ‖Complex.Gamma (point 0 t)‖ -
      x * log t| ≤ 1608 := by
  have h (b : ℝ) := (Complex.GammaSeq_tendsto_Gamma (point b t)).norm.log
    (norm_ne_zero_iff.mpr (gamma_point_ne ht b))
  refine le_of_tendsto (((h x).sub (h 0)).sub_const (x * log t)).abs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  have hp : (0 : ℝ) < n := by linarith
  rw [gamma_seq_log ht x hp, gamma_seq_log ht 0 hp]
  have he : ordinateLog t 0 = log t := by
    simp [ordinateLog, point, abs_of_pos (show 0 < t by linarith)]
  have hs := ordinate_sum ht hx (n + 1)
  rw [he] at hs
  simp only [zero_add, zero_mul]
  have hb := mul_le_mul hx (ordinate_end ht hn) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hb, abs_le.mp hs]

lemma dyadic_log {x y : ℝ} (hx : 0 < x) (h : x / 4 ≤ y) (h' : y ≤ 4 * x) :
    |log y - log x| ≤ 3 := by
  have hy : 0 < y := by linarith
  have ha := log_le_log (div_pos hx (by norm_num : (0 : ℝ) < 4)) h
  have hb := log_le_log hy h'
  rw [log_div hx.ne' (by norm_num)] at ha
  rw [log_mul (by norm_num) hx.ne'] at hb
  apply abs_le.mpr
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

lemma gammaR_norm (x t : ℝ) :
    ‖Complex.Gammaℝ (point x t)‖ =
      Real.pi ^ (-x / 2) * ‖Complex.Gamma (point (x / 2) (t / 2))‖ := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
    show point x t / 2 = point (x / 2) (t / 2) by unfold point; push_cast; ring]
  simp

lemma gammaR_pos {t : ℝ} (ht : 16 ≤ t) (x : ℝ) : 0 < ‖Complex.Gammaℝ (point x t)‖ := by
  rw [gammaR_norm]
  exact mul_pos (rpow_pos_of_pos pi_pos _) (norm_pos_iff.mpr (gamma_point_ne (by linarith) _))

lemma gammaR_horizontal {A t x : ℝ} (ha : 32 ≤ A) (ht : A / 2 ≤ t) (ht' : t ≤ 2 * A)
    (hx : |x| ≤ 8) :
    |log ‖Complex.Gammaℝ (point x t)‖ - log ‖Complex.Gamma (point 0 (t / 2))‖ -
      x / 2 * log A| ≤ 1700 := by
  have ht0 : 8 ≤ t / 2 := by linarith
  have hx' : |x / 2| ≤ 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hg := gamma_horizontal ht0 hx'
  have hj := dyadic_log (by linarith : 0 < A) (by linarith : A / 4 ≤ t / 2) (by linarith)
  have hp : |log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (log_nonneg (by linarith [pi_gt_three] : 1 ≤ Real.pi))]
    linarith [log_le_sub_one_of_pos pi_pos, pi_lt_four]
  have h1 := mul_le_mul hx' hj (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hx' hp (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h1 h2
  rw [gammaR_norm, log_mul (rpow_pos_of_pos pi_pos _).ne'
    (norm_ne_zero_iff.mpr (gamma_point_ne ht0 _)), log_rpow pi_pos]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hg, abs_le.mp h1, abs_le.mp h2]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real
open scoped ComplexConjugate

lemma gammaR_reflect (x t : ℝ) : ‖Complex.Gammaℝ (point x (-t))‖ = ‖Complex.Gammaℝ (point x t)‖ := by
  rw [gammaR_norm, gammaR_norm,
    show point (x / 2) (-t / 2) = conj (point (x / 2) (t / 2)) by rw [neg_div]; exact (show ∀ a b : ℝ, point a (-b) = conj (point a b) by intro a b; simp [point]) _ _,
    Complex.Gamma_conj, Complex.norm_conj]

lemma zeta_completed_norm {t : ℝ} (ht : 16 ≤ t) (a : ℝ) :
    ‖riemannZeta (point a t)‖ * ‖Complex.Gammaℝ (point a t)‖ =
    ‖riemannZeta (point (1 - a) t)‖ * ‖Complex.Gammaℝ (point (1 - a) t)‖ := by
  have hs : point a t ≠ 0 := norm_pos_iff.mp (ordinate_pos (by linarith) a)
  have hs' : point (1-a) (-t) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have he : point (1-a) (-t) = 1 - point a t := by unfold point; push_cast; ring
  have hc : point (1-a) (-t) = conj (point (1-a) t) := by simp [point]
  have hz : ‖riemannZeta (point (1-a) t)‖ = ‖riemannZeta (point (1-a) (-t))‖ := by
    rw [hc, riemannZeta_conj, Complex.norm_conj]
  rw [hz, ← gammaR_reflect (1-a) t, riemannZeta_def_of_ne_zero hs,
    riemannZeta_def_of_ne_zero hs', norm_div, norm_div, div_mul_cancel₀ _ (gammaR_pos ht a).ne',
    div_mul_cancel₀ _ (by rw [gammaR_reflect]; exact (gammaR_pos ht _).ne'), he,
    completedRiemannZeta_one_sub]

lemma zeta_transfer {A t a : ℝ} (ha : 32 ≤ A) (ht : A / 2 ≤ t) (ht' : t ≤ 2 * A)
    (ha₁ : -7 ≤ a) (ha₂ : a ≤ 8) :
    ‖riemannZeta (point a t)‖ ≤ exp ((1 / 2 - a) * log A + 3400) *
      ‖riemannZeta (point (1 - a) t)‖ := by
  have ht0 : 16 ≤ t := by linarith
  have hg := gammaR_horizontal ha ht ht' (abs_le.mpr ⟨by linarith, ha₂⟩ : |a| ≤ 8)
  have hh := gammaR_horizontal ha ht ht' (by rw [abs_le]; constructor <;> linarith : |1-a| ≤ 8)
  have he : ‖Complex.Gammaℝ (point (1-a) t)‖ ≤
      exp ((1 / 2 - a) * log A + 3400) * ‖Complex.Gammaℝ (point a t)‖ := by
    rw [← log_le_log_iff (gammaR_pos ht0 _) (mul_pos (exp_pos _) (gammaR_pos ht0 _)),
      log_mul (exp_pos _).ne' (gammaR_pos ht0 _).ne', log_exp]
    linarith [abs_le.mp hg, abs_le.mp hh]
  apply le_of_mul_le_mul_right _ (gammaR_pos ht0 a)
  rw [zeta_completed_norm ht0, mul_comm (exp _), mul_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

def UpperHalf (A T : ℝ) :=
  ∀ a : ℝ, 1 / 2 ≤ a → ‖riemannZeta (point a (T / 2))‖ ≤ exp (log A / 100)

def LowerFull (A T : ℝ) :=
  ∀ a : ℝ, 1 / 2 ≤ a → exp (-(log A / 100)) ≤ ‖riemannZeta (point a T)‖

lemma numerator_all {A T : ℝ} (ha : 32 ≤ A) (ht : A ≤ T) (ht' : T ≤ 2 * A)
    (hb : UpperHalf A T) {a : ℝ} (ha₁ : -3 ≤ a) :
    ‖riemannZeta (point a (T / 2))‖ ≤
      exp (max (1 / 2 - a) 0 * log A + log A / 100 + 3400) := by
  rcases le_total (1 / 2) a with h | h
  · rw [max_eq_right (by linarith : 1 / 2 - a ≤ 0)]
    exact (hb a h).trans (exp_le_exp.mpr (by linarith))
  rw [max_eq_left (by linarith : 0 ≤ 1 / 2 - a)]
  refine (zeta_transfer ha (by linarith : A / 2 ≤ T / 2) (by linarith) (by linarith : -7 ≤ a)
    (by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb (1-a) (by linarith)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

lemma denominator_all {A T : ℝ} (ha : 32 ≤ A) (ht : A ≤ T) (ht' : T ≤ 2 * A)
    (hb : LowerFull A T) {a : ℝ} (ha₁ : -6 ≤ a) :
    exp (max (1 / 2 - a) 0 * log A - log A / 100 - 3400) ≤ ‖riemannZeta (point a T)‖ := by
  rcases le_total (1 / 2) a with h | h
  · rw [max_eq_right (by linarith : 1 / 2 - a ≤ 0)]
    exact (exp_le_exp.mpr (by linarith)).trans (hb a h)
  rw [max_eq_left (by linarith : 0 ≤ 1 / 2 - a)]
  have he := (hb (1-a) (by linarith)).trans
    (zeta_transfer ha (by linarith : A / 2 ≤ T) ht' (by linarith : -7 ≤ 1-a) (by linarith))
  rw [sub_sub_cancel] at he
  apply le_of_mul_le_mul_left _ (exp_pos ((1 / 2 - (1-a)) * log A + 3400))
  rw [← exp_add]
  exact le_trans (exp_le_exp.mpr (by linarith)) he

lemma ratio_exponent (a : ℝ) : max (1 / 2 - a) 0 ≤ 1 / 4 + max (1 / 2 - 2 * a) 0 := by
  rw [max_le_iff]
  constructor <;> linarith [le_max_left (1 / 2 - 2 * a) 0, le_max_right (1 / 2 - 2 * a) 0]

theorem ratio_at_height {A T : ℝ} (ha : 32 ≤ A) (hl : 100000 ≤ log A)
    (ht : A ≤ T) (ht' : T ≤ 2 * A) (hu : UpperHalf A T) (hd : LowerFull A T)
    {a : ℝ} (ha₁ : -3 ≤ a) :
    ‖riemannZeta (point a (T / 2))‖ ≤ exp (-(log A / 2)) * T * ‖riemannZeta (point (2*a) T)‖ := by
  refine (numerator_all ha ht ht' hu ha₁).trans ?_
  have h0 : 0 < A := by linarith
  have he := denominator_all ha ht ht' hd (by linarith : -6 ≤ 2*a)
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left ht (exp_pos _).le) he
    (exp_pos _).le (mul_nonneg (exp_pos _).le (by linarith)))
  rw [show exp (-(log A / 2)) * A = exp (log A / 2) by
    conv => lhs; rhs; rw [← exp_log h0]
    rw [← exp_add]; congr 1; ring, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (ratio_exponent a) (log_nonneg (by linarith : 1 ≤ A))]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real Filter Set
open scoped Topology

def level (A : ℝ) := log A / 1000000000

def WindowBound (A t b m : ℝ) : Prop :=
  ∀ z : ℂ, b ≤ z.re → z.re ≤ 4 → |z.im - t| ≤ 2 → ‖riemannZeta z‖ ≤ exp (m * level A)

def Windows : Prop := ∀ᶠ A : ℝ in atTop, ∃ t ∈ Icc A (2 * A - 1),
    WindowBound A t (1 / 2 + 1 / 2000000) (1 / 100000000) ∧
    WindowBound A t (1 / 2 - 3 / 1000000) 5000 ∧
    WindowBound A (t / 2) (1 / 2) 5000

lemma select_height {A t : ℝ} (ha : 32 ≤ A) (hl : 1000000000 ≤ level A)
    (ht : t ∈ Icc A (2 * A - 1))
    (h1 : WindowBound A t (1 / 2 + 1 / 2000000) (1 / 100000000))
    (h2 : WindowBound A t (1 / 2 - 3 / 1000000) 5000)
    (h3 : WindowBound A (t / 2) (1 / 2) 5000) :
    ∃ T ∈ Icc A (2 * A), UpperHalf A T ∧ LowerFull A T := by
  have hb : LargeWindow (level A) t := by
    intro z hz hz' hi
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h1 z hz hz' hi
  have hs : SmallWindow (level A) t := fun z hz hz' hi => h2 z hz (by linarith) hi
  obtain ⟨T, hT, h⟩ := two_scale (by linarith [ht.1] : 3 ≤ t) hl hb hs
  have he : log A = 1000000000 * level A := by unfold level; ring
  refine ⟨T, ⟨ht.1.trans hT.1, by linarith [ht.2, hT.2]⟩, ?_, ?_⟩
  · intro a ha'
    by_cases h4 : a ≤ 4
    · have hi : |(point a (T / 2)).im - t / 2| ≤ 2 := by
        rw [im_point, abs_le]
        constructor <;> linarith [hT.1, hT.2]
      exact (h3 _ (by rw [re_point]; exact ha') (by rw [re_point]; exact h4) hi).trans (exp_le_exp.mpr (by linarith))
    exact (zeta_bound (by rw [re_point]; linarith)).trans
      (by linarith [add_one_le_exp (log A / 100)])
  · intro a ha'
    exact (exp_le_exp.mpr (by linarith)).trans (h a ha')

theorem heights_of_windows (hw : Windows) : RatioHeights := by
  refine ⟨fun A => exp (-(log A / 2)), ?_, ?_⟩
  · exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.atTop_div_const (by norm_num :
      (0 : ℝ) < 2)))
  filter_upwards [hw, eventually_ge_atTop (32 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1000000000000000000)] with A h ha hl
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  obtain ⟨T, hT, hu, hd⟩ := select_height ha (by unfold level; linarith) ht h1 h2 h3
  apply ratio_of_product hT.1 hT.2 (by linarith [hT.1]) _ _ (exp_pos _).le
  · intro σ hσ
    exact norm_pos_iff.mp ((exp_pos _).trans_le
      (denominator_all ha hT.1 hT.2 hd (by linarith [hσ.1] : -6 ≤ σ)))
  · intro a ha'
    exact ratio_at_height ha (by linarith) hT.1 hT.2 hu hd ha'.1

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real MeasureTheory Set Filter

def density (σ t : ℝ) := ‖riemannZeta (point σ t)‖ ^ 2

lemma density_continuous (σ : ℝ) {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (density σ) (Icc u v) := by
  intro t ht
  have he : point σ t ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith [ht.1]
  have hc : Continuous (point σ) := by unfold point; fun_prop
  exact (((differentiableAt_riemannZeta he).continuousAt.comp
    (hc.continuousAt (x := t))).norm.pow 2).continuousWithinAt

def budget (A p : ℝ) := A * exp ((1 - p) * log A)

lemma budget_ge {A p : ℝ} (ha : 1 ≤ A) (hp : p ≤ 1) : A ≤ budget A p :=
  le_mul_of_one_le_right (by linarith)
    (one_le_exp (mul_nonneg (sub_nonneg.mpr hp) (log_nonneg ha)))

lemma budget_power {A p : ℝ} (ha : 0 < A) (hp : 0 < p) :
    A ^ 2 * (1 / (8 * A)) ^ p ≤ budget A p := by
  calc
    _ ≤ A ^ 2 * (1 / A) ^ p := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left zero_le_one ha (by linarith)) hp.le
    _ = budget A p := by
      rw [budget, rpow_def_of_pos (by positivity : 0 < 1 / A), log_div one_ne_zero ha.ne',
        log_one, zero_sub, neg_mul, exp_neg, sub_mul, one_mul, exp_sub, exp_log ha,
        mul_comm p (log A)]
      ring

lemma linear_mass {A p σ : ℝ} (ha : 8 ≤ A) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : p + 1 / 10000000 ≤ 2 * σ) :
    (∫ t in Icc (A / 4) (4 * A), ‖spectrum σ (1 / (8 * A)) t‖ ^ 2) ≤
      160000000 * (1 / (8 * A)) ^ p := by
    have he := spectrum_energy (by positivity : 0 < 1 / (8 * A)) hp hp'
      (by linarith : p < 2 * σ)
    refine ((setIntegral_le_integral he.1 (Eventually.of_forall fun t => sq_nonneg _)).trans
      he.2).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 2 * σ - p)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 / 10000000 ≤ 2 * σ - p)
      (by positivity : 0 ≤ (1 / (8 * A)) ^ p)]


theorem mean_square {A σ p : ℝ} (ha : 8 ≤ A) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : p + 1 / 10000000 ≤ 2 * σ) (hs' : σ ≤ A) :
    ∫ t in Icc (A / 4) (4 * A), density σ t ≤ 100000000000000 * budget A p := by
  let h := 1 / (8 * A)
  let I := Icc (A / 4) (4 * A)
  have he := spectrum_energy (by unfold h; positivity : 0 < h) hp hp' (by linarith : p < 2 * σ)
  have hi : IntegrableOn (fun _ : ℝ => (800 : ℝ)) I := integrableOn_const (by simp [I])
  have hj : IntegrableOn (fun x => (320 * A) ^ 2 * 2 * ‖spectrum σ h x‖ ^ 2) I :=
    (he.1.const_mul _).integrableOn
  have hc : IntegrableOn (density σ) I :=
    (density_continuous σ (by linarith)).integrableOn_Icc
  refine (setIntegral_mono_on hc (hi.add hj) measurableSet_Icc (fun t ht =>
    spectrum_control ha (by linarith : 0 < σ) hs' ht)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, setIntegral_const, smul_eq_mul]
  have hm : volume.real I ≤ 4 * A := by
    simp only [I, Real.volume_real_Icc, max_le_iff]
    constructor <;> linarith
  have hb := linear_mass ha hp hp' hs
  have hq := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (320 * A) ^ 2 * 2)
  unfold h I at *
  linarith [budget_ge (by linarith : 1 ≤ A) hp', budget_power (by linarith : 0 < A) hp]

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open MeasureTheory Real Metric Set Filter

def hub (b : ℝ) := 100000000 + b - 1 / 4000000

def arc (b t θ : ℝ) := circleMap (point (hub b) t) 100000000 θ
def arcValue (b t θ : ℝ) := ‖riemannZeta (arc b t θ)‖ ^ 2
def angles := Icc (0 : ℝ) (2 * Real.pi)
def mass (b t : ℝ) := ∫ θ in angles, arcValue b t θ

lemma mass_nonneg (b t : ℝ) : 0 ≤ mass b t :=
  integral_nonneg fun _ => sq_nonneg _

lemma arc_coords (b t θ : ℝ) :
    |(arc b t θ).re - hub b| ≤ 100000000 ∧ |(arc b t θ).im - t| ≤ 100000000 :=
  disk_coords (circleMap_mem_closedBall _ (by norm_num) θ)

lemma arc_ne {t : ℝ} (ht : 100000000 < t) (b θ : ℝ) : arc b t θ ≠ 1 := by
  intro he
  have hi := (abs_le.mp (arc_coords b t θ).2).1
  rw [he, Complex.one_im] at hi
  linarith

lemma arc_energy {t : ℝ} (ht : 100000000 < t) (b : ℝ) :
    IntegrableOn (arcValue b t) angles := by
  have hc : Continuous (arcValue b t) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (((differentiableAt_riemannZeta (arc_ne ht b θ)).continuousAt.comp
      ((continuous_circleMap _ _).continuousAt (x := θ))).norm.pow 2)
  exact hc.continuousOn.integrableOn_Icc

lemma window_dist {b t : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : b ≤ z.re) (hz' : z.re ≤ 4)
    (hi : |z.im - t| ≤ 2) :
    dist z (point (hub b) t) ≤ 100000000 - 1 / 10000000 := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 100000000 - 1 / 10000000),
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, re_point, im_point,
    ← sq, ← sq]
  have hr : |z.re - hub b| ≤ 100000000 - 1 / 4000000 := by
    unfold hub
    rw [abs_le]
    constructor <;> linarith
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h1 h2
  linarith

lemma cauchy_factor {c z w : ℂ} (hz : dist z c ≤ 100000000 - 1 / 10000000)
    (hw : w ∈ sphere c 100000000) : ‖(w - c) / (w - z)‖ ≤ 1000000000000000 := by
  have he := mem_sphere.mp hw
  have hd : 1 / 10000000 ≤ dist w z := by linarith [dist_triangle w z c]
  rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, he, div_le_iff₀ (by linarith : 0 < dist w z)]
  linarith

lemma local_max {b t : ℝ} (ht : 100000000 < t) (hb : 0 ≤ b)
    {z : ℂ} (hz : b ≤ z.re) (hz' : z.re ≤ 4) (hi : |z.im - t| ≤ 2) :
    ‖riemannZeta z‖ ^ 2 ≤ 1000000000000000 * mass b t := by
  let c := point (hub b) t
  have hd : dist z c ≤ 100000000 - 1 / 10000000 := window_dist hb hz hz' hi
  have hr : |(100000000 : ℝ)| = 100000000 := abs_of_pos (by norm_num)
  have hf : DiffContOnCl ℂ (fun w => riemannZeta w ^ 2) (ball c |(100000000 : ℝ)|) := by
    rw [hr]
    exact ((disk_analytic (x := hub b) ht).differentiableOn.pow 2).diffContOnCl_ball
      (Set.Subset.refl _)
  have h := hf.circleAverage_smul_div (w := z) (by rw [hr, mem_ball]; linarith)
  let f (θ : ℝ) := ((arc b t θ - c) / (arc b t θ - z)) • riemannZeta (arc b t θ) ^ 2
  have hm : ‖∫ θ in angles, f θ‖ ≤ 1000000000000000 * mass b t := by
    rw [mass, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((arc_energy ht b).const_mul _)
    refine Eventually.of_forall fun θ => ?_
    unfold f
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (cauchy_factor hd (circleMap_mem_sphere c (by norm_num) θ)) (sq_nonneg _)
  rw [circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    ← integral_Icc_eq_integral_Ioc] at h
  change (2 * Real.pi)⁻¹ • (∫ θ in angles, f θ) = riemannZeta z ^ 2 at h
  rw [← norm_pow, ← h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans hm

lemma local_window {A b t m : ℝ} (ht : 100000000 < t) (hb : 0 ≤ b)
    (hm : 1000000000000000 * mass b t ≤ exp (2 * (m * level A))) :
    WindowBound A t b m := by
  intro z hz hz' hi
  rw [← sq_le_sq₀ (norm_nonneg _) (exp_pos _).le, ← exp_nat_mul]
  push_cast
  exact (local_max ht hb hz hz' hi).trans hm

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real Set MeasureTheory Filter

def times (A : ℝ) := Icc A (2 * A - 1)

lemma arc_line (b r t θ : ℝ) :
    arcValue b (t * r) θ =
      density (arc b 0 θ).re (t * r + (arc b 0 θ).im) := by
  have he : arc b (t * r) θ = point (arc b 0 θ).re (t * r + (arc b 0 θ).im) := by
    apply Complex.ext
    · rw [re_point]
      simp only [arc, circleMap, Complex.add_re, re_point]
    · rw [im_point]
      simp only [arc, circleMap, Complex.add_im, im_point, zero_add]
  unfold arcValue density
  rw [he]

lemma time_interval {A r y : ℝ} (ha : 1000000000 ≤ A) (hr : 1 / 2 ≤ r)
    (hr' : r ≤ 1) (hy : |y| ≤ 100000000) :
    A / 4 ≤ A * r + y ∧ A * r + y ≤ (2 * A - 1) * r + y ∧
      (2 * A - 1) * r + y ≤ 4 * A := by
  have h := abs_le.mp hy
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma time_mean {A r σ y p : ℝ} (ha : 1000000000 ≤ A) (hr : 1 / 2 ≤ r)
    (hr' : r ≤ 1) (hy : |y| ≤ 100000000) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : p + 1 / 10000000 ≤ 2 * σ) (hs' : σ ≤ A) :
    ∫ t in times A, density σ (t * r + y) ≤ 200000000000000 * budget A p := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1,h2,h3⟩ := time_interval ha hr hr' hy
  have hi : IntegrableOn (density σ) (Icc (A / 4) (4 * A)) :=
    (density_continuous σ (by linarith)).integrableOn_Icc
  have hsub : Icc (A * r + y) ((2*A-1) * r + y) ⊆ Icc (A/4) (4*A) := Icc_subset_Icc h1 h3
  have hbound := (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hsub _)).trans (mean_square (by linarith) hp hp' hs hs')
  rw [times, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_right (fun u => density σ (u + y)) hr0.ne',
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le h2,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  have hinv : r⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hr0]; linarith
  exact (mul_le_mul hinv hbound (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).trans_eq
    (by ring)

lemma arc_product {A r : ℝ} (ha : 1000000000 ≤ A) (hr : 1 / 2 ≤ r) (b : ℝ) :
    Integrable (Function.uncurry (fun t θ => arcValue b (t*r) θ))
      ((volume.restrict (times A)).prod (volume.restrict angles)) := by
  rw [Measure.prod_restrict]
  have hc : Continuous (fun x : ℝ × ℝ => arc b (x.1*r) x.2) := by
    unfold arc circleMap point
    fun_prop
  have hd : ContinuousOn (Function.uncurry (fun t θ => arcValue b (t*r) θ))
      (times A ×ˢ angles) := by
    intro x hx
    have h0 : 100000000 < x.1 * r := by nlinarith [hx.1.1]
    exact (((differentiableAt_riemannZeta (arc_ne h0 b x.2)).continuousAt.comp (f := fun y : ℝ × ℝ => arc b (y.1*r) y.2)
      (hc.continuousAt (x := x))).norm.pow 2).continuousWithinAt
  exact hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

set_option maxHeartbeats 1000000 in
lemma mass_mean {A r b p : ℝ} (ha : 1000000000 ≤ A) (hr : 1 / 2 ≤ r) (hr' : r ≤ 1)
    (hb : b ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hbp : p + 1 / 10000000 ≤ 2 * (b - 1 / 4000000)) :
    ∫ t in times A, mass b (t*r) ≤ 1600000000000000 * budget A p := by
  have hi := arc_product ha hr b
  have hc : IntegrableOn (fun _ : ℝ => 200000000000000 * budget A p) angles :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  unfold mass
  rw [integral_integral_swap hi]
  refine (setIntegral_mono_on hi.integral_prod_right hc measurableSet_Icc ?_).trans ?_
  · intro θ _
    have harc := arc_coords b 0 θ
    simp only [sub_zero] at harc
    have hσ := abs_le.mp harc.1
    unfold hub at hσ
    change (∫ t in times A, arcValue b (t*r) θ) ≤ _
    simp_rw [arc_line b r]
    exact time_mean ha hr hr' harc.2 hp hp' (by linarith) (by linarith)
  · have hv : volume.real angles ≤ 8 := by
      rw [angles, Real.volume_real_Icc, max_le_iff]
      constructor <;> linarith [pi_lt_four]
    rw [setIntegral_const, smul_eq_mul]
    have hq : 0 ≤ budget A p := (by linarith : 0 ≤ A).trans (budget_ge (by linarith) hp')
    exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 200000000000000 * budget A p)).trans_eq
      (by ring)

def cost (A b p r t : ℝ) := mass b (t*r) / exp ((1-p) * log A)

lemma cost_nonneg (A b p r t : ℝ) : 0 ≤ cost A b p r t :=
  div_nonneg (mass_nonneg _ _) (exp_pos _).le

def Modest (A : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (times A) ∧ ∫ t in times A, f t ≤ 1600000000000000 * A

lemma modest_cost {A r b p : ℝ} (ha : 1000000000 ≤ A) (hr : 1 / 2 ≤ r) (hr' : r ≤ 1)
    (hb : b ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hbp : p + 1 / 10000000 ≤ 2 * (b - 1 / 4000000)) :
    Modest A (cost A b p r) := by
  have hi : IntegrableOn (fun t => mass b (t*r)) (times A) := (arc_product ha hr b).integral_prod_left
  refine ⟨hi.div_const _, ?_⟩
  unfold cost
  rw [integral_div, div_le_iff₀ (exp_pos _), mul_assoc]
  exact mass_mean ha hr hr' hb hp hp' hbp

end SquareFreeFormula
end

noncomputable section
namespace SquareFreeFormula
open Real MeasureTheory Set Filter

lemma shared_time {A : ℝ} (ha : 1000000000 ≤ A) {f g k : ℝ → ℝ}
    (hf : Modest A f) (hg : Modest A g) (hk : Modest A k) :
    ∃ t ∈ times A, f t + g t + k t ≤ 10000000000000000 := by
  by_contra! h
  have hi : IntegrableOn (fun _ : ℝ => (10000000000000000 : ℝ)) (times A) :=
    integrableOn_const (by simp [times])
  have hj : IntegrableOn (fun t => f t + g t) (times A) := hf.1.add hg.1
  have hl : (∫ _t in times A, (10000000000000000 : ℝ)) ≤
      ∫ t in times A, f t + g t + k t :=
    setIntegral_mono_on hi (hj.add hk.1) measurableSet_Icc (fun t ht => (h t ht).le)
  rw [setIntegral_const, smul_eq_mul, integral_add hj hk.1, integral_add hf.1 hg.1] at hl
  have hv : A - 1 ≤ volume.real (times A) := by
    rw [times, volume_real_Icc]
    exact le_max_of_le_left (by linarith)
  linarith [hf.2, hg.2, hk.2]

lemma window_of_cost {A b p r t m : ℝ} (ht : 100000000 < t*r) (hb : 0 ≤ b)
    (hc : cost A b p r t ≤ 10000000000000000)
    (hl : 100000000000000000000000000000000 ≤
      2 * (m * level A) - (1-p) * log A) :
    WindowBound A (t*r) b m := by
  apply local_window ht hb
  rw [cost, div_le_iff₀ (exp_pos _)] at hc
  have he : 1000000000000000 * 10000000000000000 ≤
      exp (2 * (m * level A) - (1-p) * log A) :=
    by linarith [add_one_le_exp (2 * (m * level A) - (1-p) * log A)]
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_assoc] at he
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1000000000000000)).trans he

lemma windows_at {A : ℝ} (ha : 1000000000 ≤ A)
    (hl : 10 ^ 52 ≤ log A) :
    ∃ t ∈ Icc A (2 * A - 1),
      WindowBound A t (1 / 2 + 1 / 2000000) (1 / 100000000) ∧
      WindowBound A t (1 / 2 - 3 / 1000000) 5000 ∧
      WindowBound A (t / 2) (1 / 2) 5000 := by
  let b : ℝ := 1 / 2 + 1 / 2000000
  let d : ℝ := 1 / 2 - 3 / 1000000
  let p : ℝ := 1 - 8 / 1000000
  have hf : Modest A (cost A b 1 1) := by
    apply modest_cost ha <;> norm_num [b]
  have hg : Modest A (cost A d p 1) := by
    apply modest_cost ha <;> norm_num [d, p]
  have hk : Modest A (cost A (1 / 2) p (1 / 2)) := by
    apply modest_cost ha <;> norm_num [p]
  obtain ⟨t, ht, h⟩ := shared_time ha hf hg hk
  have hf' := cost_nonneg A b 1 1 t
  have hg' := cost_nonneg A d p 1 t
  have hk' := cost_nonneg A (1/2) p (1/2) t
  have ht' : A ≤ t := ht.1
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · have hc : cost A b 1 1 t ≤ 10000000000000000 :=
      (le_add_of_nonneg_right hg').trans ((le_add_of_nonneg_right hk').trans h)
    simpa only [mul_one] using window_of_cost (m := 1 / 100000000) (by linarith : 100000000 < t*1)
      (by norm_num [b] : 0 ≤ b) hc (by unfold level; linarith)
  · have hc : cost A d p 1 t ≤ 10000000000000000 :=
      (le_add_of_nonneg_left hf').trans ((le_add_of_nonneg_right hk').trans h)
    simpa only [mul_one] using window_of_cost (m := 5000) (by linarith : 100000000 < t*1)
      (by norm_num [d] : 0 ≤ d) hc (by unfold level p; linarith)
  · have hc : cost A (1/2) p (1/2) t ≤ 10000000000000000 :=
      (le_add_of_nonneg_left (add_nonneg hf' hg')).trans h
    rw [show t / 2 = t * (1 / 2) by ring]
    exact window_of_cost (by linarith) (by norm_num) hc (by unfold level p; linarith)

theorem windows : Windows := by
  filter_upwards [eventually_ge_atTop (1000000000 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (10 ^ 52))] with A ha hl
  exact windows_at ha hl

theorem heights : RatioHeights := heights_of_windows windows

end SquareFreeFormula
end

theorem OMA.solution : type_of% @OMA.S_mo_264815.main :=
  SquareFreeFormula.reduce SquareFreeFormula.heights
