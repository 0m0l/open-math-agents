import OMAReductions.R_mo_419965_R1

open OMA.S_mo_419965 Filter Topology
namespace Mass
noncomputable section
variable {t : ℝ}

def a (t : ℝ) (k : ℕ) := (-1 : ℝ)^k * t^(k.choose 2) / qPochhammer t k

lemma az (t : ℝ) : a t 0 = 1 := by simp [a, qPochhammer]

lemma recA (ht : 0 < t) (hu : t < 1) (k : ℕ) :
    a t (k+1) * (1 - t^(k+1)) = -(a t k * t^k) := by
  have hn := (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))).ne'
  unfold a qPochhammer
  rw [Finset.prod_Icc_succ_top (by omega), Nat.choose_succ_succ, Nat.choose_one_right,
    pow_add, pow_succ (-1 : ℝ), ← div_div, div_mul_cancel₀ _ hn]
  ring

lemma sa (ht : 0 < t) (hu : t < 1) : Summable (a t) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with k hk
  have hp := sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))
  have he := congrArg norm (recA ht hu k)
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (pow_nonneg ht.le k)] at he
  apply le_of_mul_le_mul_right _ hp
  rw [he, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (show t^k*t ≤ t^k by
    nlinarith [pow_nonneg ht.le k]) (norm_nonneg (a t k)),
    mul_le_mul_of_nonneg_left hk.le (norm_nonneg (a t k))]

def series (t x : ℝ) := ∑' k : ℕ, a t k * x^k

lemma bound (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    ‖a t k * x^k‖ ≤ ‖a t k‖ := by
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 k)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)

lemma weighted (ht : 0 < t) (hu : t < 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun k : ℕ => a t k * x^k) :=
  (sa ht hu).norm.of_norm_bounded (bound t hx)

lemma shift (ht : 0 < t) (hu : t < 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    series t x = (1-x) * series t (t*x) := by
  have h := weighted ht hu hx
  have g := weighted ht hu (show t*x ∈ Set.Icc (0:ℝ) 1 from
    ⟨mul_nonneg ht.le hx.1, (mul_le_of_le_one_left hx.1 hu.le).trans hx.2⟩)
  suffices series t x - series t (t*x) = -x * series t (t*x) by linarith
  unfold series
  rw [← h.tsum_sub g, (h.sub g).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_one, sub_self, zero_add]
  apply tsum_congr
  intro k
  rw [mul_pow, pow_succ x, pow_succ t]
  have e := recA ht hu k
  rw [pow_succ t] at e
  linear_combination x ^ k * x * e

lemma euler (ht : 0 < t) (hu : t < 1) :
    series t t = qPochhammerInf t ∧ qPochhammerInf t ≠ 0 := by
  have hs : Summable (fun k : ℕ => ‖-(t^(k+1))‖) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one ht.le hu)).neg.norm
  have hm : Multipliable (fun k : ℕ => 1 - t^(k+1)) := by
    simpa only [sub_eq_add_neg] using (multipliable_one_add_of_summable
      (f := fun k : ℕ => -(t^(k+1))) hs)
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => t^(n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).comp (tendsto_add_atTop_nat 1)
    have hS : Tendsto (fun n : ℕ => series t (t^(n+1))) atTop (𝓝 1) := by
      have z : series t 0 = 1 := by
        unfold series
        rw [tsum_eq_single 0]
        · simp [az]
        · intro k hk
          simp [zero_pow hk]
      rw [← z]
      exact tendsto_tsum_of_dominated_convergence (sa ht hu).norm
        (fun k => tendsto_const_nhds.mul (hlim.pow k))
        (Eventually.of_forall fun n => bound t ⟨pow_nonneg ht.le _, pow_le_one₀ ht.le hu.le⟩)
    have key (n : ℕ) : (∏ k ∈ Finset.range n, (1 - t^(k+1))) * series t (t^(n+1)) =
        series t t := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, mul_assoc, ← ih]
        congr 1
        rw [shift ht hu (show t^(n+1) ∈ Set.Icc (0:ℝ) 1 from
          ⟨pow_nonneg ht.le _, pow_le_one₀ ht.le hu.le⟩), pow_succ t (n+1), mul_comm (t^(n+1)) t]
    have h := hm.hasProd.tendsto_prod_nat.mul hS
    simp only [key, mul_one] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  · unfold qPochhammerInf
    simp only [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable _ hs
    intro k
    rw [← sub_eq_add_neg]
    exact (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))).ne'

def E (t : ℝ) (d : ℤ) := Real.exp (-(t^d))
def gap (t : ℝ) (d : ℤ) := E t (d+1) - E t d

lemma gp (ht : 0 < t) (hu : t < 1) (d : ℤ) : 0 ≤ gap t d := by
  unfold gap E
  rw [sub_nonneg, Real.exp_le_exp, neg_le_neg_iff, zpow_add₀ ht.ne', zpow_one]
  exact mul_le_of_le_one_right (by positivity) hu.le

lemma mass (ht : 0 < t) (hu : t < 1) : HasSum (gap t) 1 := by
  have hp : HasSum (fun n : ℕ => gap t n) (1 - E t 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => gp ht hu _) _).2
    have h : Tendsto (fun n : ℕ => E t n) atTop (𝓝 1) := by
      simpa [E] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).neg.rexp
    convert h.sub_const (E t 0) using 1
    funext n
    exact Finset.sum_range_sub (fun k : ℕ => E t k) n
  have hn : HasSum (fun n : ℕ => gap t (-(n+1 : ℤ))) (E t 0 - 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => gp ht hu _) _).2
    have h : Tendsto (fun n : ℕ => E t (-(n:ℤ))) atTop (𝓝 0) := by
      have hi := tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ ht |>.mpr hu)
      simpa [E, Function.comp_def] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hi)
    convert h.const_sub (E t 0) using 1
    funext n
    have eq (k : ℕ) : gap t (-(k+1 : ℤ)) = E t (-k : ℤ) - E t (-(↑(k+1 : ℕ) : ℤ)) := by
      unfold gap
      rw [show -(k+1 : ℤ) + 1 = -(k:ℤ) by omega, Nat.cast_add, Nat.cast_one]
    simp_rw [eq]
    exact Finset.sum_range_sub' (fun k : ℕ => E t (-k : ℤ)) n
  simpa using HasSum.of_nat_of_neg_add_one (f := gap t) hp hn

def b (t : ℝ) (k : ℕ) := a t k * t^k
def W (t : ℝ) (k : ℕ) (d : ℤ) := b t k * gap t (d-k-1)

lemma row (ht : 0 < t) (hu : t < 1) (k : ℕ) :
    HasSum (fun d : ℤ => gap t (d-k-1)) 1 := by
  let e : ℤ ≃ ℤ := (Equiv.subRight (k:ℤ)).trans (Equiv.subRight (1:ℤ))
  change HasSum (gap t ∘ e) 1
  rw [Equiv.hasSum_iff]
  exact mass ht hu

lemma joint (ht : 0 < t) (hu : t < 1) :
    Summable (Function.uncurry (W t)) := by
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨?_, ?_⟩
  · intro k
    exact ((row ht hu k).mul_left (b t k)).summable.norm
  · have hb : Summable (b t) := weighted ht hu ⟨ht.le,hu.le⟩
    refine hb.norm.congr fun k => ?_
    change ‖b t k‖ = ∑' d : ℤ, ‖b t k * gap t (d-k-1)‖
    simp_rw [norm_mul, Real.norm_of_nonneg (gp ht hu _)]
    rw [tsum_mul_left, (row ht hu k).tsum_eq, mul_one]

lemma regroup (ht : 0 < t) (hu : t < 1) (d : ℤ) :
    (∑' k, W t k d) = ∑' k, term t d k := by
  let C := fun k : ℕ => b t k * E t (d-k)
  let D := fun k : ℕ => b t k * E t (d-k-1)
  have he (j : ℤ) : ‖E t j‖ ≤ 1 := by
    unfold E
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hb : Summable (b t) := weighted ht hu ⟨ht.le,hu.le⟩
  have hc : Summable C := hb.norm.of_norm_bounded fun k => by
    unfold C
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he _)
  have hd : Summable D := hb.norm.of_norm_bounded fun k => by
    unfold D
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he _)
  have hs : Summable (term t d) := (sa ht hu).norm.of_norm_bounded fun k => by
    change ‖a t k * E t (d-k)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he _)
  have eq (k : ℕ) : W t k d = C k - D k := by
    simp [C,D,W,gap,mul_sub]
  simp_rw [eq]
  rw [hc.tsum_sub hd, hc.tsum_eq_zero_add, hs.tsum_eq_zero_add, add_sub_assoc,
    ← ((summable_nat_add_iff 1).2 hc).tsum_sub hd]
  congr 1
  · simp [C,b,az,term,qPochhammer,E]
  · apply tsum_congr
    intro k
    change b t (k+1) * E t (d-↑(k+1)) - b t k * E t (d-k-1) =
      a t (k+1) * E t (d-↑(k+1))
    rw [show d-↑(k+1 : ℕ) = d-k-1 by omega, ← sub_mul]
    congr 1
    unfold b
    linear_combination -1 * recA ht hu k

end
end Mass

open Mass
theorem OMA.solution : OMA.R_mo_419965_R1.H3 := by
  intro t ht hu
  have h := joint ht hu
  have hb : Summable (b t) := weighted ht hu ⟨ht.le,hu.le⟩
  have H : HasSum (fun d => ∑' k, W t k d) (qPochhammerInf t) := by
    have Hs : Summable (fun d => ∑' k, W t k d) := h.prod_symm.prod
    rw [← (euler ht hu).1]
    convert Hs.hasSum using 1
    rw [h.tsum_comm]
    unfold series
    apply tsum_congr
    intro k
    exact (by simpa [W,b] using ((row ht hu k).mul_left (b t k)).tsum_eq.symm)
  have H' := H.mul_left (1 / qPochhammerInf t)
  rw [one_div_mul_cancel (euler ht hu).2] at H'
  exact H'.congr_fun fun d => congrArg (fun x => 1 / qPochhammerInf t * x) ((regroup ht hu d).symm)
