import OMAStatements.S_mo_455130
import Mathlib
-- Credit: @pankajarm

namespace OMA.W8_455130
open OMA.S_mo_455130
open scoped lp

noncomputable def dseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma dseq_nonneg (k : ℕ) : 0 ≤ dseq k := by unfold dseq; positivity

lemma memℓp_dseq : Memℓp dseq 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  refine h.congr fun k => ?_
  have h1 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
  simp only [dseq, Real.norm_eq_abs, abs_div, abs_one]
  norm_num

noncomputable def dl : ℓ²(ℕ, ℝ) := ⟨dseq, memℓp_dseq⟩

lemma width_nonneg (k : ℕ) : 0 ≤ width k := by unfold width; positivity

lemma width_le_dseq (k : ℕ) : width k ≤ dseq k := by
  unfold width dseq
  have h1 : (1:ℝ) ≤ (k:ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma width_mul (k : ℕ) : width k * ((k:ℝ) + 1) = dseq k := by
  unfold width dseq
  have h1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  field_simp

lemma mx (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

noncomputable def cc (k : ℕ) (t : ℝ) : ℝ := width k * min 1 (((k:ℝ) + 1) * t)

noncomputable def hf (N : ℕ) (x y : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  if k < N then y k + t * (x k - y k) else max 0 (y k - cc k t)

def InBox (y : ℕ → ℝ) : Prop := ∀ n, 0 ≤ y n ∧ y n ≤ width n

lemma cc_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cc k t := by
  unfold cc
  have : 0 ≤ min 1 (((k:ℝ) + 1) * t) := le_min zero_le_one (by positivity)
  exact mul_nonneg (width_nonneg k) this

lemma hf_box (N : ℕ) {x y : ℕ → ℝ} (hx : InBox x) (hy : InBox y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : InBox (hf N x y t) := by
  intro k
  unfold hf
  obtain ⟨hx0, hx1⟩ := hx k
  obtain ⟨hy0, hy1⟩ := hy k
  split_ifs
  · constructor <;> nlinarith
  · have := cc_nonneg k ht0
    exact ⟨le_max_left _ _, max_le (width_nonneg k) (by linarith)⟩

lemma hf_zero_time (N : ℕ) (x : ℕ → ℝ) {y : ℕ → ℝ} (hy : InBox y) : hf N x y 0 = y := by
  funext k
  unfold hf cc
  split_ifs
  · simp
  · simp [(hy k).1]

lemma hf_one_time (N : ℕ) (x : ℕ → ℝ) {y : ℕ → ℝ} (hy : InBox y) (k : ℕ) :
    hf N x y 1 k = if k < N then x k else 0 := by
  unfold hf cc
  split_ifs
  · ring
  · have h1 : (1:ℝ) ≤ ((k:ℝ) + 1) * 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    rw [min_eq_left h1, mul_one]
    exact max_eq_left (by linarith [(hy k).2])

lemma hf_has_zero (N : ℕ) (x : ℕ → ℝ) {y : ℕ → ℝ} (hy : InBox y) {t : ℝ} (ht : 0 < t) :
    ∃ k, hf N x y t k = 0 := by
  refine ⟨N + ⌈1 / t⌉₊, ?_⟩
  unfold hf cc
  rw [if_neg (by omega)]
  have h1 : (1:ℝ) ≤ (((N + ⌈1 / t⌉₊ : ℕ) : ℝ) + 1) * t := by
    have h2 : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (1 / t) * t = 1 := by field_simp
    push_cast
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  rw [min_eq_left h1, mul_one]
  exact max_eq_left (by linarith [(hy (N + ⌈1 / t⌉₊)).2])

lemma hf_lip_y (N : ℕ) (x y z : ℕ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    |hf N x y t k - hf N x z t k| ≤ |y k - z k| := by
  unfold hf
  split_ifs
  · have : y k + t * (x k - y k) - (z k + t * (x k - z k)) = (1 - t) * (y k - z k) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (y k - z k)]
  · refine (mx _ _).trans ?_
    rw [show y k - cc k t - (z k - cc k t) = y k - z k by ring]

lemma cc_lip (k : ℕ) (t s : ℝ) : |cc k t - cc k s| ≤ |t - s| * dseq k := by
  unfold cc
  rw [← mul_sub, abs_mul, abs_of_nonneg (width_nonneg k), ← width_mul k]
  have h := abs_min_sub_min_le_max 1 (((k:ℝ) + 1) * t) 1 (((k:ℝ) + 1) * s)
  simp only [sub_self, abs_zero] at h
  have h2 : |((k:ℝ) + 1) * t - ((k:ℝ) + 1) * s| = ((k:ℝ) + 1) * |t - s| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [h2, max_eq_right (by positivity)] at h
  have := width_nonneg k
  calc width k * |min 1 (((k:ℝ) + 1) * t) - min 1 (((k:ℝ) + 1) * s)|
      ≤ width k * (((k:ℝ) + 1) * |t - s|) := mul_le_mul_of_nonneg_left h this
    _ = |t - s| * (width k * ((k:ℝ) + 1)) := by ring

lemma hf_lip_t (N : ℕ) {x y : ℕ → ℝ} (hx : InBox x) (hy : InBox y) (t s : ℝ) (k : ℕ) :
    |hf N x y t k - hf N x y s k| ≤ 2 * |t - s| * dseq k := by
  unfold hf
  split_ifs
  · have : y k + t * (x k - y k) - (y k + s * (x k - y k)) = (t - s) * (x k - y k) := by ring
    rw [this, abs_mul]
    have h1 : |x k - y k| ≤ 2 * dseq k := by
      have := width_le_dseq k
      rw [abs_le]; constructor <;> linarith [(hx k).1, (hx k).2, (hy k).1, (hy k).2]
    nlinarith [abs_nonneg (t - s)]
  · refine (mx _ _).trans ?_
    rw [show y k - cc k t - (y k - cc k s) = -(cc k t - cc k s) by ring, abs_neg]
    have := cc_lip k t s
    nlinarith [abs_nonneg (t - s), dseq_nonneg k]

lemma hf_self (N : ℕ) {x : ℕ → ℝ} (hx : InBox x) {t : ℝ} (ht0 : 0 ≤ t) (k : ℕ) :
    |hf N x x t k - x k| ≤ if k < N then 0 else |x k| := by
  unfold hf
  split_ifs
  · simp
  · have := cc_nonneg k ht0
    have h0 := (hx k).1
    rw [abs_of_nonneg h0, abs_le]
    constructor
    · linarith [le_max_left 0 (x k - cc k t)]
    · have : max 0 (x k - cc k t) ≤ x k := max_le h0 (by linarith)
      linarith [le_max_left 0 (x k - cc k t)]

lemma inBox_of_mem {y : ℓ²(ℕ, ℝ)} (hy : y ∈ pseudoBoundary) : InBox (y : ℕ → ℝ) := hy.1

lemma memℓp_hf (N : ℕ) {x y : ℕ → ℝ} (hx : InBox x) (hy : InBox y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Memℓp (hf N x y t) 2 := by
  refine memℓp_dseq.mono fun k => ?_
  have h := hf_box N hx hy ht0 ht1 k
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans (width_le_dseq k)

/-- The homotopy as a map into ℓ². -/
noncomputable def Hl (N : ℕ) (x : pseudoBoundary) (p : unitInterval × pseudoBoundary) :
    ℓ²(ℕ, ℝ) :=
  ⟨hf N (x.1 : ℕ → ℝ) (p.2.1 : ℕ → ℝ) p.1.1,
    memℓp_hf N x.2.1 p.2.2.1 p.1.2.1 p.1.2.2⟩

lemma Hl_apply (N : ℕ) (x : pseudoBoundary) (p : unitInterval × pseudoBoundary) (k : ℕ) :
    Hl N x p k = hf N (x.1 : ℕ → ℝ) (p.2.1 : ℕ → ℝ) p.1.1 k := rfl

lemma Hl_mem (N : ℕ) (x : pseudoBoundary) (p : unitInterval × pseudoBoundary) :
    Hl N x p ∈ pseudoBoundary := by
  refine ⟨hf_box N x.2.1 p.2.2.1 p.1.2.1 p.1.2.2, ?_⟩
  rcases eq_or_lt_of_le p.1.2.1 with h | h
  · have : hf N (x.1 : ℕ → ℝ) (p.2.1 : ℕ → ℝ) p.1.1 = (p.2.1 : ℕ → ℝ) := by
      rw [← h]; exact hf_zero_time N _ p.2.2.1
    obtain ⟨n, hn⟩ := p.2.2.2
    refine ⟨n, ?_⟩
    change hf N (x.1 : ℕ → ℝ) (p.2.1 : ℕ → ℝ) p.1.1 n = 0 ∨
      hf N (x.1 : ℕ → ℝ) (p.2.1 : ℕ → ℝ) p.1.1 n = width n
    rw [this]; exact hn
  · obtain ⟨k, hk⟩ := hf_has_zero N (x.1 : ℕ → ℝ) p.2.2.1 h
    exact ⟨k, Or.inl hk⟩

lemma norm_dl_nonneg : 0 ≤ ‖dl‖ := norm_nonneg _

lemma Hl_dist (N : ℕ) (x : pseudoBoundary) (p q : unitInterval × pseudoBoundary) :
    dist (Hl N x p) (Hl N x q) ≤ (1 + 2 * ‖dl‖) * dist p q := by
  rw [dist_eq_norm]
  have hp2 : (2 : ENNReal) ≠ 0 := by norm_num
  let mid : unitInterval × pseudoBoundary := (p.1, q.2)
  have e1 : ‖Hl N x p - Hl N x mid‖ ≤ ‖p.2.1 - q.2.1‖ := by
    apply lp.norm_mono hp2
    intro k
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, Hl_apply, mid]
    exact hf_lip_y N _ _ _ p.1.2.1 p.1.2.2 k
  have e2 : ‖Hl N x mid - Hl N x q‖ ≤ ‖(2 * |(p.1.1 : ℝ) - q.1.1|) • dl‖ := by
    apply lp.norm_mono hp2
    intro k
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, Hl_apply, mid, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    refine (hf_lip_t N x.2.1 q.2.2.1 _ _ k).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    change _ = _ * |dseq k|
    rw [abs_of_nonneg (dseq_nonneg k)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at e2
  have d1 : ‖p.2.1 - q.2.1‖ ≤ dist p q := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_eq rfl
  have d2 : |(p.1.1 : ℝ) - q.1.1| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans_eq rfl
  calc ‖Hl N x p - Hl N x q‖ ≤ ‖Hl N x p - Hl N x mid‖ + ‖Hl N x mid - Hl N x q‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ dist p q + 2 * |(p.1.1 : ℝ) - q.1.1| * ‖dl‖ := add_le_add (e1.trans d1) e2
    _ ≤ dist p q + 2 * dist p q * ‖dl‖ := by gcongr
    _ = (1 + 2 * ‖dl‖) * dist p q := by ring

lemma Hl_cont (N : ℕ) (x : pseudoBoundary) : Continuous (Hl N x) := by
  have hK : (0:ℝ) ≤ 1 + 2 * ‖dl‖ := by positivity
  exact (LipschitzWith.of_dist_le_mul (K := ⟨1 + 2 * ‖dl‖, hK⟩)
    fun p q => Hl_dist N x p q).continuous

noncomputable def F (N : ℕ) (x : pseudoBoundary) : C(unitInterval × pseudoBoundary, pseudoBoundary) :=
  ⟨fun p => ⟨Hl N x p, Hl_mem N x p⟩, (Hl_cont N x).subtype_mk _⟩

lemma F_zero (N : ℕ) (x y : pseudoBoundary) : F N x (0, y) = y := by
  apply Subtype.ext; apply lp.ext
  exact hf_zero_time N _ y.2.1

lemma F_one (N : ℕ) (x y z : pseudoBoundary) : F N x (1, y) = F N x (1, z) := by
  apply Subtype.ext; apply lp.ext
  funext k
  change hf N (x.1 : ℕ → ℝ) (y.1 : ℕ → ℝ) 1 k = hf N (x.1 : ℕ → ℝ) (z.1 : ℕ → ℝ) 1 k
  rw [hf_one_time N _ y.2.1, hf_one_time N _ z.2.1]

lemma F_near (N : ℕ) (x : pseudoBoundary) (t : unitInterval) :
    dist (F N x (t, x)) x ≤ ‖(x.1 : ℓ²(ℕ, ℝ)) - ∑ i ∈ Finset.range N, lp.single 2 i (x.1 i)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply lp.norm_mono (by norm_num)
  intro k
  change ‖hf N (x.1 : ℕ → ℝ) (x.1 : ℕ → ℝ) t.1 k - x.1 k‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (hf_self N x.2.1 t.2.1 k).trans (le_of_eq ?_)
  rw [lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply, Real.norm_eq_abs]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_range.2 h) hk
  · rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have : k ≠ i := by
        intro e; subst e; exact h (Finset.mem_range.1 hi)
      simp [this]

lemma zero_mem : (0 : ℓ²(ℕ, ℝ)) ∈ pseudoBoundary :=
  ⟨fun n => ⟨le_refl _, by simp [width_nonneg]⟩, ⟨0, Or.inl rfl⟩⟩

theorem sol : ContractibleSpace pseudoBoundary ∧ LocallyContractibleSpace pseudoBoundary := by
  have x0 : pseudoBoundary := ⟨0, zero_mem⟩
  constructor
  · rw [contractible_iff_id_nullhomotopic]
    refine ⟨F 0 x0 (1, x0), ⟨?_⟩⟩
    exact { toFun := F 0 x0
            continuous_toFun := (F 0 x0).continuous
            map_zero_left := fun y => F_zero 0 x0 y
            map_one_left := fun y => F_one 0 x0 y x0 }
  · intro x U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hsum := (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) x.1).tendsto_sum_nat
    have ht : Filter.Tendsto
        (fun N => ‖(x.1 : ℓ²(ℕ, ℝ)) - ∑ i ∈ Finset.range N, lp.single 2 i (x.1 i)‖)
        Filter.atTop (nhds 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hsum)
      simpa [norm_sub_rev] using this
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) (ε / 2) (by positivity)
    specialize hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN
    have hVU : Metric.ball x (ε / 2) ⊆ U :=
      (Metric.ball_subset_ball (by linarith)).trans hball
    refine ⟨Metric.ball x (ε / 2), hVU, Metric.ball_mem_nhds _ (by positivity), ?_⟩
    have hin : ∀ (t : unitInterval) (y : pseudoBoundary), y ∈ Metric.ball x (ε / 2) →
        F N x (t, y) ∈ U := by
      intro t y hy
      apply hball
      rw [Metric.mem_ball] at hy ⊢
      have h1 : dist (F N x (t, y)) (F N x (t, x)) ≤ dist y x := by
        rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        apply lp.norm_mono (by norm_num)
        intro k
        change ‖hf N (x.1 : ℕ → ℝ) (y.1 : ℕ → ℝ) t.1 k - hf N (x.1 : ℕ → ℝ) (x.1 : ℕ → ℝ) t.1 k‖
          ≤ ‖(y.1 : ℕ → ℝ) k - (x.1 : ℕ → ℝ) k‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact hf_lip_y N _ _ _ t.2.1 t.2.2 k
      have h2 := F_near N x t
      calc dist (F N x (t, y)) x ≤ dist (F N x (t, y)) (F N x (t, x)) + dist (F N x (t, x)) x :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (h1.trans_lt hy) (h2.trans hN.le)
        _ = ε := by ring
    refine ⟨⟨F N x (1, x), hin 1 x (Metric.mem_ball_self (by positivity))⟩, ⟨?_⟩⟩
    exact { toFun := fun p => ⟨F N x (p.1, p.2.1), hin p.1 p.2.1 p.2.2⟩
            continuous_toFun := by
              apply Continuous.subtype_mk
              exact (F N x).continuous.comp (continuous_fst.prodMk
                (continuous_subtype_val.comp continuous_snd))
            map_zero_left := fun y => by
              apply Subtype.ext
              exact F_zero N x y.1
            map_one_left := fun y => by
              apply Subtype.ext
              exact F_one N x y.1 x }

end OMA.W8_455130

theorem OMA.solution : type_of% @OMA.S_mo_455130.main := OMA.W8_455130.sol
