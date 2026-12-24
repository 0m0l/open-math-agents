import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3_H1_R1

-- Reduction Kakeya.kakeya_set_conjecture.R3.H1.R1.H1.R1 of step Kakeya.kakeya_set_conjecture.R3.H1.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H1_R1


open MeasureTheory TopologicalSpace
open scoped ENNReal

/- All dimensions in the assigned range are kept. Only finitely many centers
and one dyadic thickness enter each estimate. The constant is uniform in both. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ),
    let r := ((2:ℝ)^k)⁻¹
    let T := fun (ω x : EuclideanSpace ℝ (Fin n)) =>
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) r
    (∫⁻ ω, ⨆ i : Fin N, ((∫⁻ y in T ω (u i), ‖f y‖ₑ) / volume (T ω (u i))) ^ n
      ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        (ENNReal.ofReal (C * r ^ (-ε)) * eLpNorm f n volume) ^ n

/-- Single-tube regularity. See the tube-mass and translation lemmas in Kakeya R4. -/
def H2 : Prop := ∀ n : ℕ, n ≤ 10000 → 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →
    let T := fun (ω x : EuclideanSpace ℝ (Fin n)) =>
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ
    let A := fun ω x => (∫⁻ y in T ω x, ‖f y‖ₑ) / volume (T ω x)
    (∀ ω, LowerSemicontinuous (A ω)) ∧ (∀ x, Measurable (fun ω => A ω x))

/-- Dimension-dependent tube doubling, with no function or maximal operator. -/

lemma tube_doubling (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ δ r : ℝ, 0 < δ → δ ≤ r → r ≤ 2*δ → r ≤ 1 →
    ∀ ω x : EuclideanSpace ℝ (Fin n),
    let T := fun s => ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) s
    0 < volume (T δ) ∧ volume (T r) < ∞ ∧ volume (T r) ≤ ENNReal.ofReal K * volume (T δ) := by
  refine ⟨|(2:ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))|, by positivity, ?_⟩
  intro δ r hp _ hu _ ω x T
  have sub : T r ⊆ AffineMap.homothety x (2:ℝ) '' T δ := by
    intro y hy
    obtain ⟨t,ht,hy⟩ := Set.mem_iUnion₂.mp hy
    let z := x + (1/2:ℝ) • (y-x)
    refine ⟨z, Set.mem_iUnion₂.mpr ⟨t/2, ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm]
      have e : z - (x + (t/2) • ω) = (1/2:ℝ) • (y - (x + t • ω)) := by
        unfold z
        module
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      rw [Metric.mem_ball,dist_eq_norm] at hy
      linarith
    · simp only [z,AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
  have bd : T r ⊆ Metric.ball x (r+‖ω‖) := by
    intro y hy
    obtain ⟨t,ht,hy⟩ := Set.mem_iUnion₂.mp hy
    have h : dist (x+t • ω) x ≤ ‖ω‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    exact (dist_triangle _ (x+t • ω) _).trans_lt (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy) h)
  refine ⟨(Metric.measure_ball_pos volume x hp).trans_le (measure_mono ?_),
    (measure_mono bd).trans_lt measure_ball_lt_top, (measure_mono sub).trans_eq
      (Measure.addHaar_image_homothety volume x 2 (T δ))⟩
  exact Set.subset_iUnion₂_of_subset 0 (by constructor <;> norm_num) (by simp)

lemma dense_sup {X : Type*} [TopologicalSpace X] (u : ℕ → X) (hu : DenseRange u)
    (g : X → ℝ≥0∞) (hg : LowerSemicontinuous g) : (⨆ x, g x) = ⨆ i, g (u i) := by
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun i => le_iSup g (u i))
  by_contra! h
  obtain ⟨i,hi⟩ := hu.exists_mem_open (hg.isOpen_preimage (⨆ j, g (u j))) ⟨x,h⟩
  exact (not_lt_of_ge (le_iSup (fun j => g (u j)) i)) hi

lemma lift_finite {X Y : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace Y] (μ : Measure Y) (n : ℕ) (hn : 0 < n)
    (A D : Y → X → ℝ≥0∞) (K R : ℝ≥0∞)
    (lower : ∀ y, LowerSemicontinuous (A y))
    (meas : ∀ x, Measurable (fun y => A y x))
    (md : ∀ x, Measurable (fun y => D y x))
    (cmp : ∀ y x, A y x ≤ K * D y x)
    (bound : ∀ (u : ℕ → X) (N : ℕ),
      (∫⁻ y, ⨆ i : Fin N, D y (u i) ^ n ∂μ) ≤ R ^ n) :
    Measurable (fun y => ⨆ x, A y x) ∧
    eLpNorm (fun y => ⨆ x, A y x) n μ ≤ K * R := by
  obtain ⟨u,hu⟩ := exists_dense_seq X
  have eq (y : Y) := dense_sup u hu (A y) (lower y)
  constructor
  · simp_rw [eq]
    exact Measurable.iSup fun i => meas (u i)
  let F (N : ℕ) (y : Y) := ⨆ i : Fin N, D y (u i) ^ n
  have mf (N : ℕ) : Measurable (F N) := Measurable.iSup fun i : Fin N => (md (u i)).pow_const n
  have mono : Monotone F := by
    intro i j hij y
    exact iSup_le fun k : Fin i => le_iSup (fun l : Fin j => D y (u l) ^ n)
      ⟨k.val,k.isLt.trans_le hij⟩
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by finiteness),
      ENNReal.toReal_natCast,one_div,ENNReal.rpow_inv_le_iff hr]
  simp only [ENNReal.rpow_natCast, mul_pow]
  refine le_trans (b := ∫⁻ y, K^n * (⨆ i, F i y) ∂μ) (lintegral_mono ?_) ?_
  · intro y
    change (⨆ x, A y x) ^ n ≤ K^n * (⨆ i, F i y)
    rw [eq, ← ENNReal.rpow_natCast, ← ENNReal.le_rpow_inv_iff hr]
    refine iSup_le fun i => ?_
    rw [ENNReal.le_rpow_inv_iff hr, ENNReal.rpow_natCast]
    refine (pow_le_pow_left' (cmp y (u i)) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right (le_iSup_of_le (i+1) (le_iSup
      (fun k : Fin (i+1) => D y (u k) ^ n) ⟨i,by omega⟩)) _
  · rw [lintegral_const_mul _ (Measurable.iSup mf),lintegral_iSup mf mono]
    exact mul_le_mul_right (iSup_le (bound u)) _

lemma dyadic (δ : ℝ) (hp : 0 < δ) (h : δ ≤ 1) :
    ∃ k : ℕ, δ ≤ ((2:ℝ)^k)⁻¹ ∧ ((2:ℝ)^k)⁻¹ ≤ 2*δ := by
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near (one_le_inv₀ hp |>.mpr h) (show (1:ℝ)<2 by norm_num)
  refine ⟨k, (le_inv_comm₀ hp (by positivity)).mpr hk, ?_⟩
  rw [pow_succ] at hl
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have := (inv_lt_iff_one_lt_mul₀ hp).mp hl
  nlinarith

lemma compare {U : Type*} [MeasurableSpace U] {μ : Measure U}
    (g : U → ℝ≥0∞) (s t : Set U) (K : ℝ≥0∞)
    (h : s ⊆ t) (hp : 0 < μ s) (hb : μ t < ∞) (hd : μ t ≤ K * μ s) :
    (∫⁻ y in s, g y ∂μ) / μ s ≤ K * ((∫⁻ y in t, g y ∂μ) / μ t) := by
  have le : μ s ≤ μ t := measure_mono h
  apply (ENNReal.div_le_iff hp.ne' (le.trans_lt hb).ne).mpr
  calc
    _ ≤ ∫⁻ y in t, g y ∂μ := lintegral_mono_set h
    _ = ((∫⁻ y in t, g y ∂μ) / μ t) * μ t :=
      (ENNReal.div_mul_cancel (hp.trans_le le).ne' hb.ne).symm
    _ ≤ ((∫⁻ y in t, g y ∂μ) / μ t) * (K * μ s) := mul_le_mul_right hd _
    _ = _ := by ac_rfl

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1.H1 := by
  intro finite regular n hi lo ε he
  obtain ⟨C,hC,hfin⟩ := finite n hi lo ε he
  obtain ⟨K,hK,hvol⟩ := tube_doubling n
  refine ⟨K*C,by positivity,?_⟩
  intro δ hp hone f hf
  obtain ⟨k,hl,hu⟩ := dyadic δ hp hone
  let r := ((2:ℝ)^k)⁻¹
  have hr : 0 < r := hp.trans_le hl
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let T (s : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :=
    ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) s
  let A (s : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :=
    (∫⁻ y in T s ω x, ‖f y‖ₑ) / volume (T s ω x)
  have cmp (ω x) : A δ ω x ≤ ENNReal.ofReal K * A r ω x := by
    obtain ⟨p,b,d⟩ := hvol δ r hp hl hu hr1 ω x
    apply compare (μ := volume) (fun y => ‖f y‖ₑ) (T δ ω x) (T r ω x) _ _ p b d
    exact Set.iUnion₂_mono fun _ _ => Metric.ball_subset_ball hl
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val
  obtain ⟨low,meas⟩ := regular n hi lo δ hp hone f hf
  obtain ⟨hm,hb⟩ := lift_finite σ n (by omega) (A δ) (A r) (ENNReal.ofReal K)
    (ENNReal.ofReal (C * r ^ (-ε)) * eLpNorm f n volume)
    low meas (regular n hi lo r hr hr1 f hf).2 cmp (hfin k f hf)
  have final : eLpNorm (fun ω => ⨆ x, A δ ω x) n σ ≤
      ENNReal.ofReal (K*C * δ ^ (-ε)) * eLpNorm f n volume := by
    refine hb.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le, ← mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hl (by linarith)) (by positivity))) _
  exact ⟨⟨hm.aestronglyMeasurable,final.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩,final⟩

end OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H1_R1
