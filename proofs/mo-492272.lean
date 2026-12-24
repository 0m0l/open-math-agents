import OMAStatements.S_mo_492272

open OMA.S_mo_492272
open Filter Topology
open scoped Uniformity

namespace OMA.P_mo_492272

/-! Part 1: Geometric data on the closed unit disk -/

abbrev Disk := Metric.closedBall (0 : ℂ) 1

lemma mem_disk_iff {z : ℂ} : z ∈ Disk ↔ ‖z‖ ≤ 1 := by
  simp [Disk, Metric.mem_closedBall, dist_zero_right]

def conjD (z : Disk) : Disk :=
  ⟨starRingEnd ℂ z.1, by
    rw [mem_disk_iff, Complex.norm_conj]
    exact mem_disk_iff.mp z.2⟩

lemma continuous_conjD : Continuous conjD := by
  refine Continuous.subtype_mk ?_ _
  exact Complex.continuous_conj.comp continuous_subtype_val

lemma conjD_conjD (z : Disk) : conjD (conjD z) = z := by
  apply Subtype.ext
  simp [conjD]

lemma mul_conjD_of_norm_eq_one {z : Disk} (hz : ‖(z : ℂ)‖ = 1) :
    (z : ℂ) * (conjD z : ℂ) = 1 := by
  change (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma conjD_eq_inv_of_norm_eq_one {z : Disk} (hz : ‖(z : ℂ)‖ = 1) :
    (conjD z : ℂ) = (z : ℂ)⁻¹ := by
  have hne : (z : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  exact mul_left_cancel₀ hne (by rw [mul_conjD_of_norm_eq_one hz, mul_inv_cancel₀ hne])

structure L0 (d : ℤ) where
  f1 : C(Disk, ℂ)
  f2 : C(Disk, ℂ)
  glue : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → f1 z = (z : ℂ) ^ d * f2 (conjD z)

lemma L0.ext {d : ℤ} {a b : L0 d} (h1 : a.f1 = b.f1) (h2 : a.f2 = b.f2) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  rfl

noncomputable instance instAddCommGroupL0 (d : ℤ) : AddCommGroup (L0 d) where
  zero := ⟨0, 0, by intro z _; simp⟩
  add a b := ⟨a.f1 + b.f1, a.f2 + b.f2, by
    intro z hz
    simp only [ContinuousMap.add_apply, a.glue z hz, b.glue z hz, mul_add]⟩
  neg a := ⟨-a.f1, -a.f2, by
    intro z hz
    simp only [ContinuousMap.neg_apply, a.glue z hz, mul_neg]⟩
  sub a b := ⟨a.f1 - b.f1, a.f2 - b.f2, by
    intro z hz
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, a.glue z hz, b.glue z hz, mul_sub]⟩
  nsmul n a := ⟨n • a.f1, n • a.f2, by
    intro z hz
    rw [ContinuousMap.coe_nsmul, ContinuousMap.coe_nsmul, Pi.smul_apply, Pi.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul, a.glue z hz]
    ring⟩
  zsmul n a := ⟨n • a.f1, n • a.f2, by
    intro z hz
    rw [ContinuousMap.coe_zsmul, ContinuousMap.coe_zsmul, Pi.smul_apply, Pi.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul, a.glue z hz]
    ring⟩
  add_assoc a b c := L0.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := L0.ext (zero_add _) (zero_add _)
  add_zero a := L0.ext (add_zero _) (add_zero _)
  nsmul_zero a := L0.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := L0.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := L0.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := L0.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.f1 = (n : ℤ) • a.f1 + a.f1
    push_cast; rw [add_zsmul, one_zsmul]) (by
    change ((n + 1 : ℕ) : ℤ) • a.f2 = (n : ℤ) • a.f2 + a.f2
    push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := L0.ext (by
    change Int.negSucc n • a.f1 = -(((n + 1 : ℕ) : ℤ) • a.f1)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl) (by
    change Int.negSucc n • a.f2 = -(((n + 1 : ℕ) : ℤ) • a.f2)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  sub_eq_add_neg a b := L0.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := L0.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := L0.ext (add_comm _ _) (add_comm _ _)

@[simp] lemma L0.zero_f1 (d : ℤ) : (0 : L0 d).f1 = 0 := rfl
@[simp] lemma L0.zero_f2 (d : ℤ) : (0 : L0 d).f2 = 0 := rfl
@[simp] lemma L0.add_f1 {d : ℤ} (a b : L0 d) : (a + b).f1 = a.f1 + b.f1 := rfl
@[simp] lemma L0.add_f2 {d : ℤ} (a b : L0 d) : (a + b).f2 = a.f2 + b.f2 := rfl
@[simp] lemma L0.neg_f1 {d : ℤ} (a : L0 d) : (-a).f1 = -a.f1 := rfl
@[simp] lemma L0.neg_f2 {d : ℤ} (a : L0 d) : (-a).f2 = -a.f2 := rfl
@[simp] lemma L0.sub_f1 {d : ℤ} (a b : L0 d) : (a - b).f1 = a.f1 - b.f1 := rfl
@[simp] lemma L0.sub_f2 {d : ℤ} (a b : L0 d) : (a - b).f2 = a.f2 - b.f2 := rfl

noncomputable def mulL0 {d e s : ℤ} (h : d + e = s) (a : L0 d) (b : L0 e) : L0 s where
  f1 := a.f1 * b.f1
  f2 := a.f2 * b.f2
  glue := by
    intro z hz
    have hne : (z : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      norm_num at hz
    simp only [ContinuousMap.mul_apply, a.glue z hz, b.glue z hz]
    rw [← h, zpow_add₀ hne]
    ring

noncomputable def oneL0 : L0 0 where
  f1 := 1
  f2 := 1
  glue := by intro z _; simp

lemma mulL0_zero_left {d e s : ℤ} (h : d + e = s) (b : L0 e) : mulL0 h (0 : L0 d) b = 0 :=
  L0.ext (zero_mul _) (zero_mul _)

lemma mulL0_zero_right {d e s : ℤ} (h : d + e = s) (a : L0 d) : mulL0 h a (0 : L0 e) = 0 :=
  L0.ext (mul_zero _) (mul_zero _)

lemma mulL0_add_left {d e s : ℤ} (h : d + e = s) (a₁ a₂ : L0 d) (b : L0 e) :
    mulL0 h (a₁ + a₂) b = mulL0 h a₁ b + mulL0 h a₂ b :=
  L0.ext (add_mul _ _ _) (add_mul _ _ _)

lemma mulL0_add_right {d e s : ℤ} (h : d + e = s) (a : L0 d) (b₁ b₂ : L0 e) :
    mulL0 h a (b₁ + b₂) = mulL0 h a b₁ + mulL0 h a b₂ :=
  L0.ext (mul_add _ _ _) (mul_add _ _ _)

lemma mulL0_comm {d e s : ℤ} (h1 : d + e = s) (h2 : e + d = s) (a : L0 d) (b : L0 e) :
    mulL0 h1 a b = mulL0 h2 b a :=
  L0.ext (mul_comm _ _) (mul_comm _ _)

lemma mulL0_assoc {d₁ d₂ d₃ s₁₂ s₂₃ s : ℤ}
    (h12 : d₁ + d₂ = s₁₂) (h12_3 : s₁₂ + d₃ = s)
    (h23 : d₂ + d₃ = s₂₃) (h1_23 : d₁ + s₂₃ = s)
    (a : L0 d₁) (b : L0 d₂) (c : L0 d₃) :
    mulL0 h12_3 (mulL0 h12 a b) c = mulL0 h1_23 a (mulL0 h23 b c) :=
  L0.ext (mul_assoc _ _ _) (mul_assoc _ _ _)

lemma mulL0_one_left {d : ℤ} (a : L0 d) : mulL0 (zero_add d) oneL0 a = a :=
  L0.ext (one_mul _) (one_mul _)

lemma mulL0_one_right {d : ℤ} (a : L0 d) : mulL0 (add_zero d) a oneL0 = a :=
  L0.ext (mul_one _) (mul_one _)

def J0Plus (d : ℤ) : AddSubgroup (L0 d) where
  carrier := { u | u.f1 = 0 ∧ ∃ r : ℝ, r < 1 ∧ ∀ z : Disk, r < ‖(z : ℂ)‖ → u.f2 z = 0 }
  zero_mem' := ⟨rfl, 0, by norm_num, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha1, ra, hra, ha2⟩ ⟨hb1, rb, hrb, hb2⟩
    refine ⟨by simp [ha1, hb1], max ra rb, max_lt hra hrb, fun z hz => ?_⟩
    simp [ha2 z (lt_of_le_of_lt (le_max_left _ _) hz),
      hb2 z (lt_of_le_of_lt (le_max_right _ _) hz)]
  neg_mem' := by
    rintro a ⟨ha1, ra, hra, ha2⟩
    refine ⟨by simp [ha1], ra, hra, fun z hz => ?_⟩
    simp [ha2 z hz]

def J0Minus (d : ℤ) : AddSubgroup (L0 d) where
  carrier := { u | u.f2 = 0 ∧ ∃ r : ℝ, r < 1 ∧ ∀ z : Disk, r < ‖(z : ℂ)‖ → u.f1 z = 0 }
  zero_mem' := ⟨rfl, 0, by norm_num, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha2, ra, hra, ha1⟩ ⟨hb2, rb, hrb, hb1⟩
    refine ⟨by simp [ha2, hb2], max ra rb, max_lt hra hrb, fun z hz => ?_⟩
    simp [ha1 z (lt_of_le_of_lt (le_max_left _ _) hz),
      hb1 z (lt_of_le_of_lt (le_max_right _ _) hz)]
  neg_mem' := by
    rintro a ⟨ha2, ra, hra, ha1⟩
    refine ⟨by simp [ha2], ra, hra, fun z hz => ?_⟩
    simp [ha1 z hz]

lemma mulL0_mem_J0Plus_left {d e s : ℤ} (h : d + e = s) {a : L0 d} (ha : a ∈ J0Plus d) (b : L0 e) :
    mulL0 h a b ∈ J0Plus s := by
  rcases ha with ⟨ha1, r, hr, ha2⟩
  refine ⟨by change a.f1 * b.f1 = 0; rw [ha1, zero_mul], r, hr, fun z hz => ?_⟩
  change a.f2 z * b.f2 z = 0
  rw [ha2 z hz, zero_mul]

lemma mulL0_mem_J0Minus_left {d e s : ℤ} (h : d + e = s) {a : L0 d} (ha : a ∈ J0Minus d) (b : L0 e) :
    mulL0 h a b ∈ J0Minus s := by
  rcases ha with ⟨ha2, r, hr, ha1⟩
  refine ⟨by change a.f2 * b.f2 = 0; rw [ha2, zero_mul], r, hr, fun z hz => ?_⟩
  change a.f1 z * b.f1 z = 0
  rw [ha1 z hz, zero_mul]

noncomputable def bumpFun (r : ℝ) : C(Disk, ℂ) where
  toFun z :=
    let r0 := max r 0
    let r1 := (r0 + 1) / 2
    ((max 0 (min 1 ((r1 - ‖(z : ℂ)‖) / (r1 - r0))) : ℝ) : ℂ)
  continuous_toFun := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.max continuous_const
    apply Continuous.min continuous_const
    apply Continuous.div_const
    exact continuous_const.sub (continuous_norm.comp continuous_subtype_val)

lemma bumpFun_eq_one {r : ℝ} (hr : r < 1) {z : Disk} (hz : ‖(z : ℂ)‖ ≤ r) :
    bumpFun r z = 1 := by
  have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
  have hpos : 0 < (max r 0 + 1) / 2 - max r 0 := by linarith
  have hge : 1 ≤ ((max r 0 + 1) / 2 - ‖(z : ℂ)‖) / ((max r 0 + 1) / 2 - max r 0) := by
    rw [le_div_iff₀ hpos, one_mul]
    have h1 : ‖(z : ℂ)‖ ≤ max r 0 := le_trans hz (le_max_left _ _)
    linarith
  simp only [bumpFun, ContinuousMap.coe_mk]
  rw [min_eq_left hge, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  simp

lemma bumpFun_eq_zero {r : ℝ} (hr : r < 1) {z : Disk} (hz : (max r 0 + 1) / 2 < ‖(z : ℂ)‖) :
    bumpFun r z = 0 := by
  have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
  have hpos : 0 < (max r 0 + 1) / 2 - max r 0 := by linarith
  have hle : ((max r 0 + 1) / 2 - ‖(z : ℂ)‖) / ((max r 0 + 1) / 2 - max r 0) ≤ 0 := by
    rw [div_le_iff₀ hpos, zero_mul]
    linarith
  simp only [bumpFun, ContinuousMap.coe_mk]
  rw [min_eq_right (le_trans hle (by norm_num : (0 : ℝ) ≤ 1)), max_eq_left hle]
  simp

noncomputable def bumpL0Plus (r : ℝ) (hr : r < 1) : L0 0 where
  f1 := 0
  f2 := bumpFun r
  glue := by
    intro z hz
    have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
    have h1 : (max r 0 + 1) / 2 < ‖(conjD z : ℂ)‖ := by
      rw [show ‖(conjD z : ℂ)‖ = 1 by simp [conjD, hz]]
      linarith
    simp [bumpFun_eq_zero hr h1]

lemma bumpL0Plus_mem (r : ℝ) (hr : r < 1) : bumpL0Plus r hr ∈ J0Plus 0 := by
  refine ⟨rfl, (max r 0 + 1) / 2, ?_, fun z hz => bumpFun_eq_zero hr hz⟩
  have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
  linarith

lemma mulL0_bumpL0Plus {d : ℤ} {u : L0 d} {r : ℝ} (hr : r < 1)
    (hu1 : u.f1 = 0) (hu2 : ∀ z : Disk, r < ‖(z : ℂ)‖ → u.f2 z = 0) :
    mulL0 (zero_add d) (bumpL0Plus r hr) u = u := by
  apply L0.ext
  · change 0 * u.f1 = u.f1
    rw [hu1, zero_mul]
  · ext z
    change bumpFun r z * u.f2 z = u.f2 z
    by_cases hz : ‖(z : ℂ)‖ ≤ r
    · rw [bumpFun_eq_one hr hz, one_mul]
    · push Not at hz
      rw [hu2 z hz, mul_zero]

noncomputable def bumpL0Minus (r : ℝ) (hr : r < 1) : L0 0 where
  f1 := bumpFun r
  f2 := 0
  glue := by
    intro z hz
    have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
    have h1 : (max r 0 + 1) / 2 < ‖(z : ℂ)‖ := by
      rw [hz]; linarith
    simp [bumpFun_eq_zero hr h1]

lemma bumpL0Minus_mem (r : ℝ) (hr : r < 1) : bumpL0Minus r hr ∈ J0Minus 0 := by
  refine ⟨rfl, (max r 0 + 1) / 2, ?_, fun z hz => bumpFun_eq_zero hr hz⟩
  have hr0 : max r 0 < 1 := max_lt hr (by norm_num)
  linarith

lemma mulL0_bumpL0Minus {d : ℤ} {u : L0 d} {r : ℝ} (hr : r < 1)
    (hu2 : u.f2 = 0) (hu1 : ∀ z : Disk, r < ‖(z : ℂ)‖ → u.f1 z = 0) :
    mulL0 (zero_add d) (bumpL0Minus r hr) u = u := by
  apply L0.ext
  · ext z
    change bumpFun r z * u.f1 z = u.f1 z
    by_cases hz : ‖(z : ℂ)‖ ≤ r
    · rw [bumpFun_eq_one hr hz, one_mul]
    · push Not at hz
      rw [hu1 z hz, mul_zero]
  · change 0 * u.f2 = u.f2
    rw [hu2, zero_mul]

noncomputable def x0L0 : L0 1 where
  f1 := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  f2 := 1
  glue := by intro z _; simp

noncomputable def y0L0 : L0 1 where
  f1 := 1
  f2 := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  glue := by
    intro z hz
    simp only [ContinuousMap.one_apply, ContinuousMap.coe_mk, zpow_one]
    exact (mul_conjD_of_norm_eq_one hz).symm

noncomputable def s0L0 : L0 (-1) where
  f1 := ⟨fun z => starRingEnd ℂ (z : ℂ) / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ), by
    refine Continuous.div (Complex.continuous_conj.comp continuous_subtype_val) ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro z
      exact Complex.ofReal_ne_zero.mpr (by positivity)⟩
  f2 := ⟨fun z => 1 / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ), by
    refine Continuous.div continuous_const ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro z
      exact Complex.ofReal_ne_zero.mpr (by positivity)⟩
  glue := by
    intro z hz
    simp only [ContinuousMap.coe_mk, zpow_neg_one]
    have hc : ‖(conjD z : ℂ)‖ = 1 := by simp [conjD, hz]
    rw [hz, hc, ← conjD_eq_inv_of_norm_eq_one hz]
    change (conjD z : ℂ) / ((1 + 1 ^ 2 : ℝ) : ℂ) = (conjD z : ℂ) * (1 / ((1 + 1 ^ 2 : ℝ) : ℂ))
    ring

noncomputable def t0L0 : L0 (-1) where
  f1 := ⟨fun z => 1 / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ), by
    refine Continuous.div continuous_const ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro z
      exact Complex.ofReal_ne_zero.mpr (by positivity)⟩
  f2 := ⟨fun z => starRingEnd ℂ (z : ℂ) / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ), by
    refine Continuous.div (Complex.continuous_conj.comp continuous_subtype_val) ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro z
      exact Complex.ofReal_ne_zero.mpr (by positivity)⟩
  glue := by
    intro z hz
    simp only [ContinuousMap.coe_mk, zpow_neg_one]
    have hc : ‖(conjD z : ℂ)‖ = 1 := by simp [conjD, hz]
    have hne : (z : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    rw [hz, hc]
    have hcc : starRingEnd ℂ (conjD z : ℂ) = (z : ℂ) := by simp [conjD]
    rw [hcc]
    field_simp [hne]

lemma s0_x0_add_t0_y0 :
    mulL0 (by ring : (-1 : ℤ) + 1 = 0) s0L0 x0L0 +
    mulL0 (by ring : (-1 : ℤ) + 1 = 0) t0L0 y0L0 = oneL0 := by
  apply L0.ext
  · ext z
    change starRingEnd ℂ (z : ℂ) / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (z : ℂ) +
      1 / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * 1 = 1
    have hden : ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmc : starRingEnd ℂ (z : ℂ) * (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp [hden]
    rw [hmc]
    push_cast
    ring
  · ext z
    change 1 / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * 1 +
      starRingEnd ℂ (z : ℂ) / ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (z : ℂ) = 1
    have hden : ((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmc : starRingEnd ℂ (z : ℂ) * (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp [hden]
    rw [hmc]
    push_cast
    ring

noncomputable def invApproxFun : C(Disk, ℂ) where
  toFun z := starRingEnd ℂ (z : ℂ) / ((max (1 / 4 : ℝ) (‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ)
  continuous_toFun := by
    refine Continuous.div (Complex.continuous_conj.comp continuous_subtype_val) ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.max ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro z
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))

lemma invApproxFun_mul {z : Disk} (hz : (1 / 2 : ℝ) < ‖(z : ℂ)‖) :
    (z : ℂ) * invApproxFun z = 1 := by
  have hsq : (1 / 4 : ℝ) ≤ ‖(z : ℂ)‖ ^ 2 := by nlinarith
  simp only [invApproxFun, ContinuousMap.coe_mk, max_eq_right hsq]
  have hne : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith)
  rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact div_self hne

noncomputable def vPlusL0 : L0 (-1) where
  f1 := 1
  f2 := invApproxFun
  glue := by
    intro z hz
    have hc : ‖(conjD z : ℂ)‖ = 1 := by simp [conjD, hz]
    have h1 : (1 / 2 : ℝ) < ‖(conjD z : ℂ)‖ := by rw [hc]; norm_num
    have hmul := invApproxFun_mul h1
    have hne : (z : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hcc : invApproxFun (conjD z) = (z : ℂ) := by
      have := mul_conjD_of_norm_eq_one hz
      have hne' : (conjD z : ℂ) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hc; norm_num at hc
      exact mul_left_cancel₀ hne' (by rw [hmul, mul_comm, this])
    simp only [ContinuousMap.one_apply, zpow_neg_one, hcc, inv_mul_cancel₀ hne]

noncomputable def vMinusL0 : L0 (-1) where
  f1 := invApproxFun
  f2 := 1
  glue := by
    intro z hz
    have h1 : (1 / 2 : ℝ) < ‖(z : ℂ)‖ := by rw [hz]; norm_num
    have hmul := invApproxFun_mul h1
    have hne : (z : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    simp only [ContinuousMap.one_apply, zpow_neg_one, mul_one]
    exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

lemma y0_mul_vPlus_sub_one_mem :
    mulL0 (by ring : (1 : ℤ) + (-1) = 0) y0L0 vPlusL0 - oneL0 ∈ J0Plus 0 := by
  refine ⟨by ext z; simp [mulL0, y0L0, vPlusL0, oneL0], 1 / 2, by norm_num, fun z hz => ?_⟩
  change (z : ℂ) * invApproxFun z - 1 = 0
  rw [invApproxFun_mul hz, sub_self]

lemma x0_mul_vMinus_sub_one_mem :
    mulL0 (by ring : (1 : ℤ) + (-1) = 0) x0L0 vMinusL0 - oneL0 ∈ J0Minus 0 := by
  refine ⟨by ext z; simp [mulL0, x0L0, vMinusL0, oneL0], 1 / 2, by norm_num, fun z hz => ?_⟩
  change (z : ℂ) * invApproxFun z - 1 = 0
  rw [invApproxFun_mul hz, sub_self]

/-! Part 2: Ultrapower L d and formal Laurent series ring Laur -/

noncomputable abbrev U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

def L (d : ℤ) : Type := Filter.Germ U (L0 d)

noncomputable instance instAddCommGroupL (d : ℤ) : AddCommGroup (L d) :=
  inferInstanceAs (AddCommGroup (Filter.Germ U (L0 d)))

noncomputable def mulL {d e s : ℤ} (h : d + e = s) : L d → L e → L s :=
  Filter.Germ.map₂ (mulL0 h)

noncomputable def oneL : L 0 := Filter.Germ.const oneL0

lemma mulL_zero_left {d e s : ℤ} (h : d + e = s) (b : L e) : mulL h (0 : L d) b = 0 := by
  induction b using Filter.Germ.inductionOn with
  | h fb => exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_zero_left h (fb n))

lemma mulL_zero_right {d e s : ℤ} (h : d + e = s) (a : L d) : mulL h a (0 : L e) = 0 := by
  induction a using Filter.Germ.inductionOn with
  | h fa => exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_zero_right h (fa n))

lemma mulL_add_left {d e s : ℤ} (h : d + e = s) (a₁ a₂ : L d) (b : L e) :
    mulL h (a₁ + a₂) b = mulL h a₁ b + mulL h a₂ b := by
  induction a₁ using Filter.Germ.inductionOn with | h fa₁ =>
  induction a₂ using Filter.Germ.inductionOn with | h fa₂ =>
  induction b using Filter.Germ.inductionOn with | h fb =>
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_add_left h (fa₁ n) (fa₂ n) (fb n))

lemma mulL_add_right {d e s : ℤ} (h : d + e = s) (a : L d) (b₁ b₂ : L e) :
    mulL h a (b₁ + b₂) = mulL h a b₁ + mulL h a b₂ := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  induction b₁ using Filter.Germ.inductionOn with | h fb₁ =>
  induction b₂ using Filter.Germ.inductionOn with | h fb₂ =>
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_add_right h (fa n) (fb₁ n) (fb₂ n))

lemma mulL_comm {d e s : ℤ} (h1 : d + e = s) (h2 : e + d = s) (a : L d) (b : L e) :
    mulL h1 a b = mulL h2 b a := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  induction b using Filter.Germ.inductionOn with | h fb =>
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_comm h1 h2 (fa n) (fb n))

lemma mulL_assoc {d₁ d₂ d₃ s₁₂ s₂₃ s : ℤ}
    (h12 : d₁ + d₂ = s₁₂) (h12_3 : s₁₂ + d₃ = s)
    (h23 : d₂ + d₃ = s₂₃) (h1_23 : d₁ + s₂₃ = s)
    (a : L d₁) (b : L d₂) (c : L d₃) :
    mulL h12_3 (mulL h12 a b) c = mulL h1_23 a (mulL h23 b c) := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  induction b using Filter.Germ.inductionOn with | h fb =>
  induction c using Filter.Germ.inductionOn with | h fc =>
  exact Filter.Germ.coe_eq.mpr
    (Eventually.of_forall fun n => mulL0_assoc h12 h12_3 h23 h1_23 (fa n) (fb n) (fc n))

lemma mulL_one_left {d : ℤ} (a : L d) : mulL (zero_add d) oneL a = a := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_one_left (fa n))

lemma mulL_one_right {d : ℤ} (a : L d) : mulL (add_zero d) a oneL = a := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => mulL0_one_right (fa n))

lemma mulL_sum_left {ι : Type*} {d e s : ℤ} (h : d + e = s)
    (t : Finset ι) (f : ι → L d) (b : L e) :
    mulL h (∑ i ∈ t, f i) b = ∑ i ∈ t, mulL h (f i) b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mulL_zero_left]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mulL_add_left, ih]

lemma mulL_sum_right {ι : Type*} {d e s : ℤ} (h : d + e = s)
    (a : L d) (t : Finset ι) (g : ι → L e) :
    mulL h a (∑ i ∈ t, g i) = ∑ i ∈ t, mulL h a (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mulL_zero_right]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mulL_add_right, ih]

def JPlus (d : ℤ) : AddSubgroup (L d) where
  carrier := { x | x.LiftPred (· ∈ J0Plus d) }
  zero_mem' := Eventually.of_forall fun _ => (J0Plus d).zero_mem
  add_mem' := by
    intro a b ha hb
    induction a using Filter.Germ.inductionOn with | h fa =>
    induction b using Filter.Germ.inductionOn with | h fb =>
    exact (ha.and hb).mono fun n ⟨h1, h2⟩ => (J0Plus d).add_mem h1 h2
  neg_mem' := by
    intro a ha
    induction a using Filter.Germ.inductionOn with | h fa =>
    exact ha.mono fun n h1 => (J0Plus d).neg_mem h1

def JMinus (d : ℤ) : AddSubgroup (L d) where
  carrier := { x | x.LiftPred (· ∈ J0Minus d) }
  zero_mem' := Eventually.of_forall fun _ => (J0Minus d).zero_mem
  add_mem' := by
    intro a b ha hb
    induction a using Filter.Germ.inductionOn with | h fa =>
    induction b using Filter.Germ.inductionOn with | h fb =>
    exact (ha.and hb).mono fun n ⟨h1, h2⟩ => (J0Minus d).add_mem h1 h2
  neg_mem' := by
    intro a ha
    induction a using Filter.Germ.inductionOn with | h fa =>
    exact ha.mono fun n h1 => (J0Minus d).neg_mem h1

lemma mulL_mem_JPlus_left {d e s : ℤ} (h : d + e = s) {a : L d} (ha : a ∈ JPlus d) (b : L e) :
    mulL h a b ∈ JPlus s := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  induction b using Filter.Germ.inductionOn with | h fb =>
  exact ha.mono fun n hn => mulL0_mem_J0Plus_left h hn (fb n)

lemma mulL_mem_JMinus_left {d e s : ℤ} (h : d + e = s) {a : L d} (ha : a ∈ JMinus d) (b : L e) :
    mulL h a b ∈ JMinus s := by
  induction a using Filter.Germ.inductionOn with | h fa =>
  induction b using Filter.Germ.inductionOn with | h fb =>
  exact ha.mono fun n hn => mulL0_mem_J0Minus_left h hn (fb n)

lemma JPlus_inf_JMinus (d : ℤ) : JPlus d ⊓ JMinus d = ⊥ := by
  ext x
  simp only [Subgroup.mem_inf, AddSubgroup.mem_inf, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨hp, hm⟩
    induction x using Filter.Germ.inductionOn with | h fx =>
    exact Filter.Germ.coe_eq.mpr ((hp.and hm).mono fun n ⟨h1, h2⟩ => L0.ext h1.1 h2.1)
  · rintro rfl
    exact ⟨(JPlus d).zero_mem, (JMinus d).zero_mem⟩

structure Laur where
  coeff : (d : ℤ) → L d
  bdd : ∃ d₀ : ℤ, ∀ d < d₀, coeff d = 0

lemma Laur.ext {f g : Laur} (h : ∀ d, f.coeff d = g.coeff d) : f = g := by
  cases f; cases g
  congr
  funext d
  exact h d

noncomputable def Laur.zero : Laur := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

noncomputable def Laur.add (f g : Laur) : Laur :=
  ⟨fun d => f.coeff d + g.coeff d, by
    rcases f.bdd with ⟨df, hdf⟩
    rcases g.bdd with ⟨dg, hdg⟩
    refine ⟨min df dg, fun d hd => ?_⟩
    rw [hdf d (lt_of_lt_of_le hd (min_le_left _ _)),
      hdg d (lt_of_lt_of_le hd (min_le_right _ _)), add_zero]⟩

noncomputable def Laur.neg (f : Laur) : Laur :=
  ⟨fun d => -f.coeff d, by
    rcases f.bdd with ⟨df, hdf⟩
    exact ⟨df, fun d hd => by rw [hdf d hd, neg_zero]⟩⟩

noncomputable def Laur.sub (f g : Laur) : Laur :=
  ⟨fun d => f.coeff d - g.coeff d, by
    rcases f.bdd with ⟨df, hdf⟩
    rcases g.bdd with ⟨dg, hdg⟩
    refine ⟨min df dg, fun d hd => ?_⟩
    rw [hdf d (lt_of_lt_of_le hd (min_le_left _ _)),
      hdg d (lt_of_lt_of_le hd (min_le_right _ _)), sub_zero]⟩

noncomputable def Laur.nsmul (n : ℕ) (f : Laur) : Laur :=
  ⟨fun d => n • f.coeff d, by
    rcases f.bdd with ⟨df, hdf⟩
    exact ⟨df, fun d hd => by rw [hdf d hd, smul_zero]⟩⟩

noncomputable def Laur.zsmul (n : ℤ) (f : Laur) : Laur :=
  ⟨fun d => n • f.coeff d, by
    rcases f.bdd with ⟨df, hdf⟩
    exact ⟨df, fun d hd => by rw [hdf d hd, smul_zero]⟩⟩

noncomputable instance instAddCommGroupLaur : AddCommGroup Laur where
  zero := Laur.zero
  add := Laur.add
  neg := Laur.neg
  sub := Laur.sub
  nsmul := Laur.nsmul
  zsmul := Laur.zsmul
  add_assoc a b c := Laur.ext fun d => add_assoc _ _ _
  zero_add a := Laur.ext fun d => zero_add _
  add_zero a := Laur.ext fun d => add_zero _
  nsmul_zero a := Laur.ext fun d => zero_nsmul _
  nsmul_succ n a := Laur.ext fun d => succ_nsmul _ _
  zsmul_zero' a := Laur.ext fun d => zero_zsmul _
  zsmul_succ' n a := Laur.ext fun d => by
    change ((n + 1 : ℕ) : ℤ) • a.coeff d = (n : ℤ) • a.coeff d + a.coeff d
    push_cast
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := Laur.ext fun d => by
    change Int.negSucc n • a.coeff d = -(((n + 1 : ℕ) : ℤ) • a.coeff d)
    rw [Int.negSucc_eq, neg_zsmul]
    push_cast
    rfl
  sub_eq_add_neg a b := Laur.ext fun d => sub_eq_add_neg _ _
  neg_add_cancel a := Laur.ext fun d => neg_add_cancel _
  add_comm a b := Laur.ext fun d => add_comm _ _

@[simp] lemma Laur.zero_coeff (d : ℤ) : (0 : Laur).coeff d = 0 := rfl
@[simp] lemma Laur.add_coeff (f g : Laur) (d : ℤ) : (f + g).coeff d = f.coeff d + g.coeff d := rfl
@[simp] lemma Laur.neg_coeff (f : Laur) (d : ℤ) : (-f).coeff d = -f.coeff d := rfl
@[simp] lemma Laur.sub_coeff (f g : Laur) (d : ℤ) : (f - g).coeff d = f.coeff d - g.coeff d := rfl

noncomputable def Laur.bound (f : Laur) : ℤ := Classical.choose f.bdd

lemma Laur.coeff_eq_zero_of_lt_bound (f : Laur) {d : ℤ} (hd : d < f.bound) : f.coeff d = 0 :=
  Classical.choose_spec f.bdd d hd

noncomputable def Laur.mulCoeff (f g : Laur) (d : ℤ) : L d :=
  ∑ i ∈ Finset.Icc f.bound (d - g.bound), mulL (add_sub_cancel i d) (f.coeff i) (g.coeff (d - i))

lemma Laur.mulCoeff_eq_sum (f g : Laur) (d a b : ℤ)
    (ha : ∀ i < a, f.coeff i = 0) (hb : ∀ j < b, g.coeff j = 0) :
    Laur.mulCoeff f g d =
      ∑ i ∈ Finset.Icc a (d - b), mulL (add_sub_cancel i d) (f.coeff i) (g.coeff (d - i)) := by
  let lo := min f.bound a
  let hi := max (d - g.bound) (d - b)
  have h1 : Laur.mulCoeff f g d =
      ∑ i ∈ Finset.Icc lo hi, mulL (add_sub_cancel i d) (f.coeff i) (g.coeff (d - i)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) ?_
    intro i _ hi_not
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi_not
    rcases hi_not with hlt | hgt
    · rw [f.coeff_eq_zero_of_lt_bound hlt, mulL_zero_left]
    · rw [g.coeff_eq_zero_of_lt_bound (by omega), mulL_zero_right]
  have h2 : ∑ i ∈ Finset.Icc a (d - b),
      mulL (add_sub_cancel i d) (f.coeff i) (g.coeff (d - i)) =
      ∑ i ∈ Finset.Icc lo hi, mulL (add_sub_cancel i d) (f.coeff i) (g.coeff (d - i)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) ?_
    intro i _ hi_not
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi_not
    rcases hi_not with hlt | hgt
    · rw [ha i hlt, mulL_zero_left]
    · rw [hb (d - i) (by omega), mulL_zero_right]
  exact h1.trans h2.symm

noncomputable def Laur.mul (f g : Laur) : Laur where
  coeff := Laur.mulCoeff f g
  bdd := by
    refine ⟨f.bound + g.bound, fun d hd => ?_⟩
    unfold Laur.mulCoeff
    have hempty : Finset.Icc f.bound (d - g.bound) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty, Finset.sum_empty]

noncomputable def Laur.single (d : ℤ) (a : L d) : Laur where
  coeff e := if h : e = d then h ▸ a else 0
  bdd := ⟨d, fun e he => dif_neg (ne_of_lt he)⟩

lemma Laur.single_coeff_self (d : ℤ) (a : L d) : (Laur.single d a).coeff d = a := by
  simp [Laur.single]

lemma Laur.single_coeff_ne {d e : ℤ} (h : e ≠ d) (a : L d) : (Laur.single d a).coeff e = 0 := by
  simp [Laur.single, h]

noncomputable def Laur.one : Laur := Laur.single 0 oneL

lemma Laur.mul_comm' (f g : Laur) : Laur.mul f g = Laur.mul g f := by
  apply Laur.ext
  intro d
  change Laur.mulCoeff f g d = Laur.mulCoeff g f d
  unfold Laur.mulCoeff
  refine Finset.sum_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨d - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _
    have hsub : d - (d - i) = i := by omega
    rw [mulL_comm (add_sub_cancel i d) (by omega : (d - i) + i = d)]
    generalize_proofs hp1 hp2
    revert hp2
    generalize d - (d - i) = e at hsub
    subst hsub
    intro _
    rfl

lemma Laur.mul_one' (f : Laur) : Laur.mul f Laur.one = f := by
  apply Laur.ext
  intro d
  change Laur.mulCoeff f Laur.one d = f.coeff d
  rw [Laur.mulCoeff_eq_sum f Laur.one d (min f.bound d) 0
    (fun i hi => f.coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hi (min_le_left _ _)))
    (fun j hj => Laur.single_coeff_ne (ne_of_lt hj) oneL)]
  have hmem : d ∈ Finset.Icc (min f.bound d) (d - 0) :=
    Finset.mem_Icc.mpr ⟨min_le_right _ _, by omega⟩
  rw [Finset.sum_eq_single d]
  · have h0 : d - d = 0 := sub_self d
    generalize_proofs hp
    revert hp
    generalize d - d = e at h0
    subst h0
    intro _
    rw [show Laur.one.coeff 0 = oneL from Laur.single_coeff_self 0 oneL]
    exact mulL_one_right (f.coeff d)
  · intro i _ hid
    have hne : d - i ≠ 0 := by omega
    rw [show Laur.one.coeff (d - i) = 0 from Laur.single_coeff_ne hne oneL, mulL_zero_right]
  · intro hnot; exact absurd hmem hnot

lemma Laur.left_distrib' (f g h : Laur) : Laur.mul f (g + h) = Laur.mul f g + Laur.mul f h := by
  apply Laur.ext
  intro d
  change Laur.mulCoeff f (g + h) d = Laur.mulCoeff f g d + Laur.mulCoeff f h d
  let b := min g.bound h.bound
  have hbgh : ∀ j < b, (g + h).coeff j = 0 := fun j hj => by
    simp [g.coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hj (min_le_left _ _)),
      h.coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hj (min_le_right _ _))]
  have hbg : ∀ j < b, g.coeff j = 0 := fun j hj =>
    g.coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hj (min_le_left _ _))
  have hbh : ∀ j < b, h.coeff j = 0 := fun j hj =>
    h.coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hj (min_le_right _ _))
  rw [Laur.mulCoeff_eq_sum f (g + h) d f.bound b (fun i hi => f.coeff_eq_zero_of_lt_bound hi) hbgh,
    Laur.mulCoeff_eq_sum f g d f.bound b (fun i hi => f.coeff_eq_zero_of_lt_bound hi) hbg,
    Laur.mulCoeff_eq_sum f h d f.bound b (fun i hi => f.coeff_eq_zero_of_lt_bound hi) hbh,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mulL_add_right _ _ _ _

lemma Laur.mul_assoc' (f g h : Laur) : Laur.mul (Laur.mul f g) h = Laur.mul f (Laur.mul g h) := by
  apply Laur.ext
  intro d
  change Laur.mulCoeff (Laur.mul f g) h d = Laur.mulCoeff f (Laur.mul g h) d
  have hfg : ∀ s < f.bound + g.bound, (Laur.mul f g).coeff s = 0 := fun s hs => by
    change Laur.mulCoeff f g s = 0
    unfold Laur.mulCoeff
    rw [Finset.Icc_eq_empty_iff.mpr (by omega), Finset.sum_empty]
  have hgh : ∀ t < g.bound + h.bound, (Laur.mul g h).coeff t = 0 := fun t ht => by
    change Laur.mulCoeff g h t = 0
    unfold Laur.mulCoeff
    rw [Finset.Icc_eq_empty_iff.mpr (by omega), Finset.sum_empty]
  rw [Laur.mulCoeff_eq_sum (Laur.mul f g) h d (f.bound + g.bound) h.bound hfg
      (fun j hj => h.coeff_eq_zero_of_lt_bound hj),
    Laur.mulCoeff_eq_sum f (Laur.mul g h) d f.bound (g.bound + h.bound)
      (fun i hi => f.coeff_eq_zero_of_lt_bound hi) hgh]
  let S := (Finset.Icc f.bound (d - g.bound - h.bound)) ×ˢ
    (Finset.Icc g.bound (d - f.bound - h.bound))
  let T := S.filter (fun p => p.1 + p.2 ≤ d - h.bound)
  have hlhsT : ∑ s ∈ Finset.Icc (f.bound + g.bound) (d - h.bound),
      mulL (add_sub_cancel s d) ((Laur.mul f g).coeff s) (h.coeff (d - s)) =
      ∑ p ∈ T, mulL (add_sub_cancel p.1 d)
        (f.coeff p.1) (mulL (add_sub_cancel p.2 (d - p.1))
          (g.coeff p.2) (h.coeff (d - p.1 - p.2))) := by
    have hstep1 : ∀ s ∈ Finset.Icc (f.bound + g.bound) (d - h.bound),
        mulL (add_sub_cancel s d) ((Laur.mul f g).coeff s) (h.coeff (d - s)) =
        ∑ i ∈ Finset.Icc f.bound (s - g.bound),
          mulL (add_sub_cancel s d)
            (mulL (add_sub_cancel i s) (f.coeff i) (g.coeff (s - i))) (h.coeff (d - s)) := by
      intro s _
      exact mulL_sum_left (add_sub_cancel s d) (Finset.Icc f.bound (s - g.bound))
        (fun i => mulL (add_sub_cancel i s) (f.coeff i) (g.coeff (s - i))) (h.coeff (d - s))
    rw [Finset.sum_congr rfl hstep1, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => (x.2, x.1 - x.2)) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · intro x _
      refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro p _
      ext <;> dsimp only <;> omega
    · intro x _
      have heq : d - x.1 = d - x.2 - (x.1 - x.2) := by omega
      rw [mulL_assoc (add_sub_cancel x.2 x.1) (add_sub_cancel x.1 d)
        (by omega : (x.1 - x.2) + (d - x.1) = d - x.2) (add_sub_cancel x.2 d)]
      dsimp only
      generalize_proofs hp1 hp2
      revert hp2
      generalize d - x.1 = e at heq
      subst heq
      intro _
      rfl
  have hrhsT : ∑ i ∈ Finset.Icc f.bound (d - (g.bound + h.bound)),
      mulL (add_sub_cancel i d) (f.coeff i) ((Laur.mul g h).coeff (d - i)) =
      ∑ p ∈ T, mulL (add_sub_cancel p.1 d)
        (f.coeff p.1) (mulL (add_sub_cancel p.2 (d - p.1))
          (g.coeff p.2) (h.coeff (d - p.1 - p.2))) := by
    have hstep2 : ∀ i ∈ Finset.Icc f.bound (d - (g.bound + h.bound)),
        mulL (add_sub_cancel i d) (f.coeff i) ((Laur.mul g h).coeff (d - i)) =
        ∑ j ∈ Finset.Icc g.bound (d - i - h.bound),
          mulL (add_sub_cancel i d) (f.coeff i)
            (mulL (add_sub_cancel j (d - i)) (g.coeff j) (h.coeff (d - i - j))) := by
      intro i _
      exact mulL_sum_right (add_sub_cancel i d) (f.coeff i) (Finset.Icc g.bound (d - i - h.bound))
        (fun j => mulL (add_sub_cancel j (d - i)) (g.coeff j) (h.coeff (d - i - j)))
    rw [Finset.sum_congr rfl hstep2, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => (x.1, x.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · intro x _; rfl
    · intro p _; rfl
    · intro x _; rfl
  exact hlhsT.trans hrhsT.symm

noncomputable instance instCommRingLaur : CommRing Laur where
  mul := Laur.mul
  one := Laur.one
  mul_assoc := Laur.mul_assoc'
  one_mul f := by
    change Laur.mul Laur.one f = f
    rw [Laur.mul_comm', Laur.mul_one']
  mul_one := Laur.mul_one'
  left_distrib := Laur.left_distrib'
  right_distrib f g h := by
    change Laur.mul (f + g) h = Laur.mul f h + Laur.mul g h
    rw [Laur.mul_comm', Laur.left_distrib', Laur.mul_comm' h f, Laur.mul_comm' h g]
  zero_mul f := by
    apply Laur.ext; intro d
    change Laur.mulCoeff 0 f d = 0
    unfold Laur.mulCoeff
    exact Finset.sum_eq_zero fun i _ => mulL_zero_left _ _
  mul_zero f := by
    change Laur.mul f 0 = 0
    rw [Laur.mul_comm']
    apply Laur.ext; intro d
    change Laur.mulCoeff 0 f d = 0
    unfold Laur.mulCoeff
    exact Finset.sum_eq_zero fun i _ => mulL_zero_left _ _
  mul_comm := Laur.mul_comm'

lemma Laur.mul_single_coeff (d : ℤ) (a : L d) (f : Laur) (e : ℤ) :
    (Laur.single d a * f).coeff e = mulL (add_sub_cancel d e) a (f.coeff (e - d)) := by
  change Laur.mulCoeff (Laur.single d a) f e = _
  rw [Laur.mulCoeff_eq_sum (Laur.single d a) f e (min d (e - f.bound)) f.bound
    (fun i hi => Laur.single_coeff_ne (by omega) a)
    (fun j hj => f.coeff_eq_zero_of_lt_bound hj)]
  by_cases hle : d ≤ e - f.bound
  · rw [Finset.sum_eq_single d]
    · rw [Laur.single_coeff_self]
    · intro i _ hid
      rw [Laur.single_coeff_ne hid, mulL_zero_left]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨min_le_left _ _, hle⟩) hnot
  · push Not at hle
    rw [f.coeff_eq_zero_of_lt_bound (by omega), mulL_zero_right]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [Laur.single_coeff_ne (by omega), mulL_zero_left]

lemma Laur.mul_single_zero_coeff (a : L 0) (f : Laur) (d : ℤ) :
    (Laur.single 0 a * f).coeff d = mulL (zero_add d) a (f.coeff d) := by
  rw [Laur.mul_single_coeff]
  have h : d - 0 = d := sub_zero d
  generalize_proofs hp
  revert hp
  generalize d - 0 = e at h
  subst h
  intro _
  rfl

lemma Laur.single_mul_single (d e s : ℤ) (h : d + e = s) (a : L d) (b : L e) :
    Laur.single d a * Laur.single e b = Laur.single s (mulL h a b) := by
  apply Laur.ext
  intro k
  rw [Laur.mul_single_coeff]
  by_cases hk : k = s
  · subst k
    rw [Laur.single_coeff_self]
    have hsub : s - d = e := by omega
    generalize_proofs hp
    revert hp
    generalize s - d = e' at hsub
    subst hsub
    intro _
    rw [Laur.single_coeff_self]
  · rw [Laur.single_coeff_ne hk, Laur.single_coeff_ne (by omega), mulL_zero_right]

/-! Part 3: Topology, Uniformity, Completeness, and Huber property of Laur -/

def Isub (k : ℕ) : AddSubgroup Laur where
  carrier := { f | ∀ d : ℤ, d < k → f.coeff d = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb d hd => by simp [ha d hd, hb d hd]
  neg_mem' := fun ha d hd => by simp [ha d hd]

lemma mem_Isub_iff {k : ℕ} {f : Laur} : f ∈ Isub k ↔ ∀ d : ℤ, d < k → f.coeff d = 0 := Iff.rfl

lemma mul_mem_Isub_of_bounds {f g : Laur} {a b : ℤ}
    (hf : ∀ d < a, f.coeff d = 0) (hg : ∀ d < b, g.coeff d = 0) :
    ∀ d < a + b, (f * g).coeff d = 0 := by
  intro d hd
  change Laur.mulCoeff f g d = 0
  rw [Laur.mulCoeff_eq_sum f g d a b hf hg, Finset.Icc_eq_empty_iff.mpr (by omega), Finset.sum_empty]

lemma laurBasis : RingSubgroupsBasis Isub := by
  refine RingSubgroupsBasis.of_comm Isub ?_ ?_ ?_
  · intro i j
    refine ⟨max i j, fun f hf => ⟨fun d hd => hf d (lt_of_lt_of_le hd (Nat.cast_le.mpr (le_max_left i j))),
      fun d hd => hf d (lt_of_lt_of_le hd (Nat.cast_le.mpr (le_max_right i j)))⟩⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    intro d hd
    exact mul_mem_Isub_of_bounds ha hb d (by omega)
  · intro x i
    let m : ℕ := Int.toNat (-x.bound)
    refine ⟨i + m, fun y hy => ?_⟩
    change x * y ∈ Isub i
    intro d hd
    refine mul_mem_Isub_of_bounds (fun e he => x.coeff_eq_zero_of_lt_bound he) hy d ?_
    have hm : -(m : ℤ) ≤ x.bound := by omega
    omega

noncomputable instance instTopologicalSpaceLaur : TopologicalSpace Laur := laurBasis.topology

instance instIsTopologicalRingLaur : IsTopologicalRing Laur :=
  laurBasis.toRingFilterBasis.isTopologicalRing

noncomputable instance instUniformSpaceLaur : UniformSpace Laur :=
  IsTopologicalAddGroup.rightUniformSpace Laur

instance instIsUniformAddGroupLaur : IsUniformAddGroup Laur :=
  isUniformAddGroup_of_addCommGroup

instance instT2SpaceLaur : T2Space Laur := by
  refine IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr ?_
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hf
  have hex : ∃ d : ℤ, f.coeff d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (Laur.ext hall)
  rcases hex with ⟨d, hd⟩
  let k : ℕ := Int.toNat (d + 1)
  rw [(laurBasis.hasBasis_nhds f).mem_iff]
  refine ⟨k, trivial, fun g hg => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  rintro rfl
  have h0 : (0 - f).coeff d = 0 := hg d (by omega)
  rw [zero_sub, Laur.neg_coeff, neg_eq_zero] at h0
  exact hd h0

instance instCompleteSpaceLaur : CompleteSpace Laur := by
  refine ⟨fun {F} hF => ?_⟩
  have hmem : ∀ k : ℕ, ∃ a : Laur, { b : Laur | b - a ∈ Isub k } ∈ F := by
    intro k
    have hU : { p : Laur × Laur | p.2 - p.1 ∈ Isub k } ∈ 𝓤 Laur := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap (laurBasis.hasBasis_nhds_zero.mem_iff.mpr ⟨k, trivial, Set.Subset.rfl⟩)
    rcases (cauchy_iff.mp hF).2 _ hU with ⟨s, hs, hss⟩
    rcases (cauchy_iff.mp hF).1.nonempty_of_mem hs with ⟨a, ha⟩
    refine ⟨a, Filter.mem_of_superset hs fun b hb => hss (Set.mk_mem_prod ha hb)⟩
  choose seq hseq using hmem
  let limCoeff : (d : ℤ) → L d := fun d => (seq (Int.toNat (d + 1))).coeff d
  have hconst : ∀ k : ℕ, ∀ d : ℤ, d < k → (seq k).coeff d = limCoeff d := by
    intro k d hd
    let k' := Int.toNat (d + 1)
    have hne : ({ b : Laur | b - seq k ∈ Isub k } ∩ { b : Laur | b - seq k' ∈ Isub k' }).Nonempty :=
      (cauchy_iff.mp hF).1.nonempty_of_mem (Filter.inter_mem (hseq k) (hseq k'))
    rcases hne with ⟨b, hb1, hb2⟩
    have h1 : b.coeff d - (seq k).coeff d = 0 := hb1 d hd
    have h2 : b.coeff d - (seq k').coeff d = 0 := hb2 d (by omega)
    exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)
  have hbdd : ∃ d₀ : ℤ, ∀ d < d₀, limCoeff d = 0 := by
    refine ⟨min (seq 0).bound 0, fun d hd => ?_⟩
    rw [← hconst 0 d (lt_of_lt_of_le hd (min_le_right _ _))]
    exact (seq 0).coeff_eq_zero_of_lt_bound (lt_of_lt_of_le hd (min_le_left _ _))
  let lim : Laur := ⟨limCoeff, hbdd⟩
  refine ⟨lim, ?_⟩
  rw [Filter.le_def]
  intro s hs
  rcases (laurBasis.hasBasis_nhds lim).mem_iff.mp hs with ⟨k, -, hk⟩
  refine Filter.mem_of_superset (hseq k) fun b hb => hk ?_
  intro d hd
  have h1 : b.coeff d - (seq k).coeff d = 0 := hb d hd
  change b.coeff d - limCoeff d = 0
  rw [← hconst k d hd]
  exact h1

def A0 : Subring Laur where
  carrier := (Isub 0 : Set Laur)
  zero_mem' := (Isub 0).zero_mem
  add_mem' := (Isub 0).add_mem
  neg_mem' := (Isub 0).neg_mem
  one_mem' := fun d hd => Laur.single_coeff_ne (ne_of_lt hd) oneL
  mul_mem' := fun ha hb d hd => mul_mem_Isub_of_bounds ha hb d (by omega)

noncomputable def x0L : L 1 := Filter.Germ.const x0L0
noncomputable def y0L : L 1 := Filter.Germ.const y0L0
noncomputable def s0L : L (-1) := Filter.Germ.const s0L0
noncomputable def t0L : L (-1) := Filter.Germ.const t0L0
noncomputable def vPlusL : L (-1) := Filter.Germ.const vPlusL0
noncomputable def vMinusL : L (-1) := Filter.Germ.const vMinusL0

noncomputable def x0Laur : Laur := Laur.single 1 x0L
noncomputable def y0Laur : Laur := Laur.single 1 y0L
noncomputable def s0Laur : Laur := Laur.single (-1) s0L
noncomputable def t0Laur : Laur := Laur.single (-1) t0L
noncomputable def vPlusLaur : Laur := Laur.single (-1) vPlusL
noncomputable def vMinusLaur : Laur := Laur.single (-1) vMinusL

lemma x0Laur_mem_A0 : x0Laur ∈ A0 := fun d hd => Laur.single_coeff_ne (by omega) _
lemma y0Laur_mem_A0 : y0Laur ∈ A0 := fun d hd => Laur.single_coeff_ne (by omega) _

lemma s0_mul_x0_add_t0_mul_y0 : s0Laur * x0Laur + t0Laur * y0Laur = 1 := by
  change Laur.single (-1) _ * Laur.single 1 _ + Laur.single (-1) _ * Laur.single 1 _ = Laur.single 0 oneL
  rw [Laur.single_mul_single (-1) 1 0 (by ring), Laur.single_mul_single (-1) 1 0 (by ring)]
  apply Laur.ext
  intro d
  by_cases hd : d = 0
  · subst hd
    simp only [Laur.add_coeff, Laur.single_coeff_self]
    exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ => s0_x0_add_t0_y0)
  · simp [Laur.single_coeff_ne hd]

def I0 : Ideal A0 where
  carrier := { f : A0 | f.1 ∈ Isub 1 }
  zero_mem' := (Isub 1).zero_mem
  add_mem' := (Isub 1).add_mem
  smul_mem' := fun a b hb d hd => mul_mem_Isub_of_bounds a.2 hb d (by omega)

lemma I0_pow_eq (k : ℕ) (f : A0) : f ∈ I0 ^ k ↔ f.1 ∈ Isub k := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact f.2
  | succ k ih =>
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        intro d hd
        exact mul_mem_Isub_of_bounds ((ih a).mp ha) hb d (by omega)
      · intro a b ha hb
        exact (Isub (k + 1)).add_mem ha hb
    · intro hf
      have hs : s0Laur * f.1 ∈ A0 := fun d hd => by
        dsimp only [s0Laur]
        rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
      have ht : t0Laur * f.1 ∈ A0 := fun d hd => by
        dsimp only [t0Laur]
        rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
      have hsk : (⟨s0Laur * f.1, hs⟩ : A0) ∈ I0 ^ k := by
        rw [ih]
        intro d hd
        change (Laur.single (-1) s0L * f.1).coeff d = 0
        rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
      have htk : (⟨t0Laur * f.1, ht⟩ : A0) ∈ I0 ^ k := by
        rw [ih]
        intro d hd
        change (Laur.single (-1) t0L * f.1).coeff d = 0
        rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
      have hx : (⟨x0Laur, x0Laur_mem_A0⟩ : A0) ∈ I0 := fun d hd => Laur.single_coeff_ne (by omega) _
      have hy : (⟨y0Laur, y0Laur_mem_A0⟩ : A0) ∈ I0 := fun d hd => Laur.single_coeff_ne (by omega) _
      have heq : f = ⟨s0Laur * f.1, hs⟩ * ⟨x0Laur, x0Laur_mem_A0⟩ +
          ⟨t0Laur * f.1, ht⟩ * ⟨y0Laur, y0Laur_mem_A0⟩ := by
        apply Subtype.ext
        change f.1 = s0Laur * f.1 * x0Laur + t0Laur * f.1 * y0Laur
        calc f.1 = 1 * f.1 := (one_mul _).symm
          _ = (s0Laur * x0Laur + t0Laur * y0Laur) * f.1 := by rw [s0_mul_x0_add_t0_mul_y0]
          _ = s0Laur * f.1 * x0Laur + t0Laur * f.1 * y0Laur := by ring
      rw [heq, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hsk hx) (Ideal.mul_mem_mul htk hy)

lemma I0_fg : I0.FG := by
  classical
  refine ⟨{⟨x0Laur, x0Laur_mem_A0⟩, ⟨y0Laur, y0Laur_mem_A0⟩}, ?_⟩
  ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (fun d hd => Laur.single_coeff_ne (by omega) _))
      (Ideal.mul_mem_left _ _ (fun d hd => Laur.single_coeff_ne (by omega) _))
  · intro hf
    have hs : s0Laur * f.1 ∈ A0 := fun d hd => by
      dsimp only [s0Laur]
      rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
    have ht : t0Laur * f.1 ∈ A0 := fun d hd => by
      dsimp only [t0Laur]
      rw [Laur.mul_single_coeff, hf (d - (-1)) (by omega), mulL_zero_right]
    refine ⟨⟨s0Laur * f.1, hs⟩, ⟨t0Laur * f.1, ht⟩, ?_⟩
    apply Subtype.ext
    change s0Laur * f.1 * x0Laur + t0Laur * f.1 * y0Laur = f.1
    calc s0Laur * f.1 * x0Laur + t0Laur * f.1 * y0Laur
        = (s0Laur * x0Laur + t0Laur * y0Laur) * f.1 := by ring
      _ = 1 * f.1 := by rw [s0_mul_x0_add_t0_mul_y0]
      _ = f.1 := one_mul _

lemma huber_Laur : Huber Laur := by
  refine ⟨A0, I0, (laurBasis.openAddSubgroup 0).isOpen, I0_fg, ?_⟩
  change IsAdic I0
  rw [isAdic_iff]
  constructor
  · intro n
    have heq : ((I0 ^ n : Ideal A0) : Set A0) = ((↑) : A0 → Laur) ⁻¹' (Isub n : Set Laur) := by
      ext f
      exact I0_pow_eq n f
    rw [heq]
    exact (laurBasis.openAddSubgroup n).isOpen.preimage continuous_subtype_val
  · intro s hs
    rw [nhds_induced] at hs
    rcases hs with ⟨t, ht, hts⟩
    rcases laurBasis.hasBasis_nhds_zero.mem_iff.mp ht with ⟨n, -, hn⟩
    refine ⟨n, fun f hf => hts (hn ((I0_pow_eq n f).mp hf))⟩

/-! Part 4: Ideals KPlus, KMinus and the algebra B = (Laur ⧸ KPlus) × (Laur ⧸ KMinus) -/

def KPlus : Ideal Laur where
  carrier := { f | ∀ d : ℤ, f.coeff d ∈ JPlus d }
  zero_mem' := fun d => (JPlus d).zero_mem
  add_mem' := fun ha hb d => (JPlus d).add_mem (ha d) (hb d)
  smul_mem' := fun a b hb d => by
    change Laur.mulCoeff a b d ∈ JPlus d
    unfold Laur.mulCoeff
    refine sum_mem fun i _ => ?_
    rw [mulL_comm (add_sub_cancel i d) (by omega : (d - i) + i = d)]
    exact mulL_mem_JPlus_left _ (hb (d - i)) _

def KMinus : Ideal Laur where
  carrier := { f | ∀ d : ℤ, f.coeff d ∈ JMinus d }
  zero_mem' := fun d => (JMinus d).zero_mem
  add_mem' := fun ha hb d => (JMinus d).add_mem (ha d) (hb d)
  smul_mem' := fun a b hb d => by
    change Laur.mulCoeff a b d ∈ JMinus d
    unfold Laur.mulCoeff
    refine sum_mem fun i _ => ?_
    rw [mulL_comm (add_sub_cancel i d) (by omega : (d - i) + i = d)]
    exact mulL_mem_JMinus_left _ (hb (d - i)) _

lemma KPlus_inf_KMinus : KPlus ⊓ KMinus = ⊥ := by
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hp, hm⟩
    apply Laur.ext
    intro d
    have hmem : f.coeff d ∈ JPlus d ⊓ JMinus d := ⟨hp d, hm d⟩
    rw [JPlus_inf_JMinus] at hmem
    exact hmem
  · rintro rfl
    exact ⟨KPlus.zero_mem, KMinus.zero_mem⟩

lemma exists_mul_eq_self_KPlus {f : Laur} (hf : f ∈ KPlus) : ∃ g ∈ KPlus, g * f = f := by
  let d₀ := f.bound
  have hrep : ∀ k : ℕ, ∃ u : ℕ → L0 (d₀ + k),
      (Filter.Germ.ofFun u : L (d₀ + k)) = f.coeff (d₀ + k) ∧ ∀ n, u n ∈ J0Plus (d₀ + k) := by
    intro k
    have hk := hf (d₀ + k)
    obtain ⟨u0, hu0⟩ := Quotient.exists_rep (f.coeff (d₀ + k))
    change (Filter.Germ.ofFun u0 : L (d₀ + k)) = f.coeff (d₀ + k) at hu0
    have hev : ∀ᶠ n in U, u0 n ∈ J0Plus (d₀ + k) := by
      rw [← hu0] at hk
      exact hk
    classical
    refine ⟨fun n => if u0 n ∈ J0Plus (d₀ + k) then u0 n else 0, ?_, ?_⟩
    · rw [← hu0]
      exact Filter.Germ.coe_eq.mpr (hev.mono fun n hn => if_pos hn)
    · intro n
      dsimp only
      by_cases h : u0 n ∈ J0Plus (d₀ + k)
      · rw [if_pos h]; exact h
      · rw [if_neg h]; exact (J0Plus _).zero_mem
  choose u hu_eq hu_mem using hrep
  have hrad : ∀ k n : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ z : Disk, r < ‖(z : ℂ)‖ → (u k n).f2 z = 0 :=
    fun k n => (hu_mem k n).2
  choose r hr_lt hr_zero using hrad
  let R : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun k => r k n)
  have hR_lt : ∀ n, R n < 1 := fun n =>
    (Finset.sup'_lt_iff _).mpr fun k _ => hr_lt k n
  let g0 : ℕ → L0 0 := fun n => bumpL0Plus (R n) (hR_lt n)
  let gL : L 0 := Filter.Germ.ofFun g0
  let g : Laur := Laur.single 0 gL
  refine ⟨g, ?_, ?_⟩
  · intro d
    dsimp only [g]
    by_cases hd : d = 0
    · subst hd
      rw [Laur.single_coeff_self]
      exact Eventually.of_forall fun n => bumpL0Plus_mem (R n) (hR_lt n)
    · rw [Laur.single_coeff_ne hd]
      exact (JPlus d).zero_mem
  · apply Laur.ext
    intro d
    dsimp only [g]
    rw [Laur.mul_single_zero_coeff]
    by_cases hd : d < d₀
    · rw [f.coeff_eq_zero_of_lt_bound hd, mulL_zero_right]
    · push Not at hd
      have hdk : ∃ k : ℕ, d = d₀ + (k : ℤ) := ⟨Int.toNat (d - d₀), by omega⟩
      rcases hdk with ⟨k, rfl⟩
      rw [← hu_eq k]
      change Filter.Germ.map₂ (mulL0 (zero_add (d₀ + k))) (Filter.Germ.ofFun g0) (Filter.Germ.ofFun (u k)) =
        Filter.Germ.ofFun (u k)
      apply Filter.Germ.coe_eq.mpr
      have hge : ∀ᶠ n in U, k ≤ n := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k)
      refine hge.mono fun n hn => ?_
      refine mulL0_bumpL0Plus (hR_lt n) (hu_mem k n).1 fun z hz => ?_
      have hle : r k n ≤ R n :=
        Finset.le_sup' (f := fun j => r j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact hr_zero k n z (lt_of_le_of_lt hle hz)

lemma exists_mul_eq_self_KMinus {f : Laur} (hf : f ∈ KMinus) : ∃ g ∈ KMinus, g * f = f := by
  let d₀ := f.bound
  have hrep : ∀ k : ℕ, ∃ u : ℕ → L0 (d₀ + k),
      (Filter.Germ.ofFun u : L (d₀ + k)) = f.coeff (d₀ + k) ∧ ∀ n, u n ∈ J0Minus (d₀ + k) := by
    intro k
    have hk := hf (d₀ + k)
    obtain ⟨u0, hu0⟩ := Quotient.exists_rep (f.coeff (d₀ + k))
    change (Filter.Germ.ofFun u0 : L (d₀ + k)) = f.coeff (d₀ + k) at hu0
    have hev : ∀ᶠ n in U, u0 n ∈ J0Minus (d₀ + k) := by
      rw [← hu0] at hk
      exact hk
    classical
    refine ⟨fun n => if u0 n ∈ J0Minus (d₀ + k) then u0 n else 0, ?_, ?_⟩
    · rw [← hu0]
      exact Filter.Germ.coe_eq.mpr (hev.mono fun n hn => if_pos hn)
    · intro n
      dsimp only
      by_cases h : u0 n ∈ J0Minus (d₀ + k)
      · rw [if_pos h]; exact h
      · rw [if_neg h]; exact (J0Minus _).zero_mem
  choose u hu_eq hu_mem using hrep
  have hrad : ∀ k n : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ z : Disk, r < ‖(z : ℂ)‖ → (u k n).f1 z = 0 :=
    fun k n => (hu_mem k n).2
  choose r hr_lt hr_zero using hrad
  let R : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun k => r k n)
  have hR_lt : ∀ n, R n < 1 := fun n =>
    (Finset.sup'_lt_iff _).mpr fun k _ => hr_lt k n
  let g0 : ℕ → L0 0 := fun n => bumpL0Minus (R n) (hR_lt n)
  let gL : L 0 := Filter.Germ.ofFun g0
  let g : Laur := Laur.single 0 gL
  refine ⟨g, ?_, ?_⟩
  · intro d
    dsimp only [g]
    by_cases hd : d = 0
    · subst hd
      rw [Laur.single_coeff_self]
      exact Eventually.of_forall fun n => bumpL0Minus_mem (R n) (hR_lt n)
    · rw [Laur.single_coeff_ne hd]
      exact (JMinus d).zero_mem
  · apply Laur.ext
    intro d
    dsimp only [g]
    rw [Laur.mul_single_zero_coeff]
    by_cases hd : d < d₀
    · rw [f.coeff_eq_zero_of_lt_bound hd, mulL_zero_right]
    · push Not at hd
      have hdk : ∃ k : ℕ, d = d₀ + (k : ℤ) := ⟨Int.toNat (d - d₀), by omega⟩
      rcases hdk with ⟨k, rfl⟩
      rw [← hu_eq k]
      change Filter.Germ.map₂ (mulL0 (zero_add (d₀ + k))) (Filter.Germ.ofFun g0) (Filter.Germ.ofFun (u k)) =
        Filter.Germ.ofFun (u k)
      apply Filter.Germ.coe_eq.mpr
      have hge : ∀ᶠ n in U, k ≤ n := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k)
      refine hge.mono fun n hn => ?_
      refine mulL0_bumpL0Minus (hR_lt n) (hu_mem k n).1 fun z hz => ?_
      have hle : r k n ≤ R n :=
        Finset.le_sup' (f := fun j => r j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact hr_zero k n z (lt_of_le_of_lt hle hz)

abbrev BPlus := Laur ⧸ KPlus
abbrev BMinus := Laur ⧸ KMinus
abbrev B := BPlus × BMinus

noncomputable def QSub (K : Ideal Laur) (k : ℕ) : AddSubgroup (Laur ⧸ K) :=
  (Isub k).map (Ideal.Quotient.mk K).toAddMonoidHom

lemma qBasis (K : Ideal Laur) : RingSubgroupsBasis (QSub K) := by
  refine RingSubgroupsBasis.of_comm (QSub K) ?_ ?_ ?_
  · intro i j
    rcases laurBasis.inter i j with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, (hk ha).1, rfl⟩, ⟨a, (hk ha).2, rfl⟩⟩
  · intro i
    rcases laurBasis.mul i with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, hj ⟨a, ha, b, hb, rfl⟩, map_mul (Ideal.Quotient.mk K) a b⟩
  · intro x i
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases laurBasis.leftMul a i with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨a * b, hj hb, map_mul (Ideal.Quotient.mk K) a b⟩

noncomputable instance instTopologicalSpaceBPlus : TopologicalSpace BPlus := (qBasis KPlus).topology
noncomputable instance instTopologicalSpaceBMinus : TopologicalSpace BMinus := (qBasis KMinus).topology

instance instIsTopologicalRingBPlus : IsTopologicalRing BPlus :=
  (qBasis KPlus).toRingFilterBasis.isTopologicalRing
instance instIsTopologicalRingBMinus : IsTopologicalRing BMinus :=
  (qBasis KMinus).toRingFilterBasis.isTopologicalRing

noncomputable instance instUniformSpaceBPlus : UniformSpace BPlus :=
  IsTopologicalAddGroup.rightUniformSpace BPlus
noncomputable instance instUniformSpaceBMinus : UniformSpace BMinus :=
  IsTopologicalAddGroup.rightUniformSpace BMinus

instance instIsUniformAddGroupBPlus : IsUniformAddGroup BPlus :=
  isUniformAddGroup_of_addCommGroup
instance instIsUniformAddGroupBMinus : IsUniformAddGroup BMinus :=
  isUniformAddGroup_of_addCommGroup

lemma t2Space_quot (K : Ideal Laur)
    (hclosed : ∀ f : Laur, (∀ k : ℕ, ∃ a ∈ Isub k, ∃ b ∈ K, f = a + b) → f ∈ K) :
    @T2Space (Laur ⧸ K) (qBasis K).topology := by
  let : TopologicalSpace (Laur ⧸ K) := (qBasis K).topology
  have : IsTopologicalRing (Laur ⧸ K) := (qBasis K).toRingFilterBasis.isTopologicalRing
  refine IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr ?_
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
  have hfK : f ∉ K := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hex : ∃ k : ℕ, ¬ (∃ a ∈ Isub k, ∃ b ∈ K, f = a + b) := by
    by_contra hall; push Not at hall; exact hfK (hclosed f hall)
  rcases hex with ⟨k, hk⟩
  rw [((qBasis K).hasBasis_nhds (Ideal.Quotient.mk K f)).mem_iff]
  refine ⟨k, trivial, fun y hy => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  rintro rfl
  rcases hy with ⟨a, ha, haeq⟩
  have hsub : f + a ∈ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, ← neg_eq_iff_add_eq_zero]
    exact (by simpa using haeq : Ideal.Quotient.mk K a = -Ideal.Quotient.mk K f).symm
  exact hk ⟨-a, (Isub k).neg_mem ha, f + a, hsub, by ring⟩

instance instT2SpaceBPlus : T2Space BPlus := by
  refine t2Space_quot KPlus fun f hf d => ?_
  let k : ℕ := Int.toNat (d + 1)
  rcases hf k with ⟨a, ha, b, hb, rfl⟩
  rw [Laur.add_coeff, ha d (by omega), zero_add]
  exact hb d

instance instT2SpaceBMinus : T2Space BMinus := by
  refine t2Space_quot KMinus fun f hf d => ?_
  let k : ℕ := Int.toNat (d + 1)
  rcases hf k with ⟨a, ha, b, hb, rfl⟩
  rw [Laur.add_coeff, ha d (by omega), zero_add]
  exact hb d

lemma continuous_mk_quot (K : Ideal Laur) :
    @Continuous Laur (Laur ⧸ K) instTopologicalSpaceLaur (qBasis K).topology (Ideal.Quotient.mk K) := by
  let : TopologicalSpace (Laur ⧸ K) := (qBasis K).topology
  have : IsTopologicalRing (Laur ⧸ K) := (qBasis K).toRingFilterBasis.isTopologicalRing
  refine continuous_of_continuousAt_zero (Ideal.Quotient.mk K).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro s hs
  rcases (qBasis K).hasBasis_nhds_zero.mem_iff.mp hs with ⟨k, -, hk⟩
  rw [laurBasis.hasBasis_nhds_zero.mem_iff]
  exact ⟨k, trivial, fun a ha => hk ⟨a, ha, rfl⟩⟩

lemma isOpenMap_mk_quot (K : Ideal Laur) :
    @IsOpenMap Laur (Laur ⧸ K) instTopologicalSpaceLaur (qBasis K).topology (Ideal.Quotient.mk K) := by
  let : TopologicalSpace (Laur ⧸ K) := (qBasis K).topology
  have : IsTopologicalRing (Laur ⧸ K) := (qBasis K).toRingFilterBasis.isTopologicalRing
  intro U hU
  rw [isOpen_iff_mem_nhds] at hU ⊢
  rintro _ ⟨a, ha, rfl⟩
  rcases (laurBasis.hasBasis_nhds a).mem_iff.mp (hU a ha) with ⟨k, -, hk⟩
  rw [((qBasis K).hasBasis_nhds (Ideal.Quotient.mk K a)).mem_iff]
  refine ⟨k, trivial, fun y hy => ?_⟩
  rcases hy with ⟨d, hd, hdeq⟩
  change Ideal.Quotient.mk K d = y - Ideal.Quotient.mk K a at hdeq
  refine ⟨a + d, hk (by simpa using hd), ?_⟩
  rw [map_add, hdeq]
  ring

lemma completeSpace_quot (K : Ideal Laur) :
    @CompleteSpace (Laur ⧸ K)
      (@IsTopologicalAddGroup.rightUniformSpace (Laur ⧸ K) _ (qBasis K).topology
        (@IsTopologicalRing.to_topologicalAddGroup (Laur ⧸ K) _ (qBasis K).topology
          (qBasis K).toRingFilterBasis.isTopologicalRing)) := by
  let : TopologicalSpace (Laur ⧸ K) := (qBasis K).topology
  have : IsTopologicalRing (Laur ⧸ K) := (qBasis K).toRingFilterBasis.isTopologicalRing
  let : UniformSpace (Laur ⧸ K) := IsTopologicalAddGroup.rightUniformSpace (Laur ⧸ K)
  have : IsUniformAddGroup (Laur ⧸ K) := isUniformAddGroup_of_addCommGroup
  refine ⟨fun {F} hF => ?_⟩
  have hmem : ∀ k : ℕ, ∃ a : Laur, { y : Laur ⧸ K | y - Ideal.Quotient.mk K a ∈ QSub K k } ∈ F := by
    intro k
    have hU : { p : (Laur ⧸ K) × (Laur ⧸ K) | p.2 - p.1 ∈ QSub K k } ∈ 𝓤 (Laur ⧸ K) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap ((qBasis K).hasBasis_nhds_zero.mem_iff.mpr ⟨k, trivial, Set.Subset.rfl⟩)
    rcases (cauchy_iff.mp hF).2 _ hU with ⟨s, hs, hss⟩
    rcases (cauchy_iff.mp hF).1.nonempty_of_mem hs with ⟨x, hx⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    exact ⟨a, Filter.mem_of_superset hs fun y hy => hss (Set.mk_mem_prod hx hy)⟩
  choose a ha using hmem
  have hdiff : ∀ k : ℕ, ∃ u ∈ Isub k, ∃ w ∈ K, a (k + 1) - a k = u + w := by
    intro k
    have hne := (cauchy_iff.mp hF).1.nonempty_of_mem (Filter.inter_mem (ha k) (ha (k + 1)))
    rcases hne with ⟨y, hy1, hy2⟩
    have hsub : Ideal.Quotient.mk K (a (k + 1) - a k) ∈ QSub K k := by
      have heq : Ideal.Quotient.mk K (a (k + 1) - a k) =
          (y - Ideal.Quotient.mk K (a k)) - (y - Ideal.Quotient.mk K (a (k + 1))) := by
        rw [map_sub]; ring
      rw [heq]
      refine (QSub K k).sub_mem hy1 ?_
      rcases hy2 with ⟨v, hv, hveq⟩
      exact ⟨v, fun d hd => hv d (by omega), hveq⟩
    rcases hsub with ⟨u, hu, hueq⟩
    change Ideal.Quotient.mk K u = Ideal.Quotient.mk K (a (k + 1) - a k) at hueq
    have hw : a (k + 1) - a k - u ∈ K := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hueq, sub_self]
    exact ⟨u, hu, a (k + 1) - a k - u, hw, by ring⟩
  choose u hu w hw hdiff_eq using hdiff
  let a' : ℕ → Laur := fun k => a k - ∑ j ∈ Finset.range k, w j
  have ha'_mk : ∀ k, Ideal.Quotient.mk K (a' k) = Ideal.Quotient.mk K (a k) := fun k => by
    simp only [a', map_sub, map_sum]
    have h0 : ∑ j ∈ Finset.range k, Ideal.Quotient.mk K (w j) = 0 :=
      Finset.sum_eq_zero fun j _ => Ideal.Quotient.eq_zero_iff_mem.mpr (hw j)
    rw [h0, sub_zero]
  have ha'_step : ∀ k, a' (k + 1) - a' k ∈ Isub k := fun k => by
    have heq : a' (k + 1) - a' k = u k := by
      simp only [a', Finset.sum_range_succ]
      have := hdiff_eq k
      calc a (k + 1) - (∑ x ∈ Finset.range k, w x + w k) - (a k - ∑ x ∈ Finset.range k, w x)
          = (a (k + 1) - a k) - w k := by ring
        _ = u k := by rw [this]; ring
    rw [heq]
    exact hu k
  have ha'_diff : ∀ k m, k ≤ m → a' m - a' k ∈ Isub k := by
    intro k m hkm
    induction hkm with
    | refl => simp [(Isub k).zero_mem]
    | @step m hkm ih =>
      have heq : a' (m + 1) - a' k = (a' (m + 1) - a' m) + (a' m - a' k) := by ring
      rw [heq]
      refine (Isub k).add_mem ?_ ih
      intro d hd
      have hkmZ : (k : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hkm
      exact ha'_step m d (by omega)
  have hcauchy : CauchySeq a' := by
    rw [cauchySeq_iff]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rcases laurBasis.hasBasis_nhds_zero.mem_iff.mp hV with ⟨k, -, hk⟩
    refine ⟨k, fun m hm n hn => hVU (hk ?_)⟩
    change a' n - a' m ∈ Isub k
    have heq : a' n - a' m = (a' n - a' k) - (a' m - a' k) := by ring
    rw [heq]
    exact (Isub k).sub_mem (ha'_diff k n hn) (ha'_diff k m hm)
  rcases CompleteSpace.complete hcauchy with ⟨lim, hlim⟩
  refine ⟨Ideal.Quotient.mk K lim, ?_⟩
  rw [Filter.le_def]
  intro s hs
  rcases ((qBasis K).hasBasis_nhds (Ideal.Quotient.mk K lim)).mem_iff.mp hs with ⟨k, -, hk⟩
  have hev : ∀ᶠ m in atTop, a' m - lim ∈ Isub k := by
    have hnhds : { b : Laur | b - lim ∈ Isub k } ∈ 𝓝 lim :=
      (laurBasis.hasBasis_nhds lim).mem_iff.mpr ⟨k, trivial, Set.Subset.rfl⟩
    exact hlim hnhds
  rcases (hev.and (Filter.eventually_ge_atTop k)).exists with ⟨m, hm1, hm2⟩
  refine Filter.mem_of_superset (ha m) fun y hy => hk ?_
  change y - Ideal.Quotient.mk K lim ∈ QSub K k
  have heq : y - Ideal.Quotient.mk K lim =
      (y - Ideal.Quotient.mk K (a m)) + Ideal.Quotient.mk K (a' m - lim) := by
    rw [map_sub, ha'_mk m]
    ring
  rw [heq]
  refine (QSub K k).add_mem ?_ ⟨a' m - lim, hm1, rfl⟩
  rcases hy with ⟨v, hv, hveq⟩
  exact ⟨v, fun d hd => hv d (by omega), hveq⟩

instance instCompleteSpaceBPlus : CompleteSpace BPlus := completeSpace_quot KPlus
instance instCompleteSpaceBMinus : CompleteSpace BMinus := completeSpace_quot KMinus

lemma finite_B : Module.Finite Laur B := by
  refine Module.Finite.of_surjective
    (LinearMap.prod
      ((Algebra.linearMap Laur BPlus).comp (LinearMap.proj (R := Laur) (φ := fun _ : Fin 2 => Laur) (0 : Fin 2)))
      ((Algebra.linearMap Laur BMinus).comp (LinearMap.proj (R := Laur) (φ := fun _ : Fin 2 => Laur) (1 : Fin 2)))) ?_
  rintro ⟨x, y⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
  exact ⟨![a, b], rfl⟩

lemma flat_B : Module.Flat Laur B := by
  have htfae : Module.Flat Laur B ↔
      ∀ {l : ℕ} {f : Fin l → Laur} {x : Fin l → B}, ∑ i, f i • x i = 0 → Module.IsTrivialRelation f x :=
    (Module.Flat.tfae_equational_criterion Laur B).out 0 3
  rw [htfae]
  intro l f x hfx
  have hrep1 : ∀ i : Fin l, ∃ b : Laur, Ideal.Quotient.mk KPlus b = (x i).1 :=
    fun i => Ideal.Quotient.mk_surjective (x i).1
  have hrep2 : ∀ i : Fin l, ∃ b : Laur, Ideal.Quotient.mk KMinus b = (x i).2 :=
    fun i => Ideal.Quotient.mk_surjective (x i).2
  choose b1 hb1 using hrep1
  choose b2 hb2 using hrep2
  have hsum1 : ∑ i, f i * b1 i ∈ KPlus := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have h1 := congr_arg Prod.fst hfx
    simpa [hb1, Algebra.smul_def, Prod.fst_sum] using h1
  have hsum2 : ∑ i, f i * b2 i ∈ KMinus := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have h2 := congr_arg Prod.snd hfx
    simpa [hb2, Algebra.smul_def, Prod.snd_sum] using h2
  rcases exists_mul_eq_self_KPlus hsum1 with ⟨g1, hg1, hgf1⟩
  rcases exists_mul_eq_self_KMinus hsum2 with ⟨g2, hg2, hgf2⟩
  refine ⟨2, fun i j => if j = 0 then b1 i * (1 - g1) else b2 i * (1 - g2),
    fun j => if j = 0 then ((1 : BPlus), (0 : BMinus)) else ((0 : BPlus), (1 : BMinus)), ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    apply Prod.ext
    · simp only [↓reduceIte, if_neg h10, Prod.smul_fst, Prod.fst_add, smul_zero, add_zero, ← hb1 i]
      change Ideal.Quotient.mk KPlus (b1 i) = Ideal.Quotient.mk KPlus (b1 i * (1 - g1)) * 1
      rw [mul_one, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have heq : b1 i - b1 i * (1 - g1) = b1 i * g1 := by ring
      rw [heq]
      exact KPlus.mul_mem_left (b1 i) hg1
    · simp only [↓reduceIte, if_neg h10, Prod.smul_snd, Prod.snd_add, smul_zero, zero_add, ← hb2 i]
      change Ideal.Quotient.mk KMinus (b2 i) = Ideal.Quotient.mk KMinus (b2 i * (1 - g2)) * 1
      rw [mul_one, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have heq : b2 i - b2 i * (1 - g2) = b2 i * g2 := by ring
      rw [heq]
      exact KMinus.mul_mem_left (b2 i) hg2
  · intro j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      calc ∑ i, f i * (b1 i * (1 - g1)) = (∑ i, f i * b1 i) * (1 - g1) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, f i * b1 i) - g1 * (∑ i, f i * b1 i) := by ring
        _ = 0 := by rw [hgf1, sub_self]
    · simp only [Fin.mk_one, if_neg h10]
      calc ∑ i, f i * (b2 i * (1 - g2)) = (∑ i, f i * b2 i) * (1 - g2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, f i * b2 i) - g2 * (∑ i, f i * b2 i) := by ring
        _ = 0 := by rw [hgf2, sub_self]

lemma faithfullyFlat_B : Module.FaithfullyFlat Laur B := by
  have hfB : Module.Flat Laur B := flat_B
  refine ⟨fun m hm htop => ?_⟩
  have hle : KPlus ⊓ KMinus ≤ m := by rw [KPlus_inf_KMinus]; exact bot_le
  have hmem : (1 : B) ∈ m • (⊤ : Submodule Laur B) := by rw [htop]; trivial
  rcases hm.isPrime.inf_le.mp hle with hKp | hKm
  · have h1 : (1 : BPlus) ∈ m • (⊤ : Submodule Laur BPlus) := by
      have := Submodule.mem_map_of_mem (f := LinearMap.fst Laur BPlus BMinus) hmem
      rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr Prod.fst_surjective] at this
    have hmap : Ideal.map (Ideal.Quotient.mk KPlus) m = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hle' : m • (⊤ : Submodule Laur BPlus) ≤ (Ideal.map (Ideal.Quotient.mk KPlus) m).restrictScalars Laur := by
        rw [Submodule.smul_le]
        intro r hr x _
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_right x _ (Ideal.mem_map_of_mem _ hr)
      exact hle' h1
    have h1m : (1 : Laur) ∈ m := by
      have : Ideal.Quotient.mk KPlus 1 ∈ Ideal.map (Ideal.Quotient.mk KPlus) m := by
        rw [hmap]; trivial
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
      rcases this with ⟨r, hr, hreq⟩
      have hsub : 1 - r ∈ KPlus := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hreq, sub_self]
      have := m.add_mem (hKp hsub) hr
      rwa [sub_add_cancel] at this
    exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h1m)
  · have h1 : (1 : BMinus) ∈ m • (⊤ : Submodule Laur BMinus) := by
      have := Submodule.mem_map_of_mem (f := LinearMap.snd Laur BPlus BMinus) hmem
      rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr Prod.snd_surjective] at this
    have hmap : Ideal.map (Ideal.Quotient.mk KMinus) m = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hle' : m • (⊤ : Submodule Laur BMinus) ≤ (Ideal.map (Ideal.Quotient.mk KMinus) m).restrictScalars Laur := by
        rw [Submodule.smul_le]
        intro r hr x _
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_right x _ (Ideal.mem_map_of_mem _ hr)
      exact hle' h1
    have h1m : (1 : Laur) ∈ m := by
      have : Ideal.Quotient.mk KMinus 1 ∈ Ideal.map (Ideal.Quotient.mk KMinus) m := by
        rw [hmap]; trivial
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
      rcases this with ⟨r, hr, hreq⟩
      have hsub : 1 - r ∈ KMinus := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hreq, sub_self]
      have := m.add_mem (hKm hsub) hr
      rwa [sub_add_cancel] at this
    exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr h1m)

lemma naturalTopology_B : NaturalTopology Laur B := by
  let q : (Fin 2 → Laur) →ₗ[Laur] B :=
    LinearMap.prod
      ((Algebra.linearMap Laur BPlus).comp (LinearMap.proj (R := Laur) (φ := fun _ : Fin 2 => Laur) (0 : Fin 2)))
      ((Algebra.linearMap Laur BMinus).comp (LinearMap.proj (R := Laur) (φ := fun _ : Fin 2 => Laur) (1 : Fin 2)))
  refine ⟨2, q, ?_⟩
  have hcont : Continuous q :=
    Continuous.prodMk
      ((continuous_mk_quot KPlus).comp (continuous_apply 0))
      ((continuous_mk_quot KMinus).comp (continuous_apply 1))
  have hsurj : Function.Surjective q := by
    rintro ⟨x, y⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    exact ⟨![a, b], rfl⟩
  have hopen : IsOpenMap q := by
    let e : (Fin 2 → Laur) ≃ₜ Laur × Laur :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun p => rfl
        continuous_toFun := Continuous.prodMk (continuous_apply 0) (continuous_apply 1)
        continuous_invFun := continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd }
    have hq : (q : (Fin 2 → Laur) → B) =
        Prod.map (Ideal.Quotient.mk KPlus) (Ideal.Quotient.mk KMinus) ∘ e := by
      ext v <;> rfl
    rw [hq]
    exact ((isOpenMap_mk_quot KPlus).prodMap (isOpenMap_mk_quot KMinus)).comp e.isOpenMap
  exact IsOpenQuotientMap.isQuotientMap ⟨hsurj, hcont, hopen⟩

lemma y0_mul_vPlus_eq_one_BPlus :
    Ideal.Quotient.mk KPlus y0Laur * Ideal.Quotient.mk KPlus vPlusLaur = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk KPlus), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  intro d
  have hprod : y0Laur * vPlusLaur =
      Laur.single 0 (mulL (by ring : (1 : ℤ) + (-1) = 0)
        (Filter.Germ.const y0L0 : L 1) (Filter.Germ.const vPlusL0 : L (-1))) :=
    Laur.single_mul_single 1 (-1) 0 (by ring) (Filter.Germ.const y0L0 : L 1) (Filter.Germ.const vPlusL0 : L (-1))
  rw [hprod]
  by_cases hd : d = 0
  · subst hd
    simp only [Laur.sub_coeff, Laur.single_coeff_self]
    exact Eventually.of_forall fun _ => y0_mul_vPlus_sub_one_mem
  · simp only [Laur.sub_coeff, Laur.single_coeff_ne hd, show (1 : Laur).coeff d = 0 from Laur.single_coeff_ne hd oneL, sub_self]
    exact (JPlus d).zero_mem

lemma x0_mul_vMinus_eq_one_BMinus :
    Ideal.Quotient.mk KMinus x0Laur * Ideal.Quotient.mk KMinus vMinusLaur = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk KMinus), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  intro d
  have hprod : x0Laur * vMinusLaur =
      Laur.single 0 (mulL (by ring : (1 : ℤ) + (-1) = 0)
        (Filter.Germ.const x0L0 : L 1) (Filter.Germ.const vMinusL0 : L (-1))) :=
    Laur.single_mul_single 1 (-1) 0 (by ring) (Filter.Germ.const x0L0 : L 1) (Filter.Germ.const vMinusL0 : L (-1))
  rw [hprod]
  by_cases hd : d = 0
  · subst hd
    simp only [Laur.sub_coeff, Laur.single_coeff_self]
    exact Eventually.of_forall fun _ => x0_mul_vMinus_sub_one_mem
  · simp only [Laur.sub_coeff, Laur.single_coeff_ne hd, show (1 : Laur).coeff d = 0 from Laur.single_coeff_ne hd oneL, sub_self]
    exact (JMinus d).zero_mem

lemma y0Laur_pow_coeff (k : ℕ) : ∀ e < (k : ℤ), (y0Laur ^ k).coeff e = 0 := by
  induction k with
  | zero => intro e he; exact Laur.single_coeff_ne (ne_of_lt he) oneL
  | succ k ih =>
    intro e he
    rw [pow_succ]
    exact mul_mem_Isub_of_bounds (a := (k : ℤ)) (b := 1) ih
      (fun j hj => Laur.single_coeff_ne (by omega) _) e (by omega)

lemma x0Laur_pow_coeff (k : ℕ) : ∀ e < (k : ℤ), (x0Laur ^ k).coeff e = 0 := by
  induction k with
  | zero => intro e he; exact Laur.single_coeff_ne (ne_of_lt he) oneL
  | succ k ih =>
    intro e he
    rw [pow_succ]
    exact mul_mem_Isub_of_bounds (a := (k : ℤ)) (b := 1) ih
      (fun j hj => Laur.single_coeff_ne (by omega) _) e (by omega)

lemma vPlusLaur_pow_coeff (k : ℕ) : ∀ e < -(k : ℤ), (vPlusLaur ^ k).coeff e = 0 := by
  induction k with
  | zero => intro e he; exact Laur.single_coeff_ne (by omega) oneL
  | succ k ih =>
    intro e he
    rw [pow_succ]
    exact mul_mem_Isub_of_bounds (a := -(k : ℤ)) (b := -1) ih
      (fun j hj => Laur.single_coeff_ne (by omega) _) e (by omega)

lemma vMinusLaur_pow_coeff (k : ℕ) : ∀ e < -(k : ℤ), (vMinusLaur ^ k).coeff e = 0 := by
  induction k with
  | zero => intro e he; exact Laur.single_coeff_ne (by omega) oneL
  | succ k ih =>
    intro e he
    rw [pow_succ]
    exact mul_mem_Isub_of_bounds (a := -(k : ℤ)) (b := -1) ih
      (fun j hj => Laur.single_coeff_ne (by omega) _) e (by omega)

lemma huber_B : Huber B := by
  let B0 : Subring B :=
    (A0.map (Ideal.Quotient.mk KPlus)).prod (A0.map (Ideal.Quotient.mk KMinus))
  let tB : B0 := ⟨(Ideal.Quotient.mk KPlus y0Laur, Ideal.Quotient.mk KMinus x0Laur),
    ⟨⟨y0Laur, y0Laur_mem_A0, rfl⟩, ⟨x0Laur, x0Laur_mem_A0, rfl⟩⟩⟩
  let IB : Ideal B0 := Ideal.span {tB}
  have hB0_open : IsOpen (B0 : Set B) := by
    have heq : (B0 : Set B) = ((QSub KPlus 0 : Set BPlus) ×ˢ (QSub KMinus 0 : Set BMinus)) := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    exact ((qBasis KPlus).openAddSubgroup 0).isOpen.prod ((qBasis KMinus).openAddSubgroup 0).isOpen
  have hIB_pow : ∀ k : ℕ, ∀ x : B0, x ∈ IB ^ k ↔ x.1.1 ∈ QSub KPlus k ∧ x.1.2 ∈ QSub KMinus k := by
    intro k x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      rcases c.2 with ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩
      constructor
      · refine ⟨y0Laur ^ k * a, ?_, by simp [haeq, tB]⟩
        intro d hd
        exact mul_mem_Isub_of_bounds (a := (k : ℤ)) (b := 0) (y0Laur_pow_coeff k) ha d (by omega)
      · refine ⟨x0Laur ^ k * b, ?_, by simp [hbeq, tB]⟩
        intro d hd
        exact mul_mem_Isub_of_bounds (a := (k : ℤ)) (b := 0) (x0Laur_pow_coeff k) hb d (by omega)
    · rintro ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩
      have hva : vPlusLaur ^ k * a ∈ A0 := fun d hd =>
        mul_mem_Isub_of_bounds (a := -(k : ℤ)) (b := (k : ℤ)) (vPlusLaur_pow_coeff k) ha d (by omega)
      have hvb : vMinusLaur ^ k * b ∈ A0 := fun d hd =>
        mul_mem_Isub_of_bounds (a := -(k : ℤ)) (b := (k : ℤ)) (vMinusLaur_pow_coeff k) hb d (by omega)
      refine ⟨⟨(Ideal.Quotient.mk KPlus (vPlusLaur ^ k * a),
        Ideal.Quotient.mk KMinus (vMinusLaur ^ k * b)),
        ⟨⟨_, hva, rfl⟩, ⟨_, hvb, rfl⟩⟩⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change x.1.1 = Ideal.Quotient.mk KPlus y0Laur ^ k * Ideal.Quotient.mk KPlus (vPlusLaur ^ k * a)
        rw [← haeq, map_mul, map_pow, ← mul_assoc, ← mul_pow, y0_mul_vPlus_eq_one_BPlus, one_pow, one_mul]
        rfl
      · change x.1.2 = Ideal.Quotient.mk KMinus x0Laur ^ k * Ideal.Quotient.mk KMinus (vMinusLaur ^ k * b)
        rw [← hbeq, map_mul, map_pow, ← mul_assoc, ← mul_pow, x0_mul_vMinus_eq_one_BMinus, one_pow, one_mul]
        rfl
  refine ⟨B0, IB, hB0_open, ⟨{tB}, by simp [IB]⟩, ?_⟩
  change IsAdic IB
  rw [isAdic_iff]
  constructor
  · intro n
    have heq : ((IB ^ n : Ideal B0) : Set B0) =
        ((↑) : B0 → B) ⁻¹' ((QSub KPlus n : Set BPlus) ×ˢ (QSub KMinus n : Set BMinus)) := by
      ext x
      exact hIB_pow n x
    rw [heq]
    exact (((qBasis KPlus).openAddSubgroup n).isOpen.prod
      ((qBasis KMinus).openAddSubgroup n).isOpen).preimage continuous_subtype_val
  · intro s hs
    rw [nhds_induced] at hs
    rcases hs with ⟨t, ht, hts⟩
    rw [nhds_prod_eq] at ht
    rcases Filter.mem_prod_iff.mp ht with ⟨t1, ht1, t2, ht2, ht12⟩
    rcases (qBasis KPlus).hasBasis_nhds_zero.mem_iff.mp ht1 with ⟨n1, -, hn1⟩
    rcases (qBasis KMinus).hasBasis_nhds_zero.mem_iff.mp ht2 with ⟨n2, -, hn2⟩
    refine ⟨max n1 n2, fun x hx => ?_⟩
    rcases (hIB_pow (max n1 n2) x).mp hx with ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩
    apply hts
    apply ht12
    exact ⟨hn1 ⟨a, fun d hd => ha d (by omega), haeq⟩,
      hn2 ⟨b, fun d hd => hb d (by omega), hbeq⟩⟩

lemma hasTateUnit_B : HasTateUnit B := by
  let u : Bˣ :=
    { val := (Ideal.Quotient.mk KPlus y0Laur, Ideal.Quotient.mk KMinus x0Laur)
      inv := (Ideal.Quotient.mk KPlus vPlusLaur, Ideal.Quotient.mk KMinus vMinusLaur)
      val_inv := Prod.ext y0_mul_vPlus_eq_one_BPlus x0_mul_vMinus_eq_one_BMinus
      inv_val := Prod.ext (by rw [mul_comm]; exact y0_mul_vPlus_eq_one_BPlus)
        (by rw [mul_comm]; exact x0_mul_vMinus_eq_one_BMinus) }
  refine ⟨u, ?_⟩
  rw [IsTopologicallyNilpotent, Filter.tendsto_def]
  intro s hs
  rw [nhds_prod_eq] at hs
  rcases Filter.mem_prod_iff.mp hs with ⟨t1, ht1, t2, ht2, ht12⟩
  rcases (qBasis KPlus).hasBasis_nhds_zero.mem_iff.mp ht1 with ⟨n1, -, hn1⟩
  rcases (qBasis KMinus).hasBasis_nhds_zero.mem_iff.mp ht2 with ⟨n2, -, hn2⟩
  refine Filter.mem_of_superset (Filter.eventually_ge_atTop (max n1 n2)) fun k hk => ?_
  have hk1 : n1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : n2 ≤ k := le_trans (le_max_right _ _) hk
  apply ht12
  constructor
  · apply hn1
    refine ⟨y0Laur ^ k, fun d hd => y0Laur_pow_coeff k d (by omega),
      map_pow (Ideal.Quotient.mk KPlus) y0Laur k⟩
  · apply hn2
    refine ⟨x0Laur ^ k, fun d hd => x0Laur_pow_coeff k d (by omega),
      map_pow (Ideal.Quotient.mk KMinus) x0Laur k⟩

/-! Part 5: Disproof of HasTateUnit Laur via discrete winding number -/

lemma complex_log_mul_of_re_pos {w₁ w₂ : ℂ} (h1 : 0 < w₁.re) (h2 : 0 < w₂.re) :
    Complex.log (w₁ * w₂) = Complex.log w₁ + Complex.log w₂ := by
  have hw1 : w₁ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
  have hw2 : w₂ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h2; exact lt_irrefl 0 h2
  have ha1 : |w₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1)
  have ha2 : |w₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
  have him : |(Complex.log w₁ + Complex.log w₂).im| < Real.pi := by
    rw [Complex.add_im, Complex.log_im, Complex.log_im]
    calc |w₁.arg + w₂.arg| ≤ |w₁.arg| + |w₂.arg| := abs_add_le _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add ha1 ha2
      _ = Real.pi := add_halves Real.pi
  rw [abs_lt] at him
  have hexp : Complex.exp (Complex.log w₁ + Complex.log w₂) = w₁ * w₂ := by
    rw [Complex.exp_add, Complex.exp_log hw1, Complex.exp_log hw2]
  rw [← hexp, Complex.log_exp him.1 (le_of_lt him.2)]

lemma re_pos_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1 / 2) : 0 < w.re := by
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    have := Complex.abs_re_le_norm (w - 1)
    simpa using this
  have h2 : |w.re - 1| < 1 / 2 := lt_of_le_of_lt h1 hw
  rw [abs_lt] at h2
  linarith

lemma no_trivialization_of_pos_deg {d : ℕ} (hd : 0 < d) (f1 f2 : C(Disk, ℂ))
    (hf1 : ∀ z : Disk, f1 z ≠ 0) (hf2 : ∀ z : Disk, f2 z ≠ 0)
    (hglue : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → f1 z = (z : ℂ) ^ d * f2 (conjD z)) : False := by
  let I01 : Set ℝ := Set.Icc 0 1
  let pt1 (s t : ℝ) : Disk :=
    ⟨((max (0 : ℝ) (min 1 s) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I), by
      rw [mem_disk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 by
          rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _,
        mul_one]
      have h0 : 0 ≤ max (0 : ℝ) (min 1 s) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 s) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_of_nonneg h0]
      exact h1⟩
  let pt2 (s t : ℝ) : Disk :=
    ⟨((max (0 : ℝ) (min 1 s) : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * t * Complex.I)), by
      rw [mem_disk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ‖Complex.exp (-(2 * Real.pi * t * Complex.I))‖ = 1 by
          rw [show (-(2 * Real.pi * t * Complex.I) : ℂ) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _,
        mul_one]
      have h0 : 0 ≤ max (0 : ℝ) (min 1 s) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 s) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_of_nonneg h0]
      exact h1⟩
  let H : ℝ × ℝ → ℂ := fun p => f1 (pt1 p.1 p.2) / f2 (pt2 p.1 p.2)
  have hH_cont : Continuous H := by
    refine Continuous.div ?_ ?_ (fun p => hf2 (pt2 p.1 p.2))
    · refine f1.continuous.comp (Continuous.subtype_mk ?_ _)
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_fst))
      · exact Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
    · refine f2.continuous.comp (Continuous.subtype_mk ?_ _)
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.min continuous_fst))
      · exact Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg)
  have hH_ne : ∀ p, H p ≠ 0 := fun p => div_ne_zero (hf1 _) (hf2 _)
  have hK : IsCompact (I01 ×ˢ I01) := isCompact_Icc.prod isCompact_Icc
  have hneK : (I01 ×ˢ I01).Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rcases hK.exists_isMinOn hneK (continuous_norm.comp hH_cont).continuousOn with ⟨pmin, hpmin, hmin⟩
  set δ : ℝ := ‖H pmin‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hH_ne pmin)
  have huc := hK.uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (δ / 2) (by linarith) with ⟨ε, hε, hε_bound⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := max N0 (4 * d + 1)
  have hN_pos : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by omega : 0 < 4 * d + 1) (le_max_right _ _)
    exact Nat.cast_pos.mpr this
  have hinvN_lt : (1 : ℝ) / N < ε := by
    have h1 : 1 / ε < N := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hratio : ∀ p q : ℝ × ℝ, p ∈ I01 ×ˢ I01 → q ∈ I01 ×ˢ I01 →
      dist p q ≤ 1 / N → 0 < (H q / H p).re := by
    intro p q hp hq hdist
    have hlt : dist p q < ε := lt_of_le_of_lt hdist hinvN_lt
    have hnorm : ‖H q - H p‖ < δ / 2 := by
      simpa [dist_eq_norm] using hε_bound q hq p hp (by rw [dist_comm]; exact hlt)
    have hHp : δ ≤ ‖H p‖ := hmin hp
    have hsub : ‖H q / H p - 1‖ < 1 / 2 := by
      have hne : H p ≠ 0 := hH_ne p
      rw [show H q / H p - 1 = (H q - H p) / H p by field_simp [hne], norm_div]
      rw [div_lt_iff₀ (lt_of_lt_of_le hδ hHp)]
      nlinarith
    exact re_pos_of_norm_sub_one_lt hsub
  let W : ℕ → ℂ := fun i =>
    ∑ j ∈ Finset.range N, Complex.log (H (i / N, (j + 1 : ℕ) / N) / H (i / N, j / N))
  have hgrid : ∀ i j : ℕ, i ≤ N → j ≤ N → ((i : ℝ) / N, (j : ℝ) / N) ∈ I01 ×ˢ I01 := by
    intro i j hi hj
    refine ⟨⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi)⟩,
      ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)⟩⟩
  have hstep : ∀ i : ℕ, i < N → W (i + 1) = W i := by
    intro i hi
    have hsq : ∀ j ∈ Finset.range N,
        Complex.log (H ((i + 1 : ℕ) / N, (j + 1 : ℕ) / N) / H ((i + 1 : ℕ) / N, j / N)) -
        Complex.log (H (i / N, (j + 1 : ℕ) / N) / H (i / N, j / N)) =
        Complex.log (H ((i + 1 : ℕ) / N, (j + 1 : ℕ) / N) / H (i / N, (j + 1 : ℕ) / N)) -
        Complex.log (H ((i + 1 : ℕ) / N, j / N) / H (i / N, j / N)) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      let p00 : ℝ × ℝ := ((i : ℝ) / N, (j : ℝ) / N)
      let p10 : ℝ × ℝ := (((i + 1 : ℕ) : ℝ) / N, (j : ℝ) / N)
      let p01 : ℝ × ℝ := ((i : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N)
      let p11 : ℝ × ℝ := (((i + 1 : ℕ) : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N)
      have hp00 := hgrid i j (le_of_lt hi) (le_of_lt hjN)
      have hp10 := hgrid (i + 1) j hi (le_of_lt hjN)
      have hp01 := hgrid i (j + 1) (le_of_lt hi) hjN
      have hp11 := hgrid (i + 1) (j + 1) hi hjN
      have hd1 : dist p00 p10 ≤ 1 / N := by
        rw [Prod.dist_eq, dist_self, max_eq_left (by positivity), Real.dist_eq]
        have : (((i + 1 : ℕ) : ℝ) / N) - (i : ℝ) / N = 1 / N := by push_cast; ring
        rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      have hd2 : dist p10 p11 ≤ 1 / N := by
        rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq]
        have : (((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N = 1 / N := by push_cast; ring
        rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      have hd3 : dist p00 p01 ≤ 1 / N := by
        rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq]
        have : (((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N = 1 / N := by push_cast; ring
        rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      have hd4 : dist p01 p11 ≤ 1 / N := by
        rw [Prod.dist_eq, dist_self, max_eq_left (by positivity), Real.dist_eq]
        have : (((i + 1 : ℕ) : ℝ) / N) - (i : ℝ) / N = 1 / N := by push_cast; ring
        rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      have hl1 := complex_log_mul_of_re_pos (hratio p00 p10 hp00 hp10 hd1) (hratio p10 p11 hp10 hp11 hd2)
      have hl2 := complex_log_mul_of_re_pos (hratio p00 p01 hp00 hp01 hd3) (hratio p01 p11 hp01 hp11 hd4)
      have heq_prod : (H p10 / H p00) * (H p11 / H p10) = (H p01 / H p00) * (H p11 / H p01) := by
        have h10 := hH_ne p10
        have h01 := hH_ne p01
        have h00 := hH_ne p00
        field_simp [h10, h01, h00]
      have hlog_eq : Complex.log (H p10 / H p00) + Complex.log (H p11 / H p10) =
          Complex.log (H p01 / H p00) + Complex.log (H p11 / H p01) := by
        rw [← hl1, ← hl2, heq_prod]
      linear_combination hlog_eq
    have hper : ∀ s : ℝ, H (s, 1) = H (s, 0) := by
      intro s
      have he1 : Complex.exp (2 * Real.pi * (1 : ℝ) * Complex.I) =
          Complex.exp (2 * Real.pi * (0 : ℝ) * Complex.I) := by
        simp [Complex.exp_two_pi_mul_I]
      have he2 : Complex.exp (-(2 * Real.pi * (1 : ℂ) * Complex.I)) =
          Complex.exp (-(2 * Real.pi * (0 : ℂ) * Complex.I)) := by
        rw [show -(2 * Real.pi * (1 : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I]
        simp
      have hp1 : pt1 s 1 = pt1 s 0 := Subtype.ext (by simp [pt1])
      have hp2 : pt2 s 1 = pt2 s 0 := Subtype.ext (by dsimp [pt2]; exact congr_arg _ he2)
      simp [H, hp1, hp2]
    have hdiff_sum : W (i + 1) - W i = 0 := by
      unfold W
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hsq]
      let g : ℕ → ℂ := fun j => Complex.log (H (((i + 1 : ℕ) : ℝ) / N, (j : ℝ) / N) /
        H ((i : ℝ) / N, (j : ℝ) / N))
      change ∑ j ∈ Finset.range N, (g (j + 1) - g j) = 0
      rw [Finset.sum_range_sub g N]
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self hNne
      simp only [g, Nat.cast_zero, zero_div, hdiv, hper]
      exact sub_self _
    exact sub_eq_zero.mp hdiff_sum
  have hW_eq : W N = W 0 := by
    have : ∀ k : ℕ, k ≤ N → W k = W 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [hstep k (by omega), ih (by omega)]
    exact this N (le_refl N)
  have hW0 : W 0 = 0 := by
    unfold W
    refine Finset.sum_eq_zero fun j _ => ?_
    have hconst : ∀ t : ℝ, H (0, t) = f1 ⟨0, by simp [Disk]⟩ / f2 ⟨0, by simp [Disk]⟩ := fun t => by
      have hp1 : pt1 0 t = ⟨0, by simp [Disk]⟩ := Subtype.ext (by simp [pt1])
      have hp2 : pt2 0 t = ⟨0, by simp [Disk]⟩ := Subtype.ext (by simp [pt2])
      simp [H, hp1, hp2]
    simp only [Nat.cast_zero, zero_div, hconst]
    rw [div_self (div_ne_zero (hf1 _) (hf2 _)), Complex.log_one]
  have hWN : W N = 2 * Real.pi * (d : ℂ) * Complex.I := by
    have hH1 : ∀ t : ℝ, H (1, t) = Complex.exp (2 * Real.pi * (d : ℂ) * t * Complex.I) := fun t => by
      have hp1_val : (pt1 1 t : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) := by
        simp [pt1]
      have hnorm1 : ‖(pt1 1 t : ℂ)‖ = 1 := by
        rw [hp1_val, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hconj : conjD (pt1 1 t) = pt2 1 t := by
        apply Subtype.ext
        change starRingEnd ℂ (pt1 1 t : ℂ) = (pt2 1 t : ℂ)
        rw [hp1_val]
        simp only [pt2, min_self, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), Complex.ofReal_one, one_mul]
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
        left
        exact map_ofNat (starRingEnd ℂ) 2
      have hgl := hglue (pt1 1 t) hnorm1
      rw [hconj] at hgl
      change f1 (pt1 1 t) / f2 (pt2 1 t) = _
      rw [hgl, mul_div_cancel_right₀ _ (hf2 _), hp1_val, ← Complex.exp_nat_mul]
      congr 1
      ring
    unfold W
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self hNne
    have hterm : ∀ j ∈ Finset.range N,
        Complex.log (H ((N : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N) / H ((N : ℝ) / N, (j : ℝ) / N)) =
        2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I := by
      intro j _
      rw [hdiv, hH1, hH1, ← Complex.exp_sub]
      have hexp_arg : 2 * Real.pi * (d : ℂ) * (((((j + 1 : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I -
          2 * Real.pi * (d : ℂ) * ((((j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I := by
        push_cast
        have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hNneC]
        ring
      rw [hexp_arg]
      refine Complex.log_exp ?_ ?_
      · have him : (2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I).im = 2 * Real.pi * d / N := by
          have : 2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I =
              ((2 * Real.pi * d / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [him]
        have hpos : 0 < 2 * Real.pi * d / N := by positivity
        linarith [Real.pi_pos]
      · have him : (2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I).im = 2 * Real.pi * d / N := by
          have : 2 * Real.pi * (d : ℂ) / (N : ℂ) * Complex.I =
              ((2 * Real.pi * d / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [him]
        rw [div_le_iff₀ hN_pos]
        have h4d : (4 * d + 1 : ℝ) ≤ N := by exact_mod_cast le_max_right N0 (4 * d + 1)
        nlinarith [Real.pi_pos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNneC]
  rw [hWN, hW0] at hW_eq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hprod : 2 * (Real.pi : ℂ) * (d : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) hdC) Complex.I_ne_zero
  exact hprod hW_eq

lemma lowest_deg_const {M : ℕ} (hM : 1 ≤ M)
    (v : Fin M → C(Disk, ℂ)) (w : Fin M → C(Disk, ℂ))
    (heq : ∀ k : ℤ, 1 - (M : ℤ) ≤ k → k ≤ 0 →
      (∑ i : Fin M, ∑ j : Fin M,
        if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then v i * w j else 0) =
      if k = 0 then (1 : C(Disk, ℂ)) else 0) :
    ∃ i₀ : Fin M, (∀ z : Disk, v i₀ z ≠ 0) ∧ (∀ z : Disk, ∀ i' : Fin M, i'.1 < i₀.1 → v i' z = 0) := by
  have hpt : ∀ z : Disk, ∃ i : Fin M,
      v i z ≠ 0 ∧ (∀ i' : Fin M, i'.1 < i.1 → v i' z = 0) ∧
      w i z ≠ 0 ∧ (∀ j' : Fin M, i.1 < j'.1 → w j' z = 0) := by
    intro z
    have hv_ex : ∃ i : Fin M, v i z ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := congr_arg (fun f : C(Disk, ℂ) => f z) (heq 0 (by omega) (le_refl 0))
      simp only [if_true, ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply] at h0
      have hzero : (∑ i : Fin M, ∑ j : Fin M,
          (if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = 0 then v i * w j else 0) z) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · simp [hall i]
        · rfl
      rw [hzero] at h0
      exact zero_ne_one h0
    have hw_ex : ∃ j : Fin M, w j z ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := congr_arg (fun f : C(Disk, ℂ) => f z) (heq 0 (by omega) (le_refl 0))
      simp only [if_true, ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply] at h0
      have hzero : (∑ i : Fin M, ∑ j : Fin M,
          (if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = 0 then v i * w j else 0) z) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · simp [hall j]
        · rfl
      rw [hzero] at h0
      exact zero_ne_one h0
    classical
    let S_v := Finset.univ.filter (fun i : Fin M => v i z ≠ 0)
    have hSv : S_v.Nonempty := by
      rcases hv_ex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S_v.min' hSv
    have hi₀_mem : i₀ ∈ S_v := Finset.min'_mem S_v hSv
    have hi₀_ne : v i₀ z ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_min : ∀ i' : Fin M, i'.1 < i₀.1 → v i' z = 0 := fun i' hi' => by
      by_contra hne
      have : i₀ ≤ i' := Finset.min'_le S_v i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge this hi'
    let S_w := Finset.univ.filter (fun j : Fin M => w j z ≠ 0)
    have hSw : S_w.Nonempty := by
      rcases hw_ex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := S_w.max' hSw
    have hj₀_mem : j₀ ∈ S_w := Finset.max'_mem S_w hSw
    have hj₀_ne : w j₀ z ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_max : ∀ j' : Fin M, j₀.1 < j'.1 → w j' z = 0 := fun j' hj' => by
      by_contra hne
      have : j' ≤ j₀ := Finset.le_max' S_w j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge this hj'
    have hij : i₀ = j₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · let k : ℤ := (i₀.1 + 1 : ℤ) - (j₀.1 + 1 : ℤ)
        have hk1 : 1 - (M : ℤ) ≤ k := by omega
        have hk2 : k < 0 := by omega
        have h0 := congr_arg (fun f : C(Disk, ℂ) => f z) (heq k hk1 (le_of_lt hk2))
        simp only [if_neg (ne_of_lt hk2), ContinuousMap.zero_apply, ContinuousMap.coe_sum,
          Finset.sum_apply] at h0
        have hsum_eq : (∑ i : Fin M, ∑ j : Fin M,
            (if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then v i * w j else 0) z) =
            v i₀ z * w j₀ z := by
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [k]
            · intro j _ hjj
              have hne_k : (i₀.1 + 1 : ℤ) - (j.1 + 1 : ℤ) ≠ k := by omega
              rw [if_neg hne_k]
              rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hii
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hcond
            · by_cases hi_lt : i.1 < i₀.1
              · simp [hi₀_min i hi_lt]
              · have hj_gt : j₀.1 < j.1 := by omega
                simp [hj₀_max j hj_gt]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq] at h0
        exact mul_ne_zero hi₀_ne hj₀_ne h0
      · have h0 := congr_arg (fun f : C(Disk, ℂ) => f z) (heq 0 (by omega) (le_refl 0))
        simp only [if_true, ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply] at h0
        have hzero : (∑ i : Fin M, ∑ j : Fin M,
            (if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = 0 then v i * w j else 0) z) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hcond
          · by_cases hi_lt : i.1 < i₀.1
            · simp [hi₀_min i hi_lt]
            · have hj_gt : j₀.1 < j.1 := by omega
              simp [hj₀_max j hj_gt]
          · rfl
        rw [hzero] at h0
        exact zero_ne_one h0
    exact ⟨i₀, hi₀_ne, hi₀_min, hij ▸ hj₀_ne, hij ▸ hj₀_max⟩
  let z0 : Disk := ⟨0, by simp [Disk]⟩
  rcases hpt z0 with ⟨i₀, hi₀_ne, hi₀_min, hi₀_wne, hi₀_wmax⟩
  let S : Set Disk := { z : Disk | (∀ i' : Fin M, i'.1 < i₀.1 → v i' z = 0) ∧
    (∀ j' : Fin M, i₀.1 < j'.1 → w j' z = 0) }
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ i' : Fin M, ⋂ (_ : i'.1 < i₀.1), { z : Disk | v i' z = 0 }) ∩
        (⋂ j' : Fin M, ⋂ (_ : i₀.1 < j'.1), { z : Disk | w j' z = 0 }) := by
      ext z; simp [S]
    rw [hS_eq]
    exact (isClosed_iInter fun i' => isClosed_iInter fun _ =>
      isClosed_eq (v i').continuous continuous_const).inter
      (isClosed_iInter fun j' => isClosed_iInter fun _ =>
        isClosed_eq (w j').continuous continuous_const)
  have hS_open : IsOpen S := by
    have heq : S = { z : Disk | v i₀ z ≠ 0 } ∩ { z : Disk | w i₀ z ≠ 0 } := by
      ext z
      constructor
      · rintro ⟨hv0, hw0⟩
        rcases hpt z with ⟨i, hi_ne, hi_min, hi_wne, hi_wmax⟩
        have hieq : i = i₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact hi_ne (hv0 i hlt)
          · exact hi_wne (hw0 i hgt)
        subst hieq
        exact ⟨hi_ne, hi_wne⟩
      · rintro ⟨hvne, hwne⟩
        rcases hpt z with ⟨i, _, hi_min, _, hi_wmax⟩
        have hieq : i = i₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact hwne (hi_wmax i₀ hlt)
          · exact hvne (hi_min i₀ hgt)
        subst hieq
        exact ⟨hi_min, hi_wmax⟩
    rw [heq]
    exact (isOpen_ne_fun (v i₀).continuous continuous_const).inter
      (isOpen_ne_fun (w i₀).continuous continuous_const)
  have hS_univ : S = Set.univ := by
    have : PreconnectedSpace Disk :=
      isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨z0, hi₀_min, hi₀_wmax⟩
  refine ⟨i₀, fun z => ?_, fun z i' hi' => ?_⟩
  · have hzS : z ∈ S := by rw [hS_univ]; trivial
    rcases hpt z with ⟨i, hi_ne, _, hi_wne, _⟩
    have hieq : i = i₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hi_ne (hzS.1 i hlt)
      · exact hi_wne (hzS.2 i hgt)
    rwa [← hieq]
  · have hzS : z ∈ S := by rw [hS_univ]; trivial
    exact hzS.1 i' hi'

lemma not_hasTateUnit_Laur : ¬ HasTateUnit Laur := by
  rintro ⟨u, hu⟩
  have hnhds : (Isub 1 : Set Laur) ∈ 𝓝 (0 : Laur) :=
    laurBasis.hasBasis_nhds_zero.mem_iff.mpr ⟨1, trivial, Set.Subset.rfl⟩
  have hevN : ∀ᶠ N in atTop, (u : Laur) ^ N ∈ Isub 1 := Filter.tendsto_def.mp hu (Isub 1) hnhds
  rcases hevN.exists with ⟨N, hN⟩
  let v : Laur := (u : Laur) ^ N
  let w : Laur := ((u⁻¹ : Laurˣ) : Laur) ^ N
  have hvw : v * w = 1 := by
    change (u : Laur) ^ N * ((u⁻¹ : Laurˣ) : Laur) ^ N = 1
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hv1 : ∀ d : ℤ, d < 1 → v.coeff d = 0 := hN
  let M : ℕ := max 1 (Int.toNat (-w.bound))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hwM : ∀ d : ℤ, d < -(M : ℤ) → w.coeff d = 0 := fun d hd =>
    w.coeff_eq_zero_of_lt_bound (by omega)
  have hrep_v : ∀ i : Fin M, ∃ fv : ℕ → L0 (i.1 + 1 : ℤ),
      Filter.Germ.ofFun fv = v.coeff (i.1 + 1 : ℤ) :=
    fun i => Quotient.exists_rep _
  have hrep_w : ∀ j : Fin M, ∃ fw : ℕ → L0 (-(j.1 + 1 : ℤ)),
      Filter.Germ.ofFun fw = w.coeff (-(j.1 + 1 : ℤ)) :=
    fun j => Quotient.exists_rep _
  choose fv hfv using hrep_v
  choose fw hfw using hrep_w
  have hev_k : ∀ k : ℤ, 1 - (M : ℤ) ≤ k → k ≤ 0 →
      ∀ᶠ n in U,
        (∑ i : Fin M, ∑ j : Fin M,
          if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f1 * (fw j n).f1 else 0) =
        (if k = 0 then (1 : C(Disk, ℂ)) else 0) ∧
        (∑ i : Fin M, ∑ j : Fin M,
          if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f2 * (fw j n).f2 else 0) =
        (if k = 0 then (1 : C(Disk, ℂ)) else 0) := by
    intro k hk1 hk2
    have hcoeff : (v * w).coeff k = if hk0 : k = 0 then hk0 ▸ oneL else 0 := by
      rw [hvw]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte]
        exact Laur.single_coeff_self 0 oneL
      · simp only [dif_neg hk0]
        exact Laur.single_coeff_ne hk0 oneL
    have hmul : (v * w).coeff k =
        ∑ i : Fin M,
          if k - (i.1 + 1 : ℤ) ≥ -(M : ℤ) then
            mulL (add_sub_cancel (i.1 + 1 : ℤ) k) (v.coeff (i.1 + 1 : ℤ)) (w.coeff (k - (i.1 + 1 : ℤ)))
          else 0 := by
      change Laur.mulCoeff v w k = _
      rw [Laur.mulCoeff_eq_sum v w k 1 (-(M : ℤ)) hv1 hwM]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun i => (i.1 + 1 : ℤ))
        (fun a => if h : 1 ≤ a ∧ a ≤ M then ⟨Int.toNat (a - 1), by omega⟩ else ⟨0, hM1⟩) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_Icc]
        omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [dif_pos ⟨ha.1, by omega⟩, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [dif_pos ⟨by omega, by omega⟩]
        ext; dsimp; omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [dif_pos ⟨ha.1, by omega⟩]
        dsimp; omega
      · intro i hi
        rfl
    have hmul2 : (v * w).coeff k =
        ∑ i : Fin M, ∑ j : Fin M,
          if h : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then
            mulL (by omega : (i.1 + 1 : ℤ) + (-(j.1 + 1 : ℤ)) = k)
              (v.coeff (i.1 + 1 : ℤ)) (w.coeff (-(j.1 + 1 : ℤ)))
          else 0 := by
      rw [hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : k - (i.1 + 1 : ℤ) ≥ -(M : ℤ)
      · rw [if_pos h]
        let j0 : Fin M := ⟨Int.toNat ((i.1 + 1 : ℤ) - k - 1), by omega⟩
        have hj0 : (i.1 + 1 : ℤ) - (j0.1 + 1 : ℤ) = k := by simp [j0]; omega
        rw [Finset.sum_eq_single j0]
        · rw [dif_pos hj0]
          have heq : k - (i.1 + 1 : ℤ) = -(j0.1 + 1 : ℤ) := by omega
          generalize_proofs hp1 hp2
          revert hp1
          generalize k - (i.1 + 1 : ℤ) = e at heq
          subst heq
          intro _
          rfl
        · intro j _ hjj
          have hne : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) ≠ k := by
            intro hc
            apply hjj
            ext
            omega
          exact dif_neg hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) ≠ k := by omega
        exact dif_neg hne
    rw [hmul2] at hcoeff
    let lhs0 : ℕ → L0 k := fun n =>
      ∑ i : Fin M, ∑ j : Fin M,
        if h : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then
          mulL0 (by omega : (i.1 + 1 : ℤ) + (-(j.1 + 1 : ℤ)) = k) (fv i n) (fw j n)
        else 0
    have hlhs_eq : (Filter.Germ.ofFun lhs0 : L k) =
        ∑ i : Fin M, ∑ j : Fin M,
          if h : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then
            mulL (by omega : (i.1 + 1 : ℤ) + (-(j.1 + 1 : ℤ)) = k)
              (v.coeff (i.1 + 1 : ℤ)) (w.coeff (-(j.1 + 1 : ℤ)))
          else 0 := by
      let ofFunHom : (ℕ → L0 k) →+ L k :=
        { toFun := Filter.Germ.ofFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hlhs_pi : lhs0 = ∑ i : Fin M, ∑ j : Fin M, fun n =>
          if h : (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then
            mulL0 (by omega : (i.1 + 1 : ℤ) + (-(j.1 + 1 : ℤ)) = k) (fv i n) (fw j n)
          else 0 := by
        funext n
        simp only [lhs0, Finset.sum_apply]
      change ofFunHom lhs0 = _
      rw [hlhs_pi, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [← hfv i, ← hfw j]; rfl
      · rfl
    have heq_germ : (Filter.Germ.ofFun lhs0 : L k) = if hk0 : k = 0 then hk0 ▸ oneL else 0 := hlhs_eq.trans hcoeff
    have hev : ∀ᶠ n in U, lhs0 n = if hk0 : k = 0 then hk0 ▸ oneL0 else 0 := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte] at heq_germ ⊢
        exact Filter.Germ.coe_eq.mp heq_germ
      · simp only [dif_neg hk0] at heq_germ ⊢
        exact Filter.Germ.coe_eq.mp heq_germ
    refine hev.mono fun n hn => ?_
    have hf1_sum : (lhs0 n).f1 = ∑ i : Fin M, ∑ j : Fin M,
        if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f1 * (fw j n).f1 else 0 := by
      let f1Hom : L0 k →+ C(Disk, ℂ) :=
        { toFun := L0.f1, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change f1Hom (∑ i : Fin M, ∑ j : Fin M, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    have hf2_sum : (lhs0 n).f2 = ∑ i : Fin M, ∑ j : Fin M,
        if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f2 * (fw j n).f2 else 0 := by
      let f2Hom : L0 k →+ C(Disk, ℂ) :=
        { toFun := L0.f2, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change f2Hom (∑ i : Fin M, ∑ j : Fin M, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    constructor
    · rw [← hf1_sum, hn]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · simp [hk0]
    · rw [← hf2_sum, hn]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · simp [hk0]
  have hall_ev : ∀ᶠ n in U, ∀ k ∈ Finset.Icc (1 - (M : ℤ)) 0,
      (∑ i : Fin M, ∑ j : Fin M,
        if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f1 * (fw j n).f1 else 0) =
      (if k = 0 then (1 : C(Disk, ℂ)) else 0) ∧
      (∑ i : Fin M, ∑ j : Fin M,
        if (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ) = k then (fv i n).f2 * (fw j n).f2 else 0) =
      (if k = 0 then (1 : C(Disk, ℂ)) else 0) :=
    Filter.eventually_all_finset (Finset.Icc (1 - (M : ℤ)) 0) |>.mpr
      fun k hk => hev_k k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rcases hall_ev.exists with ⟨n, hn⟩
  rcases lowest_deg_const hM1 (fun i => (fv i n).f1) (fun j => (fw j n).f1)
      (fun k hk1 hk2 => (hn k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)).1) with ⟨i1, hi1, hi1_min⟩
  rcases lowest_deg_const hM1 (fun i => (fv i n).f2) (fun j => (fw j n).f2)
      (fun k hk1 hk2 => (hn k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)).2) with ⟨i2, hi2, hi2_min⟩
  have h1 : i1 = i2 := by
    let z1 : Disk := ⟨1, by simp [Disk]⟩
    have hnorm1 : ‖(z1 : ℂ)‖ = 1 := by simp [z1]
    have hconj1 : conjD z1 = z1 := by apply Subtype.ext; simp [conjD, z1]
    have hglue1 : ∀ i : Fin M, (fv i n).f1 z1 = (fv i n).f2 z1 := fun i => by
      have := (fv i n).glue z1 hnorm1
      simpa [z1, hconj1] using this
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h0 := hi2_min z1 i1 hlt
      rw [← hglue1 i1] at h0
      exact hi1 z1 h0
    · have h0 := hi1_min z1 i2 hgt
      rw [hglue1 i2] at h0
      exact hi2 z1 h0
  subst h1
  refine no_trivialization_of_pos_deg (Nat.succ_pos i1.1) (fv i1 n).f1 (fv i1 n).f2 hi1 hi2 ?_
  intro z hz
  have hgl := (fv i1 n).glue z hz
  rw [hgl]
  congr 1

end OMA.P_mo_492272

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492272.main) := by
  intro hmain
  exact OMA.P_mo_492272.not_hasTateUnit_Laur
    (hmain OMA.P_mo_492272.Laur OMA.P_mo_492272.B
      OMA.P_mo_492272.huber_Laur
      OMA.P_mo_492272.finite_B
      OMA.P_mo_492272.faithfullyFlat_B
      OMA.P_mo_492272.naturalTopology_B
      OMA.P_mo_492272.huber_B
      OMA.P_mo_492272.hasTateUnit_B)
