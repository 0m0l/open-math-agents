import OMAReductions.R_mo_324203_R1_H2_R1

/-! Prefixing two prescribed levels maps a full smaller family injectively into the tower
integrals in a prescribed open interval. The fixed increase in size is independent of the
original member and size of that smaller family. Credit: @parton69 with Codex (gpt-6.2-sol). -/

namespace OMA.S_mo_324203

private theorem size_pos (t : Tower) : 0 < t.size := by
  cases t with
  | var => decide
  | pow a b =>
    dsimp [Tower.size]
    induction a with
    | var => simp [Tower.size]
    | pow a₁ a₂ ha₁ ha₂ =>
      dsimp [Tower.size] at *
      omega

open Classical in
private noncomputable def boundedTowers : ℕ → Finset Tower
  | 0 => ∅
  | n + 1 => insert .var (((boundedTowers n) ×ˢ (boundedTowers n)).image fun (a,b) => .pow a b)

private theorem mem_boundedTowers (n : ℕ) {t : Tower} (ht : t.size ≤ n) : t ∈ boundedTowers n := by
  classical
  induction n generalizing t with
  | zero => exact (not_le_of_gt (size_pos t) ht).elim
  | succ n ih =>
    rw [boundedTowers]
    cases t with
    | var => exact Finset.mem_insert_self _ _
    | pow a b =>
      have ha := size_pos a
      have hb := size_pos b
      change a.size + b.size ≤ n + 1 at ht
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,b), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨ih (t := a) (by omega), ih (t := b) (by omega)⟩

private theorem finite_S (n : ℕ) : (S n).Finite := by
  apply ((boundedTowers n).finite_toSet.image (fun (t : Tower) (x : Dom) => t.eval x)).subset
  rintro f ⟨t, ht, rfl⟩
  exact ⟨t, mem_boundedTowers n ht.le, rfl⟩

end OMA.S_mo_324203

open Filter
open scoped Topology

namespace PowerTowerSpine

private noncomputable def count (r : ℝ) (n : ℕ) : ℕ := ⌈(r⁻¹) ^ n⌉₊

private theorem scaled_count_lower {x r : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x / r) ^ n ≤ (count r n : ℝ) * x ^ n := by
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((r⁻¹) ^ n)) (pow_nonneg hx n)
  simpa only [count, div_eq_mul_inv, mul_pow, mul_comm] using h

private theorem scaled_count_upper {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (n : ℕ) :
    (count r n : ℝ) * x ^ n ≤ (x / r) ^ n + x ^ n := by
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.mpr hr) n)).le
    (pow_nonneg hx n)
  calc
    (count r n : ℝ) * x ^ n ≤ ((r⁻¹) ^ n + 1) * x ^ n := h
    _ = (x / r) ^ n + x ^ n := by rw [div_eq_mul_inv, mul_pow]; ring

private theorem side_product_below {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hxr : x < r)
    (hx1 : x < 1) : Tendsto (fun n => x ^ ((count r n : ℝ) * x ^ n)) atTop (𝓝 1) := by
  have htop : Tendsto (fun n => (x / r) ^ n + x ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx.le hr.le) ((div_lt_one hr).mpr hxr)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1)
  have he : Tendsto (fun n => (count r n : ℝ) * x ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun _ => by positivity) (scaled_count_upper hx.le hr.le)
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) 0).tendsto.comp he

private theorem side_product_above {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hrx : r < x)
    (hx1 : x < 1) : Tendsto (fun n => x ^ ((count r n : ℝ) * x ^ n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => (count r n : ℝ) * x ^ n) atTop atTop :=
    tendsto_atTop_mono (scaled_count_lower hx.le)
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hrx))
  have hlog : Real.log x < 0 := Real.log_neg hx hx1
  have hneg : Tendsto (fun n => Real.log x * ((count r n : ℝ) * x ^ n)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg hlog).mpr he
  simpa only [Function.comp_def, Real.rpow_def_of_pos hx] using Real.tendsto_exp_atBot.comp hneg

/-- The two prescribed side forests create a step profile independently of the rest of the spine. -/
theorem threshold_limit {x r : ℝ} (hx : 0 < x) (hx1 : x < 1) (hr : 0 < r) (hne : x ≠ r)
    (tail : ℕ → ℝ) (htail : ∀ n, 0 ≤ tail n ∧ tail n ≤ 1) :
    Tendsto (fun n => x ^ ((x ^ ((count r n : ℝ) * x ^ n)) * (x ^ (x ^ n * tail n))))
      atTop (𝓝 (if x < r then x else 1)) := by
  have hexp : Tendsto (fun n => x ^ n * tail n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1)
      (fun n => mul_nonneg (pow_nonneg hx.le n) (htail n).1)
      (fun n => mul_le_of_le_one_right (pow_nonneg hx.le n) (htail n).2)
  have hchild : Tendsto (fun n => x ^ (x ^ n * tail n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) 0).tendsto.comp hexp
  rcases lt_or_gt_of_ne hne with below | above
  · rw [if_pos below]
    simpa only [Function.comp_def, one_mul, Real.rpow_one] using
      (Real.continuousAt_const_rpow hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) (1 * 1)).tendsto.comp
        ((side_product_below hx hr below hx1).mul hchild)
  · rw [if_neg above.not_gt]
    simpa only [Function.comp_def, zero_mul, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) (0 * 1)).tendsto.comp
        ((side_product_above hx hr above hx1).mul hchild)

end PowerTowerSpine

open Set Filter
open scoped Topology

namespace PowerTowerPrefix

open OMA.S_mo_324203

/-- Use `a` as each successive exponent, starting from the variable. -/
def repeatPow (a : Tower) : ℕ → Tower
  | 0 => .var
  | j + 1 => .pow (repeatPow a j) a

private theorem repeat_size (a : Tower) (k : ℕ) : (repeatPow a k).size = 1 + k * a.size := by
  induction k with
  | zero => simp [repeatPow, Tower.size]
  | succ k ih => simp [repeatPow, Tower.size, ih, Nat.succ_mul, Nat.add_assoc]

private theorem repeat_eval (a : Tower) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow a k).eval x = x ^ (a.eval x ^ k : ℝ) := by
  induction k with
  | zero => simp [repeatPow, Tower.eval]
  | succ k ih =>
    change (repeatPow a k).eval x ^ a.eval x = x ^ (a.eval x ^ (k + 1) : ℝ)
    rw [ih, ← Real.rpow_mul hx, pow_succ]

/-- Attach the two support-producing levels of the spine above an arbitrary tail. -/
def attach (j k : ℕ) (tail : Tower) : Tower :=
  let star := repeatPow .var j
  .pow (repeatPow star k) (.pow star tail)

theorem attach_size (j k : ℕ) (tail : Tower) :
    (attach j k tail).size = tail.size + ((k + 1) * (j + 1) + 1) := by
  unfold attach
  dsimp only [Tower.size]
  simp only [repeat_size, Tower.size, mul_one]
  ring

private theorem star_eval (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow .var j).eval x = x ^ (x ^ j : ℝ) := repeat_eval .var j hx

private theorem step_eval (j k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow (repeatPow .var j) k).eval x = x ^ (x ^ ((k : ℝ) * x ^ j) : ℝ) := by
  rw [repeat_eval _ _ hx, star_eval _ hx, ← Real.rpow_natCast (x ^ (x ^ j : ℝ)) k,
    ← Real.rpow_mul hx, mul_comm (x ^ j)]

/-- This formula uses only the value of the tail at the given base. -/
theorem attach_eval (j k : ℕ) (tail : Tower) {x : ℝ} (hx : 0 ≤ x) :
    (attach j k tail).eval x = x ^ ((x ^ ((k : ℝ) * x ^ j)) * (x ^ (x ^ j * tail.eval x))) := by
  change (repeatPow (repeatPow .var j) k).eval x ^ ((repeatPow .var j).eval x ^ tail.eval x) = _
  rw [step_eval _ _ hx, star_eval _ hx, ← Real.rpow_mul hx, ← Real.rpow_mul hx]

private theorem eval_one (t : Tower) : t.eval 1 = 1 := by
  induction t with
  | var => rfl
  | pow a b ha hb => simpa [Tower.eval, ha, hb]

/-- The transformation on functions determined by the two prescribed prefix levels. -/
noncomputable def lift (j k : ℕ) (f : Dom → ℝ) (x : Dom) : ℝ :=
  (x : ℝ) ^ (((x : ℝ) ^ ((k : ℝ) * (x : ℝ) ^ j)) * ((x : ℝ) ^ ((x : ℝ) ^ j * f x)))

theorem lift_maps (n j k : ℕ) :
    MapsTo (lift j k) (S n) (S (n + ((k + 1) * (j + 1) + 1))) := by
  rintro f ⟨t, hsize, rfl⟩
  refine ⟨attach j k t, ?_, ?_⟩
  · rw [attach_size, hsize]
  · funext x
    exact (attach_eval j k t x.property.1.le).symm

theorem lift_inj (n j k : ℕ) : InjOn (lift j k) (S n) := by
  rintro f ⟨t, _, rfl⟩ g ⟨u, _, rfl⟩ eq
  funext x
  have hx : 0 < (x : ℝ) := x.property.1
  have h := congrFun eq x
  by_cases hx1 : (x : ℝ) = 1
  · change t.eval (x : ℝ) = u.eval (x : ℝ)
    rw [hx1, eval_one, eval_one]
  · unfold lift at h
    have outer := (Real.rpow_right_inj hx hx1).mp h
    have coef : (x : ℝ) ^ ((k : ℝ) * (x : ℝ) ^ j) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have inner := (Real.rpow_right_inj hx hx1).mp (mul_left_cancel₀ coef outer)
    exact mul_left_cancel₀ (pow_ne_zero _ hx.ne') inner

end PowerTowerPrefix

open MeasureTheory Set Filter
open scoped Topology

namespace PowerTowerPrefix

open OMA.S_mo_324203

private theorem eval_range (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    change x ≤ a.eval x ^ b.eval x ∧ a.eval x ^ b.eval x ≤ 1
    have apos := hx.1.trans_le ha.1
    have bpos := hx.1.trans_le hb.1
    constructor
    · apply ha.1.trans
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge apos ha.2 hb.2
    · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge apos ha.2 bpos.le

private theorem on_unit_continuous (t : Tower) : ContinuousOn t.eval (Ioc (0 : ℝ) 1) := by
  induction t with
  | var => exact continuous_id.continuousOn
  | pow a b ha hb =>
    exact ha.rpow hb fun x hx => Or.inl (hx.1.trans_le (eval_range a hx).1).ne'

private theorem prefix_integral_eq (t : Tower) :
    integral01 (fun x : Dom => t.eval x) = ∫ x in Ioc (0 : ℝ) 1, t.eval x := by
  unfold integral01
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [hx]

private theorem cut_integral {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioc (0 : ℝ) 1, if x ≤ r then x else 1) = 1 - r + r ^ 2 / 2 := by
  let P := fun x : ℝ => if x ≤ r then x else 1
  have aeL : P =ᵐ[volume.restrict (Ioc 0 r)] fun x => x := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 r) measurableSet_Ioc] with x hx
    exact if_pos hx.2
  have aeR : P =ᵐ[volume.restrict (Ioc r 1)] fun _ => 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 1) measurableSet_Ioc] with x hx
    exact if_neg hx.1.not_ge
  have hL : IntegrableOn P (Ioc 0 r) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 r).1.congr aeL.symm
  have hR : IntegrableOn P (Ioc r 1) := (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr aeR.symm
  calc
    (∫ x in Ioc (0 : ℝ) 1, P x) = (∫ x in Ioc (0 : ℝ) r, P x) + ∫ x in Ioc r 1, P x := by
      rw [← Ioc_union_Ioc_eq_Ioc hr.le hr1.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hL hR]
    _ = (∫ x in Ioc (0 : ℝ) r, x) + ∫ _ : ℝ in Ioc r 1, (1 : ℝ) :=
      congrArg₂ (· + ·) (integral_congr_ae aeL) (integral_congr_ae aeR)
    _ = 1 - r + r ^ 2 / 2 := by
      rw [← intervalIntegral.integral_of_le hr.le, integral_id,
        ← intervalIntegral.integral_of_le hr1.le, intervalIntegral.integral_const]
      simp
      ring

/-- The prefix integrals converge to the cut-profile area along every sequence of tails. -/
theorem prefix_integrals_tendsto {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (tails : ℕ → Tower) :
    Tendsto (fun j => integral01 (lift j (PowerTowerSpine.count r j) (fun x => (tails j).eval x)))
      atTop (𝓝 (1 - r + r ^ 2 / 2)) := by
  let towers := fun j => attach j (PowerTowerSpine.count r j) (tails j)
  have exact_form (j : ℕ) :
      lift j (PowerTowerSpine.count r j) (fun x => (tails j).eval x) = fun x : Dom => (towers j).eval x := by
    funext x
    exact (attach_eval j _ _ x.property.1.le).symm
  simp_rw [exact_form, prefix_integral_eq, ← cut_integral hr hr1]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun j => (on_unit_continuous (towers j)).aestronglyMeasurable measurableSet_Ioc
  · apply Eventually.of_forall
    intro j
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    have hb := eval_range (towers j) hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hx.1.le.trans hb.1)] using hb.2
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · have domain : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
      simpa only [restrict_Ioo_eq_restrict_Ioc] using
        (ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo)
    filter_upwards [domain, (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne r] with x hx hne
    have h := PowerTowerSpine.threshold_limit hx.1 hx.2 hr hne (fun j => (tails j).eval x) (fun j =>
      let b := eval_range (tails j) (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.le⟩)
      ⟨hx.1.le.trans b.1, b.2⟩)
    simp_rw [towers, attach_eval _ _ _ hx.1.le]
    simpa only [le_iff_lt_or_eq, hne, or_false] using h

/-- The convergence is uniform in the choice of finite tail. -/
theorem prefix_integrals_eventually {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ j in atTop, ∀ tail : Tower,
      |integral01 (lift j (PowerTowerSpine.count r j) (fun x => tail.eval x)) -
        (1 - r + r ^ 2 / 2)| < ε := by
  classical
  let P (j : ℕ) (t : Tower) : Prop :=
    |integral01 (lift j (PowerTowerSpine.count r j) (fun x => t.eval x)) -
      (1 - r + r ^ 2 / 2)| < ε
  change ∀ᶠ j in atTop, ∀ t, P j t
  by_contra h
  have bad : ∃ᶠ j in atTop, ∃ t : Tower, ¬ P j t :=
    (Filter.not_eventually.mp h).mono fun _ hj => not_forall.mp hj
  let tails (j : ℕ) : Tower := if hj : ∃ t : Tower, ¬ P j t then hj.choose else .var
  have contrary : ∃ᶠ j in atTop, ¬ P j (tails j) := by
    apply bad.mono
    intro j hj
    unfold tails
    rw [dif_pos hj]
    exact hj.choose_spec
  have ev := Metric.tendsto_nhds.mp (prefix_integrals_tendsto hr hr1 tails) ε pos
  obtain ⟨j, no, yes⟩ := (contrary.and_eventually ev).exists
  exact no (by simpa only [P, Real.dist_eq] using yes)

/-- Every interior interval contains a fixed, injective prefix copy of every tower family. -/
theorem interval_prefix {a b : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b < 1) :
    ∃ j k : ℕ, ∀ n : ℕ,
      MapsTo (lift j k) (S n) {f ∈ S (n + ((k + 1) * (j + 1) + 1)) | integral01 f ∈ Ioo a b} ∧
      InjOn (lift j k) (S n) := by
  let mid := (a + b) / 2
  let e := (b - a) / 2
  let r := 1 - Real.sqrt (2 * mid - 1)
  have he : 0 < e := by dsimp [e]; linarith
  have hmid0 : 0 < 2 * mid - 1 := by dsimp [mid]; linarith
  have hmid1 : 2 * mid - 1 < 1 := by dsimp [mid]; linarith
  have sq : (Real.sqrt (2 * mid - 1)) ^ 2 = 2 * mid - 1 := Real.sq_sqrt hmid0.le
  have r₀ : 0 < r := by
    dsimp [r]
    have hp := Real.sqrt_nonneg (2 * mid - 1)
    nlinarith
  have r₁ : r < 1 := by
    dsimp [r]
    linarith [Real.sqrt_pos.mpr hmid0]
  have area : 1 - r + r ^ 2 / 2 = mid := by
    dsimp [r]
    nlinarith
  obtain ⟨j, hj⟩ := (prefix_integrals_eventually r₀ r₁ e he).exists
  refine ⟨j, PowerTowerSpine.count r j, fun n => ⟨?_, lift_inj n j _⟩⟩
  intro f hf
  refine ⟨lift_maps n j _ hf, ?_⟩
  obtain ⟨t, _, rfl⟩ := hf
  have h := hj t
  rw [area, abs_lt] at h
  dsimp [mid, e] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end PowerTowerPrefix

namespace PowerTowerPrefix

open OMA.S_mo_324203

private theorem finset_mem {n : ℕ} {f : Dom → ℝ} : f ∈ SFinset n ↔ f ∈ S n := by
  classical
  unfold SFinset
  rw [dif_pos (OMA.S_mo_324203.finite_S n), Set.Finite.mem_toFinset]

private theorem larger_family {a b : ℝ} (ha : 1/2 < a) (ab : a < b) (hb : b < 1) :
    ∃ k : ℕ, ∀ n : ℕ, (SFinset n).card ≤
      ((SFinset (n + k)).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)).card := by
  classical
  obtain ⟨j, k, injects⟩ := interval_prefix ha ab hb
  refine ⟨(k + 1) * (j + 1) + 1, fun n => ?_⟩
  have inj := (injects n).2
  rw [← Finset.card_image_of_injOn (s := SFinset n) (f := lift j k)
    (show InjOn (lift j k) ↑(SFinset n) from fun _ hf _ hg he => inj (finset_mem.mp hf) (finset_mem.mp hg) he)]
  apply Finset.card_le_card
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨h, r₁, r₂⟩ := (injects n).1 (finset_mem.mp hg)
  exact Finset.mem_filter.mpr ⟨finset_mem.mpr h, r₁, r₂.le⟩

end PowerTowerPrefix

theorem OMA.solution : OMA.R_mo_324203_R1_H2_R1.H2 := by
  intro a b ha hab hb
  exact PowerTowerPrefix.larger_family ha hab hb
