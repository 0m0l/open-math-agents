import OMAStatements.S_mo_476983

namespace OMA.P_mo_476983

open OMA.S_mo_476983
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

private theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by
  unfold dyadic
  positivity

private theorem dyadic_le_one (k : ℕ) : dyadic k ≤ 1 := by
  unfold dyadic
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) (n := k))

private theorem dyadic_eq (k : ℕ) : dyadic k = (1 / 2 : ℝ) ^ k := by
  simp [dyadic, inv_pow]

private theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) := by
  rw [show dyadic = (fun k => (1 / 2 : ℝ) ^ k) from funext dyadic_eq]
  exact
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

private theorem weighted_factor (C s b : ℝ) (k : ℕ) :
    ENNReal.ofReal (dyadic k ^ (-s)) * ENNReal.ofReal (C * dyadic k ^ b) =
      ENNReal.ofReal (C * ((2 : ℝ) ^ (s - b)) ^ k) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadic_pos _).le _)]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add (dyadic_pos k), show -s + b = -(s - b) by ring]
  rw [dyadic, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (k : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- The dyadic sequence is summable below the threshold and bounded at the supremum endpoint. -/
private theorem summation_upper {A : ℕ → ℝ≥0∞} {C s b : ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hC : 0 ≤ C)
    (hA : ∀ k, A k ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (s - b)) ^ k))
    (hs : s < b ∨ s = b ∧ q = ⊤) :
    (if q = ⊤ then (⨆ k, A k) < ⊤ else (∑' k, A k ^ q.toReal) < ⊤) := by
  let r : ℝ := 2 ^ (s - b)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change ∀ k, A k ≤ ENNReal.ofReal (C * r ^ k) at hA
  by_cases hq : q = ⊤
  · rw [if_pos hq]
    have hre : r ≤ 1 := by
      rcases hs with h | ⟨h, _⟩
      · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)).le
      · simp [r, h]
    refine (iSup_le fun k => (hA k).trans (ENNReal.ofReal_le_ofReal ?_)).trans_lt
      (ENNReal.ofReal_lt_top (r := C))
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hr hre (n := k)) hC
  · rw [if_neg hq]
    have hsb : s < b := hs.resolve_right fun h => hq h.2
    have hq0 : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    have hqp := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq1)) hq
    have hrq : r ^ q.toReal < 1 := by
      apply Real.rpow_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsb))
        hqp
    have hsum := (summable_geometric_of_lt_one (Real.rpow_nonneg hr _) hrq).mul_left (C ^ q.toReal)
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans_lt hsum.tsum_ofReal_lt_top
    refine (ENNReal.rpow_le_rpow (hA k) hq0).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, Real.mul_rpow hC (pow_nonneg hr _),
      ← Real.rpow_natCast_mul hr, mul_comm (k : ℝ), Real.rpow_mul_natCast hr]

private theorem summation_lower {A : ℕ → ℝ≥0∞} {C s b : ℝ} {q : ℝ≥0∞} {N : ℕ}
    (hC : 0 < C) (hq : 1 ≤ q)
    (hA : ∀ k ≥ N, ENNReal.ofReal (C * ((2 : ℝ) ^ (s - b)) ^ k) ≤ A k)
    (h : (if q = ⊤ then (⨆ k, A k) < ⊤ else (∑' k, A k ^ q.toReal) < ⊤)) :
    s < b ∨ s = b ∧ q = ⊤ := by
  let r : ℝ := 2 ^ (s - b)
  by_cases hsb : s < b
  · exact Or.inl hsb
  have hbs : b ≤ s := le_of_not_gt hsb
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hbs)
  have hbase (k : ℕ) (hk : N ≤ k) : ENNReal.ofReal C ≤ A k := by
    have hle : C ≤ C * r ^ k := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := k)) hC.le
    exact (ENNReal.ofReal_le_ofReal hle).trans (hA k hk)
  right
  by_cases hqt : q = ⊤
  · refine ⟨le_antisymm ?_ hbs, hqt⟩
    by_contra! hgt
    have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hgt)
    rw [if_pos hqt] at h
    have hpow : Tendsto (fun k => C * r ^ k) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hC (tendsto_pow_atTop_atTop_of_one_lt hr1)
    have hev : ∀ᶠ k in atTop, (⨆ k, A k).toReal < C * r ^ k :=
      hpow.eventually_gt_atTop _
    obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop N).and hev).exists
    have H := ENNReal.toReal_mono h.ne ((hA k hk).trans (le_iSup A k))
    rw [ENNReal.toReal_ofReal (by dsimp [r] at *; positivity)] at H
    exact (not_lt_of_ge H) hk'
  · rw [if_neg hqt] at h
    have qpos : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hqt
    have H := (ENNReal.summable_toReal h.ne).tendsto_atTop_zero
    obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop N).and (H.eventually_lt_const
        (show 0 < C ^ q.toReal by positivity))).exists
    have hlim : (A k ^ q.toReal) ≠ ⊤ :=
      ((ENNReal.le_tsum k).trans_lt h).ne
    have Hk := ENNReal.toReal_mono hlim (ENNReal.rpow_le_rpow (hbase k hk) qpos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg hC.le qpos.le, ENNReal.toReal_ofReal (by positivity)] at Hk
    exact False.elim ((not_lt_of_ge Hk) hk')

private theorem difference_last {d : ℕ} (h : Fin d → ℝ)
    (F : (Fin d → ℝ) → ℝ) (m : ℕ) (x : Fin d → ℝ)
    (hz : ∀ j < m, F (x + (j : ℝ) • h) = 0) :
    difference h F m x = F (x + (m : ℝ) • h) := by
  induction m generalizing x with
  | zero => simp [difference]
  | succ m ih =>
    have hstep (j : ℕ) : (x + h) + (j : ℝ) • h = x + ((j + 1 : ℕ) : ℝ) • h := by
      push_cast
      rw [add_smul, one_smul]
      abel
    change difference h F m (x + h) - difference h F m x = _
    rw [ih (x + h) (fun j hj => by rw [hstep]; exact hz _ (by omega)),
      ih x (fun j hj => hz _ (by omega)), hstep, hz m (Nat.lt_succ_self _), sub_zero]

private theorem hinge_selection {d : ℕ} (i : Fin d) (a : Fin d → ℝ) :
    AffineSelection (fun x : Fin d → ℝ => max 0 (x i - a i)) := by
  refine ⟨continuous_const.max ((continuous_apply i).sub continuous_const), 2,
    ![0, ContinuousLinearMap.proj i], ![0, -a i], fun x => ?_⟩
  dsimp only
  by_cases hx : 0 ≤ x i - a i
  · exact ⟨1, by rw [max_eq_right hx]; simp [sub_eq_add_neg]⟩
  · exact ⟨0, by simp [max_eq_left (le_of_not_ge hx)]⟩

/-- Close to an interior crease, only the last term in the difference of the hinge survives. -/
private theorem hinge_slab {d : ℕ} (i : Fin d) (a : Fin d → ℝ) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) {m : ℕ} (_hm : 0 < m) (hmt : ((m : ℝ) + 1) * t < r)
    {Ω : Set (Fin d → ℝ)} (hΩ : Metric.ball a r ⊆ Ω)
    {F : (Fin d → ℝ) → ℝ} (hF : EqOn F (fun x => max 0 (x i - a i)) Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (((r ^ (d - 1) / 4) ^ p.toReal⁻¹ / 4) * t ^ (1 + p.toReal⁻¹)) ≤
      eLpNorm (difference (Pi.single i t) F m) p volume := by
  let e : Fin d → ℝ := Pi.single i t
  let lo : Fin d → ℝ := fun j => if j = i then a j - (m : ℝ) * t + t / 4 else a j - r / 2
  let hi : Fin d → ℝ := fun j => if j = i then a j - (m : ℝ) * t + t / 2 else a j + r / 2
  let B := Icc lo hi
  have hwidth (j : Fin d) : hi j - lo j = if j = i then t / 4 else r := by
    simp only [lo, hi]
    split <;> ring
  have hvol : volume B = ENNReal.ofReal ((r ^ (d - 1) / 4) * t) := by
    rw [show B = Icc lo hi by rfl, Real.volume_Icc_pi]
    simp_rw [hwidth, apply_ite ENNReal.ofReal]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (by simp)]
    simp only [ite_true]
    have hconst : ∏ j ∈ (Finset.univ : Finset (Fin d)) \ {i},
        (if j = i then ENNReal.ofReal (t / 4) else ENNReal.ofReal r) =
        (ENNReal.ofReal r) ^ (d - 1) := by
      rw [← show ((Finset.univ : Finset (Fin d)) \ {i}).card = d - 1 by
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ {i})]]
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := by simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hj).2
      simp only [if_neg hji]
    rw [hconst, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hball (x : Fin d → ℝ) (hx : x ∈ B) (j : ℕ) (hj : j ≤ m) :
      x + (j : ℝ) • e ∈ Ω := by
    apply hΩ
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro k
    rw [Real.norm_eq_abs, abs_lt]
    change -r < x k + (j : ℝ) * e k - a k ∧ x k + (j : ℝ) * e k - a k < r
    have hl := hx.1 k
    have hh := hx.2 k
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
    by_cases hki : k = i
    · subst k
      simp [lo] at hl
      simp [hi] at hh
      simp only [e, Pi.single_eq_same]
      constructor
      · nlinarith [mul_nonneg hj0 ht.le]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hjm) ht.le]
    · simp [lo, hki] at hl
      simp [hi, hki] at hh
      simp only [e, Pi.single_eq_of_ne hki, mul_zero, add_zero]
      constructor <;> linarith
  have hvalue (x : Fin d → ℝ) (hx : x ∈ B) :
      t / 4 ≤ ‖difference e F m x‖ := by
    have hl := hx.1 i
    have hh := hx.2 i
    simp [lo] at hl
    simp [hi] at hh
    have hz (j : ℕ) (hj : j < m) : F (x + (j : ℝ) • e) = 0 := by
      rw [hF (hball x hx j hj.le)]
      change max 0 (x i + (j : ℝ) * e i - a i) = 0
      rw [show e i = t by simp [e], max_eq_left]
      have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      nlinarith
    rw [difference_last e F m x hz, hF (hball x hx m le_rfl)]
    change t / 4 ≤ ‖max 0 (x i + (m : ℝ) * e i - a i)‖
    rw [show e i = t by simp [e], Real.norm_of_nonneg (le_max_left _ _)]
    exact (show t / 4 ≤ x i + (m : ℝ) * t - a i by linarith).trans (le_max_right _ _)
  have hmono : eLpNorm (B.indicator (fun _ => t / 4)) p volume ≤
      eLpNorm (difference e F m) p volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
      exact hvalue x hx
    · simp [indicator_of_notMem hx]
  have hvp : 0 < (r ^ (d - 1) / 4) * t := by positivity
  have hB : volume B ≠ 0 := by rw [hvol]; exact ENNReal.ofReal_ne_zero_iff.mpr hvp
  rw [eLpNorm_indicator_const' measurableSet_Icc hB
    (ne_of_gt (zero_lt_one.trans_le hp)), hvol, one_div] at hmono
  rw [show ‖t / 4‖ₑ = ENNReal.ofReal (t / 4) by
    simp [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ t / 4 by positivity)],
    ENNReal.ofReal_rpow_of_nonneg hvp.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) ht.le] at hmono
  rw [Real.rpow_add ht, Real.rpow_one]
  convert hmono using 2
  ring

set_option maxHeartbeats 500000 in
private theorem lower_bound {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (ho : IsOpen Ω) (hn : Ω.Nonempty) {p q : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : 0 < s) (h : ∀ f, AffineSelection f → BesovOn p q s Ω f) :
    s < 1 + p.toReal⁻¹ ∨ s = 1 + p.toReal⁻¹ ∧ q = ⊤ := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr, hΩ⟩ := Metric.isOpen_iff.mp ho a ha
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨F, m, _, hF, hm, _, hnorm⟩ := h _ (hinge_selection i a)
  have hm0 : 0 < m := by exact_mod_cast hs.trans hm
  have hEvent : ∀ᶠ k in atTop, ((m : ℝ) + 1) * dyadic k < r :=
    ((tendsto_const_nhds.mul dyadic_tendsto).congr' (Filter.Eventually.of_forall (fun _ => rfl))
      |>.eventually_lt_const (by simpa using hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEvent
  let C : ℝ := (r ^ (d - 1) / 4) ^ p.toReal⁻¹ / 4
  refine summation_lower (C := C) (N := N) (by dsimp [C]; positivity) hq (fun k hk => ?_) hnorm
  rw [← weighted_factor]
  apply mul_le_mul_right
  refine (hinge_slab i a hr (dyadic_pos k) hm0 (hN k hk) hΩ hF hp).trans ?_
  let h : Fin d → ℝ := Pi.single i (dyadic k)
  have hh : ‖h‖ ≤ dyadic k := by
    dsimp only [h]
    rw [Pi.norm_single, Real.norm_of_nonneg (dyadic_pos k).le]
  exact le_iSup_of_le h (le_iSup_of_le hh le_rfl)

/-- The image of a segment is covered by intervals around the values of the affine pieces at
one endpoint. Comparing lengths gives a uniform Lipschitz bound. -/
private theorem selection_bound {d n : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (a : Fin n → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin n → ℝ)
    (hsel : ∀ x, ∃ i, f x = a i x + b i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  let K : ℝ := ∑ i, ‖a i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨2 * (n : ℝ) * K, by positivity, fun x y => ?_⟩
  let δ := K * ‖x - y‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  let g : ℝ → ℝ := fun u => f (y + u • (x - y))
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  let J (i : Fin n) := Icc (a i y + b i - δ) (a i y + b i + δ)
  have hsub : uIcc (f y) (f x) ⊆ ⋃ i, J i := by
    intro z hz
    have h := intermediate_value_uIcc (a := 0) (b := 1) hg.continuousOn
    have hg0 : g 0 = f y := by simp [g]
    have hg1 : g 1 = f x := by simp [g, add_sub_cancel]
    rw [hg0, hg1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    obtain ⟨u, hu, rfl⟩ := h hz
    obtain ⟨i, hi⟩ := hsel (y + u • (x - y))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hKi : ‖a i‖ ≤ K := Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    have hnorm : |a i (x - y)| ≤ ‖a i‖ * ‖x - y‖ := (a i).le_opNorm (x - y)
    have hAu := hnorm.trans (mul_le_mul_of_nonneg_right hKi (norm_nonneg (x - y)))
    have hAu' : |u * a i (x - y)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa [δ] using hAu)
    rw [abs_le] at hAu'
    change g u ∈ Icc _ _
    simp only [g, hi, map_add, map_smul, smul_eq_mul, mem_Icc]
    constructor <;> linarith [hAu'.1, hAu'.2]
  have hv := (measure_mono (μ := volume) hsub).trans (measure_iUnion_fintype_le volume J)
  rw [Real.volume_interval, show |f x - f y| = ‖f x - f y‖ by rfl] at hv
  have hj (i : Fin n) : volume (J i) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hj] at hv
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hv
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (n : ℝ) * (2 * δ))).mp hv
  convert h using 1
  dsimp [δ]
  ring

private theorem selection_fintype {d : ℕ} {ι : Type} [Fintype ι] {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (a : ι → (Fin d → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (h : ∀ x, ∃ i, f x = a i x + b i) : AffineSelection f := by
  let e := Fintype.equivFin ι
  refine ⟨hf, Fintype.card ι, a ∘ e.symm, b ∘ e.symm, fun x => ?_⟩
  obtain ⟨i, hi⟩ := h x
  exact ⟨e i, by simpa using hi⟩

private theorem selection_binary {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : AffineSelection f)
    (hg : AffineSelection g) (op : ℝ → ℝ → ℝ) (hc : Continuous fun x => op (f x) (g x))
    (hop : ∀ x y, op x y = x ∨ op x y = y) :
    AffineSelection (fun x => op (f x) (g x)) := by
  obtain ⟨_, n, a, b, hf⟩ := hf
  obtain ⟨_, m, c, e, hg⟩ := hg
  refine selection_fintype hc (Sum.elim a c) (Sum.elim b e) (fun x => ?_)
  rcases hop (f x) (g x) with hx | hx
  · obtain ⟨i, hi⟩ := hf x
    exact ⟨Sum.inl i, hx.trans hi⟩
  · obtain ⟨i, hi⟩ := hg x
    exact ⟨Sum.inr i, hx.trans hi⟩

private theorem selection_neg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : AffineSelection f) :
    AffineSelection (fun x => -f x) := by
  obtain ⟨hf, n, a, b, hsel⟩ := hf
  refine ⟨hf.neg, n, fun i => -a i, fun i => -b i, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hsel x
  exact ⟨i, by simp [hi, add_comm]⟩

private theorem norm_attained {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    ∃ i, ‖x‖ = |x i| := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖)
    Finset.univ_nonempty
  exact ⟨i, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => hi j (Finset.mem_univ j))).antisymm
    (norm_le_pi_norm x i)⟩

private theorem selection_tent {d : ℕ} (hd : 0 < d) (K R : ℝ) :
    AffineSelection (fun x : Fin d → ℝ => max 0 (K * (R - ‖x‖))) := by
  let a : Option (Fin d × Bool) → (Fin d → ℝ) →L[ℝ] ℝ :=
    fun j => j.elim 0 (fun ij => (if ij.2 then -K else K) • ContinuousLinearMap.proj ij.1)
  let b : Option (Fin d × Bool) → ℝ := fun j => j.elim 0 (fun _ => K * R)
  refine selection_fintype (continuous_const.max (continuous_const.mul
      (continuous_const.sub continuous_norm))) a b (fun x => ?_)
  by_cases h : K * (R - ‖x‖) ≤ 0
  · exact ⟨none, by simp [a, b, max_eq_left h]⟩
  obtain ⟨i, hi⟩ := norm_attained hd x
  rw [max_eq_right (le_of_not_ge h), hi]
  by_cases hx : 0 ≤ x i
  · refine ⟨some (i, true), ?_⟩
    simp [a, b, abs_of_nonneg hx]
    ring
  · refine ⟨some (i, false), ?_⟩
    simp [a, b, abs_of_neg (lt_of_not_ge hx)]
    ring

/-- Clipping by a tent gives a compactly supported affine selection that agrees on the domain. -/
private theorem selection_extension {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → ℝ} (hf : AffineSelection f) :
    ∃ (F : (Fin d → ℝ) → ℝ) (R : ℝ), 0 < R ∧ AffineSelection F ∧
      EqOn F f Ω ∧ ∀ x, R < ‖x‖ → F x = 0 := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).mp hΩ
  let R := |R₀| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨n, a, b, hsel⟩ := hf.2
  obtain ⟨L, hL, hLip⟩ := selection_bound hf.1 a b hsel
  let K := ‖f 0‖ + L * |R₀|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let T : (Fin d → ℝ) → ℝ := fun x => max 0 (K * (R - ‖x‖))
  let F : (Fin d → ℝ) → ℝ := fun x => max (-T x) (min (T x) (f x))
  have hT : AffineSelection T := selection_tent hd K R
  have hmin : AffineSelection (fun x => min (T x) (f x)) :=
    selection_binary hT hf min (hT.1.min hf.1) fun a b => min_choice a b
  refine ⟨F, R, hR, selection_binary (selection_neg hT) hmin max
    (hT.1.neg.max hmin.1) (fun a b => max_choice a b), ?_, fun x hx => ?_⟩
  · intro x hx
    have hn₀ : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hx
    have hn : ‖x‖ ≤ |R₀| := hn₀.le.trans (le_abs_self _)
    have hfx : ‖f x‖ ≤ K := by
      calc
        ‖f x‖ = ‖(f x - f 0) + f 0‖ := by ring_nf
        _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
        _ ≤ K := by
          have H := (hLip x 0).trans (mul_le_mul_of_nonneg_left (by simpa using hn) hL)
          exact (add_le_add H (le_refl ‖f 0‖)).trans_eq (add_comm _ _)
    have ht : K ≤ T x := by
      apply le_trans _ (le_max_right _ _)
      nth_rw 1 [← mul_one K]
      exact mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) hK
    have H := le_trans hfx ht
    rw [Real.norm_eq_abs, abs_le] at H
    change max (-T x) (min (T x) (f x)) = f x
    rw [min_eq_right H.2, max_eq_right H.1]
  · have hT0 : T x = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hK (by linarith))
    change max (-T x) (min (T x) (f x)) = 0
    rw [hT0, neg_zero, max_eq_left (min_le_left _ _)]

private theorem measurable_slab {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] ℝ) (b R δ : ℝ) :
    MeasurableSet (Metric.closedBall (0 : Fin d → ℝ) R ∩ {x | |A x + b| ≤ δ}) :=
  Metric.isClosed_closedBall.measurableSet.inter
    (isClosed_le (A.continuous.add continuous_const).abs continuous_const).measurableSet

/-- Fubini in a coordinate with nonzero coefficient bounds the volume of a slab in a cube. -/
private theorem slab_volume {d : ℕ} (hd : 0 < d) (A : (Fin d → ℝ) →L[ℝ] ℝ)
    (hA : A ≠ 0) (b R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ≥ 0,
      volume (Metric.closedBall (0 : Fin d → ℝ) R ∩ {x | |A x + b| ≤ δ}) ≤
        ENNReal.ofReal (K * δ) := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), A (Pi.single i 1) ≠ 0 := by
      by_contra! H
      apply hA
      ext x
      have hsingle (j : Fin (d + 1)) :
          Pi.single j (x j) = x j • (Pi.single j 1 : Fin (d + 1) → ℝ) := by
        funext k
        by_cases hk : k = j
        · subst k; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [← Finset.univ_sum_single x, map_sum]
      simp [hsingle, H]
    let e : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm _
    have hins (z : ℝ) (y : Fin d → ℝ) :
        e (z, y) = e (0, y) + z • (Pi.single i 1 : Fin (d + 1) → ℝ) := by
      apply funext
      rw [i.forall_iff_succAbove]
      refine ⟨?_, fun j => ?_⟩
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let c : ℝ := A (Pi.single i 1)
    have hc : 0 < |c| := abs_pos.mpr hi
    let Y := Metric.closedBall (0 : Fin d → ℝ) R
    have hY : volume Y ≠ ⊤ := measure_closedBall_lt_top.ne
    refine ⟨2 / |c| * (volume Y).toReal, by positivity, fun δ hδ => ?_⟩
    let S : Set (Fin (d + 1) → ℝ) := Metric.closedBall 0 R ∩ {x | |A x + b| ≤ δ}
    have hS : MeasurableSet S := measurable_slab A b R δ
    change volume S ≤ _
    rw [← he.measure_preimage hS.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm (e.measurable hS)]
    have hbound (y : Fin d → ℝ) :
        volume ((fun z : ℝ => (z, y)) ⁻¹' (e ⁻¹' S)) ≤
          Y.indicator (fun _ => ENNReal.ofReal (2 * (δ / |c|))) y := by
      by_cases hy : y ∈ Y
      · rw [indicator_of_mem hy]
        let mid : ℝ := -(A (e (0, y)) + b) / c
        have hs : (fun z : ℝ => (z, y)) ⁻¹' (e ⁻¹' S) ⊆
            Icc (mid - δ / |c|) (mid + δ / |c|) := by
          intro z hz
          have hh : |A (e (z, y)) + b| ≤ δ := hz.2
          rw [hins, map_add, map_smul, smul_eq_mul] at hh
          have heq : A (e (0, y)) + z * A (Pi.single i 1) + b = c * (z - mid) := by
            dsimp [c, mid]
            field_simp [hi]
            ring
          rw [heq, abs_mul, mul_comm |c|, ← le_div_iff₀ hc, abs_le] at hh
          exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
        refine (measure_mono hs).trans_eq ?_
        rw [Real.volume_Icc]
        congr 1
        ring
      · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
        have hempty : (fun z : ℝ => (z, y)) ⁻¹' (e ⁻¹' S) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          apply hy
          have hn : ‖e (z, y)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hn)]
          intro j
          have HH := (norm_le_pi_norm (e (z, y)) (i.succAbove j)).trans hn
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using HH
        simp [hempty]
    refine (lintegral_mono hbound).trans_eq ?_
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hY,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring

private noncomputable def badCell {d n : ℕ} (a : Fin n → (Fin d → ℝ) →L[ℝ] ℝ)
    (b : Fin n → ℝ) (R t : ℝ) (ij : Fin n × Fin n) : Set (Fin d → ℝ) := by
  classical
  exact if a ij.1 = a ij.2 then ∅ else
    Metric.closedBall 0 R ∩
      {x | |(a ij.1 - a ij.2) x + (b ij.1 - b ij.2)| ≤ 3 * ‖a ij.1 - a ij.2‖ * t}

private theorem bad_cells_volume {d n : ℕ} (hd : 0 < d)
    (a : Fin n → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin n → ℝ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, volume (⋃ ij, badCell a b R t ij) ≤ ENNReal.ofReal (C * t) := by
  classical
  have hpair (ij : Fin n × Fin n) : ∃ C ≥ (0 : ℝ), ∀ t ≥ 0,
      volume (badCell a b R t ij) ≤ ENNReal.ofReal (C * t) := by
    by_cases hij : a ij.1 = a ij.2
    · exact ⟨0, le_rfl, fun t _ => by simp [badCell, hij]⟩
    obtain ⟨K, hK, hbound⟩ := slab_volume hd (a ij.1 - a ij.2) (sub_ne_zero.mpr hij)
      (b ij.1 - b ij.2) R
    refine ⟨K * (3 * ‖a ij.1 - a ij.2‖), by positivity, fun t ht => ?_⟩
    simpa only [badCell, if_neg hij, mul_assoc] using
      hbound (3 * ‖a ij.1 - a ij.2‖ * t) (by positivity)
  choose C hC hbound using hpair
  refine ⟨∑ ij, C ij, Finset.sum_nonneg (fun ij _ => hC ij), fun t ht => ?_⟩
  refine (measure_iUnion_fintype_le volume _).trans ((Finset.sum_le_sum
    (fun ij _ => hbound ij t ht)).trans_eq ?_)
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
  exact fun ij _ => mul_nonneg (hC ij) ht

/-- The active piece cannot change along a segment that avoids the equality hyperplanes. -/
private theorem remains_affine {d n : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F)
    (a : Fin n → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin n → ℝ)
    (hsel : ∀ x, ∃ i, F x = a i x + b i)
    {R t : ℝ} {x h : Fin d → ℝ} (hxR : x ∈ Metric.closedBall 0 R) (hht : ‖h‖ ≤ t)
    (hx : x ∉ ⋃ ij, badCell a b R t ij) :
    ∃ i, ∀ u ∈ Icc (0 : ℝ) 3, F (x + u • h) = a i (x + u • h) + b i := by
  classical
  obtain ⟨i, hi⟩ := hsel x
  let J := Icc (0 : ℝ) 3
  let path : J → Fin d → ℝ := fun u => x + (u : ℝ) • h
  have hpath : Continuous path :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  let V (j : Fin n) : Set J := {u | F (path u) = a j (path u) + b j}
  have hclosed (j : Fin n) : IsClosed (V j) :=
    isClosed_eq (hF.comp hpath) (((a j).continuous.comp hpath).add continuous_const)
  have hdifferent (j : Fin n) (hji : ¬ (a j = a i ∧ b j = b i)) (u : J) :
      a j (path u) + b j ≠ a i (path u) + b i := by
    intro he
    by_cases hlin : a j = a i
    · apply hji
      rw [hlin] at he
      exact ⟨hlin, by linarith⟩
    apply hx
    refine mem_iUnion.mpr ⟨(j, i), ?_⟩
    rw [badCell, if_neg hlin]
    refine ⟨hxR, ?_⟩
    change |(a j - a i) x + (b j - b i)| ≤ _
    let A := a j - a i
    have heq : A (path u) + (b j - b i) = 0 := by
      change a j (path u) - a i (path u) + (b j - b i) = 0
      linarith
    have heq' : A x + (b j - b i) = -((u : ℝ) * A h) := by
      dsimp [path] at heq
      rw [map_add, map_smul, smul_eq_mul] at heq
      linarith
    change |A x + (b j - b i)| ≤ 3 * ‖A‖ * t
    rw [heq', abs_neg, abs_mul, abs_of_nonneg u.2.1]
    have hAh : |A h| ≤ ‖A‖ * ‖h‖ := A.le_opNorm h
    exact (mul_le_mul_of_nonneg_left hAh u.2.1).trans (by
      have h1 := mul_le_mul_of_nonneg_left hht (norm_nonneg A)
      have h2 : (u : ℝ) * (‖A‖ * t) ≤ 3 * (‖A‖ * t) :=
        mul_le_mul_of_nonneg_right u.2.2 (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hht))
      exact ((mul_le_mul_of_nonneg_left h1 u.2.1).trans h2).trans_eq (by ring))
  have hcompl : (V i)ᶜ = ⋃ j, if a j = a i ∧ b j = b i then ∅ else V j := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, hj⟩ := hsel (path u)
      have hc : ¬ (a j = a i ∧ b j = b i) := by
        rintro ⟨ha, hb⟩
        apply hu
        change F (path u) = a i (path u) + b i
        simpa only [ha, hb] using hj
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [if_neg hc]
      exact hj
    · rintro hua hui
      obtain ⟨j, hj⟩ := mem_iUnion.mp hua
      by_cases hc : a j = a i ∧ b j = b i
      · simp only [if_pos hc, mem_empty_iff_false] at hj
      rw [if_neg hc] at hj
      exact hdifferent j hc u (hj.symm.trans hui)
  have hCO : IsClosed ((V i)ᶜ) := by
    rw [hcompl]
    apply isClosed_iUnion_of_finite
    intro j
    split
    · exact isClosed_empty
    · exact hclosed j
  let zeroJ : J := ⟨0, by norm_num [J]⟩
  have hz : zeroJ ∈ V i := by simpa [V, path, zeroJ] using hi
  let : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
  have hclopen : IsClopen (V i) := ⟨hclosed i, by simpa only [compl_compl] using hCO.isOpen_compl⟩
  have hall := hclopen.eq_univ ⟨zeroJ, hz⟩
  exact ⟨i, fun u hu => show (⟨u, hu⟩ : J) ∈ V i from by rw [hall]; trivial⟩

private theorem difference_affine_zero {d : ℕ}
    {F : (Fin d → ℝ) → ℝ} {x h : Fin d → ℝ}
    (A : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ)
    (hA : ∀ u ∈ Icc (0 : ℝ) 3, F (x + u • h) = A (x + u • h) + b) :
    difference h F 3 x = 0 := by
  have h0 := hA (0 : ℝ) (by norm_num)
  have h1 := hA (1 : ℝ) (by norm_num)
  have h2 := hA (2 : ℝ) (by norm_num)
  have h3 := hA (3 : ℝ) (by norm_num)
  have e2 : x + (2 : ℝ) • h = x + h + h := by rw [two_smul]; abel
  have e3 : x + (3 : ℝ) • h = x + h + h + h := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
    abel
  simp only [zero_smul, add_zero, one_smul, e2, e3] at h0 h1 h2 h3
  simp only [difference, h0, h1, h2, h3, map_add]
  ring

private theorem difference_uniform {d : ℕ} {F : (Fin d → ℝ) → ℝ} {L : ℝ}
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) (h x : Fin d → ℝ) (m : ℕ) :
    ‖difference h F (m + 1) x‖ ≤ (2 : ℝ) ^ m * (L * ‖h‖) := by
  induction m generalizing x with
  | zero =>
    have hL := hLip (x + h) x
    simpa [difference, add_sub_cancel_left] using hL
  | succ m ih =>
    change ‖difference h F (m + 1) (x + h) - difference h F (m + 1) x‖ ≤ _
    exact (norm_sub_le _ _).trans ((add_le_add (ih (x + h)) (ih x)).trans_eq (by rw [pow_succ]; ring))

/-- The third difference has size of order t on a set of volume of order t. -/
private theorem global_bound {d : ℕ} (hd : 0 < d) {F : (Fin d → ℝ) → ℝ}
    (hF : AffineSelection F) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R < ‖x‖ → F x = 0) (p : ℝ≥0∞) :
    eLpNorm F p volume < ⊤ ∧
      ∃ C ≥ (0 : ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ h : Fin d → ℝ, ‖h‖ ≤ t →
        eLpNorm (difference h F 3) p volume ≤ ENNReal.ofReal (C * t ^ (1 + p.toReal⁻¹)) := by
  obtain ⟨hfc, n, a, b, hsel⟩ := hF
  obtain ⟨L, hL, hLip⟩ := selection_bound hfc a b hsel
  constructor
  · let B := Metric.closedBall (0 : Fin d → ℝ) R
    let M := ‖F 0‖ + L * R
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hB : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hmono : eLpNorm F p volume ≤ eLpNorm (B.indicator (fun _ => M)) p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, Real.norm_of_nonneg hM]
        have hnx : ‖x‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
        have H := (hLip x 0).trans (mul_le_mul_of_nonneg_left (by simpa using hnx) hL)
        calc
          ‖F x‖ = ‖(F x - F 0) + F 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_add_le _ _
          _ ≤ M := (add_le_add H (le_refl ‖F 0‖)).trans_eq (add_comm _ _)
      · have hnx : R < ‖x‖ := by
          simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        simp [indicator_of_notMem hx, hsupp x hnx]
    refine (hmono.trans (eLpNorm_indicator_const_le _ p)).trans_lt ?_
    rw [← ofReal_norm, Real.norm_of_nonneg hM, ← ENNReal.ofReal_toReal hB, one_div,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_lt_top
  obtain ⟨K, hK, hvolume⟩ := bad_cells_volume hd a b (R + 3)
  refine ⟨4 * L * K ^ p.toReal⁻¹, by positivity, fun t ht ht1 h hht => ?_⟩
  let E := ⋃ ij, badCell a b (R + 3) t ij
  have hvanish (x : Fin d → ℝ) (hx : x ∉ E) : difference h F 3 x = 0 := by
    by_cases hxR : x ∈ Metric.closedBall 0 (R + 3)
    · obtain ⟨i, hi⟩ := remains_affine hfc a b hsel hxR hht hx
      exact difference_affine_zero (a i) (b i) hi
    · apply difference_affine_zero 0 0
      intro u hu
      have hnx : R + 3 < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxR
      have hnh : ‖u • h‖ ≤ 3 := by
        rw [norm_smul, Real.norm_of_nonneg hu.1]
        exact (mul_le_mul hu.2 (hht.trans ht1) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
      have hz : ‖x‖ ≤ ‖x + u • h‖ + ‖u • h‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (x + u • h) (u • h)
      simpa using hsupp (x + u • h) (by linarith)
  have hmono : eLpNorm (difference h F 3) p volume ≤
      eLpNorm (E.indicator (fun _ => 4 * L * t)) p volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (show 0 ≤ 4 * L * t by positivity)]
      have hh := (difference_uniform hLip h x 2).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hht hL) (by positivity : 0 ≤ (2 : ℝ) ^ 2))
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc] using hh
    · simp [hvanish x hx, indicator_of_notMem hx]
  have hV : volume E ≤ ENNReal.ofReal (K * t) := hvolume t ht.le
  have hprod : ‖4 * L * t‖ₑ * volume E ^ (1 / p.toReal) ≤
      ENNReal.ofReal (4 * L * K ^ p.toReal⁻¹ * t ^ (1 + p.toReal⁻¹)) := by
    rw [one_div, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hV
      (show 0 ≤ p.toReal⁻¹ by positivity)) _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hK ht.le, Real.rpow_add ht, Real.rpow_one]
    congr 1
    ring
  exact (hmono.trans (eLpNorm_indicator_const_le _ p)).trans hprod

private theorem upper_bound {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)} (hΩ : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : s < 1 + p.toReal⁻¹ ∨ s = 1 + p.toReal⁻¹ ∧ q = ⊤) :
    ∀ f, AffineSelection f → BesovOn p q s Ω f := by
  intro f hf
  obtain ⟨F, R, hR, hF, he, hSupp⟩ := selection_extension hd hΩ hf
  obtain ⟨hLp, C, hC, hmod⟩ := global_bound hd hF hR hSupp p
  have hp1 : p.toReal⁻¹ ≤ 1 := by
    by_cases hpt : p = ⊤
    · simp [hpt]
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  have hs3 : s < (3 : ℝ) := by rcases hs with h | ⟨h, _⟩ <;> linarith
  refine ⟨F, 3, hF.1.measurable, he, by exact_mod_cast hs3, hLp, ?_⟩
  refine summation_upper hq hC (fun k => ?_) hs
  rw [← weighted_factor]
  apply mul_le_mul_right
  exact iSup_le (fun h => iSup_le (fun hh => hmod (dyadic k) (dyadic_pos k) (dyadic_le_one k) h hh))

end OMA.P_mo_476983

theorem OMA.solution : type_of% @OMA.S_mo_476983.main := by
  intro d Ω p q s hd ho hbounded hn _ _ hp hq hs
  exact ⟨OMA.P_mo_476983.lower_bound hd ho hn hp hq hs, OMA.P_mo_476983.upper_bound hd hbounded hp hq⟩
