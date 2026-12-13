import OMAStatements.S_mo_487278
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OMA.S_mo_487278
private lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity
private lemma gap_le (n : ℕ) : gap n ≤ 1/2 := by
  rw [gap, pow_succ]
  nlinarith [pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) (n := n)]
private lemma gap_small {n : ℕ} (hn : n ≠ 0) : gap n ≤ 1/4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  unfold gap
  rw [pow_succ]
  have h := gap_le k
  dsimp [gap] at h
  linarith
private lemma high_pos (n : ℕ) : 0 < high n := by unfold high; linarith [gap_pos n]
private lemma high_le (n : ℕ) : high n ≤ 1 := by unfold high; linarith [gap_le n]
private lemma low_pos {n : ℕ} (hn : n ≠ 0) : 0 < low n := by unfold low; linarith [gap_small hn]
private lemma weight_pos (n : ℕ) : 0 < weight n := ENNReal.ofReal_pos.mpr (by positivity [gap_pos n])

private lemma reflect_meas {A : Set ℝ} (ha : MeasurableSet A) : MeasurableSet (reflect A) :=
  (measurable_const.sub measurable_id) ha

private lemma reflect_I (x : ℝ) : 1-x ∈ I ↔ x ∈ I := by
  change 0 ≤ 1-x ∧ 1-x ≤ 1 ↔ 0 ≤ x ∧ x ≤ 1
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private lemma reflect_vol {A : Set ℝ} (ha : MeasurableSet A) :
    volume (reflect A ∩ I) = volume (A ∩ I) := by
  have he : reflect A ∩ I = (fun t : ℝ => 1-t) ⁻¹' (A ∩ I) := by
    ext x
    change 1-x ∈ A ∧ x ∈ I ↔ 1-x ∈ A ∧ 1-x ∈ I
    rw [reflect_I]
  rw [he]
  exact (volume.measurePreserving_sub_left 1).measure_preimage (ha.inter measurableSet_Icc).nullMeasurableSet

private lemma branch_zero_of_null {A : Set ℝ} (h : volume (A ∩ I) = 0) (n : ℕ) :
    bothBranch A n = 0 := by
  unfold bothBranch
  apply measure_mono_null (t := (high n * ·) ⁻¹' (A ∩ I))
  · rintro t ⟨ht,_,hA⟩
    refine ⟨hA, mul_nonneg (high_pos n).le ht.1, ?_⟩
    exact (mul_le_mul_of_nonneg_right (high_le n) ht.1).trans (by simpa using ht.2)
  · rw [Real.volume_preimage_mul_left (high_pos n).ne', h, mul_zero]

private lemma certain_zero_of_null {A : Set ℝ} (ha : MeasurableSet A) (h : volume (A ∩ I) = 0) :
    certain A = 0 := by
  simp [certain, branch_zero_of_null h, branch_zero_of_null ((reflect_vol ha).trans h)]

private lemma one_singleton {c : ℝ} (hc : c ≠ 0) (z : ℝ) : oneBranch {z} c = 0 := by
  apply measure_mono_null (t := (c * ·) ⁻¹' ({z} : Set ℝ)) (fun t ht => ht.2)
  simp [Real.volume_preimage_mul_left hc]

private lemma endpoint_marginal (z : ℝ) (hz : z = 0 ∨ z = 1) : marginal {z} = 1/8 := by
  have he : reflect {z} = {1-z} := by
    ext x; change 1-x = z ↔ x=1-z; constructor <;> intro h <;> linarith
  rw [marginal, he, tsum_eq_single 0]
  · rcases hz with rfl|rfl <;>
      norm_num [weight, low, high, gap, oneBranch, Real.volume_Icc, Set.ofPred_and] <;>
      change ENNReal.ofReal (1/4) / 2 * volume (Icc (0:ℝ) 1) = 8⁻¹ <;>
      rw [Real.volume_Icc] <;> norm_num [ENNReal.ofReal_div_of_pos] <;>
      rw [div_eq_mul_inv, ← ENNReal.mul_inv (a := 4) (b := 2) (by norm_num) (by norm_num)] <;> norm_num
  · intro n hn
    simp [one_singleton (low_pos hn).ne', one_singleton (high_pos n).ne']
private lemma preimage_bound {c : ℝ} (hc : 1/2 ≤ c) (D : Set ℝ) :
    volume ((c * ·) ⁻¹' D) ≤ 2 * volume D := by
  have pos : 0 < c := by linarith
  rw [Real.volume_preimage_mul_left pos.ne', abs_of_pos (inv_pos.mpr pos)]
  gcongr
  exact (ENNReal.ofReal_le_ofReal (show c⁻¹ ≤ 2 by rw [inv_le_comm₀ pos (by norm_num)]; linarith)).trans_eq
    (by norm_num)

private lemma covered_positive {K G D : Set ℝ} (hD : volume D < volume K / 4) {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hcover : K ⊆ G ∪ (((a * ·) ⁻¹' D) ∪ ((b * ·) ⁻¹' D))) : 0 < volume G := by
  by_contra! hz
  have hbound : volume K ≤ 4 * volume D := by
    calc
      _ ≤ _ := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add_right (measure_union_le _ _) _
      _ ≤ 0 + (2 * volume D + 2 * volume D) :=
        add_le_add hz (add_le_add (preimage_bound ha D) (preimage_bound hb D))
      _ = _ := by ring
  have hcontra := ENNReal.mul_lt_mul_left (a := 4) (by norm_num) (by norm_num) hD
  rw [mul_comm (volume D), mul_comm (volume K / 4), ENNReal.mul_div_cancel (by norm_num) (by norm_num)] at hcontra
  exact hcontra.not_ge hbound

private lemma fine_overlap {B : Set ℝ} (hB : MeasurableSet B) (hBI : B ⊆ I)
    (hpos : 0 < volume B) :
    ∀ᶠ n in atTop, 0 < volume {t | t ∈ I ∧
      (2*low n)*t ∈ B ∧ (2*high n)*t ∈ B} := by
  have hfin : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hBI) isCompact_Icc.measure_lt_top).ne
  obtain ⟨K,hKB,hK,hposK⟩ := hB.exists_lt_isCompact_of_ne_top hfin hpos
  obtain ⟨O,hKO,hO,_,hD⟩ := hK.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hK.measure_lt_top.ne (ε := volume K / 4)
    (ENNReal.div_ne_zero.mpr ⟨hposK.ne', by norm_num⟩)
  obtain ⟨δ,hδ,hth⟩ := hK.exists_thickening_subset_open hO hKO
  have hdec : Tendsto gap atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0)
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).mul_const (1/2:ℝ)
  filter_upwards [(tendsto_order.mp hdec).2 (δ/2) (by positivity), eventually_ge_atTop 1] with n hsmall hn
  have H : ∀ (a : ℝ), |a-1| ≤ 2 * gap n → ∀ t ∈ K, a*t ∈ O := by
    intro a ha t ht
    apply hth
    apply Metric.mem_thickening_iff.mpr
    refine ⟨t, ht, ?_⟩
    have htI := hBI (hKB ht)
    rw [Real.dist_eq, show a*t-t = (a-1)*t by ring, abs_mul, abs_of_nonneg htI.1]
    calc
      _ ≤ (2 * gap n) * 1 := mul_le_mul ha htI.2 htI.1 (by positivity [gap_pos n])
      _ < _ := by linarith
  have hL : |2*low n - 1| ≤ 2*gap n := by rw [abs_le]; dsimp [low]; constructor <;> linarith [gap_pos n]
  have hH : |2*high n - 1| ≤ 2*gap n := by rw [abs_le]; dsimp [high]; constructor <;> linarith [gap_pos n]
  apply covered_positive hD
    (a := 2*low n) (b := 2*high n)
    (by unfold low; linarith [gap_small (show n ≠ 0 by omega)]) (by unfold high; linarith [gap_pos n])
  intro t ht
  by_cases hl : (2 * low n) * t ∈ K
  · by_cases hh : (2 * high n) * t ∈ K
    · exact Or.inl ⟨hBI (hKB ht), hKB hl, hKB hh⟩
    · exact Or.inr (Or.inr ⟨H _ hH _ ht, hh⟩)
  · exact Or.inr (Or.inl ⟨H _ hL _ ht, hl⟩)
private abbrev halfI := Icc (0:ℝ) (1/2)

private lemma half_fine {A : Set ℝ} (hA : MeasurableSet A) (hm : 0 < volume (A ∩ halfI)) :
    ∀ᶠ n in atTop, 0 < bothBranch A n := by
  let B : Set ℝ := (fun t : ℝ => (1/2)*t) ⁻¹' (A ∩ halfI)
  have hB : MeasurableSet B := (measurable_const.mul measurable_id) (hA.inter measurableSet_Icc)
  have hBI : B ⊆ I := by
    rintro t ⟨_,ht,ht'⟩
    constructor <;> linarith
  have hpos : 0 < volume B := by
    rw [show volume B = _ from Real.volume_preimage_mul_left (a := (1/2:ℝ)) (by norm_num) (A ∩ halfI)]
    apply ENNReal.mul_pos _ hm.ne'
    norm_num
  filter_upwards [fine_overlap hB hBI hpos] with n hn
  apply hn.trans_le
  apply measure_mono
  rintro t ⟨ht,hL,hH⟩
  refine ⟨ht, ?_, ?_⟩
  · convert hL.1 using 1; ring
  · convert hH.1 using 1; ring

private lemma at_least_one_half {A : Set ℝ} (hA : MeasurableSet A) (hm : 0 < volume (A ∩ I)) :
    0 < volume (A ∩ halfI) ∨ 0 < volume (reflect A ∩ halfI) := by
  have he : reflect A ∩ halfI = (fun t : ℝ => 1-t) ⁻¹' (A ∩ Icc (1/2) 1) := by
    ext x
    change (1-x ∈ A ∧ (0 ≤ x ∧ x ≤ 1/2)) ↔ (1-x ∈ A ∧ (1/2 ≤ 1-x ∧ 1-x ≤ 1))
    constructor <;> rintro ⟨hx,h₁,h₂⟩ <;> exact ⟨hx,by linarith,by linarith⟩
  rw [he, (volume.measurePreserving_sub_left 1).measure_preimage (hA.inter measurableSet_Icc).nullMeasurableSet]
  by_contra! hzero
  have sub : A ∩ I ⊆ (A ∩ halfI) ∪ (A ∩ Icc (1/2) 1) := by
    rintro x ⟨hx,ht⟩
    rcases le_total x (1/2) with h | h
    · exact Or.inl ⟨hx,ht.1,h⟩
    · exact Or.inr ⟨hx,h,ht.2⟩
  have hbound := (measure_mono (μ := (volume : Measure ℝ)) sub).trans (measure_union_le _ _)
  exact hm.not_ge (hbound.trans (by rw [nonpos_iff_eq_zero.mp hzero.1, nonpos_iff_eq_zero.mp hzero.2, zero_add]))

private lemma certain_iff {A : Set ℝ} (hA : MeasurableSet A) :
    0 < certain A ↔ 0 < volume (A ∩ I) := by
  constructor
  · intro h
    contrapose! h
    exact (certain_zero_of_null hA (nonpos_iff_eq_zero.mp h)).le
  · intro h
    have ev : ∀ᶠ n in atTop, 0 < bothBranch A n + bothBranch (reflect A) n := by
      rcases at_least_one_half hA h with h | h
      · filter_upwards [half_fine hA h] with n hn
        exact hn.trans_le (le_add_right le_rfl)
      · filter_upwards [half_fine (reflect_meas hA) h] with n hn
        exact hn.trans_le (le_add_left le_rfl)
    obtain ⟨n,hn⟩ := ev.exists
    exact (ENNReal.mul_pos (weight_pos n).ne' hn.ne').trans_le (ENNReal.le_tsum n)
private lemma one_null {A : Set ℝ} (h : volume (A ∩ I) = 0) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) : oneBranch A c = 0 := by
  refine measure_mono_null (t := (c * ·) ⁻¹' (A ∩ I)) ?_ ?_
  · rintro t ⟨ht,hA⟩
    exact ⟨hA, mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_right hc1 ht.1).trans (by simpa using ht.2)⟩
  · rw [Real.volume_preimage_mul_left hc.ne', h, mul_zero]

private lemma one_mono {A B : Set ℝ} (h : A ⊆ B) (c : ℝ) : oneBranch A c ≤ oneBranch B c :=
  measure_mono (fun _ ht => ⟨ht.1, h ht.2⟩)

private lemma marginal_mono {A B : Set ℝ} (h : A ⊆ B) : marginal A ≤ marginal B := by
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (add_le_add (one_mono h _) (one_mono h _))
    (one_mono (preimage_mono h) _)) (one_mono (preimage_mono h) _)

private lemma marginal_zero {A : Set ℝ} (hA : MeasurableSet A) (h : volume (A ∩ I) = 0)
    (h0 : 0 ∉ A) (h1 : 1 ∉ A) : marginal A = 0 := by
  have hr := (reflect_vol hA).trans h
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  have hlo : low n ≤ 1 := by unfold low; linarith [gap_pos n]
  cases n with
  | zero =>
    have hu : low 0 = 0 := by norm_num [low, gap]
    have hr0 : 0 ∉ reflect A := by simpa [reflect] using h1
    rw [hu, one_null h (high_pos 0) (high_le 0), one_null hr (high_pos 0) (high_le 0)]
    simp [oneBranch, h0, hr0]
  | succ n => simp [one_null h (low_pos (Nat.succ_ne_zero n)) hlo, one_null h (high_pos _) (high_le _),
      one_null hr (low_pos (Nat.succ_ne_zero n)) hlo, one_null hr (high_pos _) (high_le _)]

private lemma certain_le_double (A : Set ℝ) : certain A ≤ 2 * marginal A := by
  rw [certain, marginal, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlow (B : Set ℝ) : bothBranch B n ≤ oneBranch B (low n) :=
    measure_mono (fun t ht => ⟨ht.1,ht.2.1⟩)
  calc
    _ ≤ oneBranch A (low n) + oneBranch (reflect A) (low n) := add_le_add (hlow _) (hlow _)
    _ ≤ (oneBranch A (low n) + oneBranch A (high n)) +
        (oneBranch (reflect A) (low n) + oneBranch (reflect A) (high n)) :=
      add_le_add (le_add_right le_rfl) (le_add_right le_rfl)
    _ = _ := by ac_rfl

private lemma marginal_iff {A : Set ℝ} (hA : MeasurableSet A) :
    0 < marginal A ↔ 0 < volume (A ∩ I) ∨ 0 ∈ A ∨ 1 ∈ A := by
  constructor
  · contrapose!
    rintro ⟨h,h₀,h₁⟩
    exact (marginal_zero hA (nonpos_iff_eq_zero.mp h) h₀ h₁).le
  · rintro (h|h|h)
    · by_contra! hz
      have := certain_le_double A
      rw [nonpos_iff_eq_zero.mp hz, mul_zero] at this
      exact ((certain_iff hA).2 h).not_ge this
    · have hz := marginal_mono (singleton_subset_iff.mpr h)
      rw [endpoint_marginal 0 (Or.inl rfl)] at hz
      exact lt_of_lt_of_le (by norm_num) hz
    · have hz := marginal_mono (singleton_subset_iff.mpr h)
      rw [endpoint_marginal 1 (Or.inr rfl)] at hz
      exact lt_of_lt_of_le (by norm_num) hz
private lemma one_univ (c : ℝ) : oneBranch univ c = 1 := by
  simp only [oneBranch, mem_univ, and_true]
  change volume (Icc (0:ℝ) 1) = 1
  simp [Real.volume_Icc]
private lemma both_univ (n : ℕ) : bothBranch univ n = 1 := by
  simp only [bothBranch, mem_univ, and_true]
  change volume (Icc (0:ℝ) 1) = 1
  simp [Real.volume_Icc]

private lemma sum_gap : ∑' n, ENNReal.ofReal (gap n) = 1 := by
  have hsum : HasSum gap 1 := by
    have hh := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).mul_right (1/2 : ℝ)
    change HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)) 1
    norm_num [pow_succ] at hh ⊢
    exact hh
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (gap_pos n).le) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma normalization : certain univ = 1 ∧ marginal univ = 1 := by
  have hrev : reflect univ = univ := rfl
  have hterm (n) : weight n * 2 = ENNReal.ofReal (gap n) := by
    rw [weight, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  constructor
  · simpa only [certain, hrev, both_univ, one_add_one_eq_two, hterm] using sum_gap
  · have eq (n) : weight n / 2 * (1+1+1+1) = ENNReal.ofReal (gap n) := by
      rw [show (1+1+1+1:ℝ≥0∞) = 2*2 by norm_num, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), hterm]
    simpa only [marginal, hrev, one_univ, eq] using sum_gap
private lemma fine_iff {A : Set ℝ} (hA : MeasurableSet A) :
    0 < volume (A ∩ I) ↔ ∀ᶠ n in atTop, 0 < bothBranch A n + bothBranch (reflect A) n := by
  constructor
  · intro h
    rcases at_least_one_half hA h with h | h
    · filter_upwards [half_fine hA h] with n hn using hn.trans_le (le_add_right le_rfl)
    · filter_upwards [half_fine (reflect_meas hA) h] with n hn using hn.trans_le (le_add_left le_rfl)
  · intro he
    by_contra! hz
    have h := nonpos_iff_eq_zero.mp hz
    obtain ⟨n, hn⟩ := he.exists
    simp [branch_zero_of_null h, branch_zero_of_null ((reflect_vol hA).trans h)] at hn

end OMA.S_mo_487278
open OMA.S_mo_487278

theorem OMA.solution : type_of% @OMA.S_mo_487278.main := by
  have hz (z : ℝ) : certain {z} = 0 := certain_zero_of_null (measurableSet_singleton z)
    (measure_mono_null inter_subset_left (measure_singleton _))
  exact ⟨normalization, ⟨endpoint_marginal 0 (Or.inl rfl), endpoint_marginal 1 (Or.inr rfl),
    hz 0, hz 1⟩, fun _ hA => ⟨certain_iff hA, marginal_iff hA, fine_iff hA⟩⟩
