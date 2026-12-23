import OMAStatements.S_mo_139443

open OMA.S_mo_139443
open MeasureTheory ENNReal Filter Topology

namespace OMA.P_mo_139443

private lemma fdiff_add_fun {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdiff r h (fun y => u y + v y) x = fdiff r h u x + fdiff r h v x := by
  simp only [fdiff, mul_add, Finset.sum_add_distrib]

private lemma fdiff_translate {d : ℕ} (r : ℕ) (h a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdiff r h (fun y => u (y + a)) x = fdiff r h u (x + a) := by
  simp only [fdiff]
  congr 1
  ext k
  rw [add_right_comm]

private lemma fdiff_succ {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdiff (r + 1) h u x = fdiff r h (fun y => u (y + h) - u y) x := by
  simp only [fdiff, mul_sub, Finset.sum_sub_distrib]
  have h1 :
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r + k) * ↑(r.choose k) * u (x + (k : ℝ) • h + h) =
      ∑ j ∈ Finset.Ico 1 (r + 2),
        (-1 : ℝ) ^ (r + 1 + j) * ↑(r.choose (j - 1)) * u (x + (j : ℝ) • h) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (-1 : ℝ) ^ (r + 1 + (1 + k)) = (-1 : ℝ) ^ (r + k) := by
      have : r + 1 + (1 + k) = r + k + 2 := by omega
      rw [this, pow_add]
      norm_num
    have hvec : x + (k : ℝ) • h + h = x + ((1 + k : ℕ) : ℝ) • h := by
      push_cast
      rw [add_smul, one_smul, add_assoc, add_comm ((k : ℝ) • h) h]
    rw [hpow, hvec]
    simp [Nat.add_sub_cancel_left]
  have h2 :
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r + k) * ↑(r.choose k) * u (x + (k : ℝ) • h) =
      - ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r + 1 + k) * ↑(r.choose k) * u (x + (k : ℝ) • h) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : r + 1 + k = (r + k) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [h1, h2, sub_neg_eq_add]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
  have hsplit :
      ∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℝ) ^ (r + 1 + k) * ↑(r.choose (k - 1)) * u (x + (k : ℝ) • h) =
      ∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r + 1 + (k + 1)) * ↑(r.choose k) * u (x + ((k + 1 : ℕ) : ℝ) • h) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : 1 + k = k + 1 := by omega
    rw [this]
    simp [Nat.add_sub_cancel]
  rw [hsplit]
  have hrhs :
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r + 1 + k) * ↑(r.choose k) * u (x + (k : ℝ) • h) =
      (-1 : ℝ) ^ (r + 1 + 0) * ↑(r.choose 0) * u (x + (0 : ℝ) • h) +
      ∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r + 1 + (k + 1)) * ↑(r.choose (k + 1)) * u (x + ((k + 1 : ℕ) : ℝ) • h) := by
    rw [Finset.sum_range_succ']
    ring
  rw [hrhs]
  have hcomb :
      (∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r + 1 + (k + 1)) * ↑(r.choose k) * u (x + ((k + 1 : ℕ) : ℝ) • h)) +
      (∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r + 1 + (k + 1)) * ↑(r.choose (k + 1)) * u (x + ((k + 1 : ℕ) : ℝ) • h)) =
      ∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r + 1 + (k + 1)) * ↑((r + 1).choose (k + 1)) * u (x + ((k + 1 : ℕ) : ℝ) • h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.add_sub_cancel, Nat.cast_zero]
  linarith [hcomb]

private lemma fdiff_succ_two_smul {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdiff (r + 1) ((2 : ℝ) • h) u x =
      fdiff r ((2 : ℝ) • h) (fun y => u (y + h) - u y) (x + h) +
      fdiff r ((2 : ℝ) • h) (fun y => u (y + h) - u y) x := by
  rw [fdiff_succ]
  have hfun : (fun y => u (y + (2 : ℝ) • h) - u y) =
      fun y => (u ((y + h) + h) - u (y + h)) + (u (y + h) - u y) := by
    ext y
    have : y + (2 : ℝ) • h = (y + h) + h := by
      rw [two_smul, add_assoc]
    rw [this]
    ring
  rw [hfun, fdiff_add_fun, fdiff_translate r ((2 : ℝ) • h) h (fun y => u (y + h) - u y) x]

private lemma aestronglyMeasurable_comp_add_right {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u volume) (a : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x => u (x + a)) volume :=
  hu.comp_measurePreserving (measurePreserving_add_right volume a)

private lemma aestronglyMeasurable_fdiff {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fdiff r h u) volume := by
  unfold fdiff
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact (aestronglyMeasurable_comp_add_right hu ((k : ℝ) • h)).const_mul _

private lemma eLpNorm_comp_add_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => v (x + a)) p volume = eLpNorm v p volume :=
  eLpNorm_comp_measurePreserving hv (measurePreserving_add_right volume a)

private lemma eLpNorm_fdiff_two_smul_le {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ), AEStronglyMeasurable u volume →
      eLpNorm (fdiff r ((2 : ℝ) • h) u) p volume ≤
        (2 : ℝ≥0∞) ^ r * eLpNorm (fdiff r h u) p volume := by
  induction r with
  | zero =>
    intro u _
    have h0 : ∀ k, fdiff 0 k u = u := fun k => by ext x; simp [fdiff]
    simp [h0]
  | succ r ih =>
    intro u hu
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y => u (y + h) - u y
    have hv : AEStronglyMeasurable v volume :=
      (aestronglyMeasurable_comp_add_right hu h).sub hu
    have hfv : AEStronglyMeasurable (fdiff r ((2 : ℝ) • h) v) volume :=
      aestronglyMeasurable_fdiff r ((2 : ℝ) • h) hv
    have heq : fdiff (r + 1) ((2 : ℝ) • h) u =
        (fun x => fdiff r ((2 : ℝ) • h) v (x + h)) + fdiff r ((2 : ℝ) • h) v := by
      ext x
      exact fdiff_succ_two_smul r h u x
    rw [heq]
    calc
      eLpNorm ((fun x => fdiff r ((2 : ℝ) • h) v (x + h)) + fdiff r ((2 : ℝ) • h) v) p volume
          ≤ eLpNorm (fun x => fdiff r ((2 : ℝ) • h) v (x + h)) p volume +
            eLpNorm (fdiff r ((2 : ℝ) • h) v) p volume :=
        eLpNorm_add_le (aestronglyMeasurable_comp_add_right hfv h) hfv hp
      _ = eLpNorm (fdiff r ((2 : ℝ) • h) v) p volume +
          eLpNorm (fdiff r ((2 : ℝ) • h) v) p volume := by
        rw [eLpNorm_comp_add_right _ h p hfv]
      _ = 2 * eLpNorm (fdiff r ((2 : ℝ) • h) v) p volume := (two_mul _).symm
      _ ≤ 2 * ((2 : ℝ≥0∞) ^ r * eLpNorm (fdiff r h v) p volume) := by
        gcongr
        exact ih v hv
      _ = (2 : ℝ≥0∞) ^ (r + 1) * eLpNorm (fdiff (r + 1) h u) p volume := by
        have hfv2 : fdiff r h v = fdiff (r + 1) h u := by
          ext x
          exact (fdiff_succ r h u x).symm
        rw [hfv2, pow_succ', mul_assoc]

private lemma modSm_mono {d : ℕ} (r : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    {s t : ℝ} (hst : s ≤ t) :
    modSm r u p s ≤ modSm r u p t := by
  unfold modSm
  refine iSup₂_le fun h hh => ?_
  exact le_iSup₂_of_le h (Metric.closedBall_subset_closedBall hst hh) le_rfl

private lemma modSm_two_mul_le {d : ℕ} (r : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (t : ℝ) :
    modSm r u p (2 * t) ≤ (2 : ℝ≥0∞) ^ r * modSm r u p t := by
  unfold modSm
  refine iSup₂_le fun h hh => ?_
  let h' : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • h
  have hh' : h' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
    rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    linarith
  have h2 : (2 : ℝ) • h' = h := by
    simp [h', smul_smul]
  calc
    eLpNorm (fdiff r h u) p volume
        = eLpNorm (fdiff r ((2 : ℝ) • h') u) p volume := by rw [h2]
    _ ≤ (2 : ℝ≥0∞) ^ r * eLpNorm (fdiff r h' u) p volume :=
        eLpNorm_fdiff_two_smul_le r h' p hp u hu
    _ ≤ (2 : ℝ≥0∞) ^ r *
          ⨆ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t, eLpNorm (fdiff r x u) p volume := by
        gcongr
        exact le_iSup₂_of_le h' hh' le_rfl

private lemma modSm_pow_two_mul_le {d : ℕ} (r : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) (t : ℝ) :
    modSm r u p ((2 : ℝ) ^ k * t) ≤ ((2 : ℝ≥0∞) ^ k) ^ r * modSm r u p t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 : ℝ) ^ (k + 1) * t = 2 * ((2 : ℝ) ^ k * t) := by ring
    rw [h1]
    calc
      modSm r u p (2 * ((2 : ℝ) ^ k * t))
          ≤ (2 : ℝ≥0∞) ^ r * modSm r u p ((2 : ℝ) ^ k * t) := modSm_two_mul_le r hu hp _
      _ ≤ (2 : ℝ≥0∞) ^ r * (((2 : ℝ≥0∞) ^ k) ^ r * modSm r u p t) := by
          gcongr
      _ = ((2 : ℝ≥0∞) ^ (k + 1)) ^ r * modSm r u p t := by
          rw [← mul_assoc, pow_succ', mul_pow]

private lemma lintegral_inv_Ioc_eq_top {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal t⁻¹ = ⊤ := by
  let I : ℕ → Set ℝ := fun n => Set.Ioc (s / (2 : ℝ) ^ (n + 1)) (s / (2 : ℝ) ^ n)
  have hmeas : ∀ n, MeasurableSet (I n) := fun _ => measurableSet_Ioc
  have hdisj : Pairwise (fun m n => Disjoint (I m) (I n)) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Set.disjoint_left]
    intro x hxm hxn
    have h1 : s / (2 : ℝ) ^ n ≤ s / (2 : ℝ) ^ (m + 1) := by
      gcongr
      · norm_num
      · omega
    linarith [hxm.1, hxn.2]
  have hsub : (⋃ n, I n) ⊆ Set.Ioc (0 : ℝ) s := by
    refine Set.iUnion_subset fun n x hx => ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (by positivity) hx.1
    · exact hx.2.trans (div_le_self hs.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hterm : ∀ n : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ t in I n, ENNReal.ofReal t⁻¹ := by
    intro n
    have hlow : ∀ t ∈ I n, ENNReal.ofReal ((2 : ℝ) ^ n / s) ≤ ENNReal.ofReal t⁻¹ := by
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      rw [← inv_div]
      exact inv_anti₀ (lt_of_le_of_lt (by positivity) ht.1) ht.2
    calc
      ENNReal.ofReal (1 / 2)
          = ENNReal.ofReal ((2 : ℝ) ^ n / s) * ENNReal.ofReal (s / (2 : ℝ) ^ (n + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hs0 : s ≠ 0 := hs.ne'
        have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [pow_succ]
        field_simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ n / s) * volume (I n) := by
        rw [Real.volume_Ioc]
        congr 2
        rw [pow_succ]
        ring
      _ = ∫⁻ _ in I n, ENNReal.ofReal ((2 : ℝ) ^ n / s) := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ t in I n, ENNReal.ofReal t⁻¹ := setLIntegral_mono' (hmeas n) hlow
  have hsum : (∑' n : ℕ, ENNReal.ofReal (1 / 2)) = ⊤ := by
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)]
  rw [eq_top_iff, ← hsum]
  calc
    (∑' n : ℕ, ENNReal.ofReal (1 / 2))
        ≤ ∑' n : ℕ, ∫⁻ t in I n, ENNReal.ofReal t⁻¹ := ENNReal.tsum_le_tsum hterm
    _ = ∫⁻ t in ⋃ n, I n, ENNReal.ofReal t⁻¹ := (lintegral_iUnion hmeas hdisj _).symm
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal t⁻¹ := lintegral_mono_set hsub

private lemma modSm_eq_zero_of_besov_ne_top {d : ℕ} (r : ℕ) (p q : ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume)
    (hfin : ∫⁻ t in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
        * ENNReal.ofReal t⁻¹ ≠ ⊤)
    {s : ℝ} (hs : 0 < s) :
    modSm r u (ENNReal.ofReal p) s = 0 := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) s
  have hlow : ∀ t ∈ Set.Ioc (0 : ℝ) s,
      C ≤ ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hts : t ≤ s := ht.2
    have hex : ∃ k : ℕ, s ≤ (2 : ℝ) ^ k * t := by
      obtain ⟨k, hk⟩ := exists_nat_gt (s / t)
      refine ⟨k, ?_⟩
      have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
      have h2 : s / t ≤ (2 : ℝ) ^ k := hk.le.trans h1
      exact (div_le_iff₀ ht0).mp h2
    classical
    let k := Nat.find hex
    have hk_ge : s ≤ (2 : ℝ) ^ k * t := Nat.find_spec hex
    have hk_le : (2 : ℝ) ^ k ≤ 2 * s / t := by
      cases hk : k with
      | zero =>
        rw [pow_zero, le_div_iff₀ ht0]
        linarith
      | succ k' =>
        have hlt : (2 : ℝ) ^ k' * t < s := not_le.mp (Nat.find_min hex (by omega : k' < k))
        rw [le_div_iff₀ ht0, pow_succ']
        linarith
    have hmod : modSm r u (ENNReal.ofReal p) s ≤
        ((2 : ℝ≥0∞) ^ k) ^ r * modSm r u (ENNReal.ofReal p) t :=
      (modSm_mono r u (ENNReal.ofReal p) hk_ge).trans (modSm_pow_two_mul_le r hu hp_enn k t)
    have hpow_le :
        ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) * ((2 : ℝ≥0∞) ^ k) ^ r ≤
          ENNReal.ofReal (t ^ (-(r : ℝ))) := by
      have h2k : ((2 : ℝ≥0∞) ^ k) ^ r = ENNReal.ofReal (((2 : ℝ) ^ k) ^ r) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
        simp
      rw [h2k, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
          Real.rpow_neg ht0.le, Real.rpow_natCast]
      rw [← div_eq_inv_mul, ← div_pow]
      have hdiv : (2 : ℝ) ^ k / (2 * s) ≤ t⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div]
        exact hk_le
      calc
        ((2 : ℝ) ^ k / (2 * s)) ^ r ≤ (t⁻¹) ^ r := by
          gcongr
        _ = (t ^ r)⁻¹ := inv_pow t r
    calc
      C = ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) s := rfl
      _ ≤ ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) *
            (((2 : ℝ≥0∞) ^ k) ^ r * modSm r u (ENNReal.ofReal p) t) := by
          gcongr
      _ = (ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) * ((2 : ℝ≥0∞) ^ k) ^ r) *
            modSm r u (ENNReal.ofReal p) t := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t := by
          gcongr
  have hC0 : C = 0 := by
    by_contra hCne
    have hCq_ne : C ^ q ≠ 0 := by
      intro h0
      exact hCne ((ENNReal.rpow_eq_zero_iff.mp h0).elim
        (fun h => h.1)
        (fun h => absurd h.2 (not_lt.mpr (by linarith : (0 : ℝ) ≤ q))))
    have htop :
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
            * ENNReal.ofReal t⁻¹ = ⊤ := by
      rw [eq_top_iff]
      calc
        ⊤ = C ^ q * ⊤ := (ENNReal.mul_top hCq_ne).symm
        _ = C ^ q * ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal t⁻¹ := by
            rw [lintegral_inv_Ioc_eq_top hs]
        _ = ∫⁻ t in Set.Ioc (0 : ℝ) s, C ^ q * ENNReal.ofReal t⁻¹ :=
            (lintegral_const_mul (C ^ q) (ENNReal.measurable_ofReal.comp measurable_inv)).symm
        _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) s,
              (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
                * ENNReal.ofReal t⁻¹ := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            gcongr
            exact hlow t ht
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
                * ENNReal.ofReal t⁻¹ :=
            lintegral_mono_set Set.Ioc_subset_Ioi_self
    exact hfin htop
  have hpos : ENNReal.ofReal ((2 * s) ^ (-(r : ℝ))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (by positivity) _
  exact (mul_eq_zero.mp hC0).resolve_left hpos

private lemma eLpNorm_translate_ball {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => u (x + a)) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) =
      eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball a R)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop, eLpNorm_eq_lintegral_rpow_enorm hp0 hptop]
  congr 1
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_sub_right_eq_self _ a]
  congr 1
  ext y
  by_cases hy : y ∈ Metric.ball a R
  · have hya : y - a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    simp [Set.indicator_of_mem hy, Set.indicator_of_mem hya]
  · have hya : y - a ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hya]

private lemma tendsto_eLpNorm_tail {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p) volume) (R : ℝ) :
    Tendsto (fun n : ℕ =>
      eLpNorm u (ENNReal.ofReal p) (volume.restrict {y | (n : ℝ) - R ≤ ‖y‖}))
      atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_pos : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hmeas_u : AEMeasurable (fun y => ‖u y‖ₑ ^ p) volume :=
    hu.aestronglyMeasurable.enorm.pow_const p
  have hfin : ∫⁻ y, ‖u y‖ₑ ^ p ∂volume ≠ ⊤ := by
    have hlt := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop, htoReal] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  have hmeas_set : ∀ n : ℕ, MeasurableSet {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖y‖} :=
    fun n => measurableSet_le measurable_const measurable_norm
  have hlim_int : Tendsto (fun n : ℕ =>
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖y‖}, ‖u y‖ₑ ^ p ∂volume)
      atTop (𝓝 0) := by
    have hrew : (fun n : ℕ =>
        ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖y‖}, ‖u y‖ₑ ^ p ∂volume) =
      fun n : ℕ => ∫⁻ y,
        ({y : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖y‖}.indicator (fun y => ‖u y‖ₑ ^ p)) y ∂volume := by
      ext n
      rw [lintegral_indicator (hmeas_set n)]
    rw [hrew]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) ∂volume := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖u y‖ₑ ^ p)
      (fun n => hmeas_u.indicator (hmeas_set n))
      (fun n => ae_of_all _ fun y => Set.indicator_le_self _ _ y)
      hfin
      (ae_of_all _ fun y => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (‖y‖ + R))] with n hn
    have hnot : y ∉ {z : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖z‖} := by
      change ¬ ((n : ℝ) - R ≤ ‖y‖)
      have h1 : ‖y‖ + R ≤ (Nat.ceil (‖y‖ + R) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (‖y‖ + R) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith
    exact (Set.indicator_of_notMem hnot (fun z => ‖u z‖ₑ ^ p)).symm
  have hrew2 : (fun n : ℕ =>
      eLpNorm u (ENNReal.ofReal p) (volume.restrict {y | (n : ℝ) - R ≤ ‖y‖})) =
    fun n : ℕ =>
      (∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | (n : ℝ) - R ≤ ‖y‖}, ‖u y‖ₑ ^ p ∂volume) ^ (1 / p) := by
    ext n
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop, htoReal]
  rw [hrew2]
  have hzero : (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ (1 / p) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [hzero]
  exact (ENNReal.continuous_rpow_const.tendsto 0).comp hlim_int

private lemma ae_eq_zero_of_fdiff_ae_zero {d : ℕ} (hd : 0 < d) (r : ℕ) (hr : 1 ≤ r)
    {p : ℝ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume)
    (hfdiff : ∀ h : EuclideanSpace ℝ (Fin d), fdiff r h u =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  let v0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hd⟩
    simp [v0] at this
  let e0 : EuclideanSpace ℝ (Fin d) := ‖v0‖⁻¹ • v0
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0_ne)]
  have hball_zero : ∀ R : ℝ, u =ᵐ[volume.restrict (Metric.ball 0 R)] 0 := by
    intro R
    have heLp0 : eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) = 0 := by
      let Cr : ℝ≥0∞ := ∑ k ∈ Finset.range r, ENNReal.ofReal (r.choose (k + 1) : ℝ)
      have hCr_ne_top : Cr ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
      have hle_n : ∀ n : ℕ,
          eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) ≤
            Cr * eLpNorm u (ENNReal.ofReal p) (volume.restrict {y | (n : ℝ) - R ≤ ‖y‖}) := by
        intro n
        let h : EuclideanSpace ℝ (Fin d) := (n : ℝ) • e0
        have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 R)),
            ‖u x‖ ≤ ‖∑ k ∈ Finset.range r,
              ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                u (x + ((k + 1 : ℕ) : ℝ) • h)‖ := by
          filter_upwards [ae_restrict_of_ae (hfdiff h)] with x hx
          simp only [Pi.zero_apply, fdiff] at hx
          rw [Finset.sum_range_succ'] at hx
          simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            Nat.cast_zero, zero_smul, add_zero] at hx
          have hu_eq : (-1 : ℝ) ^ r * u x =
              - ∑ k ∈ Finset.range r,
                  ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                    u (x + ((k + 1 : ℕ) : ℝ) • h) := by
            linarith
          have hnorm := congr_arg (fun z : ℝ => ‖z‖) hu_eq
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
          exact hnorm.le
        have h1 :
            eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) ≤
              eLpNorm (fun x => ∑ k ∈ Finset.range r,
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h))
                (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) :=
          eLpNorm_mono_ae hpt
        have h2 :
            eLpNorm (fun x => ∑ k ∈ Finset.range r,
              ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                u (x + ((k + 1 : ℕ) : ℝ) • h))
              (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) ≤
            ∑ k ∈ Finset.range r,
              eLpNorm (fun x =>
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h))
                (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) := by
          have hsum_fn :
              (fun x => ∑ k ∈ Finset.range r,
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h)) =
              ∑ k ∈ Finset.range r, fun x =>
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h) := by
            ext x
            simp
          rw [hsum_fn]
          refine eLpNorm_sum_le (fun k _ => ?_) hp_enn
          exact ((aestronglyMeasurable_comp_add_right hu.aestronglyMeasurable _).restrict).const_mul _
        have h3 :
            ∑ k ∈ Finset.range r,
              eLpNorm (fun x =>
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h))
                (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) ≤
            Cr * eLpNorm u (ENNReal.ofReal p) (volume.restrict {y | (n : ℝ) - R ≤ ‖y‖}) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          have hsmul :
              eLpNorm (fun x =>
                ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) *
                  u (x + ((k + 1 : ℕ) : ℝ) • h))
                (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) ≤
              ENNReal.ofReal (r.choose (k + 1) : ℝ) *
                eLpNorm (fun x => u (x + ((k + 1 : ℕ) : ℝ) • h))
                  (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 R)) := by
            have := eLpNorm_const_smul_le
              (c := ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)))
              (f := fun x => u (x + ((k + 1 : ℕ) : ℝ) • h))
              (p := ENNReal.ofReal p) (μ := volume.restrict (Metric.ball 0 R))
            have hcnorm : ‖((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ))‖ₑ =
                ENNReal.ofReal (r.choose (k + 1) : ℝ) := by
              rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
            simpa [Pi.smul_def, smul_eq_mul, hcnorm] using this
          refine hsmul.trans ?_
          rw [eLpNorm_translate_ball u (((k + 1 : ℕ) : ℝ) • h) R hp]
          gcongr
          intro y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy
          change (n : ℝ) - R ≤ ‖y‖
          have hnorm_a : ‖((k + 1 : ℕ) : ℝ) • h‖ = ((k + 1 : ℕ) : ℝ) * (n : ℝ) := by
            simp only [h, smul_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
            rw [abs_of_nonneg (by positivity)]
          have htri : ‖((k + 1 : ℕ) : ℝ) • h‖ - ‖y - ((k + 1 : ℕ) : ℝ) • h‖ ≤ ‖y‖ := by
            have := norm_sub_norm_le (((k + 1 : ℕ) : ℝ) • h) y
            rw [norm_sub_rev] at this
            linarith
          have hkn : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (n : ℝ) := by
            have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          linarith
        exact h1.trans (h2.trans h3)
      have htend : Tendsto (fun n : ℕ =>
          Cr * eLpNorm u (ENNReal.ofReal p) (volume.restrict {y | (n : ℝ) - R ≤ ‖y‖}))
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (tendsto_eLpNorm_tail hp hu R) (Or.inr hCr_ne_top)
      exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_n)) bot_le
    exact (eLpNorm_eq_zero_iff hu.aestronglyMeasurable.restrict hp0).mp heLp0
  have hunion : (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  have hcompl : ∀ m : ℕ, volume ({x | u x ≠ 0} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) = 0 := by
    intro m
    have hm := hball_zero (m : ℝ)
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply'] at hm
    · simpa [Set.setOf_and] using hm
    · exact measurableSet_ball
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hset : {x | ¬ u x = 0} =
      ⋃ m : ℕ, ({x | u x ≠ 0} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) := by
    rw [← Set.inter_iUnion, hunion, Set.inter_univ]
  rw [hset]
  exact measure_iUnion_null hcompl

end OMA.P_mo_139443

theorem OMA.solution : type_of% @OMA.S_mo_139443.main := by
  intro d hd r hr p q hp hq u hu hfin
  have hmod0 : ∀ s : ℝ, 0 < s → modSm r u (ENNReal.ofReal p) s = 0 := fun s hs =>
    OMA.P_mo_139443.modSm_eq_zero_of_besov_ne_top r p q hp hq hu.aestronglyMeasurable hfin hs
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hfdiff0 : ∀ h : EuclideanSpace ℝ (Fin d), fdiff r h u =ᵐ[volume] 0 := by
    intro h
    have hs : 0 < ‖h‖ + 1 := by positivity
    have hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖h‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have heLp : eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume = 0 := by
      apply le_antisymm _ bot_le
      calc
        eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume
            ≤ modSm r u (ENNReal.ofReal p) (‖h‖ + 1) := le_iSup₂_of_le h hh le_rfl
        _ = 0 := hmod0 (‖h‖ + 1) hs
    exact (eLpNorm_eq_zero_iff
      (OMA.P_mo_139443.aestronglyMeasurable_fdiff r h hu.aestronglyMeasurable) hp0).mp heLp
  exact OMA.P_mo_139443.ae_eq_zero_of_fdiff_ae_zero hd r hr hp hu hfdiff0
