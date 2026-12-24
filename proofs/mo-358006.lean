import OMAStatements.S_mo_358006
import Mathlib

-- Credit: @pankajarm

namespace OMA.X358006

open MeasureTheory Set Filter Topology

lemma convex_rpow_nonpos {k : ℝ} (hk : k ≤ 0) : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t ^ k) := by
  have h1 : ConvexOn ℝ (Ioi 0) (fun t : ℝ => k * Real.log t) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).neg.smul (c := -k) (by linarith)
    refine this.congr ?_
    intro t _
    simp only [Pi.neg_apply, smul_eq_mul]
    ring
  have hcont : ContinuousOn (fun t : ℝ => k * Real.log t) (Ioi 0) :=
    continuousOn_const.mul (Real.continuousOn_log.mono (fun t ht => ne_of_gt ht))
  have himg : Convex ℝ ((fun t : ℝ => k * Real.log t) '' Ioi 0) :=
    ((isPreconnected_Ioi.image _ hcont).ordConnected).convex
  have h2 : ConvexOn ℝ (Ioi 0) (Real.exp ∘ fun t : ℝ => k * Real.log t) :=
    (convexOn_exp.subset (subset_univ _) himg).comp h1
      (Real.exp_monotone.monotoneOn _)
  refine h2.congr ?_
  intro t ht
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos ht, mul_comm]

lemma up_closed {k x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (h2 : 2 ≤ x + x ^ k) :
    x + x ^ k ≤ y + y ^ k := by
  rcases le_or_gt 0 k with hk | hk
  · have := Real.rpow_le_rpow (by linarith) hxy hk
    linarith
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hc := (convex_rpow_nonpos hk.le).slope_mono_adjacent (x := 1) (y := x) (z := y)
      (by norm_num) (by simp; linarith) (by linarith) hlt
    simp only [Real.one_rpow] at hc
    have hx1 : 0 < x - 1 := by linarith
    have hyx : 0 < y - x := by linarith
    have e1 : -1 ≤ (x ^ k - 1) / (x - 1) := by
      rw [le_div_iff₀ hx1]; linarith
    have e2 : -1 ≤ (y ^ k - x ^ k) / (y - x) := le_trans e1 hc
    rw [le_div_iff₀ hyx] at e2
    linarith

lemma exists_root (k c : ℝ) (hc : 2 ≤ c) : ∃ a : ℝ, 1 ≤ a ∧ a + a ^ k = c ∧
    ∀ x : ℝ, 1 < x → (c ≤ x + x ^ k ↔ a ≤ x) := by
  set g : ℝ → ℝ := fun t => t + t ^ k with hg
  have gcont : ∀ t : ℝ, 0 < t → ContinuousAt g t := by
    intro t ht
    exact continuousAt_id.add (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne'))
  set T : Set ℝ := {x | 1 < x ∧ c ≤ g x} with hT
  have hcT : c ∈ T := by
    refine ⟨by linarith, ?_⟩
    have : 0 < c ^ k := Real.rpow_pos_of_pos (by linarith) _
    simp only [hg]
    linarith
  have hup : ∀ x y, x ∈ T → x ≤ y → y ∈ T := by
    intro x y hx hxy
    exact ⟨lt_of_lt_of_le hx.1 hxy, le_trans hx.2 (up_closed hx.1 hxy (le_trans hc hx.2))⟩
  have hbdd : BddBelow T := ⟨1, fun x hx => hx.1.le⟩
  set a := sInf T with ha
  have ha1 : 1 ≤ a := le_csInf ⟨c, hcT⟩ (fun x hx => hx.1.le)
  have hgt : ∀ t, a < t → t ∈ T := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨c, hcT⟩ ht
    exact hup u t hu hut.le
  have hclosed : c ≤ g a := by
    have hlim : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      (gcont a (by linarith)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hgt t ht).2
  have hiff : ∀ x : ℝ, 1 < x → (c ≤ x + x ^ k ↔ a ≤ x) := by
    intro x hx
    constructor
    · intro h
      exact csInf_le hbdd ⟨hx, h⟩
    · intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact hclosed
      · exact (hgt x hlt).2
  refine ⟨a, ha1, ?_, hiff⟩
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · have : g a = 2 := by rw [← h1]; simp [hg]; norm_num
    have := hclosed
    show g a = c
    linarith
  · by_contra hne
    have hlt : c < g a := lt_of_le_of_ne hclosed (Ne.symm hne)
    have hev : ∀ᶠ t in 𝓝 a, c < g t := (gcont a (by linarith)).eventually (lt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t := max ((1 + a) / 2) (a - ε / 2) with htdef
    have ht1 : 1 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hta : t < a := max_lt (by linarith) (by linarith)
    have hdist : dist t a < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right ((1 + a) / 2) (a - ε / 2)
        linarith
      · linarith
    have htT : t ∈ T := ⟨ht1, (hball hdist).le⟩
    have := csInf_le hbdd htT
    linarith

end OMA.X358006

namespace OMA.X358006

open MeasureTheory Set Filter Topology ArithmeticFunction

lemma vm_summable_real {t : ℝ} (ht : 1 < t) :
    Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-t)) := by
  have h := (LSeriesSummable_vonMangoldt (s := (t : ℂ)) (by simpa using ht)).norm
  refine h.congr ?_
  intro n
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

lemma vm_pos_two {n : ℕ} (h : vonMangoldt n ≠ 0) : 2 ≤ n := by
  rcases n with _ | _ | n
  · simp at h
  · simp at h
  · omega

lemma a_bound {k σ : ℝ} (hσ : max 1 k < σ) {a : ℝ} (ha : 1 ≤ a) {n : ℕ}
    (han : a + a ^ k = n) :
    a ^ (-σ) ≤ 2 ^ (σ / max 1 k) * (n : ℝ) ^ (-(σ / max 1 k)) := by
  set K := max 1 k with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  have h1 : a ≤ a ^ K := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ K := Real.rpow_le_rpow_of_exponent_le ha hK1
  have h2 : a ^ k ≤ a ^ K := Real.rpow_le_rpow_of_exponent_le ha (le_max_right _ _)
  have hn : (n : ℝ) / 2 ≤ a ^ K := by linarith
  have hnpos : 0 < (n : ℝ) / 2 := by
    have : 0 < a ^ k := Real.rpow_pos_of_pos (by linarith) _
    linarith
  set t := σ / K with ht
  have e1 : a ^ (-σ) = (a ^ K) ^ (-t) := by
    rw [← Real.rpow_mul (by linarith)]
    congr 1
    rw [ht]; field_simp
  rw [e1]
  have htpos : 0 < t := div_pos (by linarith) hKpos
  calc (a ^ K) ^ (-t) ≤ ((n : ℝ) / 2) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos hnpos hn (by linarith)
    _ = 2 ^ t * (n : ℝ) ^ (-t) := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by linarith),
          Real.rpow_neg (by norm_num)]
        rw [div_eq_mul_inv, inv_inv, mul_comm]

end OMA.X358006

namespace OMA.X358006

open MeasureTheory Set Filter Topology ArithmeticFunction

lemma setInt_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb : 1 ≤ b)
    (f : ℝ → E) : ∫ x in Ioi (1 : ℝ), (Ici b).indicator f x = ∫ x in Ioi b, f x := by
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rcases eq_or_lt_of_le hb with rfl | hlt
  · have : Ici (1 : ℝ) ∩ Ioi 1 = Ioi 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h.le, h⟩
    rw [this]
  · have : Ici b ∩ Ioi 1 = Ici b := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Ioi, and_iff_left_iff_imp]
      intro hx
      linarith
    rw [this, integral_Ici_eq_integral_Ioi]

lemma conj1_of (k : ℝ) (s : ℂ) (hs : max 1 k < s.re) (a : ℕ → ℝ) (ha1 : ∀ n, 1 ≤ a n)
    (ha : ∀ n : ℕ, 2 ≤ n → a n + a n ^ k = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ a n ≤ x)) :
    Summable (fun n : ℕ => (vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)) ∧
    OMA.S_mo_358006.F s k = ∑' n : ℕ, (vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) := by
  set σ := s.re with hσdef
  have hσ1 : 1 < σ := lt_of_le_of_lt (le_max_left _ _) hs
  set K := max 1 k with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have ht : 1 < σ / K := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hreal : Summable (fun n : ℕ => vonMangoldt n * (a n) ^ (-σ)) := by
    refine ((vm_summable_real ht).mul_left (2 ^ (σ / K))).of_nonneg_of_le
      (fun n => mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (by linarith [ha1 n]) _)) ?_
    intro n
    by_cases hn : vonMangoldt n = 0
    · rw [hn, zero_mul]
      positivity
    · have h2 := vm_pos_two hn
      have hb := a_bound hs (ha1 n) (ha n h2).1
      calc vonMangoldt n * a n ^ (-σ)
          ≤ vonMangoldt n * (2 ^ (σ / K) * (n : ℝ) ^ (-(σ / K))) :=
            mul_le_mul_of_nonneg_left hb vonMangoldt_nonneg
        _ = _ := by ring
  have hnorm : ∀ n, ‖(vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)‖ = vonMangoldt n * (a n) ^ (-σ) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [ha1 n])]
    simp [σ]
  have hsum : Summable (fun n : ℕ => (vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)) :=
    Summable.of_norm (hreal.congr (fun n => (hnorm n).symm))
  refine ⟨hsum, ?_⟩
  have hs0 : s ≠ 0 := by
    intro h
    have : σ = 0 := by rw [hσdef, h, Complex.zero_re]
    linarith
  set Fn : ℕ → ℝ → ℂ := fun n x =>
    (vonMangoldt n : ℂ) * (Ici (a n)).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1)) x with hFn
  have hw : (-s - 1).re < -1 := by simp; linarith
  have hint : ∀ n, Integrable (Fn n) (volume.restrict (Ioi 1)) := by
    intro n
    exact ((integrableOn_Ioi_cpow_of_lt hw one_pos).indicator measurableSet_Ici).const_mul _
  have hIn : ∀ n, ∫ x in Ioi (1 : ℝ), Fn n x = (vonMangoldt n : ℂ) * ((a n : ℂ) ^ (-s) / s) := by
    intro n
    simp only [Fn]
    rw [integral_const_mul, setInt_indicator (ha1 n),
      integral_Ioi_cpow_of_lt hw (by linarith [ha1 n])]
    congr 1
    have : -s - 1 + 1 = -s := by ring
    rw [this, neg_div_neg_eq]
  have hInorm : ∀ n, ∫ x in Ioi (1 : ℝ), ‖Fn n x‖ = vonMangoldt n * ((a n) ^ (-σ) / σ) := by
    intro n
    have hc : ∀ x ∈ Ioi (1 : ℝ), ‖Fn n x‖ =
        vonMangoldt n * (Ici (a n)).indicator (fun x : ℝ => x ^ (-σ - 1)) x := by
      intro x hx
      simp only [Fn, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      congr 1
      by_cases hxa : x ∈ Ici (a n)
      · rw [indicator_of_mem hxa, indicator_of_mem hxa,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Ioi.mp hx])]
        simp [σ]
      · rw [indicator_of_notMem hxa, indicator_of_notMem hxa, norm_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul, setInt_indicator (ha1 n),
      integral_Ioi_rpow_of_lt (by linarith) (by linarith [ha1 n])]
    congr 1
    have : -σ - 1 + 1 = -σ := by ring
    rw [this, neg_div_neg_eq]
  have hsumnorm : Summable (fun n => ∫ x in Ioi (1 : ℝ), ‖Fn n x‖) := by
    simp_rw [hInorm]
    exact (hreal.div_const σ).congr (fun n => by ring)
  have hswap := integral_tsum_of_summable_integral_norm hint hsumnorm
  have hpt : ∀ x ∈ Ioi (1 : ℝ),
      ∑' n, Fn n x = (OMA.S_mo_358006.psi (x + x ^ k) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro x hx
    have hx1 : 1 < x := hx
    have hxk : 0 < x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h0 : ∀ n ∉ Finset.range (Nat.floor (x + x ^ k) + 1), Fn n x = 0 := by
      intro n hn
      simp only [Fn]
      by_cases hv : vonMangoldt n = 0
      · simp [hv]
      · have h2 := vm_pos_two hv
        have hlt : x + x ^ k < n := by
          have : Nat.floor (x + x ^ k) < n := by
            simp only [Finset.mem_range, not_lt] at hn
            omega
          exact (Nat.floor_lt (by linarith)).mp this
        have hna : a n ∉ Iic x := by
          intro h
          exact absurd (((ha n h2).2 x hx1).mpr h) (not_le.mpr hlt)
        have hxn : x ∉ Ici (a n) := by simpa using hna
        rw [indicator_of_notMem hxn, mul_zero]
    rw [tsum_eq_sum h0]
    unfold OMA.S_mo_358006.psi
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Fn]
    by_cases hv : vonMangoldt n = 0
    · simp [hv]
    · have h2 := vm_pos_two hv
      have hle : (n : ℝ) ≤ x + x ^ k := by
        have : n ≤ Nat.floor (x + x ^ k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact (Nat.le_floor_iff (by linarith)).mp this
      have hxa : x ∈ Ici (a n) := ((ha n h2).2 x hx1).mp hle
      rw [indicator_of_mem hxa]
  unfold OMA.S_mo_358006.F
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, ← hswap]
  simp_rw [hIn]
  rw [← tsum_mul_left]
  congr 1
  ext n
  field_simp

end OMA.X358006

namespace OMA.X358006

open MeasureTheory Set Filter Topology ArithmeticFunction

lemma exists_a (k : ℝ) : ∃ a : ℕ → ℝ, (∀ n, 1 ≤ a n) ∧ (∀ n : ℕ, 2 ≤ n → a n + a n ^ k = n ∧
    ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ a n ≤ x)) := by
  have h : ∀ n : ℕ, ∃ a : ℝ, 1 ≤ a ∧ a + a ^ k = (if 2 ≤ n then (n : ℝ) else 2) ∧
      ∀ x : ℝ, 1 < x → ((if 2 ≤ n then (n : ℝ) else 2) ≤ x + x ^ k ↔ a ≤ x) := by
    intro n
    apply exists_root
    split_ifs with hn
    · exact_mod_cast hn
    · exact le_rfl
  choose a ha1 heq hiff using h
  refine ⟨a, ha1, fun n hn => ⟨?_, fun x hx => ?_⟩⟩
  · have := heq n
    rwa [if_pos hn] at this
  · have := hiff n x hx
    rwa [if_pos hn] at this

lemma conj2 (k : ℝ) (s : ℂ) (hk : 0 < k) (hs : max 1 k < s.re) :
    OMA.S_mo_358006.F s k = OMA.S_mo_358006.F (s / k) k⁻¹ := by
  obtain ⟨a, ha1, ha⟩ := exists_a k
  have hs' : max 1 k⁻¹ < (s / k).re := by
    rw [Complex.div_ofReal_re]
    rcases le_or_gt 1 k with h | h
    · have : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
      rw [max_eq_left this, lt_div_iff₀ hk, one_mul]
      exact lt_of_le_of_lt (le_max_right _ _) hs
    · have : 1 ≤ k⁻¹ := one_le_inv₀ hk |>.mpr h.le
      rw [max_eq_right this, lt_div_iff₀ hk, inv_mul_cancel₀ hk.ne']
      exact lt_of_le_of_lt (le_max_left _ _) hs
  set b : ℕ → ℝ := fun n => a n ^ k with hbdef
  have hb1 : ∀ n, 1 ≤ b n := fun n => Real.one_le_rpow (ha1 n) hk.le
  have hb : ∀ n : ℕ, 2 ≤ n → b n + b n ^ k⁻¹ = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k⁻¹ ↔ b n ≤ x) := by
    intro n hn
    obtain ⟨he, hi⟩ := ha n hn
    have hbb : b n ^ k⁻¹ = a n := Real.rpow_rpow_inv (by linarith [ha1 n]) hk.ne'
    refine ⟨by rw [hbb]; linarith, fun x hx => ?_⟩
    set y := x ^ k⁻¹ with hydef
    have hy : 1 < y := Real.one_lt_rpow hx (inv_pos.mpr hk)
    have hxy : x = y ^ k := (Real.rpow_inv_rpow (by linarith) hk.ne').symm
    constructor
    · intro h
      have h' : (n : ℝ) ≤ y + y ^ k := by rw [← hxy]; linarith
      have := (hi y hy).mp h'
      show a n ^ k ≤ x
      rw [hxy]
      exact Real.rpow_le_rpow (by linarith [ha1 n]) this hk.le
    · intro h
      have h' : a n ≤ y := by
        have h2 : a n ^ k ≤ y ^ k := by rw [← hxy]; exact h
        exact (Real.rpow_le_rpow_iff (by linarith [ha1 n]) (by linarith) hk).mp h2
      have := (hi y hy).mpr h'
      rw [← hxy] at this
      linarith
  rw [(conj1_of k s hs a ha1 ha).2, (conj1_of k⁻¹ (s / k) hs' b hb1 hb).2]
  congr 1
  ext n
  congr 1
  show (a n : ℂ) ^ (-s) = ((a n ^ k : ℝ) : ℂ) ^ (-(s / k))
  rw [← Complex.cpow_mul_ofReal_nonneg (by linarith [ha1 n])]
  congr 1
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma vm_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))
      (-OMA.S_mo_358006.zetaLogDeriv s) := by
  have h := (LSeriesSummable_vonMangoldt hs).LSeriesHasSum
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at h
  unfold OMA.S_mo_358006.zetaLogDeriv
  rw [← neg_div]
  unfold LSeriesHasSum at h
  convert h using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

lemma conj3a (s : ℂ) (hs : 1 < s.re) :
    OMA.S_mo_358006.F s 1 = -(2 : ℂ) ^ s * OMA.S_mo_358006.zetaLogDeriv s := by
  set a : ℕ → ℝ := fun n => if 2 ≤ n then (n : ℝ) / 2 else 1 with hadef
  have ha1 : ∀ n, 1 ≤ a n := by
    intro n
    simp only [hadef]
    split_ifs with h
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · exact le_rfl
  have ha : ∀ n : ℕ, 2 ≤ n → a n + a n ^ (1 : ℝ) = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ (1 : ℝ) ↔ a n ≤ x) := by
    intro n hn
    simp only [hadef, if_pos hn, Real.rpow_one]
    refine ⟨by ring, fun x _ => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hs' : max 1 (1 : ℝ) < s.re := by rw [max_self]; exact hs
  rw [(conj1_of 1 s hs' a ha1 ha).2]
  have hterm : ∀ n : ℕ, (vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) =
      (2 : ℂ) ^ s * ((vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) := by
    intro n
    by_cases hv : vonMangoldt n = 0
    · simp [hv]
    · have h2 := vm_pos_two hv
      have e : (a n : ℂ) = ((n : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) := by
        simp only [hadef, if_pos h2]
        push_cast
        ring
      rw [e, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (by norm_num)]
      have e2 : ((2⁻¹ : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ s := by
        have : (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        rw [this, ← Complex.cpow_mul_ofReal_nonneg (by norm_num)]
        push_cast
        ring_nf
      rw [e2]
      push_cast
      ring
  simp_rw [hterm]
  rw [tsum_mul_left, (vm_hasSum s hs).tsum_eq]
  ring

end OMA.X358006

namespace OMA.X358006

open MeasureTheory Set Filter Topology ArithmeticFunction

lemma ascP_eval (s : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval s = ∏ j ∈ Finset.range m, (s + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

lemma choose_eq_bw (s : ℂ) (m : ℕ) :
    Ring.choose (s + m - 1) m = OMA.S_mo_358006.binomialWeight s m := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  have : s + m - 1 - m + 1 = s := by ring
  rw [this, ascP_eval, smul_eq_mul, OMA.S_mo_358006.binomialWeight, div_eq_inv_mul]

lemma binom_expand (s : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    HasSum (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m * (n : ℂ) ^ (-(s + m)))
      (((((n : ℝ) - 1 : ℝ)) : ℂ) ^ (-s)) := by
  have hP := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hnorm : ‖(1 / (n : ℂ))‖ < 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_lt_one hn0]
    linarith
  have hy : (1 / (n : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [mem_eball_zero_iff, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hnorm
  have h := hP.hasSum hy
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  have h' := h.mul_left ((n : ℂ) ^ (-s))
  have e1 : (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m * (n : ℂ) ^ (-(s + m))) =
      fun i : ℕ => (n : ℂ) ^ (-s) * (Ring.choose (s + i - 1) i * (1 / (n : ℂ)) ^ i) := by
    funext m
    rw [choose_eq_bw, neg_add, Complex.cpow_add _ _ hnc, Complex.cpow_neg (n : ℂ) (m : ℂ),
      Complex.cpow_natCast, one_div, inv_pow]
    ring
  have e2 : (((((n : ℝ) - 1 : ℝ)) : ℂ) ^ (-s)) = (n : ℂ) ^ (-s) * (1 / (1 - 1 / (n : ℂ)) ^ s) := by
    have e : ((n : ℝ) - 1) = (n : ℝ) * (1 - 1 / (n : ℝ)) := by field_simp
    have h1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn0]
      linarith
    rw [e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) h1]
    congr 1
    rw [Complex.cpow_neg, one_div (((1 : ℂ) - 1 / (n : ℂ)) ^ s)]
    push_cast
    rfl
  rw [e1, e2]
  exact h'

lemma w_summable (s : ℂ) :
    Summable (fun m : ℕ => ‖OMA.S_mo_358006.binomialWeight s m‖ * (1 / 2 : ℝ) ^ m) := by
  have hP := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s
  have hr : (((1 / 2 : NNReal)) : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (s + n - 1) n).radius := by
    refine lt_of_lt_of_le ?_ hP.r_le
    rw [one_div, ENNReal.coe_inv (by norm_num)]
    norm_num
  have := FormalMultilinearSeries.summable_norm_mul_pow _ hr
  convert this using 2 with m
  rw [FormalMultilinearSeries.ofScalars_norm, choose_eq_bw]
  push_cast
  rfl

lemma conj3b (s : ℂ) (hs : 1 < s.re) :
    Summable (fun m : ℕ => OMA.S_mo_358006.binomialWeight s m *
        OMA.S_mo_358006.zetaLogDeriv (s + m)) ∧
    OMA.S_mo_358006.F s 0 = -(∑' m : ℕ, OMA.S_mo_358006.binomialWeight s m *
        OMA.S_mo_358006.zetaLogDeriv (s + m)) := by
  set a : ℕ → ℝ := fun n => if 2 ≤ n then (n : ℝ) - 1 else 1 with hadef
  have ha1 : ∀ n, 1 ≤ a n := by
    intro n
    simp only [hadef]
    split_ifs with h
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · exact le_rfl
  have ha : ∀ n : ℕ, 2 ≤ n → a n + a n ^ (0 : ℝ) = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ (0 : ℝ) ↔ a n ≤ x) := by
    intro n hn
    simp only [hadef, if_pos hn, Real.rpow_zero]
    refine ⟨by ring, fun x _ => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hs' : max 1 (0 : ℝ) < s.re := by rw [max_eq_left zero_le_one]; exact hs
  set w := OMA.S_mo_358006.binomialWeight s with hw
  set G : ℕ → ℕ → ℂ := fun n m => (vonMangoldt n : ℂ) * (w m * (n : ℂ) ^ (-(s + m))) with hG
  have hrow : ∀ n, HasSum (G n) ((vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)) := by
    intro n
    by_cases hv : vonMangoldt n = 0
    · simp only [G, hv, Complex.ofReal_zero, zero_mul]
      exact hasSum_zero
    · have h2 := vm_pos_two hv
      have := (binom_expand s n h2).mul_left (vonMangoldt n : ℂ)
      simp only [hadef, if_pos h2]
      exact this
  have hσ1 : 1 < s.re := hs
  have hGs : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded
      ((vm_summable_real hσ1).mul_of_nonneg (w_summable s)
        (fun n => mul_nonneg vonMangoldt_nonneg (by positivity))
        (fun m => by positivity)) ?_
    rintro ⟨n, m⟩
    simp only [Function.uncurry_apply_pair, G]
    by_cases hv : vonMangoldt n = 0
    · simp only [hv, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · have h2 := vm_pos_two hv
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hn0 : (0 : ℝ) < n := by linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have e : (-(s + (m : ℂ))).re = -s.re + -(m : ℝ) := by simp; ring
      rw [e, Real.rpow_add hn0, Real.rpow_neg (Nat.cast_nonneg _) (m : ℝ), Real.rpow_natCast]
      have hb : ((n : ℝ) ^ m)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hn2 m)
      have hp : 0 ≤ (n : ℝ) ^ (-s.re) := by positivity
      have hwn : 0 ≤ ‖w m‖ := norm_nonneg _
      have hv0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      calc vonMangoldt n * (‖w m‖ * ((n : ℝ) ^ (-s.re) * ((n : ℝ) ^ m)⁻¹))
          ≤ vonMangoldt n * (‖w m‖ * ((n : ℝ) ^ (-s.re) * (1 / 2 : ℝ) ^ m)) := by
            gcongr
        _ = vonMangoldt n * (n : ℝ) ^ (-s.re) * (‖w m‖ * (1 / 2 : ℝ) ^ m) := by ring
  have hcol : ∀ m : ℕ, ∑' n, G n m = -(w m * OMA.S_mo_358006.zetaLogDeriv (s + m)) := by
    intro m
    have hre : 1 < (s + m).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    have : ∀ n, G n m = w m * ((vonMangoldt n : ℂ) * (n : ℂ) ^ (-(s + m))) := by
      intro n; simp only [G]; ring
    simp_rw [this]
    rw [tsum_mul_left, (vm_hasSum (s + m) hre).tsum_eq]
    ring
  have hsumcol : Summable (fun m : ℕ => ∑' n, G n m) := by
    have := hGs.prod_symm.prod
    exact this
  refine ⟨?_, ?_⟩
  · have := hsumcol.neg
    refine this.congr (fun m => ?_)
    simp only [hcol]
    ring
  · rw [(conj1_of 0 s hs' a ha1 ha).2]
    rw [tsum_congr (fun n => (hrow n).tsum_eq.symm), ← hGs.tsum_comm]
    simp_rw [hcol]
    rw [tsum_neg]

end OMA.X358006

theorem OMA.solution : type_of% @OMA.S_mo_358006.main := by
  refine ⟨fun k s hs => ?_, fun k s hk hs => OMA.X358006.conj2 k s hk hs, fun s hs => ?_⟩
  · obtain ⟨a, ha1, ha⟩ := OMA.X358006.exists_a k
    exact ⟨a, ha1, ha, OMA.X358006.conj1_of k s hs a ha1 ha⟩
  · exact ⟨OMA.X358006.conj3a s hs, OMA.X358006.conj3b s hs⟩

