import OMAStatements.S_mo_458180

namespace OMA.S_mo_458180.Proof

open Filter Topology Set Complex
open OMA.S_mo_458180

private abbrev c0 := ZeroAtInftyContinuousMap ℕ ℂ

private lemma cocompact_nat_eq_atTop : cocompact ℕ = atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.cocompact_eq_cofinite ℕ

private def mkC0 (f : ℕ → ℂ) (hf : Tendsto f atTop (𝓝 0)) : c0 :=
  ⟨⟨f, continuous_of_discreteTopology⟩, by rw [cocompact_nat_eq_atTop]; exact hf⟩

private lemma tendsto_c0 (a : c0) : Tendsto (fun n : ℕ => a n) atTop (𝓝 0) := by
  have h := a.zero_at_infty'
  rwa [cocompact_nat_eq_atTop] at h

private lemma isSelfAdjoint_c0_iff (a : c0) :
    IsSelfAdjoint a ↔ ∀ n : ℕ, (a n).im = 0 := by
  rw [IsSelfAdjoint, DFunLike.ext_iff]
  refine forall_congr' fun n => ?_
  change (starRingEnd ℂ) (a n) = a n ↔ (a n).im = 0
  rw [Complex.conj_eq_iff_im]

private lemma star_mul_self_re_nonneg (z : ℂ) : 0 ≤ (star z * z).re ∧ (star z * z).im = 0 := by
  rw [Complex.star_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  exact ⟨by nlinarith [sq_nonneg z.re, sq_nonneg z.im], by ring⟩

private lemma le_c0_iff {a b : c0} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    LE' a b ↔ ∀ n : ℕ, (a n).re ≤ (b n).re := by
  rw [isSelfAdjoint_c0_iff] at ha hb
  constructor
  · rintro ⟨z, hz⟩ n
    have hn := congrArg (fun f : c0 => (f n).re) hz
    have hmul : (star z * z) n = star (z n) * z n := rfl
    have hsub : (b - a) n = b n - a n := rfl
    rw [hsub, hmul, Complex.sub_re] at hn
    linarith [(star_mul_self_re_nonneg (z n)).1]
  · intro hle
    have hdiff_tendsto : Tendsto (fun n : ℕ => (b n).re - (a n).re) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (b n).re) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 b)
      have h2 : Tendsto (fun n : ℕ => (a n).re) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 a)
      simpa using h1.sub h2
    have hsqrt_tendsto : Tendsto (fun n : ℕ => (Real.sqrt ((b n).re - (a n).re) : ℂ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt ((b n).re - (a n).re)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hdiff_tendsto
      rw [Real.sqrt_zero] at h1
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1
    refine ⟨mkC0 (fun n => (Real.sqrt ((b n).re - (a n).re) : ℂ)) hsqrt_tendsto, ?_⟩
    ext n
    apply Complex.ext
    · change (b n - a n).re = (star (Real.sqrt ((b n).re - (a n).re) : ℂ) *
          (Real.sqrt ((b n).re - (a n).re) : ℂ)).re
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
        Real.mul_self_sqrt (sub_nonneg.mpr (hle n)), Complex.sub_re]
    · change (b n - a n).im = (star (Real.sqrt ((b n).re - (a n).re) : ℂ) *
          (Real.sqrt ((b n).re - (a n).re) : ℂ)).im
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im,
        Complex.sub_im, ha n, hb n, sub_self]

private lemma propStar_c0 : PropStar c0 := by
  intro ι _ _ _ f b hf hb _ hbdd
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle_b : ∀ i n, (f i n).re ≤ (b n).re :=
    fun i => (le_c0_iff (hf i) hb).mp (hbdd i)
  have hbdd_above : ∀ n : ℕ, BddAbove (Set.range fun i : ι => (f i n).re) :=
    fun n => ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact hle_b i n⟩
  have h_tendsto : Tendsto (fun n : ℕ => ((⨆ i : ι, (f i n).re : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hlow : Tendsto (fun n : ℕ => (f i₀ n).re) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 (f i₀))
    have hhigh : Tendsto (fun n : ℕ => (b n).re) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 b)
    have hreal : Tendsto (fun n : ℕ => ⨆ i : ι, (f i n).re) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
        (fun n => le_ciSup (hbdd_above n) i₀)
        (fun n => ciSup_le fun i => hle_b i n)
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  let s : c0 := mkC0 (fun n => ((⨆ i : ι, (f i n).re : ℝ) : ℂ)) h_tendsto
  have hs_sa : IsSelfAdjoint s := (isSelfAdjoint_c0_iff s).mpr fun n => by simp [s, mkC0]
  refine ⟨s, hs_sa, fun i => ?_, fun t ht hft => ?_⟩
  · rw [le_c0_iff (hf i) hs_sa]
    intro n
    simpa [s, mkC0] using le_ciSup (hbdd_above n) i
  · rw [le_c0_iff hs_sa ht]
    intro n
    have hle_t : ∀ i : ι, (f i n).re ≤ (t n).re :=
      fun i => (le_c0_iff (hf i) ht).mp (hft i) n
    simpa [s, mkC0] using ciSup_le hle_t

private noncomputable def evalAt (n : ℕ) (x : Unitization ℂ c0) : ℂ :=
  x.fst + x.snd n

private lemma fst_sub_unit (x y : Unitization ℂ c0) : (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, sub_eq_add_neg]

private lemma snd_sub_unit (x y : Unitization ℂ c0) : (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, sub_eq_add_neg]

private lemma evalAt_sub (n : ℕ) (x y : Unitization ℂ c0) :
    evalAt n (x - y) = evalAt n x - evalAt n y := by
  simp only [evalAt, fst_sub_unit, snd_sub_unit]
  change x.fst - y.fst + (x.snd n - y.snd n) = (x.fst + x.snd n) - (y.fst + y.snd n)
  ring

private lemma evalAt_star_mul_self (n : ℕ) (z : Unitization ℂ c0) :
    evalAt n (star z * z) = star (evalAt n z) * evalAt n z := by
  simp only [evalAt, Unitization.fst_mul, Unitization.snd_mul, Unitization.fst_star,
    Unitization.snd_star]
  change star z.fst * z.fst + (star z.fst * z.snd n + z.fst * star (z.snd n) + star (z.snd n) * z.snd n) =
    star (z.fst + z.snd n) * (z.fst + z.snd n)
  rw [star_add]
  ring

private lemma evalAt_re_le_of_LE' {x y : Unitization ℂ c0} (h : LE' x y) (n : ℕ) :
    (evalAt n x).re ≤ (evalAt n y).re := by
  rcases h with ⟨z, hz⟩
  have h1 := congrArg (fun u => (evalAt n u).re) hz
  rw [evalAt_sub, evalAt_star_mul_self, Complex.sub_re] at h1
  linarith [(star_mul_self_re_nonneg (evalAt n z)).1]

private lemma isSelfAdjoint_unit_iff (x : Unitization ℂ c0) :
    IsSelfAdjoint x ↔ x.fst.im = 0 ∧ ∀ n : ℕ, (x.snd n).im = 0 := by
  rw [IsSelfAdjoint, Unitization.ext_iff, Unitization.fst_star, Unitization.snd_star]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.conj_eq_iff_im.mp h1, fun n => ?_⟩
    exact (isSelfAdjoint_c0_iff x.snd).mp h2 n
  · rintro ⟨h1, h2⟩
    exact ⟨Complex.conj_eq_iff_im.mpr h1, (isSelfAdjoint_c0_iff x.snd).mpr h2⟩

private def evenInd (k : ℕ) : c0 :=
  mkC0 (fun n => if n ≤ 2 * k ∧ Even n then 1 else 0) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * k)] with n hn
    simp [not_le.mpr hn])

private noncomputable def singleBump (m : ℕ) : c0 :=
  mkC0 (fun n => if n = m then (1 / 2 : ℂ) else 0) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    simp [ne_of_gt hn])

private lemma not_monotoneComplete_unit_c0 : ¬ MonotoneComplete (Unitization ℂ c0) := by
  intro hmc
  let f : ℕ → Unitization ℂ c0 := fun k => Unitization.inr (evenInd k)
  have hf_sa : ∀ k, IsSelfAdjoint (f k) := by
    intro k
    rw [isSelfAdjoint_unit_iff]
    refine ⟨by simp [f], fun n => ?_⟩
    simp only [f, Unitization.snd_inr, evenInd, mkC0]
    change (if n ≤ 2 * k ∧ Even n then (1 : ℂ) else 0).im = 0
    split_ifs <;> simp
  have hf_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → LE' (f k₁) (f k₂) := by
    intro k₁ k₂ hle
    have hsa1 : IsSelfAdjoint (evenInd k₁) :=
      (isSelfAdjoint_c0_iff _).mpr ((isSelfAdjoint_unit_iff (f k₁)).mp (hf_sa k₁)).2
    have hsa2 : IsSelfAdjoint (evenInd k₂) :=
      (isSelfAdjoint_c0_iff _).mpr ((isSelfAdjoint_unit_iff (f k₂)).mp (hf_sa k₂)).2
    have hdiff_le : LE' (evenInd k₁) (evenInd k₂) := by
      rw [le_c0_iff hsa1 hsa2]
      intro n
      simp only [evenInd, mkC0]
      change (if n ≤ 2 * k₁ ∧ Even n then (1 : ℂ) else 0).re ≤
        (if n ≤ 2 * k₂ ∧ Even n then (1 : ℂ) else 0).re
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨le_trans h1.1 (by omega), h1.2⟩
      · norm_num
      · exact le_rfl
    rcases hdiff_le with ⟨z, hz⟩
    refine ⟨Unitization.inr z, ?_⟩
    show Unitization.inr (evenInd k₂) - Unitization.inr (evenInd k₁) =
      star (Unitization.inr z) * Unitization.inr z
    rw [← Unitization.inr_sub, hz, ← Unitization.inr_star, ← Unitization.inr_mul]
  have hf_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖f k‖ ≤ C := by
    refine ⟨1, fun k => ?_⟩
    rw [Unitization.norm_inr]
    change ‖(evenInd k).toBCF‖ ≤ 1
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro n
    change ‖if n ≤ 2 * k ∧ Even n then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  obtain ⟨s, hs_sa, hs_ub, hs_lub⟩ := hmc ℕ f hf_sa hf_mono hf_bdd
  have hs_im := (isSelfAdjoint_unit_iff s).mp hs_sa
  have hc_ge_one : 1 ≤ s.fst.re := by
    have hge : ∀ k : ℕ, 1 ≤ s.fst.re + (s.snd (2 * k)).re := by
      intro k
      have h := evalAt_re_le_of_LE' (hs_ub k) (2 * k)
      have hfk : (evalAt (2 * k) (f k)).re = 1 := by
        simp only [evalAt, f, Unitization.fst_inr, Unitization.snd_inr, zero_add, evenInd, mkC0]
        change (if 2 * k ≤ 2 * k ∧ Even (2 * k) then (1 : ℂ) else 0).re = 1
        rw [if_pos ⟨le_rfl, even_two_mul k⟩]
        simp
      rw [hfk, evalAt, Complex.add_re] at h
      exact h
    have htend : Tendsto (fun k : ℕ => s.fst.re + (s.snd (2 * k)).re) atTop (𝓝 s.fst.re) := by
      have h0 : Tendsto (fun k : ℕ => (s.snd (2 * k)).re) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (s.snd n).re) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 s.snd)
        exact h1.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend (Eventually.of_forall hge)
  have hodd_small : ∀ᶠ m : ℕ in atTop, |(s.snd (2 * m + 1)).re| < 1 / 4 := by
    have h0 : Tendsto (fun m : ℕ => (s.snd (2 * m + 1)).re) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (s.snd n).re) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 s.snd)
      exact h1.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
    have hball := h0.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hball] with m hm
    simpa [Real.dist_eq] using hm
  obtain ⟨m, hm⟩ := hodd_small.exists
  let t : Unitization ℂ c0 := s - Unitization.inr (singleBump (2 * m + 1))
  have ht_sa : IsSelfAdjoint t := by
    rw [isSelfAdjoint_unit_iff]
    refine ⟨by simp [t, fst_sub_unit, hs_im.1], fun n => ?_⟩
    simp only [t, snd_sub_unit, Unitization.snd_inr]
    change (s.snd n - singleBump (2 * m + 1) n).im = 0
    rw [Complex.sub_im, hs_im.2 n, zero_sub, neg_eq_zero]
    change (if n = 2 * m + 1 then (1 / 2 : ℂ) else 0).im = 0
    split_ifs <;> simp
  have ht_ub : ∀ k : ℕ, LE' (f k) t := by
    intro k
    have hval_nonneg : ∀ n : ℕ, 0 ≤ (evalAt n (t - f k)).re := by
      intro n
      rw [evalAt_sub]
      by_cases hn : n = 2 * m + 1
      · subst hn
        have hfk0 : (evalAt (2 * m + 1) (f k)).re = 0 := by
          simp only [evalAt, f, Unitization.fst_inr, Unitization.snd_inr, zero_add, evenInd, mkC0]
          change (if 2 * m + 1 ≤ 2 * k ∧ Even (2 * m + 1) then (1 : ℂ) else 0).re = 0
          rw [if_neg (fun h => Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m) h.2)]
          simp
        have ht_val : (evalAt (2 * m + 1) t).re = s.fst.re + (s.snd (2 * m + 1)).re - 1 / 2 := by
          simp only [evalAt, t, fst_sub_unit, Unitization.fst_inr, sub_zero,
            snd_sub_unit, Unitization.snd_inr]
          change (s.fst + (s.snd (2 * m + 1) - (if 2 * m + 1 = 2 * m + 1 then (1 / 2 : ℂ) else 0))).re = _
          simp only [↓reduceIte, Complex.add_re, Complex.sub_re]
          norm_num
          ring
        rw [Complex.sub_re, hfk0, sub_zero, ht_val]
        linarith [(abs_lt.mp hm).1]
      · have ht_eq : evalAt n t = evalAt n s := by
          simp only [evalAt, t, fst_sub_unit, Unitization.fst_inr, sub_zero,
            snd_sub_unit, Unitization.snd_inr]
          change s.fst + (s.snd n - (if n = 2 * m + 1 then (1 / 2 : ℂ) else 0)) = s.fst + s.snd n
          rw [if_neg hn, sub_zero]
        rw [ht_eq, Complex.sub_re]
        linarith [evalAt_re_le_of_LE' (hs_ub k) n]
    let w : ℂ := (Real.sqrt s.fst.re : ℂ)
    have hu_tendsto : Tendsto (fun n : ℕ =>
        ((Real.sqrt (evalAt n (t - f k)).re - Real.sqrt s.fst.re : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (evalAt n (t - f k)).re) atTop (𝓝 s.fst.re) := by
        have hsnd : Tendsto (fun n : ℕ => ((t - f k).snd n).re) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tendsto_c0 (t - f k).snd)
        have hfst : (t - f k).fst.re = s.fst.re := by simp [t, f, fst_sub_unit]
        have hadd : Tendsto (fun n : ℕ => (t - f k).fst.re + ((t - f k).snd n).re) atTop (𝓝 (s.fst.re + 0)) := by
          rw [hfst]; exact tendsto_const_nhds.add hsnd
        simpa [evalAt, Complex.add_re] using hadd
      have h2 : Tendsto (fun n : ℕ => Real.sqrt (evalAt n (t - f k)).re - Real.sqrt s.fst.re) atTop (𝓝 0) := by
        simpa [Function.comp_def, sub_self] using
          ((Real.continuous_sqrt.tendsto s.fst.re).comp h1).sub
            (tendsto_const_nhds (x := Real.sqrt s.fst.re))
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h2
    let u : c0 := mkC0 (fun n => ((Real.sqrt (evalAt n (t - f k)).re - Real.sqrt s.fst.re : ℝ) : ℂ)) hu_tendsto
    refine ⟨Unitization.inl w + Unitization.inr u, ?_⟩
    have hdiff_sa : IsSelfAdjoint (t - f k) := ht_sa.sub (hf_sa k)
    have hdiff_im := (isSelfAdjoint_unit_iff (t - f k)).mp hdiff_sa
    apply Unitization.ext
    · simp only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
        Unitization.fst_inl, Unitization.fst_inr, add_zero, t, f, fst_sub_unit, sub_zero]
      apply Complex.ext
      · rw [Complex.star_def]
        dsimp only [w]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
          Real.mul_self_sqrt (by linarith)]
      · rw [Complex.star_def]
        dsimp only [w]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im, hs_im.1]
    · ext n
      apply Complex.ext
      · have h_ev := congrArg Complex.re (evalAt_star_mul_self n (Unitization.inl w + Unitization.inr u))
        have h_z : evalAt n (Unitization.inl w + Unitization.inr u) =
            (Real.sqrt (evalAt n (t - f k)).re : ℂ) := by
          simp only [evalAt, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
            Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, w, u, mkC0]
          change (Real.sqrt s.fst.re : ℂ) + ((Real.sqrt (evalAt n (t - f k)).re - Real.sqrt s.fst.re : ℝ) : ℂ) =
            (Real.sqrt (evalAt n (t - f k)).re : ℂ)
          push_cast
          ring
        rw [h_z, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
          Real.mul_self_sqrt (hval_nonneg n)] at h_ev
        have hfst_eq : (star (Unitization.inl w + Unitization.inr u) * (Unitization.inl w + Unitization.inr u)).fst.re =
            (t - f k).fst.re := by
          simp only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr, add_zero, t, f, fst_sub_unit, sub_zero]
          rw [Complex.star_def]
          dsimp only [w]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
            Real.mul_self_sqrt (by linarith)]
        simp only [evalAt, Complex.add_re] at h_ev
        linarith
      · have h_ev := congrArg Complex.im (evalAt_star_mul_self n (Unitization.inl w + Unitization.inr u))
        have h_z : evalAt n (Unitization.inl w + Unitization.inr u) =
            (Real.sqrt (evalAt n (t - f k)).re : ℂ) := by
          simp only [evalAt, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
            Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, w, u, mkC0]
          change (Real.sqrt s.fst.re : ℂ) + ((Real.sqrt (evalAt n (t - f k)).re - Real.sqrt s.fst.re : ℝ) : ℂ) =
            (Real.sqrt (evalAt n (t - f k)).re : ℂ)
          push_cast
          ring
        rw [h_z, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im] at h_ev
        have hfst_im : (star (Unitization.inl w + Unitization.inr u) * (Unitization.inl w + Unitization.inr u)).fst.im = 0 := by
          simp only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
            Unitization.fst_inl, Unitization.fst_inr, add_zero]
          rw [Complex.star_def]
          dsimp only [w]
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
        simp only [evalAt, Complex.add_im, hfst_im, zero_add] at h_ev
        rw [hdiff_im.2 n, h_ev]
  have hle_st := hs_lub t ht_sa ht_ub
  have hcontra := evalAt_re_le_of_LE' hle_st (2 * m + 1)
  have ht_eval : (evalAt (2 * m + 1) t).re = (evalAt (2 * m + 1) s).re - 1 / 2 := by
    simp only [evalAt, t, fst_sub_unit, Unitization.fst_inr, sub_zero,
      snd_sub_unit, Unitization.snd_inr]
    change (s.fst + (s.snd (2 * m + 1) - (if 2 * m + 1 = 2 * m + 1 then (1 / 2 : ℂ) else 0))).re =
      (s.fst + s.snd (2 * m + 1)).re - 1 / 2
    simp only [↓reduceIte, Complex.add_re, Complex.sub_re]
    norm_num
    ring
  linarith

end OMA.S_mo_458180.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro hmain
  exact OMA.S_mo_458180.Proof.not_monotoneComplete_unit_c0
    (hmain OMA.S_mo_458180.Proof.c0 OMA.S_mo_458180.Proof.propStar_c0)
