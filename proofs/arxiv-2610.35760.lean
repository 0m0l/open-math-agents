import OMAStatements.S_arxiv_2610_35760
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := by
  classical
  intro ℓ L hp hl μ _ hs h hh _
  let d := ℓ * h
  have hd : 0 < d := mul_pos hp hh
  let N := ⌊L / d⌋₊ + 1
  let s (i : ℕ) := Set.Icc ℓ L ∩ Set.Ico ((i : ℝ)*d) (((i : ℝ)+1)*d)
  have sm (i) : MeasurableSet (s i) := measurableSet_Icc.inter measurableSet_Ico
  let f (i : ℕ) := (s i).indicator (fun _ => 1 / μ (s i))
  have fm (i) : Measurable (f i) := measurable_const.indicator (sm i)
  have cover (a) (ha : a ∈ Set.Icc ℓ L) : ∃ i ∈ Finset.range N, a ∈ s i := by
    refine ⟨⌊a/d⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ha.2 hd.le))), ha, ?_, ?_⟩
    · exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hp.le.trans ha.1) hd.le))
    · exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have bound (i a) (ha : a ∈ s i) : μ (s i) ≤ μ (Set.Icc (a*(1-h)) L) := by
    apply measure_mono
    intro b hb
    have h1 := ha.2.2
    have h2 := hb.2.1
    have h3 := mul_le_mul_of_nonneg_right ha.1.1 hh.le
    change ℓ * h ≤ a * h at h3
    constructor
    · dsimp [d] at h1 h2
      nlinarith
    · exact hb.1.2
  have hae : ∀ᵐ a ∂μ, a ∈ Set.Icc ℓ L := ae_iff.mpr hs
  constructor
  · have hn (i : ℕ) : ∀ᵐ a ∂μ, a ∈ s i → 0 < μ (s i) := by
      by_cases hi : μ (s i) = 0
      · have hz : ∀ᵐ a ∂μ, a ∉ s i := ae_iff.mpr (by simpa using hi)
        filter_upwards [hz] with a ha using fun hm => (ha hm).elim
      · exact Filter.Eventually.of_forall fun _ _ => bot_lt_iff_ne_bot.mpr hi
    filter_upwards [hae, ae_all_iff.mpr hn] with a ha hn'
    obtain ⟨i, _, hi⟩ := cover a ha
    exact (hn' i hi).trans_le (bound i a hi)
  · calc
      _ ≤ ∫⁻ a, ∑ i ∈ Finset.range N, f i a ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hae] with a ha
        obtain ⟨i, hi, hm⟩ := cover a ha
        apply le_trans _ (Finset.single_le_sum (f := fun j => f j a) (fun _ _ => bot_le) hi)
        simpa [f, hm] using ENNReal.div_le_div_left (bound i a hm) 1
      _ = _ := lintegral_finsetSum _ (fun i _ => fm i)
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ENNReal) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [f, lintegral_indicator (sm i), lintegral_const, one_div] using ENNReal.inv_mul_le_one (μ (s i))
      _ = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hL : 0 < L := hp.trans hl
        have hF := Nat.floor_le (div_nonneg hL.le hd.le)
        have hD : d ≤ L := by dsimp [d]; nlinarith [mul_nonneg hp.le (show 0 ≤ 1-h by linarith)]
        have hone : 1 ≤ L/d := (le_div_iff₀ hd).mpr (by simpa using hD)
        have he : 2*L/ℓ/h = 2*(L/d) := by dsimp [d]; ring
        rw [he]
        dsimp [N]
        push_cast
        linarith
