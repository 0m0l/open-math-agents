import OMAStatements.S_arxiv_2604_05938

-- Credit: @RiverMint78

/-!
# A free-wave reduction of Ruffenach–Tzvetkov Conjecture 1.7

Source: https://arxiv.org/html/2604.05938v2

The first hypothesis gives almost-sure convergence of the free cutoffs in a spatial Hölder
norm. Square summability of the weighted data is proved below using finite variance.
Each subsequent hypothesis is deterministic.
For the local problem, the sine propagator's dyadic convolution kernels have summable
L¹ bounds on compact time intervals, so the cubic correction can be treated in a Hölder
algebra. For the global branch at β ≥ 1/3, the energy space embeds into L⁶ and the
correction's energy estimate gives continuation and stability. The global branch below
1/3 is kept separate.
-/

namespace OMA.R_arxiv_2604_05938_R1

open MeasureTheory
open OMA.S_arxiv_2604_05938
open scoped ENNReal

/-- Centering and finite variance suffice for the linear estimates on the sharp Fourier cutoffs. -/
def H1 : Prop :=
  ∀ (θ : Measure ℝ) [IsProbabilityMeasure θ], centeredFiniteVariance θ →
    ∀ β α s : ℝ, 0 < β → β < 1 / 2 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
      ∀ᵐ sample ∂noiseLaw θ,
        ∃ z : ℕ → ℝ → ℝ → ℝ,
          (∀ (N : ℕ) (t x : ℝ),
            z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
              let freq := |2 * Real.pi * (n : ℝ)| ^ β
              (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
                truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
                Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) ∧
          (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
            ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
              let d : ℝ → ℝ := fun x => z M t x - z K t x
              |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2))

/-- Local stability for a fixed sample whose free cutoffs satisfy the linear estimates. -/
def H2 : Prop :=
  ∀ β α s : ℝ, 0 < β → β < 1 / 2 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ),
      (∀ (N : ℕ) (t x : ℝ),
        z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
          let freq := |2 * Real.pi * (n : ℝ)| ^ β
          (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
            truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun x => z M t x - z K t x
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2)) →
      (Summable fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) →
      ∃ (T : ℝ) (_ : 0 < T) (u : ℕ → ℝ → ℝ → ℝ),
        SolvesTruncations sample α β (Set.Icc 0 T) u ∧ SobolevCauchyOn s β (Set.Icc 0 T) u

/-- Deterministic global stability in the range where the energy space embeds in L⁶. -/
def H3 : Prop :=
  ∀ β α s : ℝ, 1 / 3 ≤ β → β < 1 / 2 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ),
      (∀ (N : ℕ) (t x : ℝ),
        z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
          let freq := |2 * Real.pi * (n : ℝ)| ^ β
          (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
            truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun x => z M t x - z K t x
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2)) →
      (Summable fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) →
      ∃ u : ℕ → ℝ → ℝ → ℝ, SolvesTruncations sample α β Set.univ u ∧
        ∀ R : ℝ, 0 < R → SobolevCauchyOn s β (Set.Icc (-R) R) u

/-- Deterministic global stability in the remaining range of the conjecture. -/
def H4 : Prop :=
  ∀ β α s : ℝ, 1 / 4 < β → β < 1 / 3 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ),
      (∀ (N : ℕ) (t x : ℝ),
        z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
          let freq := |2 * Real.pi * (n : ℝ)| ^ β
          (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
            truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun x => z M t x - z K t x
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2)) →
      (Summable fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) →
      ∃ u : ℕ → ℝ → ℝ → ℝ, SolvesTruncations sample α β Set.univ u ∧
        ∀ R : ℝ, 0 < R → SobolevCauchyOn s β (Set.Icc (-R) R) u

section

private theorem weighted_squares (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : Integrable (fun x : ℝ => x ^ 2) θ) (w : ℤ → ℝ)
    (hw : Summable w) (hw₀ : ∀ n, 0 ≤ w n) (coord : ℤ → Fin 2 × ℤ) :
    ∀ᵐ ω ∂noiseLaw θ, Summable (fun n => w n * (ω (coord n)) ^ 2) := by
  let g (n : ℤ) (ω : WaveNoise) : ℝ := w n * (ω (coord n)) ^ 2
  let q (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ 2)
  have hq : Measurable q := by fun_prop
  have hg (n : ℤ) : Measurable (g n) := by
    dsimp [g]
    fun_prop
  have hnorm (n : ℤ) (ω : WaveNoise) :
      ‖g n ω‖ₑ = ‖w n‖ₑ * q (ω (coord n)) := by
    rw [show g n ω = w n * (ω (coord n)) ^ 2 from rfl, enorm_mul,
      Real.enorm_eq_ofReal (sq_nonneg _)]
  have havg (n : ℤ) : eLpNorm (g n) 1 (noiseLaw θ) =
      ‖w n‖ₑ * ∫⁻ x : ℝ, q x ∂θ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [hnorm]
    have hqm : Measurable (fun ω : WaveNoise => q (ω (coord n))) := by fun_prop
    rw [lintegral_const_mul _ hqm]
    have h := (measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℤ => θ) (coord n)).lintegral_comp hq
    exact congrArg (fun a => ‖w n‖ₑ * a) h
  have hmoment : (∫⁻ x : ℝ, q x ∂θ) ≠ ⊤ := by
    have heq (x : ℝ) : q x = ‖x ^ 2‖ₑ := (Real.enorm_eq_ofReal (sq_nonneg x)).symm
    simpa only [heq] using hθ.hasFiniteIntegral.ne
  have hwn (n : ℤ) : ‖w n‖ = w n := Real.norm_of_nonneg (hw₀ n)
  have hweights : (∑' n, ‖w n‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa only [hwn] using hw)
  have hs : (∑' n, eLpNorm (g n) 1 (noiseLaw θ)) ≠ ⊤ := by
    simp_rw [havg]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hweights hmoment
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl
    (fun n => (hg n).aestronglyMeasurable) hs] with ω hω
  have hωn (n : ℤ) : ‖g n ω‖ = w n * (ω (coord n)) ^ 2 :=
    Real.norm_of_nonneg (mul_nonneg (hw₀ n) (sq_nonneg _))
  simpa only [hωn] using hω

private theorem wave_weight_summable {r : ℝ} (hr : r < -1) :
    Summable (fun n : ℤ => waveBracket n ^ r) := by
  have hbase : Summable (fun n : ℤ => |(n : ℝ)| ^ r) := by
    simpa only [neg_neg] using Real.summable_abs_int_rpow (b := -r) (by linarith)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbr (n : ℤ) : |(n : ℝ)| ≤ waveBracket n := by
    unfold waveBracket
    rw [Real.le_sqrt (abs_nonneg _) (by positivity)]
    have hm : |(n : ℝ)| ≤ |2 * Real.pi * (n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (abs_nonneg (n : ℝ))
    have hs' := mul_self_le_mul_self (abs_nonneg _) hm
    simp only [← sq, sq_abs] at hs'
    rw [sq_abs]
    linarith
  classical
  have hzero : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    simpa using hn
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_ (hbase.add hzero)
  intro n
  by_cases hn : n = 0
  · subst n
    simp [waveBracket, Real.zero_rpow (ne_of_lt (lt_trans hr (by norm_num)))]
  · simp only [hn, if_false, add_zero]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (by exact_mod_cast hn)) (hbr n) (by linarith)

private theorem noise_sq_le (ω : WaveNoise) (i : Fin 2) (n : ℤ) :
    ‖fourierNoise ω i n‖ ^ 2 ≤ (ω (i, (n.natAbs : ℤ))) ^ 2 + (ω (i, -(n.natAbs : ℤ))) ^ 2 := by
  by_cases hz : n = 0
  · subst n
    simp only [fourierNoise, if_true, Int.natAbs_zero, Int.ofNat_zero, neg_zero,
      Complex.sq_norm, Complex.normSq_ofReal]
    nlinarith [sq_nonneg (ω (i, 0))]
  · rw [Complex.sq_norm]
    by_cases hp : 0 < n <;> simp [fourierNoise, hz, hp, Complex.normSq_apply, pow_two]

private theorem ae_wave_data_summable (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : centeredFiniteVariance θ) {α s : ℝ} (hs : s < α - 1 / 2) :
    ∀ᵐ sample ∂noiseLaw θ,
      Summable (fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) := by
  let w (n : ℤ) := waveBracket n ^ (2 * (s - α))
  have hw : Summable w := wave_weight_summable (by linarith)
  have hw₀ (n : ℤ) : 0 ≤ w n := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  let hp (i : Fin 2) := weighted_squares θ hθ.2 w hw hw₀ (fun n => (i, (n.natAbs : ℤ)))
  let hm (i : Fin 2) := weighted_squares θ hθ.2 w hw hw₀ (fun n => (i, -(n.natAbs : ℤ)))
  filter_upwards [hp 0, hm 0, hp 1, hm 1] with ω h₀ h₁ h₂ h₃
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw₀ n) (by positivity)) ?_
    ((h₀.add h₁).add (h₂.add h₃))
  intro n
  change w n * (‖fourierNoise ω 0 n‖ ^ 2 + ‖fourierNoise ω 1 n‖ ^ 2) ≤ _
  exact (mul_le_mul_of_nonneg_left (add_le_add (noise_sq_le ω 0 n) (noise_sq_le ω 1 n)) (hw₀ n)).trans_eq
    (by ring)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2604_05938.main := by
  intro hlinear hlocal hlarge hsmall θ _ hθ β α s hβpos hβ hαpos hα hspos hs
  filter_upwards [hlinear θ hθ β α s hβpos hβ hαpos hα hspos hs,
    ae_wave_data_summable θ hθ hs] with sample hsample hdata
  obtain ⟨z, hz, hfree⟩ := hsample
  constructor
  · intro hβglobal
    by_cases hthird : 1 / 3 ≤ β
    · exact hlarge β α s hthird hβ hαpos hα hspos hs sample z hz hfree hdata
    · exact hsmall β α s hβglobal (lt_of_not_ge hthird) hαpos hα hspos hs sample z hz hfree hdata
  · intro _
    exact hlocal β α s hβpos hβ hαpos hα hspos hs sample z hz hfree hdata

end OMA.R_arxiv_2604_05938_R1
