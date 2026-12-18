import OMAStatements.S_mo_512520

open Filter Set Complex Asymptotics
open scoped Topology BigOperators

namespace SectorialPole

/-- A bounded holomorphic function on a left half-plane satisfies its boundary bound. -/
theorem norm_le_of_left_halfPlane {f : ℂ → ℂ} {a C B : ℝ}
    (hf : DifferentiableOn ℂ f {w | w.re ≤ a})
    (hB : ∀ w : ℂ, w.re ≤ a → ‖f w‖ ≤ B)
    (hC : ∀ w : ℂ, w.re = a → ‖f w‖ ≤ C)
    {z : ℂ} (hz : z.re ≤ a) : ‖f z‖ ≤ C := by
  have hB₀ : 0 ≤ B := (norm_nonneg (f a)).trans (hB a (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg (f a)).trans (hC a (by simp))
  let g (s : ℝ) (w : ℂ) := Complex.exp ((s : ℂ) * (w - a)) * f w
  have hg_norm (s : ℝ) (w : ℂ) : ‖g s w‖ = Real.exp (s * (w.re - a)) * ‖f w‖ := by
    simp [g, Complex.norm_exp, Complex.mul_re]
  have hperturbed (δ : ℝ) (hδ : 0 < δ) : ‖f z‖ ≤ C + δ := by
    have hpos : 0 < (C + δ) / (B + 1) := div_pos (by linarith) (by linarith)
    have htilt (s : ℝ) (hs : 0 < s) : ‖g s z‖ ≤ C + δ := by
      let b := min (z.re - 1) (a + Real.log ((C + δ) / (B + 1)) / s)
      have hbz : b ≤ z.re := (min_le_left _ _).trans (by linarith)
      have hba : b < a := (min_le_left _ _).trans_lt (by linarith)
      have hlower : s * (b - a) ≤ Real.log ((C + δ) / (B + 1)) := by
        have hb := min_le_right (z.re - 1) (a + Real.log ((C + δ) / (B + 1)) / s)
        have hb' : b - a ≤ Real.log ((C + δ) / (B + 1)) / s := by
          change b ≤ _ at hb
          linarith
        have hmul := mul_le_mul_of_nonneg_left hb' hs.le
        rw [mul_div_cancel₀ _ hs.ne'] at hmul
        exact hmul
      have hdiff : DiffContOnCl ℂ (g s) (Complex.re ⁻¹' Ioo b a) := by
        have hg : DifferentiableOn ℂ (g s) {w | w.re ≤ a} := by
          unfold g
          exact (by fun_prop : Differentiable ℂ fun w : ℂ =>
            Complex.exp ((s : ℂ) * (w - a))).differentiableOn.mul hf
        apply DifferentiableOn.diffContOnCl
        apply hg.mono
        exact closure_minimal (fun _ hw => hw.2.le) (isClosed_le Complex.continuous_re continuous_const)
      have hgB :
          ∃ c < Real.pi / (a - b), ∃ M,
            g s =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo b a)]
              (fun w => Real.exp (M * Real.exp (c * |w.im|))) := by
        refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hba), 0, IsBigO.of_bound B ?_⟩
        have he : ∀ᶠ w : ℂ in 𝓟 (Complex.re ⁻¹' Ioo b a), w ∈ Complex.re ⁻¹' Ioo b a :=
          eventually_mem_principal _
        filter_upwards [he.filter_mono inf_le_right] with w hw
        have hwa : w.re ≤ a := hw.2.le
        rw [hg_norm]
        simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
        have he : Real.exp (s * (w.re - a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hwa))
        exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using hB w hwa)
      apply PhragmenLindelof.vertical_strip hdiff hgB _ _ hbz hz
      · intro w hw
        rw [hg_norm, hw]
        have he := Real.exp_monotone hlower
        rw [Real.exp_log hpos] at he
        calc
          Real.exp (s * (b - a)) * ‖f w‖ ≤ ((C + δ) / (B + 1)) * (B + 1) :=
            mul_le_mul he (by linarith [hB w (hw.trans_le hba.le)]) (norm_nonneg _) hpos.le
          _ = C + δ := div_mul_cancel₀ _ (by linarith)
      · intro w hw
        rw [hg_norm, hw, sub_self, mul_zero, Real.exp_zero, one_mul]
        exact (hC w hw).trans (by linarith)
    have hcontinuous : Continuous (fun s : ℝ => ‖g s z‖) := by
      unfold g
      fun_prop
    have hlim : Tendsto (fun s : ℝ => ‖g s z‖) (𝓝[>] 0) (𝓝 ‖f z‖) := by
      simpa only [g, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
        (hcontinuous.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    have he : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact le_of_tendsto hlim (he.mono fun s hs => htilt s hs)
  by_contra! h
  linarith [hperturbed ((‖f z‖ - C) / 2) (by linarith)]

/-- The filter on which the real part goes to negative infinity, with unrestricted imaginary part. -/
def farLeft : Filter ℂ := comap Complex.re atBot

theorem exp_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℂ => Complex.exp ((c : ℂ) * w)) farLeft (𝓝 0) := by
  have hre : Tendsto Complex.re farLeft atBot := tendsto_comap
  have h := Real.tendsto_exp_atBot.comp (hre.const_mul_atBot hc)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Complex.norm_exp, Complex.mul_re, Function.comp_def] using h

theorem exp_tendsto_zero_farLeft : Tendsto Complex.exp farLeft (𝓝 0) := by
  simpa using exp_tendsto_zero (c := 1) one_pos

/-- A finite sum with a unique smallest exponent has a uniform leading term on the left. -/
theorem leading_term {ι : Type*} [Fintype ι] (α : ι → ℝ) (A : ι → ℂ → ℂ)
    (hA : ∀ i, ContinuousAt (A i) 0) (i₀ : ι)
    (hmin : ∀ i, i ≠ i₀ → α i₀ < α i) :
    ∃ u : ℂ → ℂ, Tendsto u farLeft (𝓝 (A i₀ 0)) ∧
      ∀ w : ℂ, (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) =
        Complex.exp ((α i₀ : ℂ) * w) * u w := by
  classical
  let u (w : ℂ) := ∑ i, Complex.exp (((α i - α i₀ : ℝ) : ℂ) * w) * A i (Complex.exp w)
  have ha (i : ι) : Tendsto (fun w : ℂ => A i (Complex.exp w)) farLeft (𝓝 (A i 0)) :=
    (hA i).tendsto.comp exp_tendsto_zero_farLeft
  have hterm (i : ι) :
      Tendsto (fun w : ℂ => Complex.exp (((α i - α i₀ : ℝ) : ℂ) * w) * A i (Complex.exp w))
        farLeft (𝓝 (if i = i₀ then A i₀ 0 else 0)) := by
    by_cases hi : i = i₀
    · subst i
      simpa using ha i₀
    · simpa [hi] using (exp_tendsto_zero (sub_pos.mpr (hmin i hi))).mul (ha i)
  refine ⟨u, ?_, ?_⟩
  · simpa [u] using tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  · intro w
    dsimp only [u]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- After collecting exponents modulo integers, factoring out analytic vanishing orders
selects a unique least exponent. -/
theorem leading_term_of_analytic_groups {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) (A : ι → ℂ → ℂ)
    (hA : ∀ i, AnalyticAt ℂ (A i) 0)
    (hN : ∀ i, ¬ ∀ᶠ z in 𝓝 0, A i z = 0)
    (hsep : ∀ i j, i ≠ j → ∀ n : ℤ, α i - α j ≠ n) :
    ∃ (ν : ℝ) (C : ℂ) (u : ℂ → ℂ), C ≠ 0 ∧ Tendsto u farLeft (𝓝 C) ∧
      ∀ᶠ w : ℂ in farLeft, (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) =
        Complex.exp ((ν : ℂ) * w) * u w := by
  classical
  have hfactor (i : ι) : ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, A i z = z ^ n * g z := by
    obtain ⟨n, g, hga, hgn, h⟩ := (hA i).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (hN i)
    exact ⟨n, g, hga, hgn, by simpa [smul_eq_mul] using h⟩
  choose n g hga hgn h using hfactor
  let β (i : ι) : ℝ := α i + n i
  have hβ : Function.Injective β := by
    intro i j hij
    by_contra hne
    apply hsep i j hne ((n j : ℤ) - (n i : ℤ))
    change α i + (n i : ℝ) = α j + (n j : ℝ) at hij
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    linarith
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ β Finset.univ_nonempty
  have hmin : ∀ i, i ≠ i₀ → β i₀ < β i := fun i hi =>
    lt_of_le_of_ne (hi₀ i (Finset.mem_univ i)) (fun e => hi (hβ e.symm))
  obtain ⟨u, hu, heu⟩ := leading_term β g (fun i => (hga i).continuousAt) i₀ hmin
  refine ⟨β i₀, g i₀ 0, u, hgn i₀, hu, ?_⟩
  have hcompose (i : ι) : ∀ᶠ w : ℂ in farLeft,
      A i (Complex.exp w) = Complex.exp w ^ n i * g i (Complex.exp w) :=
    exp_tendsto_zero_farLeft.eventually (h i)
  filter_upwards [eventually_all.mpr hcompose] with w hw
  rw [← heu w]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hw i, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast [β]
  ring



/-- Group any finite collection of real exponents by their fractional parts.
A sum with nonzero germ has a leading exponential on the full left tail. -/
theorem eventually_zero_or_leading_term {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (A : ι → ℂ → ℂ) (hA : ∀ i, AnalyticAt ℂ (A i) 0) :
    (∀ᶠ w : ℂ in farLeft, (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) = 0) ∨
    ∃ (ν : ℝ) (C : ℂ) (u : ℂ → ℂ), C ≠ 0 ∧ Tendsto u farLeft (𝓝 C) ∧
      ∀ᶠ w : ℂ in farLeft, (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) =
        Complex.exp ((ν : ℂ) * w) * u w := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · simp [Finset.univ_eq_empty]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i => ⌊α i⌋) Finset.univ_nonempty
  let m : ℤ := ⌊α i₀⌋
  let frac (i : ι) := Int.fract (α i)
  let k (i : ι) := (⌊α i⌋ - m).toNat
  let T := Finset.univ.image frac
  let G (b : ℝ) (t : ℂ) := ∑ i ∈ Finset.univ.filter (fun i => frac i = b), t ^ k i * A i t
  let S := T.filter (fun b => ¬ ∀ᶠ t in 𝓝 0, G b t = 0)
  have hm (i : ι) : m ≤ ⌊α i⌋ := hi₀ i (Finset.mem_univ i)
  have hk (i : ι) : (k i : ℤ) = ⌊α i⌋ - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm i))
  have hα (i : ι) : α i = m + frac i + k i := by
    have he := congrArg (fun n : ℤ => (n : ℝ)) (hk i)
    push_cast at he
    unfold frac
    linarith [Int.floor_add_fract (α i)]
  have hga (b : ℝ) : AnalyticAt ℂ (G b) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow (k i)).mul (hA i)
  have hgrp (w : ℂ) :
      (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) =
        Complex.exp ((m : ℂ) * w) *
          (∑ b ∈ T, Complex.exp ((b : ℂ) * w) * G b (Complex.exp w)) := by
    let term (i : ι) :=
      Complex.exp ((m : ℂ) * w) *
        (Complex.exp ((frac i : ℂ) * w) * (Complex.exp w ^ k i * A i (Complex.exp w)))
    calc
      _ = ∑ i, term i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [term]
        simp only [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
        congr 2
        have he := congrArg (fun x : ℝ => (x : ℂ)) (hα i)
        push_cast at he
        rw [he]
        ring
      _ = ∑ b ∈ T, ∑ i ∈ Finset.univ.filter (fun i => frac i = b), term i := by
        exact (Finset.sum_fiberwise_of_maps_to
          (g := frac) (fun i hi => Finset.mem_image_of_mem frac hi) term).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        dsimp only [G]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [term]
        rw [(Finset.mem_filter.mp hi).2]
  have hcollect (b : T) : ∀ᶠ w in farLeft, (b : ℝ) ∉ S → G b (Complex.exp w) = 0 := by
    by_cases hb : (b : ℝ) ∈ S
    · exact Eventually.of_forall fun w h => (h hb).elim
    · have he : ∀ᶠ t in 𝓝 0, G b t = 0 := by
        by_contra hn
        exact hb (Finset.mem_filter.mpr ⟨b.property, hn⟩)
      exact (exp_tendsto_zero_farLeft.eventually he).mono fun _ h _ => h
  have htrim : ∀ᶠ w in farLeft,
      (∑ i, Complex.exp ((α i : ℂ) * w) * A i (Complex.exp w)) =
        Complex.exp ((m : ℂ) * w) *
          (∑ b ∈ S, Complex.exp ((b : ℂ) * w) * G b (Complex.exp w)) := by
    filter_upwards [eventually_all.mpr hcollect] with w hw
    rw [hgrp w]
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hbs
    rw [hw ⟨b, hb⟩ hbs, mul_zero]
  by_cases hS : S.Nonempty
  · right
    let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hsep (b c : S) (hbc : b ≠ c) (n : ℤ) : (b : ℝ) - c ≠ (n : ℝ) := by
      intro he
      have hfrac (x : S) : 0 ≤ (x : ℝ) ∧ (x : ℝ) < 1 := by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp x.property).1
        rw [← hi]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [(hfrac b).1, (hfrac c).2]
      have hhi : (n : ℝ) < 1 := by linarith [(hfrac b).2, (hfrac c).1]
      have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
      have hhi' : n < 1 := by exact_mod_cast hhi
      have hn : n = 0 := by omega
      apply hbc
      apply Subtype.ext
      simpa [hn, sub_eq_zero] using he
    obtain ⟨ν, C, u, hC, hu, he⟩ := leading_term_of_analytic_groups
      (fun b : S => (b : ℝ)) (fun b => G b) (fun b => hga b)
      (fun b => (Finset.mem_filter.mp b.property).2) hsep
    refine ⟨m + ν, C, u, hC, hu, ?_⟩
    filter_upwards [htrim, he] with w hw hdom
    rw [Finset.sum_coe_sort S (fun b : ℝ => Complex.exp ((b : ℂ) * w) * G b (Complex.exp w))] at hdom
    rw [hw, hdom, ← mul_assoc, ← Complex.exp_add]
    push_cast
    rw [add_mul]
  · left
    have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa [hs] using htrim

/-- The leading exponent of a quotient is the difference of the two orders. -/
theorem quotient_leading_term {R Q u v : ℂ → ℂ} {p q : ℝ} {A B : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hu : Tendsto u farLeft (𝓝 A))
    (hv : Tendsto v farLeft (𝓝 B))
    (hR : ∀ᶠ w in farLeft, R w = Complex.exp ((p : ℂ) * w) * u w)
    (hQ : ∀ᶠ w in farLeft, Q w = Complex.exp ((q : ℂ) * w) * v w) :
    Tendsto (fun w => u w / v w) farLeft (𝓝 (A / B)) ∧ A / B ≠ 0 ∧
      ∀ᶠ w in farLeft, Q w ≠ 0 ∧ R w / Q w =
        Complex.exp (((p - q : ℝ) : ℂ) * w) * (u w / v w) := by
  refine ⟨hu.div hv hB, div_ne_zero hA hB, ?_⟩
  filter_upwards [hR, hQ, hv.eventually_ne hB] with w hwR hwQ hwv
  constructor
  · rw [hwQ]
    exact mul_ne_zero (Complex.exp_ne_zero _) hwv
  · rw [hwR, hwQ, mul_div_mul_comm, ← Complex.exp_sub]
    congr 2
    push_cast
    ring

/-- Nonnegative leading order gives a uniform bound along the left tail of the lift. -/
theorem norm_eventually_le_of_nonneg_order {f u : ℂ → ℂ} {ν : ℝ} {A : ℂ}
    (hν : 0 ≤ ν) (hu : Tendsto u farLeft (𝓝 A))
    (hf : ∀ᶠ w in farLeft, f w = Complex.exp ((ν : ℂ) * w) * u w) :
    ∀ᶠ w in farLeft, ‖f w‖ ≤ ‖A‖ + 1 := by
  have hre : Tendsto Complex.re farLeft atBot := tendsto_comap
  filter_upwards [hf, hu.norm.eventually_le_const (lt_add_one ‖A‖),
      hre.eventually_le_atBot (0 : ℝ)] with w hw hwu hre₀
  rw [hw, norm_mul, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdecay : Real.exp (ν * w.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν hre₀)
  exact (mul_le_mul_of_nonneg_right hdecay (norm_nonneg _)).trans (by simpa using hwu)

/-- Approaching the puncture in the coordinate disk corresponds to the left-tail filter. -/
theorem log_tendsto_farLeft : Tendsto Complex.log (𝓝[≠] (0 : ℂ)) farLeft := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ({0}ᶜ : Set ℂ) := self_mem_nhdsWithin
      exact he.mono fun z hz => norm_pos_iff.mpr (by simpa using hz)
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def, Complex.log_re] using Real.tendsto_log_nhdsGT_zero.comp hn

/-- The lifted leading term becomes the sectorial form in the original coordinate. -/
theorem principal_sector_form {R Q u : ℂ → ℂ} {ν : ℝ} {C : ℂ}
    (hu : Tendsto u farLeft (𝓝 C))
    (hRQ : ∀ᶠ w in farLeft, Q w ≠ 0 ∧ R w / Q w =
      Complex.exp ((ν : ℂ) * w) * u w) :
    Tendsto (u ∘ Complex.log) (𝓝[≠] (0 : ℂ)) (𝓝 C) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Q (Complex.log t) ≠ 0 ∧
        R (Complex.log t) / Q (Complex.log t) =
          Complex.exp ((ν : ℂ) * Complex.log t) * u (Complex.log t) :=
  ⟨hu.comp log_tendsto_farLeft, log_tendsto_farLeft.eventually hRQ⟩

end SectorialPole

open Filter Set Metric Complex
open scoped Topology BigOperators

namespace SectorialPole

open OMA.S_mo_512520

/-- In logarithmic coordinates the exact Lean power sum is a finite sum of the required form. -/
theorem powerSum_on_logarithmic_lift {m k : ℕ} (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (n : Fin m → ℤ) (V : Fin m → ℂ → ℂ) (w : ℂ) :
    powerSum c a (fun j => (n j : ℂ) * w + V j (Complex.exp w)) =
      ∑ i, Complex.exp ((((∑ j, a i j * (n j : ℝ)) : ℝ) : ℂ) * w) *
          (c i * Complex.exp (∑ j, (a i j : ℂ) * V j (Complex.exp w))) := by
  rw [powerSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Complex.exp_sum]
  have he : (∑ j, (a i j : ℂ) * ((n j : ℂ) * w + V j (Complex.exp w))) =
      (((∑ j, a i j * (n j : ℝ)) : ℝ) : ℂ) * w +
        (∑ j, (a i j : ℂ) * V j (Complex.exp w)) := by
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul]
  rw [he, Complex.exp_add]
  ring

theorem logarithmic_lift_coefficient_analytic {m : ℕ}
    (c : ℂ) (a : Fin m → ℝ) (V : Fin m → ℂ → ℂ)
    (hV : ∀ j, AnalyticAt ℂ (V j) 0) :
    AnalyticAt ℂ (fun t => c * Complex.exp (∑ j, (a j : ℂ) * V j t)) 0 := by
  apply analyticAt_const.mul
  apply AnalyticAt.cexp
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hV j)



/-- The exact power sum has a uniform leading term on a lift unless it vanishes there. -/
theorem lifted_powerSum_zero_or_leading_term {m k : ℕ} (c : Fin k → ℂ)
    (a : Fin k → Fin m → ℝ) (n : Fin m → ℤ) (V : Fin m → ℂ → ℂ)
    (hV : ∀ j, AnalyticAt ℂ (V j) 0) :
    (∀ᶠ w in farLeft, powerSum c a (fun j => (n j : ℂ) * w + V j (Complex.exp w)) = 0) ∨
    ∃ (ν : ℝ) (C : ℂ) (u : ℂ → ℂ), C ≠ 0 ∧ Tendsto u farLeft (𝓝 C) ∧
      ∀ᶠ w in farLeft,
        powerSum c a (fun j => (n j : ℂ) * w + V j (Complex.exp w)) =
          Complex.exp ((ν : ℂ) * w) * u w := by
  simpa only [powerSum_on_logarithmic_lift] using
    eventually_zero_or_leading_term (fun i => ∑ j, a i j * (n j : ℝ))
      (fun i t => c i * Complex.exp (∑ j, (a i j : ℂ) * V j t))
      (fun i => logarithmic_lift_coefficient_analytic (c i) (a i) V hV)

/-- Choose an analytic logarithm of a nonzero analytic germ with a prescribed value. -/
theorem exists_analytic_log_of_unit_germ {f : ℂ → ℂ} {L₀ : ℂ}
    (hf : AnalyticAt ℂ f 0) (h₀ : f 0 ≠ 0) (hL₀ : Complex.exp L₀ = f 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ L 0 = L₀ ∧
      ∀ᶠ t in 𝓝 0, Complex.exp (L t) = f t := by
  let g (t : ℂ) := f t / f 0
  let L (t : ℂ) := Complex.log (g t) + L₀
  have hg₀ : g 0 = 1 := div_self h₀
  have hg : AnalyticAt ℂ g 0 := hf.div analyticAt_const h₀
  refine ⟨L, (hg.clog (by rw [hg₀]; exact one_mem_slitPlane)).add analyticAt_const, ?_, ?_⟩
  · simp [L, hg₀]
  · have hgn : ∀ᶠ t in 𝓝 0, g t ≠ 0 :=
      hg.continuousAt.tendsto.eventually_ne (by rw [hg₀]; exact one_ne_zero)
    filter_upwards [hgn] with t ht
    change Complex.exp (Complex.log (g t) + L₀) = f t
    rw [Complex.exp_add, Complex.exp_log ht, hL₀]
    exact div_mul_cancel₀ (f t) h₀

/-- A nonzero meromorphic germ lifts to an integer multiple of w plus an analytic unit logarithm. -/
theorem exists_logarithmic_lift_of_meromorphic_germ {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (hfinite : meromorphicOrderAt f 0 ≠ ⊤) :
    ∃ (n : ℤ) (V : ℂ → ℂ), AnalyticAt ℂ V 0 ∧
      ∀ᶠ w in farLeft, Complex.exp ((n : ℂ) * w + V (Complex.exp w)) = f (Complex.exp w) := by
  let n := (meromorphicOrderAt f 0).untop₀
  obtain ⟨g, hga, hg₀, hgf⟩ := (meromorphicOrderAt_ne_top_iff hf).mp hfinite
  obtain ⟨V, hVa, -, hV⟩ := exists_analytic_log_of_unit_germ hga hg₀ (Complex.exp_log hg₀)
  refine ⟨n, V, hVa, ?_⟩
  have he : Tendsto Complex.exp farLeft (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨exp_tendsto_zero_farLeft, ?_⟩
    exact Eventually.of_forall fun w => by simp [Complex.exp_ne_zero w]
  filter_upwards [he.eventually hgf, exp_tendsto_zero_farLeft.eventually hV] with w hw hg
  rw [Complex.exp_add, Complex.exp_int_mul, hg]
  simpa [n, sub_zero, smul_eq_mul] using hw.symm

/-- A negative order on a logarithmic lift supplies all the witnesses of the exact conclusion
once the coordinate chart and the lifted logs have been constructed. -/
theorem sectorial_witness_of_negative_order
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m k l : ℕ} (G : Fin m → X → ℂ)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b : X × (Fin m → ℂ)) (p : X) (θ r angle ν : ℝ) (C : ℂ)
    (logs : ℂ → Fin m → ℂ) (R Q u : ℂ → ℂ)
    (hr : 0 < r) (hangle : 0 < angle) (hangle' : angle < Real.pi)
    (hν : ν < 0) (hC : C ≠ 0)
    (hchart : MapsTo
      (fun z => chartAt ℂ p p + Complex.exp ((θ : ℂ) * Complex.I) * z)
      (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hlog : ∀ j, AnalyticOnNhd ℂ (fun z => logs z j) (sector r angle))
    (hmem : ∀ z ∈ sector r angle,
      (fromLocalCoordinate p θ z, logs z) ∈ connectedComponentIn (logCover G) b)
    (hR : ∀ z ∈ sector r angle, powerSum c a (logs z) = R (Complex.log z))
    (hQ : ∀ z ∈ sector r angle, powerSum d e (logs z) = Q (Complex.log z))
    (hu : Tendsto u farLeft (𝓝 C))
    (hRQ : ∀ᶠ w in farLeft, Q w ≠ 0 ∧ R w / Q w =
      Complex.exp ((ν : ℂ) * w) * u w) :
    ∃ (p : X) (θ r angle ν : ℝ) (logs : ℂ → Fin m → ℂ) (u : ℂ → ℂ) (C : ℂ),
      0 < r ∧ 0 < angle ∧ angle < Real.pi ∧ ν < 0 ∧ C ≠ 0 ∧
      MapsTo (fun z => chartAt ℂ p p + Complex.exp ((θ : ℂ) * Complex.I) * z)
        (ball (0 : ℂ) r) (chartAt ℂ p).target ∧
      (∀ j, AnalyticOnNhd ℂ (fun z => logs z j) (sector r angle)) ∧
      (∀ z ∈ sector r angle,
        (fromLocalCoordinate p θ z, logs z) ∈ connectedComponentIn (logCover G) b ∧
        powerSum d e (logs z) ≠ 0 ∧
        powerSum c a (logs z) / powerSum d e (logs z) =
          Complex.exp ((ν : ℂ) * Complex.log z) * u z) ∧
      Tendsto u (𝓝[sector r angle] 0) (𝓝 C) := by
  obtain ⟨hlim, hevent⟩ := principal_sector_form hu hRQ
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hevent) with
    ⟨δ, hδ, hsmall⟩
  have hsubset : sector (min r δ) angle ⊆ sector r angle := by
    intro z hz
    exact ⟨hz.1, hz.2.1.trans_le (min_le_left _ _), hz.2.2⟩
  refine ⟨p, θ, min r δ, angle, ν, logs, u ∘ Complex.log, C,
    lt_min hr hδ, hangle, hangle', hν, hC, ?_, ?_, ?_, ?_⟩
  · exact hchart.mono_left (ball_subset_ball (min_le_left _ _))
  · exact fun j => (hlog j).mono hsubset
  · intro z hz
    have hz₀ : z ∈ ({0}ᶜ : Set ℂ) := by
      simpa using (norm_pos_iff.mp hz.1)
    have hzd : dist z (0 : ℂ) < δ := by
      rw [dist_zero_right]
      exact hz.2.1.trans_le (min_le_right _ _)
    obtain ⟨hqn, hratio⟩ := hsmall hzd hz₀
    refine ⟨hmem z (hsubset hz), ?_, ?_⟩
    · rwa [hQ z (hsubset hz)]
    · rw [hR z (hsubset hz), hQ z (hsubset hz)]
      exact hratio
  · apply hlim.mono_left
    apply nhdsWithin_mono
    intro z hz
    simpa using (norm_pos_iff.mp hz.1)


/-- Translation by a logarithm period fixes the projected value. -/
def logShift {X : Type*} {m : ℕ} (δ : Fin m → ℂ) (x : X × (Fin m → ℂ)) :
    X × (Fin m → ℂ) := (x.1, x.2 + δ)

theorem continuous_logShift {X : Type*} [TopologicalSpace X] {m : ℕ} (δ : Fin m → ℂ) :
    Continuous (logShift (X := X) δ) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem logShift_mapsTo_logCover {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : ℕ} {G : Fin m → X → ℂ} {δ : Fin m → ℂ} (hδ : ∀ j, Complex.exp (δ j) = 1) :
    MapsTo (logShift δ) (logCover G) (logCover G) := by
  intro x hx j
  exact ⟨(hx j).1, (hx j).2.1, by
    simp [logShift, Complex.exp_add, hδ j, (hx j).2.2]⟩

theorem logShift_preserves_component {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : ℕ} {G : Fin m → X → ℂ} {δ : Fin m → ℂ} (hδ : ∀ j, Complex.exp (δ j) = 1)
    {b x : X × (Fin m → ℂ)}
    (hx : x ∈ connectedComponentIn (logCover G) b)
    (hx' : logShift δ x ∈ connectedComponentIn (logCover G) b) :
    MapsTo (logShift δ) (connectedComponentIn (logCover G) b)
      (connectedComponentIn (logCover G) b) := by
  have hmaps := logShift_mapsTo_logCover (G := G) hδ
  have hsub := connectedComponentIn_mono (logShift δ x) hmaps.image_subset
  have hc := (continuous_logShift δ).continuousOn.mapsTo_connectedComponentIn
    (connectedComponentIn_subset _ _ hx)
  rw [← connectedComponentIn_eq hx] at hc
  intro w hw
  rw [connectedComponentIn_eq hx']
  exact hsub (hc hw)

/-- The logarithmic shifts that preserve a connected component act transitively in each fiber. -/
theorem exists_logShift_of_same_fiber {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : ℕ} {G : Fin m → X → ℂ} {b x y : X × (Fin m → ℂ)}
    (hx : x ∈ connectedComponentIn (logCover G) b)
    (hy : y ∈ connectedComponentIn (logCover G) b) (hproj : x.1 = y.1) :
    ∃ δ : Fin m → ℂ, (∀ j, Complex.exp (δ j) = 1) ∧ logShift δ x = y ∧
      MapsTo (logShift δ) (connectedComponentIn (logCover G) b)
        (connectedComponentIn (logCover G) b) := by
  let δ := y.2 - x.2
  have hxg := connectedComponentIn_subset _ _ hx
  have hyg := connectedComponentIn_subset _ _ hy
  have hδ (j : Fin m) : Complex.exp (δ j) = 1 := by
    change Complex.exp (y.2 j - x.2 j) = 1
    rw [Complex.exp_sub, (hxg j).2.2, (hyg j).2.2, ← hproj]
    exact div_self (hxg j).2.1
  have he : logShift δ x = y := by
    apply Prod.ext
    · exact hproj
    · funext j
      change x.2 j + (y.2 j - x.2 j) = y.2 j
      ring
  exact ⟨δ, hδ, he, logShift_preserves_component hδ hx (he ▸ hy)⟩

/-- Each monomial is multiplied by its own phase under a logarithm shift. -/
theorem powerSum_add_logs {m k : ℕ} (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (logs δ : Fin m → ℂ) :
    powerSum c a (logs + δ) =
      powerSum (fun i => c i * ∏ j, Complex.exp ((a i j : ℂ) * δ j)) a logs := by
  simp only [powerSum, Pi.add_apply, mul_add, Complex.exp_add, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring


theorem norm_monomial_phase {m : ℕ} (a : Fin m → ℝ) (δ : Fin m → ℂ)
    (hδ : ∀ j, Complex.exp (δ j) = 1) :
    ‖∏ j, Complex.exp ((a j : ℂ) * δ j)‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j hj
  have hr : (δ j).re = 0 := by
    have h := congrArg norm (hδ j)
    simpa only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] using h
  simp [Complex.norm_exp, Complex.mul_re, hr]

/-- A connected graph of valid logarithms remains in the component of its starting point. -/
theorem log_graph_mapsTo_component {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [ChartedSpace ℂ X] {m : ℕ} {G : Fin m → X → ℂ} {U : Set A}
    {F : A → X × (Fin m → ℂ)} {b : X × (Fin m → ℂ)} {a : A}
    (hU : IsPreconnected U) (hF : ContinuousOn F U)
    (hvalid : MapsTo F U (logCover G))
    (ha : a ∈ U) (hbase : F a ∈ connectedComponentIn (logCover G) b) :
    MapsTo F U (connectedComponentIn (logCover G) b) := by
  rw [connectedComponentIn_eq hbase]
  have hsub := (hU.image F hF).subset_connectedComponentIn (mem_image_of_mem F ha) hvalid.image_subset
  exact fun y hy => hsub (mem_image_of_mem F hy)

end SectorialPole

open Filter Set
open scoped Topology

namespace SectorialPole

/-- A property that holds in a punctured neighborhood holds in punctured neighborhoods
of nearby points. -/
theorem isOpen_setOf_puncturedGerm {X : Type*} [TopologicalSpace X] [T1Space X]
    (P : X → Prop) : IsOpen {x : X | ∀ᶠ y in 𝓝[≠] x, P y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, y ∈ ({x}ᶜ : Set X) → P y := eventually_nhdsWithin_iff.mp hx
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp h
  have ho : IsOpen U := hUo
  apply mem_of_superset (ho.mem_nhds hxU)
  intro y hy
  by_cases hyx : y = x
  · simpa [hyx] using hx
  · have hV : ∀ᶠ z in 𝓝 y, z ∈ U \ {x} :=
      (ho.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
    have hyP : ∀ᶠ z in 𝓝 y, P z := hV.mono fun z hz => hU hz.1 hz.2
    exact hyP.filter_mono nhdsWithin_le_nhds

/-- The zero and nonzero punctured germs cannot both occur in a connected space. -/
theorem eventually_ne_zero_of_punctured_germ_dichotomy {X A : Type*}
    [TopologicalSpace X] [T1Space X] [PreconnectedSpace X] [Zero A]
    (f : X → A) (hbot : ∀ x : X, (𝓝[≠] x).NeBot)
    (hlocal : ∀ x : X, (∀ᶠ y in 𝓝[≠] x, f y = 0) ∨ (∀ᶠ y in 𝓝[≠] x, f y ≠ 0))
    {x₀ : X} (hx₀ : ∀ᶠ y in 𝓝[≠] x₀, f y ≠ 0) :
    ∀ x : X, ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  let Z := {x : X | ∀ᶠ y in 𝓝[≠] x, f y = 0}
  have hdisj (x : X) (hn : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0) : x ∉ Z := by
    intro hz
    let : (𝓝[≠] x).NeBot := hbot x
    have hz' : ∀ᶠ y in 𝓝[≠] x, f y = 0 := hz
    obtain ⟨y, hy₁, hy₂⟩ := (hz'.and hn).exists
    exact hy₂ hy₁
  have he : Zᶜ = {x : X | ∀ᶠ y in 𝓝[≠] x, f y ≠ 0} := by
    ext x
    exact ⟨fun hx => (hlocal x).resolve_left hx, hdisj x⟩
  have hc : IsClopen Z :=
    ⟨isOpen_compl_iff.mp (he ▸ isOpen_setOf_puncturedGerm fun y => f y ≠ 0),
      isOpen_setOf_puncturedGerm fun y => f y = 0⟩
  have hZ : Z = ∅ := (isClopen_iff.mp hc).resolve_right fun h =>
    hdisj x₀ hx₀ ((Set.eq_univ_iff_forall.mp h) x₀)
  intro x
  have hx : x ∈ Zᶜ := by simp [hZ]
  rwa [he] at hx

end SectorialPole

open Filter Set Metric Complex
open scoped Topology

namespace SectorialPole

/-- Uniform convergence on the boundary of a disk controls convergence on the whole disk. -/
theorem exists_uniform_limit_on_disk {F : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ n, DifferentiableOn ℂ (F n) (closedBall z r))
    (hB : TendstoUniformlyOn F B atTop (sphere z r)) :
    ∃ H : ℂ → ℂ, TendstoUniformlyOn F H atTop (closedBall z r) ∧
      DifferentiableOn ℂ H (ball z r) := by
  classical
  have hclosure : closure (ball z r) = closedBall z r := closure_ball z hr.ne'
  have hfrontier : frontier (ball z r) = sphere z r := frontier_ball z hr.ne'
  have hc : UniformCauchySeqOn F atTop (closedBall z r) := by
    intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.mp hU
    have he := (Metric.tendstoUniformlyOn_iff.mp hB) (ε / 4) (by positivity)
    filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually he] with nm hm hn
    intro x hx
    apply hUε
    have hd : DiffContOnCl ℂ (fun w => F nm.1 w - F nm.2 w) (ball z r) := by
      apply DifferentiableOn.diffContOnCl
      rw [hclosure]
      exact (hF nm.1).sub (hF nm.2)
    have hbound (w : ℂ) (hw : w ∈ frontier (ball z r)) :
        ‖F nm.1 w - F nm.2 w‖ ≤ ε / 2 := by
      rw [hfrontier] at hw
      have h1 := hm w hw
      have h2 := hn w hw
      rw [← dist_eq_norm]
      linarith [dist_triangle_left (F nm.1 w) (F nm.2 w) (B w)]
    rw [dist_eq_norm]
    have hx' : x ∈ closure (ball z r) := by rwa [hclosure]
    exact lt_of_le_of_lt
      (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound hx')
      (by linarith)
  have hpt (x : ℂ) (hx : x ∈ closedBall z r) :
      ∃ y : ℂ, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
  let H (x : ℂ) := if hx : x ∈ closedBall z r then (hpt x hx).choose else 0
  have hlim : TendstoUniformlyOn F H atTop (closedBall z r) := by
    apply hc.tendstoUniformlyOn_of_tendsto
    intro x hx
    simpa only [H, dif_pos hx] using (hpt x hx).choose_spec
  refine ⟨H, hlim, ?_⟩
  exact (hlim.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hF n).mono ball_subset_closedBall) isOpen_ball

/-- A boundary limit of holomorphic quotients extends through the limiting denominator's zeros. -/
theorem exists_quotient_extension_of_boundary_limit
    {F P Q : ℕ → ℂ → ℂ} {B p q : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ n, DifferentiableOn ℂ (F n) (closedBall z r))
    (hB : TendstoUniformlyOn F B atTop (sphere z r))
    (hp : ∀ x ∈ closedBall z r, Tendsto (fun n => P n x) atTop (𝓝 (p x)))
    (hq : ∀ x ∈ closedBall z r, Tendsto (fun n => Q n x) atTop (𝓝 (q x)))
    (hrel : ∀ n x, x ∈ closedBall z r → F n x * Q n x = P n x) :
    ∃ H : ℂ → ℂ, TendstoUniformlyOn F H atTop (closedBall z r) ∧
      DifferentiableOn ℂ H (ball z r) ∧
      EqOn (fun x => H x * q x) p (closedBall z r) := by
  obtain ⟨H, hH, hHd⟩ := exists_uniform_limit_on_disk hr hF hB
  refine ⟨H, hH, hHd, ?_⟩
  intro x hx
  have h1 := (hH.tendsto_at hx).mul (hq x hx)
  have h2 : Tendsto (fun n => F n x * Q n x) atTop (𝓝 (p x)) := by
    simpa only [fun n => hrel n x hx] using hp x hx
  exact tendsto_nhds_unique h1 h2

end SectorialPole

open scoped BigOperators

namespace SectorialPole

/-- A relation between functions of distinct deck characters splits character by character. -/
theorem eq_zero_of_character_relation {ι Γ L : Type*}
    (T : Γ → L → L) (χ : ι → Γ → ℂ) (hχ : Function.Injective χ)
    (i₀ : ι) (s : Finset ι) (hi₀ : i₀ ∉ s) (f : ι → L → ℂ)
    (heig : ∀ i γ x, f i (T γ x) = χ i γ * f i x)
    (hzero : ∀ x, f i₀ x + ∑ i ∈ s, f i x = 0) : ∀ x, f i₀ x = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hzero
  | insert j s hjs ih =>
    have hne : i₀ ≠ j := by
      intro e
      exact hi₀ (e ▸ Finset.mem_insert_self _ _)
    have hnot : i₀ ∉ s := fun h => hi₀ (Finset.mem_insert_of_mem h)
    obtain ⟨γ, hγ⟩ := Function.ne_iff.mp (hχ.ne hne)
    let g (i : ι) (x : L) := (χ i γ - χ j γ) * f i x
    have hgeig (i : ι) (δ : Γ) (x : L) : g i (T δ x) = χ i δ * g i x := by
      simp only [g, heig]
      ring
    have hsum (x : L) : g i₀ x + ∑ i ∈ s, g i x = 0 := by
      have htx := hzero (T γ x)
      have hx := hzero x
      rw [Finset.sum_insert hjs] at htx hx
      simp_rw [heig] at htx
      simp only [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination htx - χ j γ * hx
    intro x
    have hx : g i₀ x = 0 := ih hnot g hgeig hsum x
    exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hγ)

/-- Finite sums of distinct deck characters cannot cancel unless every summand vanishes. -/
theorem eq_zero_of_character_sum {ι Γ L : Type*} [Fintype ι]
    (T : Γ → L → L) (χ : ι → Γ → ℂ) (hχ : Function.Injective χ)
    (f : ι → L → ℂ) (heig : ∀ i γ x, f i (T γ x) = χ i γ * f i x)
    (hzero : ∀ x, ∑ i, f i x = 0) : ∀ i x, f i x = 0 := by
  classical
  intro i
  apply eq_zero_of_character_relation T χ hχ i (Finset.univ.erase i)
    (Finset.notMem_erase i _) f heig
  intro x
  rw [Finset.add_sum_erase Finset.univ (fun j => f j x) (Finset.mem_univ i)]
  exact hzero x

/-- Nonzero phase multipliers preserve proportionality of the two character sums. -/
theorem ratio_const_of_phase_ratio_const {ι Γ L : Type*} [Fintype ι]
    (T : Γ → L → L) (χ : ι → Γ → ℂ) (hχ : Function.Injective χ)
    (P Q : ι → L → ℂ) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) (c : ℂ)
    (hP : ∀ i γ x, P i (T γ x) = χ i γ * P i x)
    (hQ : ∀ i γ x, Q i (T γ x) = χ i γ * Q i x)
    (h : ∀ x, (∑ i, a i * P i x) = c * (∑ i, a i * Q i x)) :
    ∀ x, (∑ i, P i x) = c * (∑ i, Q i x) := by
  let f (i : ι) (x : L) := a i * (P i x - c * Q i x)
  have heig (i : ι) (γ : Γ) (x : L) : f i (T γ x) = χ i γ * f i x := by
    simp only [f, hP, hQ]
    ring
  have hsum (x : L) : ∑ i, f i x = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib]
    have he : (∑ i, a i * (c * Q i x)) = c * (∑ i, a i * Q i x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [he, h x, sub_self]
  have hzero := eq_zero_of_character_sum T χ hχ f heig hsum
  intro x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (hzero i x)).resolve_left (ha i)

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def regular (f : X → ℂ) : Set X :=
  {x | AnalyticAt ℂ (inChart f x) (chartAt ℂ x x) ∧ f x ≠ 0}

def regularLocus {m : ℕ} (G : Fin m → X → ℂ) : Set X :=
  ⋂ j, regular (G j)

theorem analyticAt_chart_change [IsManifold 𝓘(ℂ, ℂ) ω X] {p q x : X}
    (hp : x ∈ (chartAt ℂ p).source) (hq : x ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) := by
  have hsource : chartAt ℂ p x ∈
      ((extChartAt 𝓘(ℂ, ℂ) p).symm ≫ extChartAt 𝓘(ℂ, ℂ) q).source := by
    simpa [extChartAt, PartialEquiv.trans_source, hp, hq,
      (chartAt ℂ p).left_inv hp] using (chartAt ℂ p).map_source hp
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) q p hsource
  have h' : ContDiffAt ℂ ω (chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) := by
    simpa [extChartAt, contDiffWithinAt_univ] using h
  exact h'.analyticAt

theorem analyticAt_inChart_of_mem_source [IsManifold 𝓘(ℂ, ℂ) ω X] {f : X → ℂ}
    {p q x : X} (hp : x ∈ (chartAt ℂ p).source) (hq : x ∈ (chartAt ℂ q).source)
    (h : AnalyticAt ℂ (inChart f q) (chartAt ℂ q x)) :
    AnalyticAt ℂ (inChart f p) (chartAt ℂ p x) := by
  have hg := analyticAt_chart_change hp hq
  have hh : AnalyticAt ℂ (inChart f q)
      ((chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p x)) := by
    simpa only [Function.comp_apply, (chartAt ℂ p).left_inv hp] using h
  apply (hh.comp hg).congr
  have hcont : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p x) :=
    (chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hp)
  have hs : ∀ᶠ z in 𝓝 (chartAt ℂ p x), (chartAt ℂ p).symm z ∈ (chartAt ℂ q).source := by
    apply hcont.tendsto.eventually
    rw [(chartAt ℂ p).left_inv hp]
    exact (chartAt ℂ q).open_source.mem_nhds hq
  filter_upwards [hs] with z hz
  simp only [inChart, Function.comp_apply, (chartAt ℂ q).left_inv hz]

theorem eventually_regular_of_inChart [IsManifold 𝓘(ℂ, ℂ) ω X] {f : X → ℂ}
    {p x : X} (hp : x ∈ (chartAt ℂ p).source)
    (h : AnalyticAt ℂ (inChart f p) (chartAt ℂ p x)) (hn : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ regular f := by
  let e := chartAt ℂ p
  have hc : ContinuousAt e x := e.continuousAt hp
  have ha := hc.tendsto.eventually h.eventually_analyticAt
  have hne : inChart f p (e x) ≠ 0 := by
    simpa [e, inChart, (chartAt ℂ p).left_inv hp] using hn
  have hn' := hc.tendsto.eventually (h.continuousAt.tendsto.eventually_ne hne)
  filter_upwards [e.open_source.mem_nhds hp, ha, hn'] with y hy hya hyn
  exact ⟨analyticAt_inChart_of_mem_source (mem_chart_source ℂ y) hy hya,
    by simpa [e, inChart, (chartAt ℂ p).left_inv hy] using hyn⟩

theorem isOpen_regular [IsManifold 𝓘(ℂ, ℂ) ω X] (f : X → ℂ) :
    IsOpen (regular f) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact eventually_regular_of_inChart (mem_chart_source ℂ x) hx.1 hx.2

/-- A chart takes punctured neighborhoods to punctured neighborhoods. -/
theorem tendsto_punctured_partialHomeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : OpenPartialHomeomorph A B)
    {x : A} (hx : x ∈ e.source) : Tendsto e (𝓝[≠] x) (𝓝[≠] e x) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hs : ∀ᶠ y in 𝓝[≠] x, y ∈ e.source :=
    nhdsWithin_le_nhds (e.open_source.mem_nhds hx)
  filter_upwards [hs, self_mem_nhdsWithin (s := ({x}ᶜ : Set A))] with y hy hne
  exact fun h => hne (e.injOn hy hx h)

theorem punctured_nhds_neBot (x : X) : (𝓝[≠] x).NeBot := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have ht := tendsto_punctured_partialHomeomorph e.symm (e.map_source hx)
  rw [e.left_inv hx] at ht
  exact ht.neBot

theorem meromorphic_zero_or_nonzero {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) :
    (∀ᶠ y in 𝓝[≠] z, f y = 0) ∨ (∀ᶠ y in 𝓝[≠] z, f y ≠ 0) := by
  by_cases hz : meromorphicOrderAt f z = ⊤
  · exact Or.inl (meromorphicOrderAt_eq_top_iff.mp hz)
  · obtain ⟨g, hga, hg₀, hgf⟩ := (meromorphicOrderAt_ne_top_iff hf).mp hz
    right
    have hgn : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
      (hga.continuousAt.tendsto.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [hgf, hgn, self_mem_nhdsWithin (s := ({z}ᶜ : Set ℂ))] with y hy hyn hyz
    rw [hy, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hyz)) hyn

theorem eventually_regular_of_meromorphic [T2Space X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (f : X → ℂ)
    (hf : ∀ x, MeromorphicAt (inChart f x) (chartAt ℂ x x)) (hn : (regular f).Nonempty) :
    ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∈ regular f := by
  have hchart (x : X) :
      Tendsto (chartAt ℂ x) (𝓝[≠] x) (𝓝[≠] chartAt ℂ x x) :=
    tendsto_punctured_partialHomeomorph _ (mem_chart_source ℂ x)
  have hsource (x : X) : ∀ᶠ y in 𝓝[≠] x, y ∈ (chartAt ℂ x).source :=
    nhdsWithin_le_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  obtain ⟨x₀, hx₀⟩ := hn
  have hreg₀ : ∀ᶠ y in 𝓝[≠] x₀, y ∈ regular f :=
    nhdsWithin_le_nhds ((isOpen_regular f).mem_nhds hx₀)
  have hne := eventually_ne_zero_of_punctured_germ_dichotomy f punctured_nhds_neBot
    (fun x => by
      rcases meromorphic_zero_or_nonzero (hf x) with hz | hz
      · left
        filter_upwards [(hchart x).eventually hz, hsource x] with y hy hs
        simpa [inChart, (chartAt ℂ x).left_inv hs] using hy
      · right
        filter_upwards [(hchart x).eventually hz, hsource x] with y hy hs
        simpa [inChart, (chartAt ℂ x).left_inv hs] using hy) (hreg₀.mono fun _ hy => hy.2)
  intro x
  filter_upwards [(hchart x).eventually (hf x).eventually_analyticAt, hsource x,
    hne x] with y hy hs hyn
  exact ⟨analyticAt_inChart_of_mem_source (mem_chart_source ℂ y) hs hy, hyn⟩

theorem isOpen_regularLocus [IsManifold 𝓘(ℂ, ℂ) ω X] {m : ℕ} (G : Fin m → X → ℂ) :
    IsOpen (regularLocus G) :=
  isOpen_iInter_of_finite fun j => isOpen_regular (G j)

theorem eventually_regularLocus [T2Space X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {m : ℕ} (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, (regular (G j)).Nonempty) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ regularLocus G := by
  simpa [regularLocus, Set.mem_iInter] using
    (Filter.eventually_all.mpr fun j =>
      eventually_regular_of_meromorphic (G j) (hMeromorphic j) (hNonzero j) x)

theorem finite_compl_regularLocus [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {m : ℕ} (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, (regular (G j)).Nonempty) :
    (regularLocus G)ᶜ.Finite := by
  classical
  by_contra! h
  obtain ⟨x, hx, hxacc⟩ := exists_nhds_ne_inf_principal_neBot
    (isOpen_regularLocus G).isClosed_compl.isCompact h
  have hreg := eventually_regularLocus G hMeromorphic hNonzero x
  have hreg' := hreg.filter_mono
    (inf_le_left : 𝓝[≠] x ⊓ 𝓟 (regularLocus G)ᶜ ≤ 𝓝[≠] x)
  have hnot : ∀ᶠ y in 𝓝[≠] x ⊓ 𝓟 (regularLocus G)ᶜ, y ∈ (regularLocus G)ᶜ :=
    (show ∀ᶠ y in 𝓟 (regularLocus G)ᶜ, y ∈ (regularLocus G)ᶜ from mem_principal_self _).filter_mono inf_le_right
  obtain ⟨y, hy, hny⟩ := (hreg'.and hnot).exists
  exact hny hy

end SectorialPole

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

noncomputable def logGraph {m : ℕ} (p : X) (L : ℂ → Fin m → ℂ)
    (z : ℂ) : X × (Fin m → ℂ) :=
  ((chartAt ℂ p).symm z, L z)

theorem mem_regularLocus_of_logCover {m : ℕ} {G : Fin m → X → ℂ}
    {b : X × (Fin m → ℂ)} (hb : b ∈ logCover G) :
    b.1 ∈ regularLocus G :=
  Set.mem_iInter.mpr fun j => ⟨(hb j).1, (hb j).2.1⟩

/-- Coordinate neighborhoods of the chosen component are graphs of analytic logarithms. -/
theorem exists_local_log_graph {m : ℕ} {G : Fin m → X → ℂ}
    {b b₀ : X × (Fin m → ℂ)} (hb : b ∈ connectedComponentIn (logCover G) b₀) :
    ∃ (r : ℝ) (L : ℂ → Fin m → ℂ), 0 < r ∧
      ball (chartAt ℂ b.1 b.1) r ⊆ (chartAt ℂ b.1).target ∧
      (∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ b.1 b.1) r)) ∧
      logGraph b.1 L (chartAt ℂ b.1 b.1) = b ∧
      MapsTo (logGraph b.1 L) (ball (chartAt ℂ b.1 b.1) r)
        (connectedComponentIn (logCover G) b₀) ∧
      ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b,
        chartAt ℂ b.1 y.1 ∈ ball (chartAt ℂ b.1 b.1) r ∧
          logGraph b.1 L (chartAt ℂ b.1 y.1) = y := by
  classical
  let U := connectedComponentIn (logCover G) b₀
  let e := chartAt ℂ b.1
  let z₀ := e b.1
  have hsource : b.1 ∈ e.source := mem_chart_source ℂ b.1
  have htarget : z₀ ∈ e.target := e.map_source hsource
  have hz₀ : e.symm z₀ = b.1 := e.left_inv hsource
  have hb' : b ∈ logCover G := connectedComponentIn_subset _ _ hb
  have ha (j : Fin m) : AnalyticAt ℂ (fun z => inChart (G j) b.1 z / G j b.1) z₀ :=
    (hb' j).1.div analyticAt_const (hb' j).2.1
  let g (j : Fin m) (z : ℂ) := inChart (G j) b.1 z / G j b.1
  have hg₀ (j : Fin m) : g j z₀ = 1 := by
    simp [g, inChart, show (chartAt ℂ b.1).symm z₀ = b.1 from hz₀, (hb' j).2.1]
  let L (z : ℂ) (j : Fin m) := Complex.log (g j z) + b.2 j
  have hL (j : Fin m) : AnalyticAt ℂ (fun z => L z j) z₀ :=
    ((ha j).clog (by change g j z₀ ∈ Complex.slitPlane; rw [hg₀ j]; exact Complex.one_mem_slitPlane)).add analyticAt_const
  have hL₀ : L z₀ = b.2 := by
    funext j
    simp [L, hg₀]
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ e.target ∧ e.symm z ∈ regularLocus G ∧
      ∀ j, AnalyticAt ℂ (fun t => L t j) z := by
    have hreg : e.symm z₀ ∈ regularLocus G := hz₀ ▸ mem_regularLocus_of_logCover hb'
    exact (show ∀ᶠ z in 𝓝 z₀, z ∈ e.target from e.open_target.mem_nhds htarget).and <|
      ((e.continuousAt_symm htarget).tendsto.eventually
        ((isOpen_regularLocus G).mem_nhds hreg)).and <|
        Filter.eventually_all.mpr fun j => (hL j).eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hballtarget : ball z₀ r ⊆ e.target := fun z hz => (hball hz).1
  have hballL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball z₀ r) :=
    fun j z hz => (hball hz).2.2 j
  have hF₀ : logGraph b.1 L z₀ = b := Prod.ext hz₀ hL₀
  refine ⟨r, L, hr, hballtarget, hballL, hF₀, ?_, ?_⟩
  · apply log_graph_mapsTo_component (convex_ball z₀ r).isPreconnected
      ((e.continuousOn_symm.mono hballtarget).prodMk
        (continuousOn_pi.mpr fun j => (hballL j).continuousOn))
    · intro z hz j
      have hreg := Set.mem_iInter.mp (hball hz).2.1 j
      refine ⟨hreg.1, hreg.2, ?_⟩
      have hgj : g j z ≠ 0 := div_ne_zero hreg.2 (hb' j).2.1
      change Complex.exp (Complex.log (g j z) + b.2 j) = G j (e.symm z)
      rw [
        Complex.exp_add, Complex.exp_log hgj, (hb' j).2.2]
      exact div_mul_cancel₀ (G j (e.symm z)) (hb' j).2.1
    · exact mem_ball_self hr
    · change logGraph b.1 L z₀ ∈ U
      rwa [hF₀]
  · have hbsource : ∀ᶠ y : X × (Fin m → ℂ) in 𝓝[U] b, y.1 ∈ e.source :=
      (continuous_fst.continuousAt.tendsto.eventually (e.open_source.mem_nhds hsource)).filter_mono
        nhdsWithin_le_nhds
    have hbball : ∀ᶠ y : X × (Fin m → ℂ) in 𝓝[U] b, e y.1 ∈ ball z₀ r :=
      (((e.continuousAt hsource).comp continuous_fst.continuousAt).tendsto.eventually
        (ball_mem_nhds z₀ hr)).filter_mono nhdsWithin_le_nhds
    have hclose : ∀ᶠ y : X × (Fin m → ℂ) in 𝓝[U] b,
        ∀ j, -(Real.pi) < (y.2 j - b.2 j).im ∧ (y.2 j - b.2 j).im < Real.pi := by
      refine Filter.eventually_all.mpr fun j => ?_
      have hcont : Continuous (fun y : X × (Fin m → ℂ) => (y.2 j - b.2 j).im) :=
        Complex.continuous_im.comp (((continuous_apply j).comp continuous_snd).sub continuous_const)
      have hmem : Set.Ioo (-Real.pi) Real.pi ∈
          𝓝 ((b.2 j - b.2 j).im) := by
        simp only [sub_self, Complex.zero_im]
        exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
      exact (hcont.continuousAt.tendsto.eventually hmem).filter_mono nhdsWithin_le_nhds
    filter_upwards [hbsource, hbball, hclose, self_mem_nhdsWithin (s := U)] with y hys hyr hyclose hy
    refine ⟨hyr, Prod.ext (e.left_inv hys) ?_⟩
    funext j
    have hy' : y ∈ logCover G := connectedComponentIn_subset _ _ hy
    have hexp : Complex.exp (y.2 j - b.2 j) = g j (e y.1) := by
      rw [Complex.exp_sub, (hy' j).2.2, (hb' j).2.2]
      change G j y.1 / G j b.1 = G j (e.symm (e y.1)) / G j b.1
      rw [e.left_inv hys]
    change Complex.log (g j (e y.1)) + b.2 j = y.2 j
    rw [← hexp, Complex.log_exp (hyclose j).1 (hyclose j).2.le, sub_add_cancel]

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- On a small deleted coordinate disk each meromorphic input is an integer
power of the coordinate times a unit with an analytic logarithm. -/
theorem exists_local_meromorphic_log_data [T2Space X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {m : ℕ} (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, (regular (G j)).Nonempty) (p : X) :
    ∃ (r : ℝ) (n : Fin m → ℤ) (V : Fin m → ℂ → ℂ), 0 < r ∧
      MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target ∧
      (∀ j, AnalyticOnNhd ℂ (V j) (ball 0 r)) ∧
      ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
        (chartAt ℂ p).symm (chartAt ℂ p p + t) ∈ regularLocus G ∧
          ∀ j, G j ((chartAt ℂ p).symm (chartAt ℂ p p + t)) =
            t ^ (n j) * Complex.exp (V j t) := by
  classical
  let E := chartAt ℂ p
  let z₀ := E p
  have hp : p ∈ E.source := mem_chart_source ℂ p
  have htarget : z₀ ∈ E.target := E.map_source hp
  have hpre : Tendsto E.symm (𝓝[≠] z₀) (𝓝[≠] p) := by
    have he : E.symm z₀ = p := E.left_inv hp
    simpa only [he] using
      tendsto_punctured_partialHomeomorph E.symm htarget
  have hshift : Tendsto (fun t : ℂ => z₀ + t) (𝓝[≠] 0) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℂ => z₀ + t) := continuous_const.add continuous_id
      simpa using hcont.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ))] with t ht
      simpa using ht
  have hreg := hpre.eventually (eventually_regularLocus G hMeromorphic hNonzero p)
  have hLog (j : Fin m) : ∃ (n : ℤ) (V : ℂ → ℂ), AnalyticAt ℂ V 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        inChart (G j) p (z₀ + t) = t ^ n * Complex.exp (V t) := by
    have hfinite : meromorphicOrderAt (inChart (G j) p) z₀ ≠ ⊤ := by
      intro ht
      have hz := meromorphicOrderAt_eq_top_iff.mp ht
      obtain ⟨z, hr, hz⟩ := (hreg.and hz).exists
      exact (Set.mem_iInter.mp hr j).2 hz
    obtain ⟨g, hga, hgn, hfac⟩ := (meromorphicOrderAt_ne_top_iff (hMeromorphic j p)).mp hfinite
    let g₀ (t : ℂ) := g (z₀ + t)
    have ha : AnalyticAt ℂ g₀ 0 := by
      have hlt : AnalyticAt ℂ (fun t : ℂ => z₀ + t) 0 := analyticAt_const.add analyticAt_id
      have hgu : AnalyticAt ℂ g (z₀ + 0) := by simpa using hga
      exact hgu.comp hlt
    have hn₀ : g₀ 0 ≠ 0 := by simpa [g₀] using hgn
    obtain ⟨V, hVa, -, hV⟩ := exists_analytic_log_of_unit_germ ha hn₀ (Complex.exp_log hn₀)
    refine ⟨(meromorphicOrderAt (inChart (G j) p) z₀).untop₀, V, hVa, ?_⟩
    filter_upwards [hshift.eventually hfac, hV.filter_mono nhdsWithin_le_nhds] with t ht hlog
    change inChart (G j) p (z₀ + t) = (z₀ + t - z₀) ^
      (meromorphicOrderAt (inChart (G j) p) z₀).untop₀ • g (z₀ + t) at ht
    simpa only [g₀, hlog, smul_eq_mul, add_sub_cancel_left] using ht
  choose n V hVa hV using hLog
  have hpunct : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      E.symm (z₀ + t) ∈ regularLocus G ∧
        ∀ j, G j (E.symm (z₀ + t)) = t ^ (n j) * Complex.exp (V j t) :=
    (hshift.eventually hreg).and (Filter.eventually_all.mpr hV)
  have hc : Continuous (fun t : ℂ => z₀ + t) := continuous_const.add continuous_id
  have htar₀ : z₀ + (0 : ℂ) ∈ E.target := by simpa using htarget
  have hnear := (hc.continuousAt.tendsto.eventually (E.open_target.mem_nhds htar₀)).and <|
    (Filter.eventually_all.mpr fun j => (hVa j).eventually_analyticAt).and <|
      eventually_nhdsWithin_iff.mp hpunct
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, n, V, hr, fun t ht => (hball ht).1, fun j t ht => (hball ht).2.1 j, ?_⟩
  exact fun t ht htn => (hball ht).2.2 htn

/-- Match a half-plane lift to an arbitrary starting point by shifting its unit logarithms. -/
theorem exists_halfPlane_log_lift [IsManifold 𝓘(ℂ, ℂ) ω X]
    {m : ℕ} {G : Fin m → X → ℂ} {p : X} {r : ℝ} {n : Fin m → ℤ}
    {V : Fin m → ℂ → ℂ}
    (hchart : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hVa : ∀ j, AnalyticOnNhd ℂ (V j) (ball 0 r))
    (hdata : ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      (chartAt ℂ p).symm (chartAt ℂ p p + t) ∈ regularLocus G ∧
        ∀ j, G j ((chartAt ℂ p).symm (chartAt ℂ p p + t)) =
          t ^ (n j) * Complex.exp (V j t))
    {b b₀ : X × (Fin m → ℂ)} {w₀ : ℂ}
    (hb : b ∈ connectedComponentIn (logCover G) b₀)
    (hw₀ : Real.exp w₀.re < r)
    (hb₀ : (chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp w₀) = b.1) :
    ∃ W : Fin m → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r)) ∧
      (fun j => (n j : ℂ) * w₀ + W j (Complex.exp w₀)) = b.2 ∧
      MapsTo (fun w : ℂ =>
        ((chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp w),
          fun j => (n j : ℂ) * w + W j (Complex.exp w)))
        {w : ℂ | Real.exp w.re < r} (connectedComponentIn (logCover G) b₀) := by
  let E := chartAt ℂ p
  have hb' : b ∈ logCover G := connectedComponentIn_subset _ _ hb
  have ht (w : ℂ) (hw : Real.exp w.re < r) : Complex.exp w ∈ ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_exp] using hw
  let δ (j : Fin m) : ℂ := b.2 j - ((n j : ℂ) * w₀ + V j (Complex.exp w₀))
  let W (j : Fin m) (t : ℂ) := V j t + δ j
  have hδ (j : Fin m) : Complex.exp (δ j) = 1 := by
    have h := (hdata (Complex.exp w₀) (ht w₀ hw₀) (Complex.exp_ne_zero w₀)).2 j
    rw [hb₀] at h
    change Complex.exp (b.2 j - ((n j : ℂ) * w₀ + V j (Complex.exp w₀))) = 1
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul, (hb' j).2.2, ← h]
    exact div_self (hb' j).2.1
  have hWa : ∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r) := by
    intro j t ht
    exact (hVa j t ht).add analyticAt_const
  have hW₀ : (fun j => (n j : ℂ) * w₀ + W j (Complex.exp w₀)) = b.2 := by
    funext j
    simp only [W, δ]
    abel
  refine ⟨W, hWa, hW₀, ?_⟩
  have hr : 0 < r := (Real.exp_pos _).trans hw₀
  have hset : {w : ℂ | Real.exp w.re < r} = {w : ℂ | w.re < Real.log r} := by
    ext w
    exact (Real.lt_log_iff_exp_lt hr).symm
  let F (w : ℂ) : X × (Fin m → ℂ) :=
    (E.symm (E p + Complex.exp w), fun j => (n j : ℂ) * w + W j (Complex.exp w))
  have hFc : ContinuousOn F {w : ℂ | Real.exp w.re < r} := by
    apply ContinuousOn.prodMk
    · exact E.continuousOn_symm.comp (continuous_const.add Complex.continuous_exp).continuousOn
        (fun w hw => hchart (ht w hw))
    · apply continuousOn_pi.mpr
      intro j
      exact (continuous_const.mul continuous_id).continuousOn.add
        ((hWa j).continuousOn.comp Complex.continuous_exp.continuousOn fun w hw => ht w hw)
  have hvalid : MapsTo F {w : ℂ | Real.exp w.re < r} (logCover G) := by
    intro w hw j
    obtain ⟨hreg, hG⟩ := hdata (Complex.exp w) (ht w hw) (Complex.exp_ne_zero w)
    have h := Set.mem_iInter.mp hreg j
    refine ⟨h.1, h.2, ?_⟩
    change Complex.exp ((n j : ℂ) * w + (V j (Complex.exp w) + δ j)) = _
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_add, hδ, mul_one, ← hG j]
  have hconn : IsPreconnected {w : ℂ | Real.exp w.re < r} := by
    rw [hset]
    exact (convex_halfSpace_lt (𝕜 := ℝ) Complex.reLm.isLinear (Real.log r)).isPreconnected
  have hF₀ : F w₀ = b := Prod.ext hb₀ hW₀
  have hbase : F w₀ ∈ connectedComponentIn (logCover G) b₀ := by rwa [hF₀]
  exact log_graph_mapsTo_component hconn hFc hvalid hw₀ hbase

end SectorialPole

open Filter Set Metric Complex
open scoped Topology

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def hasSectorialPole {m k l : ℕ} (G : Fin m → X → ℂ)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ) (b : X × (Fin m → ℂ)) : Prop :=
  ∃ (p : X) (θ r angle ν : ℝ) (logs : ℂ → Fin m → ℂ) (u : ℂ → ℂ) (C : ℂ),
    0 < r ∧ 0 < angle ∧ angle < Real.pi ∧ ν < 0 ∧ C ≠ 0 ∧
    MapsTo (fun z => chartAt ℂ p p + Complex.exp ((θ : ℂ) * Complex.I) * z)
      (ball (0 : ℂ) r) (chartAt ℂ p).target ∧
    (∀ j, AnalyticOnNhd ℂ (fun z => logs z j) (sector r angle)) ∧
    (∀ z ∈ sector r angle,
      (fromLocalCoordinate p θ z, logs z) ∈ connectedComponentIn (logCover G) b ∧
      powerSum d e (logs z) ≠ 0 ∧
      powerSum c a (logs z) / powerSum d e (logs z) =
        Complex.exp ((ν : ℂ) * Complex.log z) * u z) ∧
    Tendsto u (𝓝[sector r angle] 0) (𝓝 C)

theorem slitPlane_of_mem_sector_half_pi {r : ℝ} {z : ℂ}
    (hz : z ∈ sector r (Real.pi / 2)) : z ∈ Complex.slitPlane := by
  have hn : z ≠ 0 := norm_pos_iff.mp hz.1
  have ha := abs_lt.mp hz.2.2
  have hcos := Real.cos_pos_of_mem_Ioo (show Complex.arg z ∈
    Ioo (-(Real.pi / 2)) (Real.pi / 2) from ha)
  have hpos : 0 < z.re := by
    rw [Complex.cos_arg hn] at hcos
    exact (div_pos_iff_of_pos_right hz.1).mp hcos
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

/-- A logarithm half-plane gives either an identically zero denominator germ,
a sectorial pole, or a bounded quotient in the far-left tail. -/
theorem pole_or_eventually_bounded_lift {m k l : ℕ} (G : Fin m → X → ℂ)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b : X × (Fin m → ℂ)) (p : X) {r : ℝ} (hr : 0 < r)
    (n : Fin m → ℤ) (W : Fin m → ℂ → ℂ)
    (hchart : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hWa : ∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r))
    (hlift : MapsTo (fun w : ℂ =>
      ((chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp w),
        fun j => (n j : ℂ) * w + W j (Complex.exp w)))
      {w : ℂ | Real.exp w.re < r} (connectedComponentIn (logCover G) b)) :
    let logs := fun (w : ℂ) j => (n j : ℂ) * w + W j (Complex.exp w)
    (∀ᶠ w in farLeft, powerSum d e (logs w) = 0) ∨
      hasSectorialPole G c a d e b ∨
      ∃ B : ℝ, ∀ᶠ w in farLeft, powerSum d e (logs w) ≠ 0 ∧
        ‖powerSum c a (logs w) / powerSum d e (logs w)‖ ≤ B := by
  intro logs
  let R (w : ℂ) := powerSum c a (logs w)
  let Q (w : ℂ) := powerSum d e (logs w)
  have hW₀ (j : Fin m) : AnalyticAt ℂ (W j) 0 := hWa j 0 (mem_ball_self hr)
  rcases lifted_powerSum_zero_or_leading_term d e n W hW₀ with hQ | ⟨q, B, v, hB, hv, hQ⟩
  · exact Or.inl hQ
  have hQne : ∀ᶠ w in farLeft, Q w ≠ 0 := by
    filter_upwards [hQ, hv.eventually_ne hB] with w hw hn
    change powerSum d e (fun j => (n j : ℂ) * w + W j (Complex.exp w)) ≠ 0
    rw [hw]
    exact mul_ne_zero (Complex.exp_ne_zero _) hn
  right
  rcases lifted_powerSum_zero_or_leading_term c a n W hW₀ with hR | ⟨s, A, u, hA, hu, hR⟩
  · right
    refine ⟨0, ?_⟩
    filter_upwards [hQne, hR] with w hqn hrz
    refine ⟨hqn, ?_⟩
    change ‖powerSum c a (fun j => (n j : ℂ) * w + W j (Complex.exp w)) / Q w‖ ≤ 0
    simp [hrz]
  obtain ⟨hlim, hne, heq⟩ := quotient_leading_term (R := R) (Q := Q) hA hB hu hv hR hQ
  by_cases hneg : s - q < 0
  · left
    let angle := Real.pi / 2
    let L (t : ℂ) (j : Fin m) := (n j : ℂ) * Complex.log t + W j t
    have htball {t : ℂ} (ht : t ∈ sector r angle) : t ∈ ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using ht.2.1
    have htn {t : ℂ} (ht : t ∈ sector r angle) : t ≠ 0 := norm_pos_iff.mp ht.1
    have hlogs {t : ℂ} (ht : t ∈ sector r angle) : logs (Complex.log t) = L t := by
      simp only [logs, L, Complex.exp_log (htn ht)]
    exact sectorial_witness_of_negative_order G c a d e b p 0 r angle (s - q) (A / B)
      L R Q (fun w => u w / v w) hr (by dsimp [angle]; positivity)
      (by dsimp [angle]; linarith [Real.pi_pos]) hneg hne
      (by simpa using hchart)
      (fun j t ht => ((analyticAt_const.mul
        (analyticAt_id.clog (slitPlane_of_mem_sector_half_pi ht))).add (hWa j t (htball ht))))
      (fun t ht => by
        have hwt : Real.exp (Complex.log t).re < r := by
          rw [← Complex.norm_exp, Complex.exp_log (htn ht)]
          exact ht.2.1
        simpa [fromLocalCoordinate, Complex.exp_log (htn ht), ← hlogs ht, logs] using
          hlift (show Complex.log t ∈ {w : ℂ | Real.exp w.re < r} from hwt))
      (fun t ht => congrArg (powerSum c a) (hlogs ht).symm)
      (fun t ht => congrArg (powerSum d e) (hlogs ht).symm) hlim heq
  · right
    exact ⟨‖A / B‖ + 1, hQne.and
      (norm_eventually_le_of_nonneg_order (le_of_not_gt hneg) hlim (heq.mono fun _ h => h.2))⟩

end SectorialPole

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

def BranchAnalytic {m : ℕ} (U : Set (X × (Fin m → ℂ)))
    (f : X × (Fin m → ℂ) → ℂ) : Prop :=
  ∀ b ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ b.1 b.1) ∧
    ∀ᶠ y in 𝓝[U] b, f y = g (chartAt ℂ b.1 y.1)

/-- Pull a germ in the coordinate disk back through the projection. -/
theorem tendsto_branch_coordinate {m : ℕ} {U : Set (X × (Fin m → ℂ))}
    (b : X × (Fin m → ℂ)) :
    Tendsto (fun y : X × (Fin m → ℂ) => chartAt ℂ b.1 y.1) (𝓝[U] b)
      (𝓝 (chartAt ℂ b.1 b.1)) :=
  (((chartAt ℂ b.1).continuousAt (mem_chart_source ℂ b.1)).comp
    continuous_fst.continuousAt).tendsto.mono_left nhdsWithin_le_nhds

theorem analyticAt_powerSum_comp {m k : ℕ} (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    {L : ℂ → Fin m → ℂ} {z : ℂ} (hL : ∀ j, AnalyticAt ℂ (fun t => L t j) z) :
    AnalyticAt ℂ (fun t => powerSum c a (L t)) z := by
  unfold powerSum
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro j hj
  exact (analyticAt_const.mul (hL j)).cexp

set_option maxHeartbeats 700000 in
theorem branchAnalytic_powerSum {m k : ℕ} {G : Fin m → X → ℂ}
    (b₀ : X × (Fin m → ℂ)) (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ) :
    BranchAnalytic (connectedComponentIn (logCover G) b₀) (fun b => powerSum c a b.2) := by
  unfold BranchAnalytic
  intro b hb
  obtain ⟨r, L, hr, _, hL, _, _, hevent⟩ :=
    exists_local_log_graph (G := G) (b := b) (b₀ := b₀) hb
  have hA (j : Fin m) : AnalyticAt ℂ (fun t => L t j) (chartAt ℂ b.1 b.1) :=
    hL j _ (mem_ball_self hr)
  refine ⟨fun t => powerSum c a (L t), analyticAt_powerSum_comp c a hA, ?_⟩
  filter_upwards [hevent] with y hy
  have hlogs := congrArg Prod.snd hy.2
  change L (chartAt ℂ b.1 y.1) = y.2 at hlogs
  rw [hlogs]

theorem BranchAnalytic.continuousOn {m : ℕ} {U : Set (X × (Fin m → ℂ))}
    {f : X × (Fin m → ℂ) → ℂ} (hf : BranchAnalytic U f) : ContinuousOn f U := by
  intro b hb
  obtain ⟨g, hg, heq⟩ := hf b hb
  have hval : f b = g (chartAt ℂ b.1 b.1) := (eventually_nhdsWithin_iff.mp heq).self_of_nhds hb
  change Tendsto f (𝓝[U] b) (𝓝 (f b))
  rw [hval]
  exact (hg.continuousAt.tendsto.comp (tendsto_branch_coordinate b)).congr'
    (heq.mono fun y hy => hy.symm)

theorem log_graph_tendsto {m : ℕ} {G : Fin m → X → ℂ}
    {b b₀ : X × (Fin m → ℂ)} {L : ℂ → Fin m → ℂ} {r : ℝ} (hr : 0 < r)
    (htar : ball (chartAt ℂ b.1 b.1) r ⊆ (chartAt ℂ b.1).target)
    (hL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ b.1 b.1) r))
    (hF : logGraph b.1 L (chartAt ℂ b.1 b.1) = b)
    (hmap : MapsTo (logGraph b.1 L) (ball (chartAt ℂ b.1 b.1) r)
      (connectedComponentIn (logCover G) b₀)) :
    Tendsto (logGraph b.1 L) (𝓝 (chartAt ℂ b.1 b.1))
      (𝓝[connectedComponentIn (logCover G) b₀] b) := by
  have hc : ContinuousOn (logGraph b.1 L) (ball (chartAt ℂ b.1 b.1) r) :=
    ((chartAt ℂ b.1).continuousOn_symm.mono htar).prodMk
      (continuousOn_pi.mpr fun j => (hL j).continuousOn)
  have hn := ball_mem_nhds (chartAt ℂ b.1 b.1) hr
  have hca := (hc _ (mem_ball_self hr)).continuousAt hn
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [hF] using hca.tendsto
  · filter_upwards [hn] with t ht
    exact hmap ht

/-- In a logarithm chart a local maximum of the modulus makes the branch locally constant. -/
theorem BranchAnalytic.eventually_constant_of_local_max {m : ℕ} {G : Fin m → X → ℂ}
    {b b₀ : X × (Fin m → ℂ)} {f : X × (Fin m → ℂ) → ℂ}
    (hf : BranchAnalytic (connectedComponentIn (logCover G) b₀) f)
    (hb : b ∈ connectedComponentIn (logCover G) b₀)
    (hmax : ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b, ‖f y‖ ≤ ‖f b‖) :
    ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b, f y = f b := by
  obtain ⟨g, hg, heq⟩ := hf b hb
  obtain ⟨r, L, hr, htar, hL, hF, hmap, _⟩ := exists_local_log_graph hb
  let z₀ := chartAt ℂ b.1 b.1
  have hval : f b = g z₀ := (eventually_nhdsWithin_iff.mp heq).self_of_nhds hb
  have ht := log_graph_tendsto hr htar hL hF hmap
  have hle : IsLocalMax (norm ∘ g) z₀ := by
    filter_upwards [ht.eventually hmax, ht.eventually heq, ball_mem_nhds z₀ hr] with t hm hq ht
    change f (logGraph b.1 L t) = g (chartAt ℂ b.1 ((chartAt ℂ b.1).symm t)) at hq
    rw [(chartAt ℂ b.1).right_inv (htar ht)] at hq
    change ‖g t‖ ≤ ‖g z₀‖
    rwa [← hq, ← hval]
  have hgconst := Complex.eventually_eq_of_isLocalMax_norm
    (hg.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hle
  filter_upwards [(tendsto_branch_coordinate b).eventually hgconst, heq] with y hy hyq
  exact hyq.trans (hy.trans hval.symm)

/-- A branch is either identically zero in a neighborhood or nonzero off its center. -/
theorem BranchAnalytic.zero_or_nonzero_germ {m : ℕ} {G : Fin m → X → ℂ}
    {b b₀ : X × (Fin m → ℂ)} {f : X × (Fin m → ℂ) → ℂ}
    (hf : BranchAnalytic (connectedComponentIn (logCover G) b₀) f)
    (hb : b ∈ connectedComponentIn (logCover G) b₀) :
    (∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b, f y = 0) ∨
      ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b, y ≠ b → f y ≠ 0 := by
  obtain ⟨g, hg, heq⟩ := hf b hb
  have hcoord := tendsto_branch_coordinate
    (U := connectedComponentIn (logCover G) b₀) b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · left
    filter_upwards [heq, hcoord.eventually hz] with y hy hgy
    exact hy.trans hgy
  · right
    obtain ⟨r, L, _, _, _, hF, _, hgraph⟩ := exists_local_log_graph hb
    filter_upwards [heq, hgraph, hcoord.eventually (eventually_nhdsWithin_iff.mp hn)] with
      y hy hygraph hgy hyb
    have hne : chartAt ℂ b.1 y.1 ≠ chartAt ℂ b.1 b.1 := by
      intro he
      exact hyb (hygraph.2.symm.trans ((congrArg (logGraph b.1 L) he).trans hF))
    exact fun h => hgy hne (hy.symm.trans h)

/-- The branch identity theorem, using isolated zeros in each disk chart. -/
theorem BranchAnalytic.zero_germ_eqOn {m : ℕ} {G : Fin m → X → ℂ}
    {b b₀ : X × (Fin m → ℂ)} {f : X × (Fin m → ℂ) → ℂ}
    (hf : BranchAnalytic (connectedComponentIn (logCover G) b₀) f)
    (hb : b ∈ connectedComponentIn (logCover G) b₀)
    (hzero : ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] b, f y = 0) :
    EqOn f 0 (connectedComponentIn (logCover G) b₀) := by
  let U := connectedComponentIn (logCover G) b₀
  let F (x : U) := f x.1
  let S := interior {x : U | F x = 0}
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hv (x : U) : Tendsto (fun y : U => y.1) (𝓝 x) (𝓝[U] x.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.tendsto,
      Eventually.of_forall Subtype.property⟩
  have hs : IsOpen S := isOpen_interior
  have hso : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hn : ∀ᶠ y in 𝓝 x, y ≠ x → F y ≠ 0 := by
      rcases hf.zero_or_nonzero_germ x.2 with hz | hn
      · exact (hx (mem_interior_iff_mem_nhds.mpr
          ((hv x).eventually hz))).elim
      · exact ((hv x).eventually hn).mono fun y hy hyx =>
          hy (fun e => hyx (Subtype.ext e))
    filter_upwards [hn] with y hy
    by_cases hyx : y = x
    · simpa [hyx] using hx
    · intro h
      have hEq : y ∈ {x : U | F x = 0} := interior_subset h
      exact hy hyx hEq
  have hSb : (⟨b, hb⟩ : U) ∈ S :=
    mem_interior_iff_mem_nhds.mpr ((hv (⟨b, hb⟩ : U)).eventually hzero)
  have hSuniv : S = univ := (isClopen_iff.mp ⟨isOpen_compl_iff.mp hso, hs⟩).resolve_left
    (fun h => by simpa [h] using hSb)
  intro y hy
  have hEq : (⟨y, hy⟩ : U) ∈ {x : U | F x = 0} :=
    interior_subset (show (⟨y, hy⟩ : U) ∈ S by simp [hSuniv])
  exact hEq

/-- A branch remains analytic when expressed on any local logarithm graph. -/
theorem BranchAnalytic.analyticOnNhd_logGraph {m : ℕ} {U : Set (X × (Fin m → ℂ))}
    {f : X × (Fin m → ℂ) → ℂ} (hf : BranchAnalytic U f)
    (p : X) {r : ℝ} {L : ℂ → Fin m → ℂ}
    (htar : ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target)
    (hL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ p p) r))
    (hmap : MapsTo (logGraph p L) (ball (chartAt ℂ p p) r) U) :
    AnalyticOnNhd ℂ (f ∘ logGraph p L) (ball (chartAt ℂ p p) r) := by
  intro t ht
  let y := logGraph p L t
  have hy : y ∈ U := hmap ht
  have hta : t ∈ (chartAt ℂ p).target := htar ht
  have hps : y.1 ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hta
  have hcz : chartAt ℂ p y.1 = t := (chartAt ℂ p).right_inv hta
  have hc := analyticAt_chart_change hps (mem_chart_source ℂ y.1)
  rw [hcz] at hc
  obtain ⟨g, hga, hg⟩ := hf y hy
  have hg' : AnalyticAt ℂ g ((chartAt ℂ y.1 ∘ (chartAt ℂ p).symm) t) := hga
  have hFc : ContinuousOn (logGraph p L) (ball (chartAt ℂ p p) r) :=
    ((chartAt ℂ p).continuousOn_symm.mono htar).prodMk
      (continuousOn_pi.mpr fun j => (hL j).continuousOn)
  have hmem := isOpen_ball.mem_nhds ht
  have hFt : Tendsto (logGraph p L) (𝓝 t) (𝓝[U] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((hFc t ht).continuousAt hmem).tendsto, ?_⟩
    filter_upwards [hmem] with w hw
    exact hmap hw
  exact (hg'.comp hc).congr ((hFt.eventually hg).mono fun _ he => he.symm)


end SectorialPole

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

/-- Near a regular point that is approached by the branch, the entire
coordinate disk lifts to that branch. -/
theorem exists_log_graph_of_closure_projection {m : ℕ} {G : Fin m → X → ℂ}
    (b₀ : X × (Fin m → ℂ)) {p : X} (hp : p ∈ regularLocus G)
    (hpcl : p ∈ closure (Prod.fst '' connectedComponentIn (logCover G) b₀)) :
    ∃ (r : ℝ) (L : ℂ → Fin m → ℂ), 0 < r ∧
      ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target ∧
      (∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ p p) r)) ∧
      MapsTo (logGraph p L) (ball (chartAt ℂ p p) r) (connectedComponentIn (logCover G) b₀) := by
  let U := connectedComponentIn (logCover G) b₀
  let b : X × (Fin m → ℂ) := (p, fun j => Complex.log (G j p))
  have hb : b ∈ logCover G := by
    intro j
    have h := Set.mem_iInter.mp hp j
    exact ⟨h.1, h.2, Complex.exp_log h.2⟩
  obtain ⟨r, L, hr, htar, hLa, hF, hmap, _⟩ :=
    exists_local_log_graph (mem_connectedComponentIn hb)
  let e := chartAt ℂ p
  let z₀ := e p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  have hpx : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ e y ∈ ball z₀ r :=
    (show ∀ᶠ y in 𝓝 p, y ∈ e.source from e.open_source.mem_nhds hps).and
      ((e.continuousAt hps).tendsto.eventually (ball_mem_nhds z₀ hr))
  obtain ⟨q, hq, w, hw, hwq⟩ := (mem_closure_iff_nhds.mp hpcl) _ hpx
  let x := logGraph p L (e q)
  have hx : x ∈ logCover G := connectedComponentIn_subset _ _ (hmap hq.2)
  have hw' : w ∈ logCover G := connectedComponentIn_subset _ _ hw
  have hxq : x.1 = w.1 := (e.left_inv hq.1).trans hwq.symm
  let δ := w.2 - x.2
  have hδ (j : Fin m) : Complex.exp (δ j) = 1 := by
    simp only [δ, Pi.sub_apply, Complex.exp_sub, (hw' j).2.2, (hx j).2.2, hxq]
    exact div_self (hw' j).2.1
  have hxw : logShift δ x = w := by
    refine Prod.ext hxq ?_
    funext j
    change x.2 j + (w.2 j - x.2 j) = w.2 j
    abel
  let L' (z : ℂ) (j : Fin m) := L z j + δ j
  have hL' (j : Fin m) : AnalyticOnNhd ℂ (fun z => L' z j) (ball z₀ r) :=
    fun z hz => (hLa j z hz).add analyticAt_const
  refine ⟨r, L', hr, htar, hL', ?_⟩
  have hc : ContinuousOn (logGraph p L') (ball z₀ r) :=
    (e.continuousOn_symm.mono htar).prodMk (continuousOn_pi.mpr fun j => (hL' j).continuousOn)
  have hvalid : MapsTo (logGraph p L') (ball z₀ r) (logCover G) := by
    intro z hz
    exact logShift_mapsTo_logCover hδ (connectedComponentIn_subset _ _ (hmap hz))
  have hbase : logGraph p L' (e q) ∈ U := by
    change logShift δ x ∈ U
    rwa [hxw]
  exact log_graph_mapsTo_component (convex_ball z₀ r).isPreconnected hc hvalid hq.2 hbase

theorem closure_projection_inter_regular {m : ℕ} {G : Fin m → X → ℂ}
    (b₀ : X × (Fin m → ℂ)) :
    closure (Prod.fst '' connectedComponentIn (logCover G) b₀) ∩ regularLocus G =
      Prod.fst '' connectedComponentIn (logCover G) b₀ := by
  refine subset_antisymm ?_ ?_
  · intro p hp
    obtain ⟨r, L, hr, _, _, hmap⟩ := exists_log_graph_of_closure_projection b₀ hp.2 hp.1
    exact ⟨_, hmap (mem_ball_self hr), (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  · intro p hp
    refine ⟨subset_closure hp, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hp
    exact mem_regularLocus_of_logCover (connectedComponentIn_subset _ _ hx)

/-- A compact part of the regular base has a compact set of logarithm
representatives for the fibers of the chosen branch that meet it. -/
theorem exists_compact_log_representatives {m : ℕ} {G : Fin m → X → ℂ}
    (b₀ : X × (Fin m → ℂ)) {B : Set X} (hB : IsCompact B)
    (hBreg : B ⊆ regularLocus G) :
    ∃ D : Set (X × (Fin m → ℂ)), IsCompact D ∧
      D ⊆ connectedComponentIn (logCover G) b₀ ∧
      B ∩ (Prod.fst '' connectedComponentIn (logCover G) b₀) ⊆ Prod.fst '' D := by
  classical
  let U := connectedComponentIn (logCover G) b₀
  let K := B ∩ closure (Prod.fst '' U)
  have hK : IsCompact K := hB.inter_right isClosed_closure
  have hK' : K = B ∩ (Prod.fst '' U) := by
    refine subset_antisymm (fun p hp => ⟨hp.1, ?_⟩) (fun _ hp => ⟨hp.1, subset_closure hp.2⟩)
    rw [← closure_projection_inter_regular b₀]
    exact ⟨hp.2, hBreg hp.1⟩
  have hchart (p : K) := exists_log_graph_of_closure_projection b₀ (hBreg p.2.1) p.2.2
  choose r L hr htar hL hmap using hchart
  let E (p : K) := chartAt ℂ p.1
  let V (p : K) : Set X :=
    (E p).source ∩ (E p) ⁻¹' ball (E p p.1) (r p / 2)
  have hV (p : K) : V p ∈ 𝓝 p.1 := by
    have hps : p.1 ∈ (E p).source := mem_chart_source ℂ p.1
    exact inter_mem ((E p).open_source.mem_nhds hps)
      (((E p).continuousAt hps).tendsto (ball_mem_nhds _ (half_pos (hr p))))
  let F (p : K) := logGraph p.1 (L p)
  let D (p : K) : Set (X × (Fin m → ℂ)) :=
    F p '' closedBall (E p p.1) (r p / 2)
  have hball (p : K) :
      closedBall (E p p.1) (r p / 2) ⊆ ball (E p p.1) (r p) :=
    closedBall_subset_ball (half_lt_self (hr p))
  have hDc (p : K) : IsCompact (D p) := by
    apply (isCompact_closedBall _ _).image_of_continuousOn
    exact ((E p).continuousOn_symm.mono ((hball p).trans (htar p))).prodMk
      (continuousOn_pi.mpr fun j => (hL p j).continuousOn.mono (hball p))
  have hDs (p : K) : D p ⊆ U := (image_mono (hball p)).trans (hmap p).image_subset
  have hVD (p : K) : V p ⊆ Prod.fst '' D p := by
    intro q hq
    refine ⟨F p (E p q), mem_image_of_mem _ (ball_subset_closedBall hq.2), ?_⟩
    exact (E p).left_inv hq.1
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun p hp => V ⟨p, hp⟩) (fun p hp => hV ⟨p, hp⟩)
  refine ⟨⋃ p ∈ s, D p, s.finite_toSet.isCompact_biUnion (fun p _ => hDc p),
    iUnion₂_subset fun p _ => hDs p, ?_⟩
  rw [← hK']
  intro p hp
  obtain ⟨q, hqs, hpv⟩ := mem_iUnion₂.mp (hs hp)
  obtain ⟨x, hx, hxp⟩ := hVD q hpv
  exact ⟨x, mem_iUnion₂.mpr ⟨q, hqs, hx⟩, hxp⟩

end SectorialPole

open Set Filter
open scoped Topology BigOperators

namespace SectorialPole

/-- The closure of all vectors of deck phases. -/
def phaseClosure {J Γ : Type*} (χ : J → Γ → ℂ) : Set (J → ℂ) :=
  closure (range (fun γ : Γ => fun j => χ j γ))

theorem norm_eq_one_of_mem_phaseClosure {J Γ : Type*}
    {χ : J → Γ → ℂ} (hχ : ∀ j γ, ‖χ j γ‖ = 1)
    {z : J → ℂ} (hz : z ∈ phaseClosure χ) (j : J) : ‖z j‖ = 1 :=
  closure_minimal (t := {z : J → ℂ | ‖z j‖ = 1})
    (range_subset_iff.mpr fun γ => hχ j γ)
    (isClosed_eq (continuous_apply j).norm continuous_const) hz

theorem isCompact_phaseClosure {J Γ : Type*}
    {χ : J → Γ → ℂ} (hχ : ∀ j γ, ‖χ j γ‖ = 1) : IsCompact (phaseClosure χ) := by
  have hπ : IsCompact ((univ : Set J).pi fun _ => Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  apply hπ.of_isClosed_subset isClosed_closure
  intro z hz j hj
  simpa [Metric.mem_sphere, dist_zero_right] using norm_eq_one_of_mem_phaseClosure hχ hz j

/-- Multiplying each character component by a nonzero scalar preserves
every relation that is linear in the components. -/
theorem sum_eq_zero_of_phase_sum_eq_zero {J Γ L : Type*} [Fintype J]
    (T : Γ → L → L) (χ : J → Γ → ℂ) (hχ : ∀ j γ, ‖χ j γ‖ = 1)
    {z : J → ℂ} (hz : z ∈ phaseClosure χ) (f : J → L → ℂ)
    (heig : ∀ j γ x, f j (T γ x) = χ j γ * f j x)
    (hzero : ∀ x, ∑ j, z j * f j x = 0) :
    ∀ x, ∑ j, f j x = 0 := by
  classical
  let I := range χ
  let key (j : J) : I := ⟨χ j, mem_range_self j⟩
  letI : Finite I := (finite_range χ).to_subtype
  letI : Fintype I := Fintype.ofFinite I
  let g (i : I) (x : L) := ∑ j with key j = i, f j x
  let a (i : I) : ℂ := z (i.2.choose)
  have ha₀ (i : I) : a i ≠ 0 := by
    have hp := norm_eq_one_of_mem_phaseClosure hχ hz i.2.choose
    intro ha
    simp [a, ha] at hp
  have ha (i : I) (j : J) (hij : key j = i) : z j = a i := by
    have hval : χ j = χ i.2.choose :=
      (congrArg Subtype.val hij).trans i.2.choose_spec.symm
    apply closure_minimal (t := {w : J → ℂ | w j = w i.2.choose}) _ _ hz
    · exact range_subset_iff.mpr fun γ => congrFun hval γ
    · exact isClosed_eq (continuous_apply j) (continuous_apply i.2.choose)
  have hgeig (i : I) (γ : Γ) (x : L) : g i (T γ x) = i.1 γ * g i x := by
    simp only [g, Finset.mul_sum, heig]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (fun a : ℂ => a * f j x) (congrArg (fun k : I => k.1 γ) (Finset.mem_filter.mp hj).2)
  have hsum (x : L) : ∑ i, a i * g i x = 0 := by
    rw [← hzero x, ← Finset.sum_fiberwise Finset.univ key fun j => z j * f j x]
    simp only [g, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha i j (Finset.mem_filter.mp hj).2]
  have hzero' := eq_zero_of_character_sum T (fun i : I => i.1) Subtype.val_injective
    (fun i x => a i * g i x)
    (fun i γ x => by rw [hgeig]; ring) hsum
  intro x
  rw [← Finset.sum_fiberwise Finset.univ key fun j => f j x]
  exact Finset.sum_eq_zero fun i _ => (mul_eq_zero.mp (hzero' i x)).resolve_left (ha₀ i)

theorem ratio_eq_of_phase_ratio_eq {J Γ L : Type*} [Fintype J]
    (T : Γ → L → L) (χ : J → Γ → ℂ) (hχ : ∀ j γ, ‖χ j γ‖ = 1)
    {z : J → ℂ} (hz : z ∈ phaseClosure χ) (P Q : J → L → ℂ) (c : ℂ)
    (hP : ∀ j γ x, P j (T γ x) = χ j γ * P j x)
    (hQ : ∀ j γ x, Q j (T γ x) = χ j γ * Q j x)
    (hrel : ∀ x, (∑ j, z j * P j x) = c * ∑ j, z j * Q j x) :
    ∀ x, (∑ j, P j x) = c * ∑ j, Q j x := by
  let f (i : J) (x : L) := P i x - c * Q i x
  have heig (j : J) (γ : Γ) (x : L) : f j (T γ x) = χ j γ * f j x := by
    simp only [f, hP, hQ]
    ring
  have hzero (x : L) : ∑ j, z j * f j x = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib]
    rw [hrel x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  intro x
  have h := sum_eq_zero_of_phase_sum_eq_zero T χ hχ hz f heig hzero x
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] at h
  exact h

end SectorialPole

open Filter Set Metric
open scoped Topology

namespace SectorialPole

/-- Compactness makes an eventual condition uniform along the second coordinate. -/
theorem eventually_forall_compact_of_eventually_prod {K A : Type*}
    [TopologicalSpace K] [TopologicalSpace A] {k : K} {D : Set A} (hD : IsCompact D)
    {P : K × A → Prop} (hP : ∀ x ∈ D, ∀ᶠ p in 𝓝 (k, x), P p) :
    ∀ᶠ k' in 𝓝 k, ∀ x ∈ D, P (k', x) := by
  have he : {p | P p} ∈ (𝓝 k) ×ˢ (𝓝ˢ D) := hD.mem_prod_nhdsSet_of_forall
    (fun x hx => by rw [← nhds_prod_eq]; exact hP x hx)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp he
  have hDV : D ⊆ V := subset_of_mem_nhdsSet hV
  filter_upwards [hU] with k' hk' x hx
  exact hUV ⟨hk', hDV hx⟩

theorem tendstoUniformlyOn_of_jointContinuousAt_compact {K A B : Type*}
    [TopologicalSpace K] [TopologicalSpace A] [PseudoMetricSpace B]
    {k : K} {D : Set A} (hD : IsCompact D) (F : K → A → B)
    (hF : ∀ x ∈ D, ContinuousAt (Function.uncurry F) (k, x)) :
    TendstoUniformlyOn F (F k) (𝓝 k) D := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  refine eventually_forall_compact_of_eventually_prod (k := k) hD
    (P := fun p => dist (F k p.2) (F p.1 p.2) < ε) ?_
  intro x hx
  have hconst : ContinuousAt (fun p : K × A => (k, p.2)) (k, x) :=
    continuous_const.prodMk continuous_snd |>.continuousAt
  have hfixed : ContinuousAt (fun p : K × A => F k p.2) (k, x) := by
    have hc : ContinuousAt (Function.uncurry F ∘ fun p : K × A => (k, p.2)) (k, x) :=
      (hF x hx).comp_of_eq hconst rfl
    exact hc
  have hdist : ContinuousAt (fun p : K × A => dist (F k p.2) (F p.1 p.2)) (k, x) :=
    hfixed.dist (hF x hx)
  exact hdist.tendsto.eventually_lt tendsto_const_nhds (by simpa using hε)

/-- Uniform convergence of holomorphic functions on a circle extends to its closed disk. -/
theorem tendstoUniformlyOn_closedBall_of_sphere {ι : Type*} {f : Filter ι}
    {F : ι → ℂ → ℂ} {H : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ᶠ i in f, DifferentiableOn ℂ (F i) (closedBall z r))
    (hH : DifferentiableOn ℂ H (closedBall z r))
    (hlim : TendstoUniformlyOn F H f (sphere z r)) :
    TendstoUniformlyOn F H f (closedBall z r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hlim' := (Metric.tendstoUniformlyOn_iff.mp hlim) (ε / 2) (half_pos hε)
  filter_upwards [hF, hlim'] with i hi he x hx
  have hclosure : closure (ball z r) = closedBall z r := closure_ball z hr.ne'
  have hdiff : DiffContOnCl ℂ (fun w => H w - F i w) (ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [hclosure]
    exact hH.sub hi
  have hbd (w : ℂ) (hw : w ∈ frontier (ball z r)) : ‖H w - F i w‖ ≤ ε / 2 := by
    rw [frontier_ball z hr.ne'] at hw
    exact le_of_lt (by simpa only [dist_eq_norm] using he w hw)
  rw [dist_eq_norm]
  exact (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbd
    (by rwa [hclosure])).trans_lt (half_lt_self hε)

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

/-- Removing the pole alternative leaves an analytic quotient in a regular logarithm chart. -/
theorem quotient_germ_of_no_sectorialPole {m k l : ℕ} {G : Fin m → X → ℂ}
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    {b₀ : X × (Fin m → ℂ)} {p : X} {r : ℝ} {L : ℂ → Fin m → ℂ}
    (hr : 0 < r)
    (htar : ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target)
    (hL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ p p) r))
    (hgraph : MapsTo (logGraph p L) (ball (chartAt ℂ p p) r)
      (connectedComponentIn (logCover G) b₀))
    (hQnz : ∀ᶠ z in 𝓝[≠] chartAt ℂ p p, powerSum d e (L z) ≠ 0)
    (hpole : ¬ hasSectorialPole G c a d e b₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), g z * powerSum d e (L z) = powerSum c a (L z) := by
  let z₀ := chartAt ℂ p p
  let P (z : ℂ) := powerSum c a (L z)
  let Q (z : ℂ) := powerSum d e (L z)
  have hP : AnalyticAt ℂ P z₀ :=
    analyticAt_powerSum_comp c a (fun j => hL j _ (mem_ball_self hr))
  have hQ : AnalyticAt ℂ Q z₀ :=
    analyticAt_powerSum_comp d e (fun j => hL j _ (mem_ball_self hr))
  let f (z : ℂ) := P z / Q z
  have hf : MeromorphicAt f z₀ := hP.meromorphicAt.div hQ.meromorphicAt
  by_cases ho : 0 ≤ meromorphicOrderAt f z₀
  · obtain ⟨g, hg, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
    refine ⟨g, hg, (AnalyticAt.frequently_eq_iff_eventually_eq (hg.mul hQ) hP).mp ?_⟩
    apply Eventually.frequently
    filter_upwards [hfg, hQnz] with z he hn
    change g z * Q z = P z
    rw [← he]
    exact div_mul_cancel₀ (P z) hn
  · exfalso
    apply hpole
    have hlt : meromorphicOrderAt f z₀ < 0 := lt_of_not_ge ho
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    have hnneg : n < 0 := by simpa [← hn] using hlt
    obtain ⟨g, hg, hg₀, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn.symm
    have hnear : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ →
        Q z ≠ 0 ∧ f z = (z - z₀) ^ n * g z := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_mul, f] using
        (eventually_nhdsWithin_iff.mp (hQnz.and hfg))
    obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hnear
    let ρ := min r δ
    let α := Real.pi / 2
    have hρ : 0 < ρ := lt_min hr hδ
    have hshift₀ : ∀ t ∈ ball (0 : ℂ) ρ, z₀ + t ∈ ball z₀ r := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have htt : ‖t‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      simpa only [add_sub_cancel_left] using htt.trans_le (min_le_left r δ)
    have hshift : AnalyticAt ℂ (fun t : ℂ => z₀ + t) 0 := analyticAt_const.add analyticAt_id
    refine ⟨p, 0, ρ, α, n, (fun t => L (z₀ + t)), (fun t => g (z₀ + t)), g z₀,
      hρ, by dsimp [α]; positivity, by dsimp [α]; linarith [Real.pi_pos],
      by exact_mod_cast hnneg, hg₀, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using htar (hshift₀ t ht)
    · intro j t ht
      have htb : t ∈ ball (0 : ℂ) ρ := by simpa [Metric.mem_ball, dist_zero_right] using ht.2.1
      exact (hL j _ (hshift₀ t htb)).comp (analyticAt_const.add analyticAt_id)
    · intro t ht
      have htb : t ∈ ball (0 : ℂ) ρ := by simpa [Metric.mem_ball, dist_zero_right] using ht.2.1
      have htn : t ≠ 0 := norm_pos_iff.mp ht.1
      have hdist : dist (z₀ + t) z₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact ht.2.1.trans_le (min_le_right r δ)
      obtain ⟨hqn, hq⟩ := he hdist (by simpa using htn)
      refine ⟨?_, hqn, ?_⟩
      · simpa [fromLocalCoordinate, logGraph, z₀] using hgraph (hshift₀ t htb)
      · change f (z₀ + t) = Complex.exp ((((n : ℝ) : ℂ)) * Complex.log t) * g (z₀ + t)
        rw [hq, add_sub_cancel_left, show (((n : ℝ) : ℂ)) = (n : ℂ) by norm_cast,
          Complex.exp_int_mul, Complex.exp_log htn]
    · have hgg : AnalyticAt ℂ g (z₀ + 0) := by simpa using hg
      have hgc := (hgg.comp hshift).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := sector ρ α) (a := (0 : ℂ)))
      simpa only [Function.comp_def, add_zero] using hgc

end SectorialPole

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

/-- Continuous local quotients of the same pair agree when nonzero denominator
values are frequent. -/
theorem quotient_germ_value_unique {A : Type*} [TopologicalSpace A]
    {U : Set A} {x : A} {P Q f g : A → ℂ}
    (hQ : ∃ᶠ y in 𝓝[U] x, Q y ≠ 0)
    (hf : ContinuousWithinAt f U x) (hg : ContinuousWithinAt g U x)
    (hfQ : ∀ᶠ y in 𝓝[U] x, f y * Q y = P y)
    (hgQ : ∀ᶠ y in 𝓝[U] x, g y * Q y = P y) : f x = g x := by
  by_contra hfg
  have hne := (hf.sub hg).tendsto.eventually_ne (sub_ne_zero.mpr hfg)
  obtain ⟨y, hyQ, hyf, hyg, hyne⟩ := (hQ.and_eventually (hfQ.and (hgQ.and hne))).exists
  exact hyne (sub_eq_zero.mpr (mul_right_cancel₀ hyQ (hyf.trans hyg.symm)))

/-- Glue analytic chart representatives whose products with the same
denominator agree. -/
theorem exists_branchAnalytic_quotient_of_local {m : ℕ} {U : Set (X × (Fin m → ℂ))}
    {P Q : X × (Fin m → ℂ) → ℂ}
    (hQ : ∀ x ∈ U, ∃ᶠ y in 𝓝[U] x, Q y ≠ 0)
    (hlocal : ∀ x ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ x.1 x.1) ∧
      ∀ᶠ y in 𝓝[U] x, g (chartAt ℂ x.1 y.1) * Q y = P y) :
    ∃ H : X × (Fin m → ℂ) → ℂ, BranchAnalytic U H ∧ ∀ x ∈ U, H x * Q x = P x := by
  classical
  choose g hga hgQ using hlocal
  let H (x : X × (Fin m → ℂ)) : ℂ :=
    if hx : x ∈ U then g x hx (chartAt ℂ x.1 x.1) else 0
  refine ⟨H, ?_, ?_⟩
  · intro x hx
    refine ⟨g x hx, hga x hx, ?_⟩
    let E := chartAt ℂ x.1
    have hsource : x.1 ∈ E.source := mem_chart_source ℂ x.1
    have ha := (tendsto_branch_coordinate (U := U) x).eventually (hga x hx).eventually_analyticAt
    have hs : ∀ᶠ y : X × (Fin m → ℂ) in 𝓝[U] x, y.1 ∈ E.source :=
      (continuous_fst.continuousAt.tendsto.eventually (E.open_source.mem_nhds hsource)).filter_mono
        nhdsWithin_le_nhds
    have hQnear : ∀ᶠ y in 𝓝[U] x, ∀ᶠ z in 𝓝[U] y, g x hx (E z.1) * Q z = P z := by
      have ht := (eventually_nhdsWithin_iff.mp (hgQ x hx)).eventually_nhds
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hy => eventually_nhdsWithin_iff.mpr hy
    filter_upwards [self_mem_nhdsWithin (s := U), hs, ha, hQnear] with y hy hys hya hyq
    simp only [H, dif_pos hy]
    apply quotient_germ_value_unique (hQ y hy) _ _ (hgQ y hy) hyq
    · exact (hga y hy).continuousAt.tendsto.comp (tendsto_branch_coordinate (U := U) y)
    · have hc : ContinuousAt (fun z : X × (Fin m → ℂ) => E z.1) y :=
        (E.continuousAt hys).comp continuous_fst.continuousAt
      exact (hya.continuousAt.comp_of_eq hc rfl).continuousWithinAt
  · intro x hx
    simp only [H, dif_pos hx]
    exact (hgQ x hx).self_of_nhdsWithin hx

/-- Under the assumption of no sectorial pole the chosen quotient has
a holomorphic continuation everywhere on the logarithm component. -/
theorem exists_branchAnalytic_quotient_of_no_sectorialPole {m k l : ℕ} {G : Fin m → X → ℂ}
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b₀ : X × (Fin m → ℂ)) (hb₀ : b₀ ∈ logCover G)
    (hDenominator : powerSum d e b₀.2 ≠ 0)
    (hpole : ¬ hasSectorialPole G c a d e b₀) :
    ∃ H : X × (Fin m → ℂ) → ℂ,
      BranchAnalytic (connectedComponentIn (logCover G) b₀) H ∧
      ∀ x ∈ connectedComponentIn (logCover G) b₀, H x * powerSum d e x.2 = powerSum c a x.2 := by
  let U := connectedComponentIn (logCover G) b₀
  let Q (x : X × (Fin m → ℂ)) := powerSum d e x.2
  have hQ := branchAnalytic_powerSum (G := G) b₀ d e
  have hQne (x : X × (Fin m → ℂ)) (hx : x ∈ U) : ∃ᶠ y in 𝓝[U] x, Q y ≠ 0 := by
    change ¬ ∀ᶠ z in 𝓝[U] x, ¬ (Q z ≠ 0)
    intro heq
    have h := hQ.zero_germ_eqOn hx (heq.mono fun _ hy => not_ne_iff.mp hy)
      (mem_connectedComponentIn hb₀)
    exact hDenominator h
  apply exists_branchAnalytic_quotient_of_local hQne
  intro x hx
  obtain ⟨r, L, hr, htar, hL, hF, hmap, hnear⟩ := exists_local_log_graph hx
  have hq (z : ℂ) (hz : z ∈ ball (chartAt ℂ x.1 x.1) r) :
      AnalyticAt ℂ (fun t => powerSum d e (L t)) z :=
    analyticAt_powerSum_comp d e (fun j => hL j _ hz)
  have hqnear : ∀ᶠ z in 𝓝[≠] chartAt ℂ x.1 x.1, powerSum d e (L z) ≠ 0 := by
    apply ((hq _ (mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro hz
    have he := hnear.and ((tendsto_branch_coordinate (U := U) x).eventually hz)
    have ht : ∀ᶠ y in 𝓝[U] x, Q y = 0 := by
      filter_upwards [he] with y hy
      change powerSum d e y.2 = 0
      have hlogs : L (chartAt ℂ x.1 y.1) = y.2 := congrArg Prod.snd hy.1.2
      exact (congrArg (powerSum d e) hlogs).symm.trans hy.2
    exact (hQne x hx) (ht.mono fun _ hy => not_ne_iff.mpr hy)
  obtain ⟨g, hga, hg⟩ := quotient_germ_of_no_sectorialPole c a d e hr htar hL hmap hqnear hpole
  refine ⟨g, hga, ?_⟩
  filter_upwards [(tendsto_branch_coordinate (U := U) x).eventually hg, hnear] with y hy hyG
  have hlogs : L (chartAt ℂ x.1 y.1) = y.2 := congrArg Prod.snd hyG.2
  change g (chartAt ℂ x.1 y.1) * powerSum d e y.2 = powerSum c a y.2
  rwa [hlogs] at hy

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

noncomputable def halfPlaneLift {m : ℕ} (p : X) (n : Fin m → ℤ) (W : Fin m → ℂ → ℂ)
    (w : ℂ) : X × (Fin m → ℂ) :=
  ((chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp w),
    fun j => (n j : ℂ) * w + W j (Complex.exp w))

theorem continuousOn_halfPlaneLift {m : ℕ} {p : X} {n : Fin m → ℤ}
    {W : Fin m → ℂ → ℂ} {r : ℝ}
    (htar : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hW : ∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r)) :
    ContinuousOn (halfPlaneLift p n W) {w : ℂ | Real.exp w.re < r} := by
  have ht (w : ℂ) (hw : Real.exp w.re < r) : Complex.exp w ∈ ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_exp] using hw
  apply ContinuousOn.prodMk
  · exact (chartAt ℂ p).continuousOn_symm.comp (continuous_const.add Complex.continuous_exp).continuousOn
      (fun w hw => htar (ht w hw))
  · apply continuousOn_pi.mpr
    intro j
    exact (continuous_const.mul continuous_id).continuousOn.add
      ((hW j).continuousOn.comp Complex.continuous_exp.continuousOn fun w hw => ht w hw)

theorem BranchAnalytic.analyticOnNhd_halfPlaneLift {m : ℕ}
    {U : Set (X × (Fin m → ℂ))} {f : X × (Fin m → ℂ) → ℂ} (hf : BranchAnalytic U f)
    {p : X} {n : Fin m → ℤ} {W : Fin m → ℂ → ℂ} {r : ℝ}
    (htar : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hW : ∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r))
    (hmap : MapsTo (halfPlaneLift p n W) {w : ℂ | Real.exp w.re < r} U) :
    AnalyticOnNhd ℂ (f ∘ halfPlaneLift p n W) {w : ℂ | Real.exp w.re < r} := by
  let S := {w : ℂ | Real.exp w.re < r}
  let E := chartAt ℂ p
  let C (w : ℂ) := E p + Complex.exp w
  let F := halfPlaneLift p n W
  have hSo : IsOpen S := isOpen_lt (Real.continuous_exp.comp Complex.continuous_re) continuous_const
  intro w hw
  let y := F w
  have hy : y ∈ U := hmap hw
  have hw' : Complex.exp w ∈ ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_exp] using hw
  have hwt : C w ∈ E.target := htar hw'
  have hps : y.1 ∈ E.source := E.map_target hwt
  have hcz : E y.1 = C w := E.right_inv hwt
  have hc := analyticAt_chart_change hps (mem_chart_source ℂ y.1)
  rw [hcz] at hc
  have hC : AnalyticAt ℂ C w := analyticAt_const.add (analyticAt_id.cexp)
  obtain ⟨g, hga, he⟩ := hf y hy
  have hg : AnalyticAt ℂ g ((chartAt ℂ y.1 ∘ E.symm ∘ C) w) := hga
  have hFc := continuousOn_halfPlaneLift htar hW (p := p) (n := n)
  have hFw : Tendsto F (𝓝 w) (𝓝[U] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((hFc w hw).continuousAt (hSo.mem_nhds hw)).tendsto, ?_⟩
    filter_upwards [hSo.mem_nhds hw] with t ht
    exact hmap ht
  exact (hg.comp (hc.comp hC)).congr ((hFw.eventually he).mono fun _ h => h.symm)

theorem exists_real_cutoff_of_eventually_farLeft {P : ℂ → Prop}
    (h : ∀ᶠ w in farLeft, P w) : ∃ a : ℝ, ∀ w, w.re ≤ a → P w := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (Filter.eventually_comap.mp h)
  exact ⟨a, fun w hw => ha w.re hw w rfl⟩

/-- A nonzero branch cannot vanish throughout the left tail of a logarithm lift. -/
theorem not_eventually_zero_on_halfPlaneLift {m : ℕ} {G : Fin m → X → ℂ}
    {b₀ : X × (Fin m → ℂ)} {Q : X × (Fin m → ℂ) → ℂ}
    (hQ : BranchAnalytic (connectedComponentIn (logCover G) b₀) Q)
    (hQne : ∃ y ∈ connectedComponentIn (logCover G) b₀, Q y ≠ 0)
    {p : X} {r : ℝ} (hr : 0 < r) {n : Fin m → ℤ} {W : Fin m → ℂ → ℂ}
    (htar : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hW : ∀ j, AnalyticOnNhd ℂ (W j) (ball 0 r))
    (hmap : MapsTo (halfPlaneLift p n W) {w : ℂ | Real.exp w.re < r}
      (connectedComponentIn (logCover G) b₀)) :
    ¬ ∀ᶠ w in farLeft, Q (halfPlaneLift p n W w) = 0 := by
  intro hz
  obtain ⟨a, ha⟩ := exists_real_cutoff_of_eventually_farLeft hz
  let s := min a (Real.log r) - 1
  have hsa : s < a := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hsr : Real.exp s < r :=
    (Real.lt_log_iff_exp_lt hr).mp ((sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _))
  let F := halfPlaneLift p n W
  let b := F (s : ℂ)
  let U := connectedComponentIn (logCover G) b₀
  have hmem : (s : ℂ) ∈ {w : ℂ | Real.exp w.re < r} := by simpa using hsr
  have hb : b ∈ U := hmap hmem
  rcases hQ.zero_or_nonzero_germ hb with hz' | hne
  · obtain ⟨y, hy, hyQ⟩ := hQne
    exact hyQ (hQ.zero_germ_eqOn hb hz' hy)
  have hSo : IsOpen {w : ℂ | Real.exp w.re < r} :=
    isOpen_lt (Real.continuous_exp.comp Complex.continuous_re) continuous_const
  have hF := (continuousOn_halfPlaneLift htar hW (p := p) (n := n) _ hmem).continuousAt
    (hSo.mem_nhds hmem)
  have hreal : Tendsto (fun t : ℝ => F (t : ℂ)) (𝓝[<] s) (𝓝[U] b) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hF.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    have hSnear : ∀ᶠ t in 𝓝[<] s, t ∈ Iio s := self_mem_nhdsWithin
    filter_upwards [hSnear] with t ht
    apply hmap
    simpa using (Real.exp_lt_exp.mpr ht).trans hsr
  have hless : ∀ᶠ t in 𝓝[<] s, t < s := self_mem_nhdsWithin
  have hfail : ∀ᶠ t in 𝓝[<] s, False := by
    filter_upwards [hreal.eventually hne, hless] with t ht hts
    have htr := (Real.exp_lt_exp.mpr hts).trans hsr
    have hne' : F (t : ℂ) ≠ b := by
      intro h
      have h₁ : Complex.exp (t : ℂ) ∈ ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_exp] using htr
      have h₂ : Complex.exp (s : ℂ) ∈ ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_exp] using hsr
      have he : chartAt ℂ p p + Complex.exp (t : ℂ) = chartAt ℂ p p + Complex.exp (s : ℂ) :=
        (chartAt ℂ p).symm.injOn (htar h₁) (htar h₂) (congrArg Prod.fst h)
      have hexp : Complex.exp (t : ℂ) = Complex.exp (s : ℂ) := add_left_cancel he
      have hr' := congrArg norm hexp
      rw [Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re] at hr'
      exact (Real.exp_lt_exp.mpr hts).ne hr'
    exact ht hne' (ha (t : ℂ) (by simpa using hts.le.trans hsa.le))
  obtain ⟨_, hc⟩ := hfail.exists
  exact hc

end SectorialPole

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

/-- A nonzero analytic denominator has nonzero values arbitrarily close to every point. -/
theorem BranchAnalytic.frequently_ne_zero {m : ℕ} {G : Fin m → X → ℂ}
    {b₀ y : X × (Fin m → ℂ)} {Q : X × (Fin m → ℂ) → ℂ}
    (hQ : BranchAnalytic (connectedComponentIn (logCover G) b₀) Q)
    (hy : y ∈ connectedComponentIn (logCover G) b₀)
    (hn : ∃ x ∈ connectedComponentIn (logCover G) b₀, Q x ≠ 0) :
    ∃ᶠ x in 𝓝[connectedComponentIn (logCover G) b₀] y, Q x ≠ 0 := by
  change ¬ ∀ᶠ z in 𝓝[connectedComponentIn (logCover G) b₀] y, ¬ (Q z ≠ 0)
  intro he
  obtain ⟨x, hx, hne⟩ := hn
  exact hne (hQ.zero_germ_eqOn hy (he.mono fun _ h => not_ne_iff.mp h) hx)

theorem exists_log_circle_avoiding_zeros {m : ℕ} {G : Fin m → X → ℂ}
    {b₀ x : X × (Fin m → ℂ)} {Q : X × (Fin m → ℂ) → ℂ}
    {r : ℝ} {L : ℂ → Fin m → ℂ} (hr : 0 < r)
    (hx : x ∈ connectedComponentIn (logCover G) b₀)
    (hQ : BranchAnalytic (connectedComponentIn (logCover G) b₀) Q)
    (hQne : ∃ y ∈ connectedComponentIn (logCover G) b₀, Q y ≠ 0)
    (htar : ball (chartAt ℂ x.1 x.1) r ⊆ (chartAt ℂ x.1).target)
    (hL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ x.1 x.1) r))
    (hmap : MapsTo (logGraph x.1 L) (ball (chartAt ℂ x.1 x.1) r)
      (connectedComponentIn (logCover G) b₀))
    (hnear : ∀ᶠ y in 𝓝[connectedComponentIn (logCover G) b₀] x,
      chartAt ℂ x.1 y.1 ∈ ball (chartAt ℂ x.1 x.1) r ∧
      logGraph x.1 L (chartAt ℂ x.1 y.1) = y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      ∀ t ∈ sphere (chartAt ℂ x.1 x.1) ρ, Q (logGraph x.1 L t) ≠ 0 := by
  let z₀ := chartAt ℂ x.1 x.1
  have ha := hQ.analyticOnNhd_logGraph x.1 htar hL hmap _ (mem_ball_self hr)
  have he : ∀ᶠ z in 𝓝[≠] z₀, (Q ∘ logGraph x.1 L) z ≠ 0 := by
    apply ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    have hZ := (tendsto_branch_coordinate (U := connectedComponentIn (logCover G) b₀) x).eventually hz
    apply (hQ.frequently_ne_zero hx hQne)
    filter_upwards [hZ, hnear] with y hy hy'
    simpa only [Function.comp_apply, hy'.2, not_ne_iff] using hy
  obtain ⟨δ, hδ, ht⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let ρ := min r δ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hδ)
  have hρr : ρ < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have hρδ : ρ < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  refine ⟨ρ, hρ, hρr, ?_⟩
  intro t ht'
  have hd : dist t z₀ = ρ := ht'
  exact ht (hd.trans_lt hρδ) (fun h => by
    have hh : t = z₀ := h
    have he : 0 = ρ := by simpa [hh] using hd
    exact hρ.ne' he.symm)

set_option maxHeartbeats 1400000 in
theorem exists_continuous_phase_quotients {K : Type*} [TopologicalSpace K] [FirstCountableTopology K]
    {m : ℕ} {G : Fin m → X → ℂ} (b₀ : X × (Fin m → ℂ)) {D : Set K} (hD : Dense D)
    (P Q : K → (X × (Fin m → ℂ)) → ℂ)
    (hPc : ContinuousOn (Function.uncurry P) (univ ×ˢ connectedComponentIn (logCover G) b₀))
    (hQc : ContinuousOn (Function.uncurry Q) (univ ×ˢ connectedComponentIn (logCover G) b₀))
    (hQa : ∀ k, BranchAnalytic (connectedComponentIn (logCover G) b₀) (Q k))
    (hQne : ∀ k, ∃ y ∈ connectedComponentIn (logCover G) b₀, Q k y ≠ 0)
    (F : D → (X × (Fin m → ℂ)) → ℂ)
    (hFa : ∀ k, BranchAnalytic (connectedComponentIn (logCover G) b₀) (F k))
    (hFQ : ∀ k y, y ∈ connectedComponentIn (logCover G) b₀ → F k y * Q k y = P k y) :
    ∃ H : K → (X × (Fin m → ℂ)) → ℂ,
      (∀ k, BranchAnalytic (connectedComponentIn (logCover G) b₀) (H k)) ∧
      (∀ k y, y ∈ connectedComponentIn (logCover G) b₀ → H k y * Q k y = P k y) ∧
      (∀ k : D, ∀ y ∈ connectedComponentIn (logCover G) b₀, H k y = F k y) ∧
      ContinuousOn (Function.uncurry H) (univ ×ˢ connectedComponentIn (logCover G) b₀) := by
  classical
  let U := connectedComponentIn (logCover G) b₀
  have localChart (k : K) (x : X × (Fin m → ℂ)) (hx : x ∈ U) :
      ∃ (r ρ : ℝ) (L : ℂ → Fin m → ℂ), 0 < ρ ∧ ρ < r ∧
        ball (chartAt ℂ x.1 x.1) r ⊆ (chartAt ℂ x.1).target ∧
        (∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ x.1 x.1) r)) ∧
        logGraph x.1 L (chartAt ℂ x.1 x.1) = x ∧
        MapsTo (logGraph x.1 L) (ball (chartAt ℂ x.1 x.1) r) U ∧
        (∀ᶠ y in 𝓝[U] x,
          chartAt ℂ x.1 y.1 ∈ ball (chartAt ℂ x.1 x.1) ρ ∧
          logGraph x.1 L (chartAt ℂ x.1 y.1) = y) ∧
        (∀ t ∈ sphere (chartAt ℂ x.1 x.1) ρ, Q k (logGraph x.1 L t) ≠ 0) := by
    obtain ⟨r, L, hr, htar, hL, hF, hmap, hnear⟩ := exists_local_log_graph hx
    obtain ⟨ρ, hρ, hρr, hbd⟩ :=
      exists_log_circle_avoiding_zeros hr hx (hQa k) (hQne k) htar hL hmap hnear
    have hb := (tendsto_branch_coordinate (U := U) x).eventually (ball_mem_nhds _ hρ)
    exact ⟨r, ρ, L, hρ, hρr, htar, hL, hF, hmap,
      (hb.and hnear).mono fun _ h => ⟨h.1, h.2.2⟩, hbd⟩
  have compChart (x : X × (Fin m → ℂ)) (r : ℝ) (L : ℂ → Fin m → ℂ)
      (htar : ball (chartAt ℂ x.1 x.1) r ⊆ (chartAt ℂ x.1).target)
      (hL : ∀ j, AnalyticOnNhd ℂ (fun z => L z j) (ball (chartAt ℂ x.1 x.1) r))
      (hmap : MapsTo (logGraph x.1 L) (ball (chartAt ℂ x.1 x.1) r) U)
      (R : K → (X × (Fin m → ℂ)) → ℂ)
      (hR : ContinuousOn (Function.uncurry R) (univ ×ˢ U)) (k : K)
      (z : ℂ) (hz : z ∈ ball (chartAt ℂ x.1 x.1) r) :
      ContinuousAt (fun kt : K × ℂ => R kt.1 (logGraph x.1 L kt.2)) (k, z) := by
    have hc : ContinuousOn (logGraph x.1 L) (ball (chartAt ℂ x.1 x.1) r) :=
      ((chartAt ℂ x.1).continuousOn_symm.mono htar).prodMk
        (continuousOn_pi.mpr fun j => (hL j).continuousOn)
    have hsc : ContinuousOn (fun kt : K × ℂ => (kt.1, logGraph x.1 L kt.2))
        (univ ×ˢ ball (chartAt ℂ x.1 x.1) r) :=
      continuous_fst.continuousOn.prodMk
        (hc.comp continuous_snd.continuousOn fun _ h => h.2)
    have h := hR.comp hsc (fun _ h => ⟨mem_univ _, hmap h.2⟩)
    exact (h (k, z) ⟨mem_univ _, hz⟩).continuousAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hz⟩)
  have hlocal (k : K) (x : X × (Fin m → ℂ)) (hx : x ∈ U) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ x.1 x.1) ∧
        ∀ᶠ y in 𝓝[U] x, g (chartAt ℂ x.1 y.1) * Q k y = P k y := by
    obtain ⟨r, ρ, L, hρ, hρr, htar, hL, hF₀, hmap, hnear, hQbd⟩ := localChart k x hx
    let z₀ := chartAt ℂ x.1 x.1
    let f := logGraph x.1 L
    let p (k : K) (z : ℂ) := P k (f z)
    let q (k : K) (z : ℂ) := Q k (f z)
    let ratio (k : K) (z : ℂ) := p k z / q k z
    have hsmall : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball hρr
    have hcircle : sphere z₀ ρ ⊆ closedBall z₀ ρ := sphere_subset_closedBall
    have hcp (z : ℂ) (hz : z ∈ closedBall z₀ ρ) :=
      compChart x r L htar hL hmap P hPc k z (hsmall hz)
    have hcq (z : ℂ) (hz : z ∈ closedBall z₀ ρ) :=
      compChart x r L htar hL hmap Q hQc k z (hsmall hz)
    have hconv := tendstoUniformlyOn_of_jointContinuousAt_compact
      (isCompact_sphere z₀ ρ) ratio (fun z hz => (hcp z (hcircle hz)).div (hcq z (hcircle hz)) (hQbd z hz))
    have hnz := eventually_forall_compact_of_eventually_prod (k := k)
      (isCompact_sphere z₀ ρ) (P := fun kt => q kt.1 kt.2 ≠ 0)
      (fun z hz => (hcq z (hcircle hz)).tendsto.eventually_ne (hQbd z hz))
    have hk : k ∈ closure D := hD k
    obtain ⟨s, hs, hsk⟩ := mem_closure_iff_seq_limit.mp hk
    let E (n : ℕ) (z : ℂ) := F ⟨s n, hs n⟩ (f z)
    have hEa (n : ℕ) : DifferentiableOn ℂ (E n) (closedBall z₀ ρ) := by
      exact ((hFa ⟨s n, hs n⟩).analyticOnNhd_logGraph x.1 htar hL hmap).differentiableOn.mono hsmall
    have hEq (n : ℕ) (z : ℂ) (hz : z ∈ closedBall z₀ ρ) :
        E n z * q (s n) z = p (s n) z := hFQ ⟨s n, hs n⟩ (f z) (hmap (hsmall hz))
    have hB : TendstoUniformlyOn E (ratio k) atTop (sphere z₀ ρ) := by
      apply (hconv.seq_tendstoUniformlyOn s hsk).congr
      filter_upwards [hsk.eventually hnz] with n hn t ht
      exact ((eq_div_iff (hn t ht)).mpr (hEq n t (hcircle ht))).symm
    have hp (z : ℂ) (hz : z ∈ closedBall z₀ ρ) :
        Tendsto (fun n => p (s n) z) atTop (𝓝 (p k z)) :=
      (hcp z hz).tendsto.comp (hsk.prodMk_nhds tendsto_const_nhds)
    have hq (z : ℂ) (hz : z ∈ closedBall z₀ ρ) :
        Tendsto (fun n => q (s n) z) atTop (𝓝 (q k z)) :=
      (hcq z hz).tendsto.comp (hsk.prodMk_nhds tendsto_const_nhds)
    obtain ⟨g, _, hga, hg⟩ := exists_quotient_extension_of_boundary_limit hρ hEa hB hp hq hEq
    refine ⟨g, hga.analyticAt (ball_mem_nhds _ hρ), ?_⟩
    filter_upwards [hnear] with y hy
    have he := hg (ball_subset_closedBall hy.1)
    simpa only [p, q, f, hy.2] using he
  have existsH (k : K) :=
    exists_branchAnalytic_quotient_of_local (fun _ hy => (hQa k).frequently_ne_zero hy (hQne k))
      (hlocal k)
  choose H hHa hHQ using existsH
  refine ⟨H, hHa, hHQ, ?_, ?_⟩
  · intro k x hx
    apply quotient_germ_value_unique ((hQa k).frequently_ne_zero hx (hQne k))
      ((hHa k).continuousOn x hx) ((hFa k).continuousOn x hx)
    · filter_upwards [self_mem_nhdsWithin (s := U)] with y hy
      exact hHQ k y hy
    · filter_upwards [self_mem_nhdsWithin (s := U)] with y hy
      exact hFQ k y hy
  · intro kx hkx
    obtain ⟨k, x⟩ := kx
    have hx : x ∈ U := hkx.2
    obtain ⟨r, ρ, L, hρ, hρr, htar, hL, hF₀, hmap, hnear, hQbd⟩ := localChart k x hx
    let z₀ := chartAt ℂ x.1 x.1
    let f := logGraph x.1 L
    let E (k' : K) (z : ℂ) := H k' (f z)
    let p (k' : K) (z : ℂ) := P k' (f z)
    let q (k' : K) (z : ℂ) := Q k' (f z)
    let ratio (k' : K) (z : ℂ) := p k' z / q k' z
    have hsmall : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball hρr
    have hcircle : sphere z₀ ρ ⊆ closedBall z₀ ρ := sphere_subset_closedBall
    have hcp (z : ℂ) (hz : z ∈ sphere z₀ ρ) :=
      compChart x r L htar hL hmap P hPc k z (hsmall (hcircle hz))
    have hcq (z : ℂ) (hz : z ∈ sphere z₀ ρ) :=
      compChart x r L htar hL hmap Q hQc k z (hsmall (hcircle hz))
    have hconv := tendstoUniformlyOn_of_jointContinuousAt_compact
      (isCompact_sphere z₀ ρ) ratio (fun z hz => (hcp z hz).div (hcq z hz) (hQbd z hz))
    have hnz := eventually_forall_compact_of_eventually_prod (k := k)
      (isCompact_sphere z₀ ρ) (P := fun kt => q kt.1 kt.2 ≠ 0)
      (fun z hz => (hcq z hz).tendsto.eventually_ne (hQbd z hz))
    have hdiff (k' : K) : DifferentiableOn ℂ (E k') (closedBall z₀ ρ) :=
      ((hHa k').analyticOnNhd_logGraph x.1 htar hL hmap).differentiableOn.mono hsmall
    have hEq (k' : K) (z : ℂ) (hz : z ∈ sphere z₀ ρ) (hn : q k' z ≠ 0) :
        ratio k' z = E k' z :=
      ((eq_div_iff hn).mpr (hHQ k' (f z) (hmap (hsmall (hcircle hz))))).symm
    have hbd : TendstoUniformlyOn E (E k) (𝓝 k) (sphere z₀ ρ) :=
      (hconv.congr (hnz.mono fun k' hk' z hz => hEq k' z hz (hk' z hz))).congr_right
        (fun z hz => hEq k z hz (hQbd z hz))
    have hfull := tendstoUniformlyOn_closedBall_of_sphere hρ
      (Eventually.of_forall hdiff) (hdiff k) hbd
    change Tendsto (Function.uncurry H) (𝓝[univ ×ˢ U] (k, x)) (𝓝 (H k x))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hknear := (Metric.tendstoUniformlyOn_iff.mp hfull) (ε / 2) (half_pos hε)
    have hcentre : E k z₀ = H k x := congrArg (H k) hF₀
    have hEcont := ((hdiff k).continuousOn z₀ (mem_closedBall_self hρ.le)).continuousAt
      (closedBall_mem_nhds z₀ hρ)
    have hxnear : ∀ᶠ y in 𝓝[U] x, dist (E k (chartAt ℂ x.1 y.1)) (E k z₀) < ε / 2 :=
      (hEcont.tendsto.comp (tendsto_branch_coordinate (U := U) x)).eventually
        (ball_mem_nhds _ (half_pos hε))
    have hfst : Tendsto Prod.fst (𝓝[univ ×ˢ U] (k, x)) (𝓝 k) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsnd : Tendsto Prod.snd (𝓝[univ ×ˢ U] (k, x)) (𝓝[U] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨
        continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := univ ×ˢ U)] with y hy
      exact hy.2
    filter_upwards [hfst.eventually hknear, hsnd.eventually hnear, hsnd.eventually hxnear] with
      kx hku hy hxc
    have he := hku _ (ball_subset_closedBall hy.1)
    change dist (E k (chartAt ℂ x.1 kx.2.1)) (H kx.1 (f (chartAt ℂ x.1 kx.2.1))) < ε / 2 at he
    rw [show f (chartAt ℂ x.1 kx.2.1) = kx.2 from hy.2] at he
    change dist (H kx.1 kx.2) (H k x) < ε
    rw [← hcentre]
    calc
      _ ≤ dist (H kx.1 kx.2) (E k (chartAt ℂ x.1 kx.2.1)) +
          dist (E k (chartAt ℂ x.1 kx.2.1)) (E k z₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact he) hxc
      _ = ε := by ring

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

theorem regular_of_mem_log_component {m : ℕ} {G : Fin m → X → ℂ}
    {b₀ x : X × (Fin m → ℂ)} (hx : x ∈ connectedComponentIn (logCover G) b₀) :
    x.1 ∈ regularLocus G :=
  mem_regularLocus_of_logCover (connectedComponentIn_subset _ _ hx)

/-- If there is no pole, the norm throughout a local deleted disk is
bounded by the norm on the same branch over its boundary circle. -/
theorem norm_le_of_bound_on_log_circle {m k l : ℕ} {G : Fin m → X → ℂ}
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    {b₀ : X × (Fin m → ℂ)} (hb₀ : b₀ ∈ logCover G)
    (hden : powerSum d e b₀.2 ≠ 0) (hpole : ¬ hasSectorialPole G c a d e b₀)
    {H : X × (Fin m → ℂ) → ℂ}
    (hHa : BranchAnalytic (connectedComponentIn (logCover G) b₀) H)
    (hHQ : ∀ y ∈ connectedComponentIn (logCover G) b₀, H y * powerSum d e y.2 = powerSum c a y.2)
    (hcompact : ∀ B : Set X, IsCompact B → B ⊆ regularLocus G →
      ∃ M : ℝ, ∀ y ∈ connectedComponentIn (logCover G) b₀, y.1 ∈ B → ‖H y‖ ≤ M)
    {p : X} {r ρ C : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) {n : Fin m → ℤ}
    {V : Fin m → ℂ → ℂ}
    (htar : MapsTo (fun t => chartAt ℂ p p + t) (ball (0 : ℂ) r) (chartAt ℂ p).target)
    (hVa : ∀ j, AnalyticOnNhd ℂ (V j) (ball 0 r))
    (hdata : ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      (chartAt ℂ p).symm (chartAt ℂ p p + t) ∈ regularLocus G ∧
        ∀ j, G j ((chartAt ℂ p).symm (chartAt ℂ p p + t)) =
          t ^ (n j) * Complex.exp (V j t))
    (hcircle : ∀ y ∈ connectedComponentIn (logCover G) b₀,
      y.1 ∈ (chartAt ℂ p).symm '' sphere (chartAt ℂ p p) ρ → ‖H y‖ ≤ C)
    {y : X × (Fin m → ℂ)} (hy : y ∈ connectedComponentIn (logCover G) b₀)
    (hyp : y.1 ≠ p) (hys : y.1 ∈ (chartAt ℂ p).source)
    (hyρ : chartAt ℂ p y.1 ∈ ball (chartAt ℂ p p) ρ) :
    ‖H y‖ ≤ C := by
  let U := connectedComponentIn (logCover G) b₀
  let E := chartAt ℂ p
  let z₀ := E p
  let t := E y.1 - z₀
  have ht : t ≠ 0 := sub_ne_zero.mpr
    (fun h => hyp (E.injOn hys (mem_chart_source ℂ p) h))
  let w₀ := Complex.log t
  have hwt : Complex.exp w₀ = t := Complex.exp_log ht
  have htρ : ‖t‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, t] using hyρ
  have hwe : Real.exp w₀.re < r := by
    rw [← Complex.norm_exp, hwt]
    exact htρ.trans hρr
  have hwy : E.symm (z₀ + Complex.exp w₀) = y.1 := by
    rw [hwt, show z₀ + t = E y.1 by simp [t], E.left_inv hys]
  obtain ⟨W, hW, hW₀, hmap⟩ := exists_halfPlane_log_lift htar hVa hdata hy hwe hwy
  let F := halfPlaneLift p n W
  have hFy : F w₀ = y := Prod.ext hwy hW₀
  have hQ := branchAnalytic_powerSum (G := G) b₀ d e
  have hQnot := not_eventually_zero_on_halfPlaneLift hQ
    ⟨b₀, mem_connectedComponentIn hb₀, hden⟩ (hρ.trans hρr) htar hW hmap
  rcases pole_or_eventually_bounded_lift G c a d e b₀ p (hρ.trans hρr) n W htar hW hmap with
    hn | hp | ⟨M, hM⟩
  · exact (hQnot hn).elim
  · exact (hpole hp).elim
  obtain ⟨b, hb⟩ := exists_real_cutoff_of_eventually_farLeft hM
  let a₀ := Real.log ρ
  let b₁ := min b a₀
  have hb₁ : b₁ ≤ b := min_le_left _ _
  let A := closedBall z₀ ρ \ ball z₀ (Real.exp b₁)
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hzdata (z : ℂ) (hz : z ∈ A) : z - z₀ ∈ ball (0 : ℂ) r ∧ z - z₀ ≠ 0 := by
    have hup : ‖z - z₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
    have hlo : Real.exp b₁ ≤ ‖z - z₀‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hz.2
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hup.trans_lt hρr,
      norm_pos_iff.mp ((Real.exp_pos b₁).trans_le hlo)⟩
  have hAt : A ⊆ E.target := by
    intro z hz
    have he := htar (hzdata z hz).1
    change z₀ + (z - z₀) ∈ E.target at he
    simpa using he
  have hAreg : E.symm '' A ⊆ regularLocus G := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hdata (z - z₀) (hzdata z hz).1 (hzdata z hz).2
    have hh : E.symm (z₀ + (z - z₀)) ∈ regularLocus G := h.1
    simpa using hh
  obtain ⟨N, hN⟩ := hcompact (E.symm '' A)
    (hAc.image_of_continuousOn (E.continuousOn_symm.mono hAt)) hAreg
  have hdom (w : ℂ) (hw : w.re ≤ a₀) : Real.exp w.re < r := by
    have h := Real.exp_monotone hw
    rw [Real.exp_log hρ] at h
    exact h.trans_lt hρr
  have hB (w : ℂ) (hw : w.re ≤ a₀) : ‖(H ∘ F) w‖ ≤ max M N := by
    have hFw : F w ∈ U := hmap (hdom w hw)
    by_cases htail : w.re ≤ b₁
    · obtain ⟨hq, hm⟩ := hb w (htail.trans hb₁)
      have hh : H (F w) = powerSum c a (F w).2 / powerSum d e (F w).2 :=
        (eq_div_iff hq).mpr (hHQ _ hFw)
      exact (show ‖H (F w)‖ ≤ M by rw [hh]; exact hm).trans (le_max_left _ _)
    · apply (hN _ hFw ?_).trans (le_max_right _ _)
      refine ⟨z₀ + Complex.exp w, ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact (Real.exp_monotone hw).trans_eq (Real.exp_log hρ)
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact not_lt.mpr (Real.exp_monotone (le_of_not_ge htail))
  have hC (w : ℂ) (hw : w.re = a₀) : ‖(H ∘ F) w‖ ≤ C := by
    have hFw : F w ∈ U := hmap (hdom w hw.le)
    apply hcircle _ hFw
    refine ⟨z₀ + Complex.exp w, ?_, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw]
    exact Real.exp_log hρ
  have hdiff : DifferentiableOn ℂ (H ∘ F) {w : ℂ | w.re ≤ a₀} :=
    (hHa.analyticOnNhd_halfPlaneLift htar hW hmap).differentiableOn.mono (fun w hw => hdom w hw)
  have hw₀ : w₀.re ≤ a₀ := by
    apply (Real.exp_le_exp).mp
    rw [Real.exp_log hρ, ← Complex.norm_exp, hwt]
    exact htρ.le
  have h := norm_le_of_left_halfPlane hdiff hB hC hw₀
  simpa only [Function.comp_apply, hFy] using h

end SectorialPole

open Filter Set
open scoped Topology Manifold ContDiff BigOperators

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

abbrev DeckPeriod {m : ℕ} (G : Fin m → X → ℂ) (b₀ : X × (Fin m → ℂ)) :=
  {δ : Fin m → ℂ // (∀ j, Complex.exp (δ j) = 1) ∧
    MapsTo (logShift δ) (connectedComponentIn (logCover G) b₀)
      (connectedComponentIn (logCover G) b₀)}

noncomputable def deckPhase {m k l : ℕ} {G : Fin m → X → ℂ} {b₀ : X × (Fin m → ℂ)}
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ) (i : Fin k ⊕ Fin l)
    (δ : DeckPeriod G b₀) : ℂ :=
  ∏ j, Complex.exp (((Sum.elim a e i j : ℝ) : ℂ) * δ.1 j)

abbrev DeckParameters {m k l : ℕ} (G : Fin m → X → ℂ) (b₀ : X × (Fin m → ℂ))
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ) :=
  ↥(phaseClosure (deckPhase (G := G) (b₀ := b₀) a e))

theorem deckPhase_norm {m k l : ℕ} {G : Fin m → X → ℂ} {b₀ : X × (Fin m → ℂ)}
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ)
    (i : Fin k ⊕ Fin l) (δ : DeckPeriod G b₀) : ‖deckPhase a e i δ‖ = 1 :=
  norm_monomial_phase (Sum.elim a e i) δ.1 δ.2.1

noncomputable def deckParameter {m k l : ℕ}
    {G : Fin m → X → ℂ} {b₀ : X × (Fin m → ℂ)}
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ)
    (δ : DeckPeriod G b₀) : DeckParameters G b₀ a e :=
  ⟨fun i => deckPhase a e i δ, subset_closure (mem_range_self δ)⟩

theorem denseRange_deckParameter {m k l : ℕ}
    {G : Fin m → X → ℂ} {b₀ : X × (Fin m → ℂ)}
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ) :
    DenseRange (deckParameter (G := G) (b₀ := b₀) a e) := by
  intro z
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change z.1 ∈ closure (Subtype.val '' range (deckParameter a e))
  have hImage : (Subtype.val '' range (deckParameter (G := G) (b₀ := b₀) a e)) =
      range (fun δ : DeckPeriod G b₀ => fun i => deckPhase a e i δ) := by
    ext f
    constructor
    · rintro ⟨_, ⟨δ, rfl⟩, rfl⟩
      exact mem_range_self δ
    · rintro ⟨δ, rfl⟩
      exact ⟨_, mem_range_self δ, rfl⟩
  rw [hImage]
  exact z.2

theorem compactSpace_deckParameters {m k l : ℕ}
    (G : Fin m → X → ℂ) (b₀ : X × (Fin m → ℂ))
    (a : Fin k → Fin m → ℝ) (e : Fin l → Fin m → ℝ) :
    CompactSpace (DeckParameters G b₀ a e) :=
  isCompact_iff_compactSpace.mp (isCompact_phaseClosure (deckPhase_norm (G := G) (b₀ := b₀) a e))

theorem BranchAnalytic.comp_logShift {m : ℕ} {G : Fin m → X → ℂ}
    {b₀ : X × (Fin m → ℂ)} {H : X × (Fin m → ℂ) → ℂ}
    (hHa : BranchAnalytic (connectedComponentIn (logCover G) b₀) H)
    (δ : DeckPeriod G b₀) :
    BranchAnalytic (connectedComponentIn (logCover G) b₀) (H ∘ logShift δ.1) := by
  let U := connectedComponentIn (logCover G) b₀
  intro x hx
  obtain ⟨g, hg, he⟩ := hHa (logShift δ.1 x) (δ.2.2 hx)
  have ht : Tendsto (logShift δ.1) (𝓝[U] x) (𝓝[U] (logShift δ.1 x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      (continuous_logShift δ.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := U)] with y hy
    exact δ.2.2 hy
  exact ⟨g, hg, ht.eventually he⟩

set_option maxHeartbeats 1200000 in
theorem exists_deck_quotient_family [IsManifold 𝓘(ℂ, ℂ) ω X]
    {m k l : ℕ} {G : Fin m → X → ℂ} (b₀ : X × (Fin m → ℂ)) (hb : b₀ ∈ logCover G)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (hn : powerSum d e b₀.2 ≠ 0)
    {F : X × (Fin m → ℂ) → ℂ}
    (hFa : BranchAnalytic (connectedComponentIn (logCover G) b₀) F)
    (hFQ : ∀ x ∈ connectedComponentIn (logCover G) b₀,
      F x * powerSum d e x.2 = powerSum c a x.2) :
    let U := connectedComponentIn (logCover G) b₀
    let K := DeckParameters G b₀ a e
    ∃ H : K → (X × (Fin m → ℂ)) → ℂ,
      (∀ k, BranchAnalytic U (H k)) ∧
      ContinuousOn (Function.uncurry H) (univ ×ˢ U) ∧
      (∀ k x, x ∈ U → H k x ∈ closure (F '' U)) ∧
      (∀ x ∈ U, ∀ y ∈ U, x.1 = y.1 → ∃ k, H k x = F y) ∧
      (∀ k C, (∀ x ∈ U, H k x = C) → ∀ x ∈ U,
        powerSum c a x.2 = C * powerSum d e x.2) := by
  classical
  intro U K
  let J := Fin k ⊕ Fin l
  let Γ := DeckPeriod G b₀
  let χ := deckPhase (G := G) (b₀ := b₀) a e
  let T (δ : Γ) (x : U) : U := ⟨logShift δ.1 x.1, δ.2.2 x.2⟩
  let weight (z : K) (i : J) := z.1 i
  let P (z : K) (x : X × (Fin m → ℂ)) :=
    powerSum (fun i => weight z (.inl i) * c i) a x.2
  let Q (z : K) (x : X × (Fin m → ℂ)) :=
    powerSum (fun i => weight z (.inr i) * d i) e x.2
  let p (i : J) (x : U) : ℂ :=
    Sum.elim (fun i => c i * ∏ j, Complex.exp ((a i j : ℂ) * x.1.2 j)) (fun _ => 0) i
  let q (i : J) (x : U) : ℂ :=
    Sum.elim (fun _ => 0) (fun i => d i * ∏ j, Complex.exp ((e i j : ℂ) * x.1.2 j)) i
  have hpeig (i : J) (δ : Γ) (x : U) : p i (T δ x) = χ i δ * p i x := by
    cases i with
    | inl i =>
      simp only [p, χ, T, logShift, Pi.add_apply, deckPhase, Sum.elim_inl, mul_add,
        Complex.exp_add, Finset.prod_mul_distrib]
      ring
    | inr i => simp [p]
  have hqeig (i : J) (δ : Γ) (x : U) : q i (T δ x) = χ i δ * q i x := by
    cases i with
    | inl i => simp [q]
    | inr i =>
      simp only [q, χ, T, logShift, Pi.add_apply, deckPhase, Sum.elim_inr, mul_add,
        Complex.exp_add, Finset.prod_mul_distrib]
      ring
  have hp (x : U) : ∑ i, p i x = powerSum c a x.1.2 := by
    change (∑ i : Fin k ⊕ Fin l, p i x) = _
    rw [Fintype.sum_sum_type]
    simp [p, powerSum]
  have hq (x : U) : ∑ i, q i x = powerSum d e x.1.2 := by
    change (∑ i : Fin k ⊕ Fin l, q i x) = _
    rw [Fintype.sum_sum_type]
    simp [q, powerSum]
  have hP (z : K) (x : U) : ∑ i, weight z i * p i x = P z x.1 := by
    change (∑ i : Fin k ⊕ Fin l, weight z i * p i x) = _
    rw [Fintype.sum_sum_type]
    simp [p, P, powerSum, mul_assoc]
  have hQ (z : K) (x : U) : ∑ i, weight z i * q i x = Q z x.1 := by
    change (∑ i : Fin k ⊕ Fin l, weight z i * q i x) = _
    rw [Fintype.sum_sum_type]
    simp [q, Q, powerSum, mul_assoc]
  have hQne (z : K) : ∃ x ∈ U, Q z x ≠ 0 := by
    by_contra! hzero
    have h : ∀ x : U, ∑ i, weight z i * q i x = 0 :=
      fun x => (hQ z x).trans (hzero x.1 x.2)
    let x₀ : U := ⟨b₀, mem_connectedComponentIn hb⟩
    have he := sum_eq_zero_of_phase_sum_eq_zero T χ (deckPhase_norm a e) z.2 q hqeig h x₀
    exact hn ((hq x₀).symm.trans he)
  have hcont (z : J) : Continuous (fun k : K => weight k z) :=
    (continuous_apply z).comp continuous_subtype_val
  have hPc : Continuous (Function.uncurry P) := by
    unfold P powerSum Function.uncurry
    apply continuous_finsetSum
    intro i hi
    exact (((hcont (Sum.inl i)).comp continuous_fst).mul continuous_const).mul
      (continuous_finsetProd _ fun j _ => Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))
  have hQc : Continuous (Function.uncurry Q) := by
    unfold Q powerSum Function.uncurry
    apply continuous_finsetSum
    intro i hi
    exact (((hcont (Sum.inr i)).comp continuous_fst).mul continuous_const).mul
      (continuous_finsetProd _ fun j _ => Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))
  let D := range (deckParameter (G := G) (b₀ := b₀) a e)
  let δ (z : D) : Γ := z.2.choose
  have hδ (z : D) : deckParameter a e (δ z) = z.1 := z.2.choose_spec
  let F' (z : D) := F ∘ logShift (δ z).1
  have hF'a (z : D) : BranchAnalytic U (F' z) := hFa.comp_logShift (δ z)
  have hDeck (η : Γ) (x : X × (Fin m → ℂ)) :
      P (deckParameter a e η) x = powerSum c a (logShift η.1 x).2 ∧
      Q (deckParameter a e η) x = powerSum d e (logShift η.1 x).2 := by
    constructor
    · rw [show (logShift η.1 x).2 = x.2 + η.1 from rfl, powerSum_add_logs]
      unfold P powerSum
      apply Finset.sum_congr rfl
      intro i hi
      simp only [weight, deckParameter, deckPhase, Sum.elim_inl]
      ring
    · rw [show (logShift η.1 x).2 = x.2 + η.1 from rfl, powerSum_add_logs]
      unfold Q powerSum
      apply Finset.sum_congr rfl
      intro i hi
      simp only [weight, deckParameter, deckPhase, Sum.elim_inr]
      ring
  have hF'Q (z : D) (x : X × (Fin m → ℂ)) (hx : x ∈ U) :
      F' z x * Q z.1 x = P z.1 x := by
    rw [← hδ z, (hDeck (δ z) x).1, (hDeck (δ z) x).2]
    exact hFQ _ ((δ z).2.2 hx)
  obtain ⟨H, hHa, hHQ, hHD, hHc⟩ := exists_continuous_phase_quotients b₀
    (denseRange_deckParameter a e) P Q hPc.continuousOn hQc.continuousOn
    (fun z => branchAnalytic_powerSum b₀ _ e) hQne F' hF'a hF'Q
  have hTrans (η : Γ) (x : X × (Fin m → ℂ)) (hx : x ∈ U) :
      H (deckParameter a e η) x = F (logShift η.1 x) := by
    apply quotient_germ_value_unique
      ((branchAnalytic_powerSum b₀ (fun i => weight (deckParameter a e η) (.inr i) * d i) e)
        |>.frequently_ne_zero hx (hQne _))
      ((hHa _).continuousOn x hx) ((hFa.comp_logShift η).continuousOn x hx)
    · filter_upwards [self_mem_nhdsWithin (s := U)] with y hy
      exact hHQ _ y hy
    · filter_upwards [self_mem_nhdsWithin (s := U)] with y hy
      change F (logShift η.1 y) * Q (deckParameter a e η) y = P (deckParameter a e η) y
      rw [(hDeck η y).1, (hDeck η y).2]
      exact hFQ _ (η.2.2 hy)
  refine ⟨H, hHa, hHc, ?_, ?_, ?_⟩
  · intro z x hx
    have hc : Continuous (fun z : K => H z x) := by
      have he := hHc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z (_ : z ∈ univ) => ⟨mem_univ _, hx⟩)
      exact continuousOn_univ.mp he
    have hz := hc.continuousAt.continuousWithinAt.mem_closure_image ((denseRange_deckParameter a e) z)
    apply closure_mono _ hz
    rintro t ⟨v, ⟨η, rfl⟩, rfl⟩
    change H (deckParameter a e η) x ∈ F '' U
    rw [hTrans η x hx]
    exact ⟨_, η.2.2 hx, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨δ, hδ, hxy', hmap⟩ := exists_logShift_of_same_fiber hx hy hxy
    let η : Γ := ⟨δ, hδ, hmap⟩
    exact ⟨deckParameter a e η, (hTrans η x hx).trans (congrArg F hxy')⟩
  · intro z C hconst x hx
    have hrel (y : U) : (∑ i, weight z i * p i y) = C * ∑ i, weight z i * q i y := by
      rw [hP z y, hQ z y, ← hHQ z y.1 y.2, hconst y.1 y.2]
    have he := ratio_eq_of_phase_ratio_eq T χ (deckPhase_norm a e) z.2 p q C hpeig hqeig hrel
      (⟨x, hx⟩ : U)
    rwa [hp, hq] at he

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

/-- Take the maximum of the phase family over compact representatives
of a regular base set. -/
theorem exists_phase_maximum_on_base {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {m : ℕ} {G : Fin m → X → ℂ} {b₀ : X × (Fin m → ℂ)} (hb₀ : b₀ ∈ logCover G)
    (H : K → (X × (Fin m → ℂ)) → ℂ) (F : X × (Fin m → ℂ) → ℂ)
    (hHc : ContinuousOn (Function.uncurry H) (univ ×ˢ connectedComponentIn (logCover G) b₀))
    (htrans : ∀ x ∈ connectedComponentIn (logCover G) b₀,
      ∀ y ∈ connectedComponentIn (logCover G) b₀, x.1 = y.1 → ∃ k, H k x = F y)
    (B : Set X) (hB : IsCompact B) (hBreg : B ⊆ regularLocus G) :
    ∃ k x, x ∈ connectedComponentIn (logCover G) b₀ ∧
      ∀ y ∈ connectedComponentIn (logCover G) b₀, y.1 ∈ B → ‖F y‖ ≤ ‖H k x‖ := by
  let U := connectedComponentIn (logCover G) b₀
  have hb : b₀ ∈ U := mem_connectedComponentIn hb₀
  obtain ⟨k₀, _⟩ := htrans b₀ hb b₀ hb rfl
  obtain ⟨D, hDc, hDu, hD⟩ := exists_compact_log_representatives b₀ hB hBreg
  let D' := insert b₀ D
  have hD'c : IsCompact D' := hDc.insert b₀
  have hD'u : D' ⊆ U := insert_subset hb hDu
  have hProd : IsCompact ((univ : Set K) ×ˢ D') := isCompact_univ.prod hD'c
  have hsub : (univ : Set K) ×ˢ D' ⊆ univ ×ˢ U := fun _ h => ⟨h.1, hD'u h.2⟩
  obtain ⟨kx, hkx, hmax⟩ := hProd.exists_isMaxOn
    ⟨(k₀, b₀), mem_univ k₀, mem_insert b₀ D⟩ (hHc.mono hsub).norm
  refine ⟨kx.1, kx.2, hD'u hkx.2, ?_⟩
  intro y hy hyB
  obtain ⟨x, hx, hxy⟩ := hD ⟨hyB, mem_image_of_mem _ hy⟩
  obtain ⟨k, hk⟩ := htrans x (hDu hx) y hy hxy
  rw [← hk]
  exact hmax (show (k, x) ∈ (univ : Set K) ×ˢ D' from ⟨mem_univ k, mem_insert_of_mem b₀ hx⟩)

set_option maxHeartbeats 1500000 in
theorem contradiction_of_deck_quotient_family [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {m k l : ℕ} (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, (regular (G j)).Nonempty)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b : X × (Fin m → ℂ)) (hb : b ∈ logCover G) (hd : powerSum d e b.2 ≠ 0)
    (hc : ∃ b' ∈ connectedComponentIn (logCover G) b, powerSum d e b'.2 ≠ 0 ∧
      powerSum c a b'.2 / powerSum d e b'.2 ≠ powerSum c a b.2 / powerSum d e b.2)
    (hpole : ¬ hasSectorialPole G c a d e b)
    (F : X × (Fin m → ℂ) → ℂ) (H : K → (X × (Fin m → ℂ)) → ℂ)
    (hFa : BranchAnalytic (connectedComponentIn (logCover G) b) F)
    (hFQ : ∀ x ∈ connectedComponentIn (logCover G) b,
      F x * powerSum d e x.2 = powerSum c a x.2)
    (hHa : ∀ k, BranchAnalytic (connectedComponentIn (logCover G) b) (H k))
    (hHc : ContinuousOn (Function.uncurry H) (univ ×ˢ connectedComponentIn (logCover G) b))
    (hclos : ∀ k x, x ∈ connectedComponentIn (logCover G) b →
      H k x ∈ closure (F '' connectedComponentIn (logCover G) b))
    (htrans : ∀ x ∈ connectedComponentIn (logCover G) b,
      ∀ y ∈ connectedComponentIn (logCover G) b, x.1 = y.1 → ∃ k, H k x = F y)
    (hconst : ∀ k C, (∀ x ∈ connectedComponentIn (logCover G) b, H k x = C) →
      ∀ x ∈ connectedComponentIn (logCover G) b, powerSum c a x.2 = C * powerSum d e x.2) :
    False := by
  classical
  let U := connectedComponentIn (logCover G) b
  have hbU : b ∈ U := mem_connectedComponentIn hb
  have hcompact (B : Set X) (hB : IsCompact B) (hBreg : B ⊆ regularLocus G) :
      ∃ M : ℝ, ∀ y ∈ U, y.1 ∈ B → ‖F y‖ ≤ M := by
    obtain ⟨k, x, _, h⟩ := exists_phase_maximum_on_base hb H F hHc htrans B hB hBreg
    exact ⟨‖H k x‖, h⟩
  let S := (regularLocus G)ᶜ
  letI : Finite S := (finite_compl_regularLocus G hMeromorphic hNonzero).to_subtype
  have hlift (p : S) := exists_local_meromorphic_log_data G hMeromorphic hNonzero p.1
  choose r n V hr htar hVa hdata using hlift
  let E (p : S) := chartAt ℂ p.1
  let ρ (p : S) := r p / 2
  have hρ (p : S) : 0 < ρ p := half_pos (hr p)
  have hρr (p : S) : ρ p < r p := half_lt_self (hr p)
  let D (p : S) : Set X := (E p).source ∩ (E p) ⁻¹' ball (E p p.1) (ρ p)
  let W (p : S) : Set X := (E p).symm '' sphere (E p p.1) (ρ p)
  have hDo (p : S) : IsOpen (D p) :=
    (E p).continuousOn.isOpen_inter_preimage (E p).open_source isOpen_ball
  have hpD (p : S) : p.1 ∈ D p := ⟨mem_chart_source ℂ _, mem_ball_self (hρ p)⟩
  have hzW (p : S) (z : ℂ) (hz : z ∈ sphere (E p p.1) (ρ p)) :
      z - E p p.1 ∈ ball (0 : ℂ) (r p) ∧ z - E p p.1 ≠ 0 := by
    have h : ‖z - E p p.1‖ = ρ p := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right, h] using hρr p,
      norm_pos_iff.mp (by rw [h]; exact hρ p)⟩
  have hWs (p : S) : sphere (E p p.1) (ρ p) ⊆ (E p).target := by
    intro z hz
    have h := htar p (hzW p z hz).1
    change E p p.1 + (z - E p p.1) ∈ (E p).target at h
    simpa using h
  have hWc (p : S) : IsCompact (W p) :=
    (isCompact_sphere _ _).image_of_continuousOn ((E p).continuousOn_symm.mono (hWs p))
  have hWreg (p : S) : W p ⊆ regularLocus G := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hdata p (z - E p p.1) (hzW p z hz).1 (hzW p z hz).2
    have hh : (E p).symm (E p p.1 + (z - E p p.1)) ∈ regularLocus G := h.1
    simpa using hh
  let B : Set X := (⋃ p, D p)ᶜ ∪ ⋃ p, W p
  have hB : IsCompact B :=
    (isOpen_iUnion hDo).isClosed_compl.isCompact.union (isCompact_iUnion hWc)
  have hBreg : B ⊆ regularLocus G := by
    intro x hx
    rcases hx with hd | hw
    · by_contra hn
      exact hd (mem_iUnion.mpr ⟨⟨x, hn⟩, hpD ⟨x, hn⟩⟩)
    · obtain ⟨p, hp⟩ := mem_iUnion.mp hw
      exact hWreg p hp
  obtain ⟨k₀, x₀, hx₀, hBbound⟩ := exists_phase_maximum_on_base hb H F hHc htrans B hB hBreg
  let M := ‖H k₀ x₀‖
  have hFbound (y : X × (Fin m → ℂ)) (hy : y ∈ U) : ‖F y‖ ≤ M := by
    by_cases hyB : y.1 ∈ B
    · exact hBbound y hy hyB
    · have hyD : y.1 ∈ ⋃ p, D p := by
        by_contra hn
        exact hyB (Or.inl hn)
      obtain ⟨p, hp⟩ := mem_iUnion.mp hyD
      have hne : y.1 ≠ p.1 := fun eq => p.2 (eq ▸ regular_of_mem_log_component hy)
      exact norm_le_of_bound_on_log_circle c a d e hb hd hpole hFa hFQ hcompact
        (hρ p) (hρr p) (htar p) (hVa p) (hdata p)
        (fun z hz hzw => hBbound z hz (Or.inr (mem_iUnion.mpr ⟨p, hzw⟩)))
        hy hne hp.1 hp.2
  have hHbound (k : K) (y : X × (Fin m → ℂ)) (hy : y ∈ U) : ‖H k y‖ ≤ M := by
    have hs : IsClosed {z : ℂ | ‖z‖ ≤ M} := isClosed_le continuous_norm continuous_const
    apply closure_minimal (t := {z : ℂ | ‖z‖ ≤ M}) _ hs (hclos k y hy)
    rintro _ ⟨x, hx, rfl⟩
    exact hFbound x hx
  have hloc : ∀ᶠ y in 𝓝[U] x₀, H k₀ y = H k₀ x₀ :=
    (hHa k₀).eventually_constant_of_local_max hx₀
      ((show ∀ᶠ y in 𝓝[U] x₀, y ∈ U from self_mem_nhdsWithin).mono
        fun y hy => hHbound k₀ y hy)
  have hdiff : BranchAnalytic U (fun y => H k₀ y - H k₀ x₀) := by
    intro y hy
    obtain ⟨g, hg, he⟩ := hHa k₀ y hy
    exact ⟨fun t => g t - H k₀ x₀, hg.sub analyticAt_const,
      he.mono fun _ hz => congrArg (fun t : ℂ => t - H k₀ x₀) hz⟩
  have heq (y : X × (Fin m → ℂ)) (hy : y ∈ U) : H k₀ y = H k₀ x₀ :=
    sub_eq_zero.mp (hdiff.zero_germ_eqOn hx₀ (hloc.mono fun _ h => sub_eq_zero.mpr h) hy)
  have hres := hconst k₀ (H k₀ x₀) heq
  obtain ⟨y, hy, hyD, hyN⟩ := hc
  apply hyN
  exact ((div_eq_iff hyD).mpr (hres y hy)).trans ((div_eq_iff hd).mpr (hres b hbU)).symm

end SectorialPole

open Filter Set Metric Complex
open scoped Topology Manifold ContDiff

namespace SectorialPole

open OMA.S_mo_512520

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable [IsManifold 𝓘(ℂ, ℂ) ω X]

set_option maxHeartbeats 1500000 in
theorem sectorial_pole [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (m k l : ℕ) (G : Fin m → X → ℂ)
    (hMeromorphic : ∀ j x, MeromorphicAt (inChart (G j) x) (chartAt ℂ x x))
    (hNonzero : ∀ j, ∃ x, AnalyticAt ℂ (inChart (G j) x) (chartAt ℂ x x) ∧ G j x ≠ 0)
    (c : Fin k → ℂ) (a : Fin k → Fin m → ℝ)
    (d : Fin l → ℂ) (e : Fin l → Fin m → ℝ)
    (b : X × (Fin m → ℂ)) (hb : b ∈ logCover G)
    (hd : powerSum d e b.2 ≠ 0)
    (hc : ∃ b' ∈ connectedComponentIn (logCover G) b, powerSum d e b'.2 ≠ 0 ∧
      powerSum c a b'.2 / powerSum d e b'.2 ≠ powerSum c a b.2 / powerSum d e b.2) :
    hasSectorialPole G c a d e b := by
  classical
  by_contra hpole
  let K := DeckParameters G b a e
  letI : CompactSpace K := compactSpace_deckParameters G b a e
  obtain ⟨F, hFa, hFQ⟩ := exists_branchAnalytic_quotient_of_no_sectorialPole c a d e b hb hd hpole
  obtain ⟨H, hHa, hHc, hclos, htrans, hconst⟩ := exists_deck_quotient_family b hb c a d e hd hFa hFQ
  exact contradiction_of_deck_quotient_family G hMeromorphic hNonzero c a d e b hb hd hc
    hpole F H hFa hFQ hHa hHc hclos htrans hconst

end SectorialPole

theorem OMA.solution : type_of% @OMA.S_mo_512520.main := by
  intro X _ _ _ _ _ _ _ m k l G hm hn c a d e b hb hd hc
  exact SectorialPole.sectorial_pole m k l G hm hn c a d e b hb hd hc
