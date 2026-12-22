import OMAStatements.S_arxiv_2412_07500

open MeasureTheory Filter Topology Set
open scoped Real Interval BigOperators

namespace Arxiv241207500Proof

abbrev IsH2 := OMA.S_arxiv_2412_07500.IsH2
noncomputable abbrev J := OMA.S_arxiv_2412_07500.J
abbrev betaStarSet := OMA.S_arxiv_2412_07500.betaStarSet
abbrev periodicFucikSpectrum := OMA.S_arxiv_2412_07500.periodicFucikSpectrum
abbrev betaHatSet := OMA.S_arxiv_2412_07500.betaHatSet

/-! ### Section 1: Elementary `IsH2` calculus, IBP, upper bound `β ≤ 1`, and nonemptiness -/

lemma max_sq_add_max_neg_sq (x : ℝ) :
    (max x 0) ^ 2 + (max (-x) 0) ^ 2 = x ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  · push Not at hx
    rw [max_eq_right hx.le, max_eq_left (by linarith)]; ring

lemma max_mul_self (x : ℝ) : max x 0 * x = (max x 0) ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, sq]
  · rw [max_eq_right (le_of_not_ge hx), zero_mul, zero_pow two_ne_zero]

lemma neg_max_neg_mul_self (x : ℝ) : -(max (-x) 0) * x = (max (-x) 0) ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

lemma integrable_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  have hf2 : Integrable (fun x => f x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun x => g x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

lemma integrable_J_integrand {α β : ℝ} {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    Integrable (fun x : ℝ => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2
      + α * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) volume := by
  have hv0 : Integrable (fun x => v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.1.aestronglyMeasurable).mp hv.1
  have hv1 : Integrable (fun x => v₁ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.1.aestronglyMeasurable).mp hv.2.1
  have hv2 : Integrable (fun x => v₂ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.2.1.aestronglyMeasurable).mp hv.2.2.1
  have hpos : Integrable (fun x => (max (v x) 0) ^ 2) volume := by
    refine hv0.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (-(v x)) 0)]
  have hneg : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := by
    refine hv0.mono' (((continuous_neg.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (v x) 0)]
  exact ((hv2.sub (hv1.const_mul 2)).add (hpos.const_mul α)).add (hneg.const_mul β)

/-- Fubini integration by parts for any two functions satisfying FTC on `[a, b]`. -/
lemma ibp_of_ftc_both {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {f f₁ : ℝ → ℝ} {g g₁ : ℝ → E}
    (hf₁ : IntegrableOn f₁ (Ioc a b) volume) (hg₁ : IntegrableOn g₁ (Ioc a b) volume)
    (hftc_f : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∫ x in s..t, f₁ x = f t - f s)
    (hftc_g : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∫ x in s..t, g₁ x = g t - g s) :
    ∫ x in a..b, (f x • g₁ x + f₁ x • g x) = f b • g b - f a • g a := by
  have htri_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd |>.measurableSet
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let F : ℝ × ℝ → E := T.indicator (fun p => f₁ p.1 • g₁ p.2)
  have hprod_int : Integrable (fun p : ℝ × ℝ => f₁ p.1 • g₁ p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    hf₁.smul_prod hg₁
  have hF_int : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    hprod_int.indicator htri_meas
  -- Fubini LHS: integrate `t` (`p.1`) first, then `x` (`p.2`)
  have hF_swap := integral_prod_symm F hF_int
  have hF_direct := integral_prod F hF_int
  have hlhs_inner : ∀ x ∈ Ioc a b,
      ∫ t in Ioc a b, F (t, x) = (f x - f a) • g₁ x := by
    intro x hx
    have h1 : ∫ t in Ioc a b, F (t, x) = ∫ t in Ioc a x, f₁ t • g₁ x := by
      have hset : (Ioc a b) ∩ Iic x = Ioc a x := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hx.2⟩, h2⟩⟩
      have hind : ∀ t ∈ Ioc a b, F (t, x) = (Iic x).indicator (fun t => f₁ t • g₁ x) t := by
        intro t _
        by_cases htx : t ≤ x
        · simp [F, T, htx]
        · simp [F, T, htx]
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Iic, hset]
    rw [h1, integral_smul_const, ← intervalIntegral.integral_of_le hx.1.le,
      hftc_f a x le_rfl hx.1.le hx.2]
  have hrhs_inner : ∀ t ∈ Ioc a b,
      ∫ x in Ioc a b, F (t, x) = f₁ t • (g b - g t) := by
    intro t ht
    have h1 : ∫ x in Ioc a b, F (t, x) = ∫ x in Ioc t b, f₁ t • g₁ x := by
      have hset_ae : ((Ioc a b) ∩ Ici t : Set ℝ) =ᵐ[volume] Ioc t b := by
        have hdiff : ((Ioc a b) ∩ Ici t : Set ℝ) = Ioc t b ∪ {t} := by
          ext x
          simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_union, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            rcases h3.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, h2⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨⟨ht.1.trans h1, h2⟩, h1.le⟩
            · exact ⟨⟨ht.1, ht.2⟩, le_rfl⟩
        rw [hdiff]
        exact union_ae_eq_left_of_ae_eq_empty (by simp)
      have hind : ∀ x ∈ Ioc a b, F (t, x) = (Ici t).indicator (fun x => f₁ t • g₁ x) x := by
        intro x _
        by_cases htx : t ≤ x
        · simp [F, T, htx]
        · simp [F, T, htx]
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset_ae]
    rw [h1, integral_smul, ← intervalIntegral.integral_of_le ht.2,
      hftc_g t b ht.1.le ht.2 le_rfl]
  have hEq : ∫ x in Ioc a b, (f x - f a) • g₁ x = ∫ t in Ioc a b, f₁ t • (g b - g t) := by
    calc ∫ x in Ioc a b, (f x - f a) • g₁ x
        = ∫ x in Ioc a b, ∫ t in Ioc a b, F (t, x) :=
          (setIntegral_congr_fun measurableSet_Ioc hlhs_inner).symm
      _ = ∫ p, F p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := hF_swap.symm
      _ = ∫ t in Ioc a b, ∫ x in Ioc a b, F (t, x) := hF_direct
      _ = ∫ t in Ioc a b, f₁ t • (g b - g t) :=
          setIntegral_congr_fun measurableSet_Ioc hrhs_inner
  -- Now expand both sides using integrability of `f x • g₁ x`, `f a • g₁ x`, `f₁ t • g b`, `f₁ t • g t`
  have hf_cont : ContinuousOn f (Icc a b) := by
    have hprim : ContinuousOn (fun x => ∫ t in a..x, f₁ t) (Icc a b) :=
      (intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (by
        rw [uIcc_of_le hab]; exact hf₁.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
        (by rw [uIcc_of_le hab])
    have heq : EqOn f (fun x => f a + ∫ t in a..x, f₁ t) (Icc a b) := by
      intro x hx; dsimp only; rw [hftc_f a x le_rfl hx.1 hx.2]; ring
    exact (continuousOn_const.add hprim).congr heq
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hprim : ContinuousOn (fun x => ∫ t in a..x, g₁ t) (Icc a b) :=
      (intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (by
        rw [uIcc_of_le hab]; exact hg₁.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
        (by rw [uIcc_of_le hab])
    have heq : EqOn g (fun x => g a + ∫ t in a..x, g₁ t) (Icc a b) := by
      intro x hx; dsimp only; rw [hftc_g a x le_rfl hx.1 hx.2, add_sub_cancel]
    exact (continuousOn_const.add hprim).congr heq
  rcases isCompact_Icc.exists_bound_of_continuousOn hf_cont with ⟨Mf, hMf⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hg_cont with ⟨Mg, hMg⟩
  have hfg1 : IntegrableOn (fun x => f x • g₁ x) (Ioc a b) volume := by
    refine (hg₁.norm.const_mul Mf).mono'
      ((hf_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.smul
        hg₁.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hMf x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  have hf1g : IntegrableOn (fun x => f₁ x • g x) (Ioc a b) volume := by
    refine (hf₁.norm.const_mul Mg).mono'
      (hf₁.aestronglyMeasurable.smul
        ((hg_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  have h1 : ∫ x in Ioc a b, (f x - f a) • g₁ x =
      (∫ x in Ioc a b, f x • g₁ x) - f a • (g b - g a) := by
    have hsub : (fun x => (f x - f a) • g₁ x) = fun x => f x • g₁ x - f a • g₁ x := by
      ext x; rw [sub_smul]
    have hfa : IntegrableOn (fun x => f a • g₁ x) (Ioc a b) volume := hg₁.smul (f a)
    have hgb : ∫ x in Ioc a b, g₁ x = g b - g a := by
      rw [← intervalIntegral.integral_of_le hab]; exact hftc_g a b le_rfl hab le_rfl
    rw [hsub, integral_sub hfg1 hfa, integral_smul, hgb]
  have h2 : ∫ t in Ioc a b, f₁ t • (g b - g t) =
      (f b - f a) • g b - ∫ t in Ioc a b, f₁ t • g t := by
    have hsub : (fun t => f₁ t • (g b - g t)) = fun t => f₁ t • g b - f₁ t • g t := by
      ext t; rw [smul_sub]
    rw [hsub, integral_sub (hf₁.smul_const (g b)) hf1g, integral_smul_const,
      ← intervalIntegral.integral_of_le hab, hftc_f a b le_rfl hab le_rfl]
  rw [h1, h2] at hEq
  rw [intervalIntegral.integral_of_le hab, integral_add hfg1 hf1g]
  -- Algebra: `A - f a • (g b - g a) = (f b - f a) • g b - B  ⟹  A + B = f b • g b - f a • g a`
  have halg : (∫ x in Ioc a b, f x • g₁ x) + ∫ t in Ioc a b, f₁ t • g t =
      (f b - f a) • g b + f a • (g b - g a) := by
    have := congrArg (· + (∫ t in Ioc a b, f₁ t • g t) + f a • (g b - g a)) hEq
    abel_nf at this ⊢
    exact this
  rw [halg, sub_smul, smul_sub]
  abel

lemma isH2_energy_ge_neg_l2 {v v₁ v₂ : ℝ → ℝ} (hv : IsH2 v v₁ v₂) :
    0 ≤ ∫ x : ℝ, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) := by
  have hint_main : Integrable (fun x : ℝ => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) volume := by
    have hv0 := (memLp_two_iff_integrable_sq hv.1.aestronglyMeasurable).mp hv.1
    have hv1 := (memLp_two_iff_integrable_sq hv.2.1.aestronglyMeasurable).mp hv.2.1
    have hv2 := (memLp_two_iff_integrable_sq hv.2.2.1.aestronglyMeasurable).mp hv.2.2.1
    exact (hv2.sub (hv1.const_mul 2)).add hv0
  have hint_prod : Integrable (fun x : ℝ => v x * v₁ x) volume :=
    integrable_mul_of_memLp_two hv.1 hv.2.1
  have hbound : ∀ R : ℝ, 0 < R →
      -(2 * (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) ≤
        ∫ x in (-R)..R, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) := by
    intro R hR
    have hv1_ioc : IntegrableOn v₁ (Ioc (-R) R) volume :=
      (hv.2.1.mono_measure Measure.restrict_le_self).integrable one_le_two
    have hv2_ioc : IntegrableOn v₂ (Ioc (-R) R) volume :=
      (hv.2.2.1.mono_measure Measure.restrict_le_self).integrable one_le_two
    have hibp : ∫ x in (-R)..R, (v x * v₂ x + v₁ x * v₁ x) = v R * v₁ R - v (-R) * v₁ (-R) := by
      simpa [smul_eq_mul] using ibp_of_ftc_both (a := -R) (b := R) (by linarith)
        hv1_ioc hv2_ioc (fun s t _ _ _ => hv.2.2.2.1 s t) (fun s t _ _ _ => hv.2.2.2.2 s t)
    have hsq_int : IntervalIntegrable (fun x => (v₂ x + v x) ^ 2) volume (-R) R := by
      have h0 := (memLp_two_iff_integrable_sq hv.1.aestronglyMeasurable).mp hv.1
      have h2 := (memLp_two_iff_integrable_sq hv.2.2.1.aestronglyMeasurable).mp hv.2.2.1
      have h02 := integrable_mul_of_memLp_two hv.2.2.1 hv.1
      have hall : Integrable (fun x => (v₂ x + v x) ^ 2) volume := by
        have heq : (fun x => (v₂ x + v x) ^ 2) = fun x => v₂ x ^ 2 + 2 * (v₂ x * v x) + v x ^ 2 := by
          ext x; ring
        rw [heq]; exact (h2.add (h02.const_mul 2)).add h0
      exact hall.intervalIntegrable
    have hprod_int : IntervalIntegrable (fun x => v x * v₂ x + v₁ x * v₁ x) volume (-R) R := by
      have h1 := (memLp_two_iff_integrable_sq hv.2.1.aestronglyMeasurable).mp hv.2.1
      have h02 := integrable_mul_of_memLp_two hv.1 hv.2.2.1
      have hall : Integrable (fun x => v x * v₂ x + v₁ x * v₁ x) volume := by
        have heq : (fun x => v x * v₂ x + v₁ x * v₁ x) = fun x => v x * v₂ x + v₁ x ^ 2 := by
          ext x; ring
        rw [heq]; exact h02.add h1
      exact hall.intervalIntegrable
    have hident : ∫ x in (-R)..R, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) =
        (∫ x in (-R)..R, (v₂ x + v x) ^ 2) - 2 * (v R * v₁ R - v (-R) * v₁ (-R)) := by
      have hsub : (fun x => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) =
          fun x => (v₂ x + v x) ^ 2 - 2 * (v x * v₂ x + v₁ x * v₁ x) := by
        ext x; ring
      rw [hsub, intervalIntegral.integral_sub hsq_int (hprod_int.const_mul 2),
        intervalIntegral.integral_const_mul, hibp]
    have hnn : 0 ≤ ∫ x in (-R)..R, (v₂ x + v x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
    have habs : v R * v₁ R - v (-R) * v₁ (-R) ≤ |v R * v₁ R| + |v (-R) * v₁ (-R)| := by
      linarith [le_abs_self (v R * v₁ R), neg_le_abs (v (-R) * v₁ (-R))]
    linarith
  -- Find arbitrarily large `R` with `|v R * v₁ R| + |v (-R) * v₁ (-R)| < ε`
  have hsmall : ∀ (M ε : ℝ), 0 < ε → ∃ R : ℝ, max M 1 ≤ R ∧
      |v R * v₁ R| + |v (-R) * v₁ (-R)| < ε := by
    intro M ε hε
    by_contra hno
    push Not at hno
    let a : ℝ := max M 1
    have hsum_int : Integrable (fun R : ℝ => |v R * v₁ R| + |v (-R) * v₁ (-R)|) volume :=
      hint_prod.norm.add hint_prod.norm.comp_neg
    let N : ℕ := ⌈((∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) + 1) / ε⌉₊ + 1
    have hN_pos : 0 < (N : ℝ) := by positivity
    have hN_gt : (∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) < ε * (N : ℝ) := by
      have h1 : ((∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) + 1) / ε ≤ (N : ℝ) := by
        calc ((∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) + 1) / ε
            ≤ (⌈((∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|)) + 1) / ε⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hle : ε * (N : ℝ) ≤ ∫ R in Ioc a (a + N), (|v R * v₁ R| + |v (-R) * v₁ (-R)|) := by
      have hconst : ∫ _ in Ioc a (a + N), ε = ε * (N : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      rw [← hconst]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hsum_int.integrableOn measurableSet_Ioc
      intro R hR
      exact hno R hR.1.le
    have hle2 : ∫ R in Ioc a (a + N), (|v R * v₁ R| + |v (-R) * v₁ (-R)|) ≤
        ∫ R : ℝ, (|v R * v₁ R| + |v (-R) * v₁ (-R)|) :=
      setIntegral_le_integral hsum_int (ae_of_all _ fun R => add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  -- Now prove `0 ≤ ∫ x, ...` by contradiction
  by_contra hlt
  push Not at hlt
  set I := ∫ x : ℝ, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2)
  have htend : Tendsto (fun R : ℝ => ∫ x in (-R)..R, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2))
      atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral hint_main tendsto_neg_atTop_atBot tendsto_id
  have hev := (Metric.tendsto_atTop.mp htend) (-I / 3) (by linarith)
  rcases hev with ⟨M, hM⟩
  rcases hsmall M (-I / 6) (by linarith) with ⟨R, hRM, hRsmall⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hRM)
  have hdist := hM R ((le_max_left M 1).trans hRM)
  rw [Real.dist_eq] at hdist
  have hbd := hbound R hR_pos
  linarith [(abs_lt.mp hdist).2]

lemma betaStarSet_le_one {q : ℝ} (hq : 1 < q) {β : ℝ} (hβ : β ∈ betaStarSet q) : β ≤ 1 := by
  rcases hβ with ⟨hβ_pos, v, v₁, v₂, hv, hne, hJ0⟩
  by_contra hgt
  push Not at hgt
  have henergy := isH2_energy_ge_neg_l2 hv
  have hv0 : Integrable (fun x => v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.1.aestronglyMeasurable).mp hv.1
  have hv1 : Integrable (fun x => v₁ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.1.aestronglyMeasurable).mp hv.2.1
  have hv2 : Integrable (fun x => v₂ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.2.1.aestronglyMeasurable).mp hv.2.2.1
  have hpos_int : Integrable (fun x => (max (v x) 0) ^ 2) volume := by
    refine hv0.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (-(v x)) 0)]
  have hneg_int : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := by
    refine hv0.mono' (((continuous_neg.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (v x) 0)]
  have hA : Integrable (fun x => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2) volume :=
    (hv2.sub (hv1.const_mul 2)).add hv0
  have hB : Integrable (fun x => (q * β - 1) * (max (v x) 0) ^ 2 +
      (β - 1) * (max (-(v x)) 0) ^ 2) volume :=
    (hpos_int.const_mul _).add (hneg_int.const_mul _)
  have hsplit : J (q * β) β v v₁ v₂ =
      (∫ x, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 + (v x) ^ 2)) +
      (∫ x, ((q * β - 1) * (max (v x) 0) ^ 2 + (β - 1) * (max (-(v x)) 0) ^ 2)) := by
    change ∫ x : ℝ, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
      q * β * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) = _
    rw [← integral_add hA hB]
    congr 1; ext x
    have hm := max_sq_add_max_neg_sq (v x)
    nlinarith
  have hB_ge : (β - 1) * ∫ x, v x ^ 2 ≤
      ∫ x, ((q * β - 1) * (max (v x) 0) ^ 2 + (β - 1) * (max (-(v x)) 0) ^ 2) := by
    rw [← integral_const_mul]
    apply integral_mono (hv0.const_mul (β - 1)) hB
    intro x
    have hm := max_sq_add_max_neg_sq (v x)
    have hqβ : β - 1 ≤ q * β - 1 := by nlinarith
    have hnn := sq_nonneg (max (v x) 0)
    nlinarith
  have hv_pos : 0 < ∫ x : ℝ, v x ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∫ x : ℝ, v x ^ 2 := integral_nonneg fun x => sq_nonneg (v x)
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      have hae : (fun x : ℝ => v x ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hv0).mp h0.symm
      apply hne
      filter_upwards [hae] with x hx
      simpa using sq_eq_zero_iff.mp hx
    · exact hpos
  have hpos_B : 0 < (β - 1) * ∫ x, v x ^ 2 := mul_pos (by linarith) hv_pos
  linarith

/-- Explicit compactly supported `C²` test function showing `betaStarSet q` is nonempty. -/
lemma betaStarSet_nonempty {q : ℝ} (hq : 1 < q) : (betaStarSet q).Nonempty := by
  let L : ℝ := 20 * Real.pi
  have hL : 0 < L := by positivity
  let p : ℝ → ℝ := fun x => Real.cos x - (1 / 2) * Real.cos (11 * x / 10) - (1 / 2) * Real.cos (9 * x / 10)
  let p1 : ℝ → ℝ := fun x => -Real.sin x + (11 / 20) * Real.sin (11 * x / 10) + (9 / 20) * Real.sin (9 * x / 10)
  let p2 : ℝ → ℝ := fun x => -Real.cos x + (121 / 200) * Real.cos (11 * x / 10) + (81 / 200) * Real.cos (9 * x / 10)
  have hp_d : ∀ x : ℝ, HasDerivAt p (p1 x) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.cos t) (-Real.sin x) x := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun t => Real.cos (11 * t / 10)) (-Real.sin (11 * x / 10) * (11 / 10)) x := by
      have ha : HasDerivAt (fun t => 11 * t / 10) (11 / 10) x := by
        simpa using ((hasDerivAt_id x).const_mul (11 : ℝ)).div_const (10 : ℝ)
      exact (Real.hasDerivAt_cos _).comp x ha
    have h3 : HasDerivAt (fun t => Real.cos (9 * t / 10)) (-Real.sin (9 * x / 10) * (9 / 10)) x := by
      have ha : HasDerivAt (fun t => 9 * t / 10) (9 / 10) x := by
        simpa using ((hasDerivAt_id x).const_mul (9 : ℝ)).div_const (10 : ℝ)
      exact (Real.hasDerivAt_cos _).comp x ha
    have hcomb := (h1.sub (h2.const_mul (1 / 2 : ℝ))).sub (h3.const_mul (1 / 2 : ℝ))
    exact hcomb.congr_deriv (by dsimp only [p1]; ring)
  have hp1_d : ∀ x : ℝ, HasDerivAt p1 (p2 x) x := by
    intro x
    have h1 : HasDerivAt (fun t => -Real.sin t) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg
    have h2 : HasDerivAt (fun t => Real.sin (11 * t / 10)) (Real.cos (11 * x / 10) * (11 / 10)) x := by
      have ha : HasDerivAt (fun t => 11 * t / 10) (11 / 10) x := by
        simpa using ((hasDerivAt_id x).const_mul (11 : ℝ)).div_const (10 : ℝ)
      exact (Real.hasDerivAt_sin _).comp x ha
    have h3 : HasDerivAt (fun t => Real.sin (9 * t / 10)) (Real.cos (9 * x / 10) * (9 / 10)) x := by
      have ha : HasDerivAt (fun t => 9 * t / 10) (9 / 10) x := by
        simpa using ((hasDerivAt_id x).const_mul (9 : ℝ)).div_const (10 : ℝ)
      exact (Real.hasDerivAt_sin _).comp x ha
    have hcomb := (h1.add (h2.const_mul (11 / 20 : ℝ))).add (h3.const_mul (9 / 20 : ℝ))
    exact hcomb.congr_deriv (by dsimp only [p2]; ring)
  have hp0 : p 0 = 0 := by simp [p]; ring
  have hp10 : p1 0 = 0 := by simp [p1]
  have hpL : p L = 0 := by
    dsimp [p, L]
    have c1 : Real.cos (20 * Real.pi) = 1 := by
      rw [show (20 : ℝ) * Real.pi = (10 : ℕ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_nat_mul_two_pi 10
    have c2 : Real.cos (11 * (20 * Real.pi) / 10) = 1 := by
      rw [show 11 * (20 * Real.pi) / 10 = (11 : ℕ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_nat_mul_two_pi 11
    have c3 : Real.cos (9 * (20 * Real.pi) / 10) = 1 := by
      rw [show 9 * (20 * Real.pi) / 10 = (9 : ℕ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_nat_mul_two_pi 9
    rw [c1, c2, c3]; ring
  have hp1L : p1 L = 0 := by
    dsimp [p1, L]
    have s1 : Real.sin (20 * Real.pi) = 0 := by
      rw [show (20 : ℝ) * Real.pi = (20 : ℕ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 20
    have s2 : Real.sin (11 * (20 * Real.pi) / 10) = 0 := by
      rw [show 11 * (20 * Real.pi) / 10 = (22 : ℕ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 22
    have s3 : Real.sin (9 * (20 * Real.pi) / 10) = 0 := by
      rw [show 9 * (20 * Real.pi) / 10 = (18 : ℕ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 18
    rw [s1, s2, s3]; ring
  let v : ℝ → ℝ := (Icc 0 L).indicator p
  let v1 : ℝ → ℝ := (Icc 0 L).indicator p1
  let v2 : ℝ → ℝ := (Icc 0 L).indicator p2
  have hmemLp_ind : ∀ g : ℝ → ℝ, Continuous g → MemLp ((Icc 0 L).indicator g) 2 volume := by
    intro g hg
    have hint : Integrable ((Icc 0 L).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hg.continuousOn.integrableOn_Icc
    rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
    have hsq : (fun x => ((Icc 0 L).indicator g x) ^ 2) = (Icc 0 L).indicator (fun x => g x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc 0 L <;> simp [hx]
    rw [hsq, integrable_indicator_iff measurableSet_Icc]
    exact (hg.pow 2).continuousOn.integrableOn_Icc
  have hftc_ind : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → Continuous f' →
      f 0 = 0 → f L = 0 →
      ∀ a b : ℝ, ∫ x in a..b, (Icc 0 L).indicator f' x =
        (Icc 0 L).indicator f b - (Icc 0 L).indicator f a := by
    intro f f' hd hf' h0 hL0
    have h0x : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, (Icc 0 L).indicator f' t = (Icc 0 L).indicator f x := by
      intro x
      by_cases hx0 : x < 0
      · rw [indicator_of_notMem (fun h => not_le.mpr hx0 h.1)]
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        have hzero : EqOn ((Icc 0 L).indicator f') (fun _ => 0) (Ioo x 0) := fun t ht =>
          indicator_of_notMem (fun h => not_le.mpr ht.2 h.1) _
        rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
      · push Not at hx0
        by_cases hxL : x ≤ L
        · have hxI : x ∈ Icc 0 L := ⟨hx0, hxL⟩
          rw [Set.indicator_of_mem hxI]
          have heq : EqOn ((Icc 0 L).indicator f') f' (Icc 0 x) := fun t ht =>
            Set.indicator_of_mem (s := Icc 0 L) ⟨ht.1, ht.2.trans hxL⟩ f'
          rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hx0]; exact heq),
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
              (hf'.intervalIntegrable _ _), h0, sub_zero]
        · push Not at hxL
          rw [indicator_of_notMem (fun h => not_le.mpr hxL h.2)]
          have hint1 : IntervalIntegrable ((Icc 0 L).indicator f') volume 0 L :=
            ((integrable_indicator_iff measurableSet_Icc).mpr
              hf'.continuousOn.integrableOn_Icc).intervalIntegrable
          have hint2 : IntervalIntegrable ((Icc 0 L).indicator f') volume L x :=
            ((integrable_indicator_iff measurableSet_Icc).mpr
              hf'.continuousOn.integrableOn_Icc).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          have h1 : ∫ t in (0 : ℝ)..L, (Icc 0 L).indicator f' t = 0 := by
            have heq : EqOn ((Icc 0 L).indicator f') f' (Icc 0 L) := fun t ht => indicator_of_mem ht _
            rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact heq),
              intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
                (hf'.intervalIntegrable _ _), h0, hL0, sub_self]
          have h2 : ∫ t in L..x, (Icc 0 L).indicator f' t = 0 := by
            have hzero : EqOn ((Icc 0 L).indicator f') (fun _ => 0) (Ioo L x) := fun t ht =>
              indicator_of_notMem (fun h => not_le.mpr ht.1 h.2) _
            rw [intervalIntegral.integral_of_le hxL.le, integral_Ioc_eq_integral_Ioo,
              setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
          rw [h1, h2, add_zero]
    intro a b
    have hint_all : Integrable ((Icc 0 L).indicator f') volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf'.continuousOn.integrableOn_Icc
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) hint_all.intervalIntegrable
      hint_all.intervalIntegrable, intervalIntegral.integral_symm 0 a, h0x a, h0x b]
    ring
  have hp_cont : Continuous p := by fun_prop
  have hp1_cont : Continuous p1 := by fun_prop
  have hp2_cont : Continuous p2 := by fun_prop
  have hIsH2 : IsH2 v v1 v2 :=
    ⟨hmemLp_ind p hp_cont, hmemLp_ind p1 hp1_cont, hmemLp_ind p2 hp2_cont,
      hftc_ind p p1 hp_d hp1_cont hp0 hpL, hftc_ind p1 p2 hp1_d hp2_cont hp10 hp1L⟩
  -- Explicit trig orthogonality on `[0, 20π]`
  have hcos_cont : ∀ k : ℕ, Continuous (fun x : ℝ => Real.cos ((k : ℝ) * x / 10)) := fun k =>
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 10)
  have hcos_int : ∀ m : ℕ, 0 < m → ∫ x in (0 : ℝ)..L, Real.cos ((m : ℝ) * x / 10) = 0 := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hd : ∀ x : ℝ, HasDerivAt (fun t => (10 / (m : ℝ)) * Real.sin ((m : ℝ) * t / 10))
        (Real.cos ((m : ℝ) * x / 10)) x := by
      intro x
      have ha : HasDerivAt (fun t => (m : ℝ) * t / 10) ((m : ℝ) / 10) x := by
        simpa using ((hasDerivAt_id x).const_mul (m : ℝ)).div_const (10 : ℝ)
      have h1 := ((Real.hasDerivAt_sin _).comp x ha).const_mul (10 / (m : ℝ))
      exact h1.congr_deriv (by field_simp [hm_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hcos_cont m).intervalIntegrable _ _)]
    have hs : Real.sin ((m : ℝ) * L / 10) = 0 := by
      dsimp [L]
      rw [show (m : ℝ) * (20 * Real.pi) / 10 = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * m)
    simp [hs]
  have hcos_sq : ∀ m : ℕ, 0 < m → ∫ x in (0 : ℝ)..L, Real.cos ((m : ℝ) * x / 10) ^ 2 = L / 2 := by
    intro m hm
    have hpt : ∀ x : ℝ, Real.cos ((m : ℝ) * x / 10) ^ 2 =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * m : ℕ) : ℝ) * x / 10) := by
      intro x
      have h2 := Real.cos_sq ((m : ℝ) * x / 10)
      rw [h2]; push_cast
      have harg : 2 * ((m : ℝ) * x / 10) = 2 * (m : ℝ) * x / 10 := by ring
      rw [harg]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcos_cont (2 * m)).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      hcos_int (2 * m) (by omega), mul_zero, add_zero, sub_zero, smul_eq_mul]; ring
  have hsin_sq : ∀ m : ℕ, 0 < m → ∫ x in (0 : ℝ)..L, Real.sin ((m : ℝ) * x / 10) ^ 2 = L / 2 := by
    intro m hm
    have hpt : ∀ x : ℝ, Real.sin ((m : ℝ) * x / 10) ^ 2 =
        (1 : ℝ) - Real.cos ((m : ℝ) * x / 10) ^ 2 := by
      intro x; linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * x / 10)]
    simp_rw [hpt]
    have hcsq_int : IntervalIntegrable (fun x : ℝ => Real.cos ((m : ℝ) * x / 10) ^ 2) volume 0 L :=
      ((hcos_cont m).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcsq_int,
      intervalIntegral.integral_const, hcos_sq m hm, sub_zero, smul_eq_mul]; ring
  have hcos_mul : ∀ m n : ℕ, n < m →
      ∫ x in (0 : ℝ)..L, Real.cos ((m : ℝ) * x / 10) * Real.cos ((n : ℝ) * x / 10) = 0 := by
    intro m n hnm
    have hpt : ∀ x : ℝ, Real.cos ((m : ℝ) * x / 10) * Real.cos ((n : ℝ) * x / 10) =
        (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * x / 10) +
          (1 / 2 : ℝ) * Real.cos (((m - n : ℕ) : ℝ) * x / 10) := by
      intro x
      have h1 := Real.cos_add ((m : ℝ) * x / 10) ((n : ℝ) * x / 10)
      have h2 := Real.cos_sub ((m : ℝ) * x / 10) ((n : ℝ) * x / 10)
      have ha : (m : ℝ) * x / 10 + (n : ℝ) * x / 10 = ((m + n : ℕ) : ℝ) * x / 10 := by push_cast; ring
      have hb : (m : ℝ) * x / 10 - (n : ℝ) * x / 10 = ((m - n : ℕ) : ℝ) * x / 10 := by
        rw [Nat.cast_sub hnm.le]; ring
      rw [ha] at h1; rw [hb] at h2; linarith
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
      (((hcos_cont (m + n)).intervalIntegrable _ _).const_mul _)
      (((hcos_cont (m - n)).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_int (m + n) (by omega), hcos_int (m - n) (by omega)]; ring
  have hsin_mul : ∀ m n : ℕ, n < m →
      ∫ x in (0 : ℝ)..L, Real.sin ((m : ℝ) * x / 10) * Real.sin ((n : ℝ) * x / 10) = 0 := by
    intro m n hnm
    have hpt : ∀ x : ℝ, Real.sin ((m : ℝ) * x / 10) * Real.sin ((n : ℝ) * x / 10) =
        (1 / 2 : ℝ) * Real.cos (((m - n : ℕ) : ℝ) * x / 10) -
          (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * x / 10) := by
      intro x
      have h1 := Real.cos_add ((m : ℝ) * x / 10) ((n : ℝ) * x / 10)
      have h2 := Real.cos_sub ((m : ℝ) * x / 10) ((n : ℝ) * x / 10)
      have ha : (m : ℝ) * x / 10 + (n : ℝ) * x / 10 = ((m + n : ℕ) : ℝ) * x / 10 := by push_cast; ring
      have hb : (m : ℝ) * x / 10 - (n : ℝ) * x / 10 = ((m - n : ℕ) : ℝ) * x / 10 := by
        rw [Nat.cast_sub hnm.le]; ring
      rw [ha] at h1; rw [hb] at h2; linarith
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      (((hcos_cont (m - n)).intervalIntegrable _ _).const_mul _)
      (((hcos_cont (m + n)).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_int (m - n) (by omega), hcos_int (m + n) (by omega)]; ring
  -- Evaluate `∫ (v2^2 - 2 v1^2) < 0` and `∫ v^2 > 0`
  have hcos_lin_sq : ∀ a b c : ℝ,
      ∫ x in (0 : ℝ)..L, (a * Real.cos ((10 : ℕ) * x / 10) +
        b * Real.cos ((11 : ℕ) * x / 10) + c * Real.cos ((9 : ℕ) * x / 10)) ^ 2 =
        (a ^ 2 + b ^ 2 + c ^ 2) * (L / 2) := by
    intro a b c
    have hexp : (fun x : ℝ => (a * Real.cos ((10 : ℕ) * x / 10) +
        b * Real.cos ((11 : ℕ) * x / 10) + c * Real.cos ((9 : ℕ) * x / 10)) ^ 2) =
        fun x => a ^ 2 * Real.cos ((10 : ℕ) * x / 10) ^ 2 +
          b ^ 2 * Real.cos ((11 : ℕ) * x / 10) ^ 2 +
          c ^ 2 * Real.cos ((9 : ℕ) * x / 10) ^ 2 +
          2 * a * b * (Real.cos ((11 : ℕ) * x / 10) * Real.cos ((10 : ℕ) * x / 10)) +
          2 * a * c * (Real.cos ((10 : ℕ) * x / 10) * Real.cos ((9 : ℕ) * x / 10)) +
          2 * b * c * (Real.cos ((11 : ℕ) * x / 10) * Real.cos ((9 : ℕ) * x / 10)) := by
      ext x; ring
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 L :=
      fun _ hf => hf.intervalIntegrable _ _
    rw [hexp,
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_sq 10 (by omega), hcos_sq 11 (by omega), hcos_sq 9 (by omega),
      hcos_mul 11 10 (by omega), hcos_mul 10 9 (by omega), hcos_mul 11 9 (by omega)]
    ring
  have hsin_lin_sq : ∀ a b c : ℝ,
      ∫ x in (0 : ℝ)..L, (a * Real.sin ((10 : ℕ) * x / 10) +
        b * Real.sin ((11 : ℕ) * x / 10) + c * Real.sin ((9 : ℕ) * x / 10)) ^ 2 =
        (a ^ 2 + b ^ 2 + c ^ 2) * (L / 2) := by
    intro a b c
    have hexp : (fun x : ℝ => (a * Real.sin ((10 : ℕ) * x / 10) +
        b * Real.sin ((11 : ℕ) * x / 10) + c * Real.sin ((9 : ℕ) * x / 10)) ^ 2) =
        fun x => a ^ 2 * Real.sin ((10 : ℕ) * x / 10) ^ 2 +
          b ^ 2 * Real.sin ((11 : ℕ) * x / 10) ^ 2 +
          c ^ 2 * Real.sin ((9 : ℕ) * x / 10) ^ 2 +
          2 * a * b * (Real.sin ((11 : ℕ) * x / 10) * Real.sin ((10 : ℕ) * x / 10)) +
          2 * a * c * (Real.sin ((10 : ℕ) * x / 10) * Real.sin ((9 : ℕ) * x / 10)) +
          2 * b * c * (Real.sin ((11 : ℕ) * x / 10) * Real.sin ((9 : ℕ) * x / 10)) := by
      ext x; ring
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 L :=
      fun _ hf => hf.intervalIntegrable _ _
    rw [hexp,
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsin_sq 10 (by omega), hsin_sq 11 (by omega), hsin_sq 9 (by omega),
      hsin_mul 11 10 (by omega), hsin_mul 10 9 (by omega), hsin_mul 11 9 (by omega)]
    ring
  have hind_int_eq : ∀ g : ℝ → ℝ, ∫ x : ℝ, (Icc 0 L).indicator g x = ∫ x in (0 : ℝ)..L, g x := by
    intro g
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL.le]
  have hI0 : ∫ x : ℝ, v x ^ 2 = (3 / 2 : ℝ) * (L / 2) := by
    have hsq : (fun x => v x ^ 2) = (Icc 0 L).indicator (fun x => p x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc 0 L <;> simp [v, hx]
    rw [hsq, hind_int_eq]
    have hpeq : (fun x => p x ^ 2) = fun x =>
        (1 * Real.cos ((10 : ℕ) * x / 10) + (-1 / 2) * Real.cos ((11 : ℕ) * x / 10) +
          (-1 / 2) * Real.cos ((9 : ℕ) * x / 10)) ^ 2 := by
      ext x; dsimp [p]
      rw [show (10 : ℝ) * x / 10 = x by ring]; ring
    rw [hpeq, hcos_lin_sq]; ring
  have hI1 : ∫ x : ℝ, v1 x ^ 2 = (1 + (11 / 20 : ℝ) ^ 2 + (9 / 20 : ℝ) ^ 2) * (L / 2) := by
    have hsq : (fun x => v1 x ^ 2) = (Icc 0 L).indicator (fun x => p1 x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc 0 L <;> simp [v1, hx]
    rw [hsq, hind_int_eq]
    have hpeq : (fun x => p1 x ^ 2) = fun x =>
        ((-1) * Real.sin ((10 : ℕ) * x / 10) + (11 / 20) * Real.sin ((11 : ℕ) * x / 10) +
          (9 / 20) * Real.sin ((9 : ℕ) * x / 10)) ^ 2 := by
      ext x; dsimp [p1]
      rw [show (10 : ℝ) * x / 10 = x by ring]; ring
    rw [hpeq, hsin_lin_sq]; ring
  have hI2 : ∫ x : ℝ, v2 x ^ 2 = (1 + (121 / 200 : ℝ) ^ 2 + (81 / 200 : ℝ) ^ 2) * (L / 2) := by
    have hsq : (fun x => v2 x ^ 2) = (Icc 0 L).indicator (fun x => p2 x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc 0 L <;> simp [v2, hx]
    rw [hsq, hind_int_eq]
    have hpeq : (fun x => p2 x ^ 2) = fun x =>
        ((-1) * Real.cos ((10 : ℕ) * x / 10) + (121 / 200) * Real.cos ((11 : ℕ) * x / 10) +
          (81 / 200) * Real.cos ((9 : ℕ) * x / 10)) ^ 2 := by
      ext x; dsimp [p2]
      rw [show (10 : ℝ) * x / 10 = x by ring]; ring
    rw [hpeq, hcos_lin_sq]; ring
  have hnum_pos : 0 < 2 * (∫ x : ℝ, v1 x ^ 2) - ∫ x : ℝ, v2 x ^ 2 := by
    rw [hI1, hI2]
    have : 0 < L / 2 := by linarith
    nlinarith
  have hv0_int : Integrable (fun x => v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hIsH2.1.aestronglyMeasurable).mp hIsH2.1
  have hv1_int : Integrable (fun x => v1 x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hIsH2.2.1.aestronglyMeasurable).mp hIsH2.2.1
  have hv2_int : Integrable (fun x => v2 x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hIsH2.2.2.1.aestronglyMeasurable).mp hIsH2.2.2.1
  have hpos_int : Integrable (fun x => (max (v x) 0) ^ 2) volume := by
    refine hv0_int.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hIsH2.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (-(v x)) 0)]
  have hneg_int : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := by
    refine hv0_int.mono' (((continuous_neg.max continuous_const).comp_aestronglyMeasurable
      hIsH2.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (v x) 0)]
  let D : ℝ := ∫ x : ℝ, (q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2)
  have hD_pos : 0 < D := by
    have hge : ∫ x : ℝ, v x ^ 2 ≤ D := by
      apply integral_mono hv0_int ((hpos_int.const_mul q).add hneg_int)
      intro x
      dsimp only [Pi.add_apply]
      have hm := max_sq_add_max_neg_sq (v x)
      have hqmul : (max (v x) 0) ^ 2 ≤ q * (max (v x) 0) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hq.le (sq_nonneg (max (v x) 0))
      linarith
    have hI0_pos : 0 < ∫ x : ℝ, v x ^ 2 := by rw [hI0]; positivity
    linarith
  have hv_ne : ¬ (v =ᵐ[volume] 0) := by
    intro h0
    have hzero : ∫ x : ℝ, v x ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      simp [hx]
    rw [hI0] at hzero
    linarith [show (0 : ℝ) < (3 / 2 : ℝ) * (L / 2) by positivity]
  let β₀ : ℝ := (2 * (∫ x : ℝ, v1 x ^ 2) - ∫ x : ℝ, v2 x ^ 2) / D
  refine ⟨β₀, div_pos hnum_pos hD_pos, v, v1, v2, hIsH2, hv_ne, ?_⟩
  change ∫ x : ℝ, ((v2 x) ^ 2 - 2 * (v1 x) ^ 2 +
      q * β₀ * (max (v x) 0) ^ 2 + β₀ * (max (-(v x)) 0) ^ 2) = 0
  have hsplit : (fun x : ℝ => (v2 x) ^ 2 - 2 * (v1 x) ^ 2 +
      q * β₀ * (max (v x) 0) ^ 2 + β₀ * (max (-(v x)) 0) ^ 2) =
      fun x => ((v2 x) ^ 2 - 2 * (v1 x) ^ 2) +
        β₀ * (q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2) := by
    ext x; ring
  have hA_int : Integrable (fun x => v2 x ^ 2 - 2 * v1 x ^ 2) volume :=
    hv2_int.sub (hv1_int.const_mul 2)
  have hB_int : Integrable (fun x => q * max (v x) 0 ^ 2 + max (-v x) 0 ^ 2) volume :=
    (hpos_int.const_mul q).add hneg_int
  rw [hsplit, integral_add hA_int (hB_int.const_mul β₀),
    integral_sub hv2_int (hv1_int.const_mul 2), integral_const_mul, integral_const_mul]
  change (∫ x, v2 x ^ 2) - 2 * (∫ x, v1 x ^ 2) + β₀ * D = 0
  dsimp [β₀]
  field_simp [hD_pos.ne']
  ring

/-! ### Section 2: `C²` quintic ramp and Half 1 (`β̂(q) ≤ β*(q)`) -/

noncomputable def q5 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

noncomputable def q5d (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4

noncomputable def q5dd (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t - 180 * t ^ 2 + 120 * t ^ 3

lemma q5_bounds (t : ℝ) : |q5 t| ≤ 1 ∧ |q5d t| ≤ 30 ∧ |q5dd t| ≤ 180 := by
  by_cases h0 : t ≤ 0
  · simp [q5, q5d, q5dd, h0]
  · push Not at h0
    by_cases h1 : 1 ≤ t
    · simp [q5, q5d, q5dd, not_le.mpr h0, h1]
    · push Not at h1
      simp only [q5, q5d, q5dd, not_le.mpr h0, not_le.mpr h1, ite_false]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg h0.le 3
      have h1mt : 0 ≤ 1 - t := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_le]
        have hlo : 0 ≤ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
          have : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
          rw [this]; positivity
        have hhi : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 ≤ 1 := by
          have : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) = (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
          nlinarith [pow_nonneg h1mt 3, sq_nonneg t]
        constructor <;> linarith
      · rw [abs_le]
        have hf : 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = 30 * t ^ 2 * (1 - t) ^ 2 := by ring
        rw [hf]
        have hnn : 0 ≤ 30 * t ^ 2 * (1 - t) ^ 2 := by positivity
        have hle1 : t ^ 2 ≤ 1 := by nlinarith
        have hle2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
        constructor <;> nlinarith
      · rw [abs_le]
        have hf : 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = 60 * t * (1 - t) * (1 - 2 * t) := by ring
        rw [hf]
        have h1m : 0 ≤ t * (1 - t) := mul_nonneg h0.le h1mt
        have hle : t * (1 - t) ≤ 1 := by nlinarith
        have habs : -1 ≤ 1 - 2 * t ∧ 1 - 2 * t ≤ 1 := ⟨by linarith, by linarith⟩
        constructor <;> nlinarith

lemma hasDerivAt_q5 (t : ℝ) : HasDerivAt q5 (q5d t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
      (30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4) x := by
    intro x
    have h1 := ((hasDerivAt_pow 3 x).const_mul (10 : ℝ))
    have h2 := ((hasDerivAt_pow 4 x).const_mul (15 : ℝ))
    have h3 := ((hasDerivAt_pow 5 x).const_mul (6 : ℝ))
    exact ((h1.sub h2).add h3).congr_deriv (by norm_num; ring)
  by_cases h0 : t < 0
  · simp only [q5d, h0.le, ite_true]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with s (hs : s < 0)
    simp [q5, hs.le]
  · push Not at h0
    rcases h0.eq_or_lt with rfl | h0pos
    · -- At `t = 0`: left and right derivatives both equal `0`
      simp only [q5d, le_refl, ite_true]
      rw [hasDerivAt_iff_tendsto_slope]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min 1 (ε / 30), lt_min zero_lt_one (by positivity), fun s hs hdist => ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      have hq0 : q5 0 = 0 := by simp [q5]
      rw [slope_def_field, hq0, sub_zero, sub_zero]
      by_cases hs0 : s ≤ 0
      · simp [q5, hs0, hε]
      · push Not at hs0
        have hs1 : s < 1 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hdist (min_le_left _ _))
        simp only [q5, not_le.mpr hs0, not_le.mpr hs1, ite_false]
        have hdiv : (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) / s = s ^ 2 * (10 - 15 * s + 6 * s ^ 2) := by
          field_simp [hs0.ne']
        rw [hdiv, abs_mul, abs_of_nonneg (sq_nonneg s)]
        have hpoly : |10 - 15 * s + 6 * s ^ 2| ≤ 25 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
        have hs_le : s ^ 2 ≤ s := by nlinarith
        have hs_lt : s < ε / 30 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hdist (min_le_right _ _))
        nlinarith
    · by_cases h1 : 1 < t
      · simp only [q5d, not_le.mpr h0pos, h1.le, ite_false, ite_true]
        refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1] with s (hs : 1 < s)
        simp [q5, not_le.mpr (lt_trans zero_lt_one hs), hs.le]
      · push Not at h1
        rcases h1.eq_or_lt with rfl | h1lt
        · simp only [q5d, show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ite_false, ite_true]
          rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 30), lt_min (by norm_num) (by positivity), fun s hs hdist => ?_⟩
          rw [Real.dist_eq] at hdist
          rw [Real.dist_eq, sub_zero]
          have hq1 : q5 1 = 1 := by simp [q5]
          rw [slope_def_field, hq1]
          by_cases hs1 : 1 ≤ s
          · have hs0 : ¬(s ≤ 0) := by linarith
            simp [q5, hs0, hs1, hε]
          · push Not at hs1
            have hs0 : 0 < s := by
              have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
              linarith
            simp only [q5, not_le.mpr hs0, not_le.mpr hs1, ite_false]
            have hne : s - 1 ≠ 0 := by linarith
            have hdiv : (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 - 1) / (s - 1) =
                (s - 1) ^ 2 * (6 * s ^ 2 + 3 * s + 1) := by
              field_simp [hne]; ring
            rw [hdiv, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hpoly : |6 * s ^ 2 + 3 * s + 1| ≤ 10 := by
              rw [abs_of_nonneg (by positivity)]; nlinarith
            have hd_lt : |s - 1| < ε / 30 := lt_of_lt_of_le hdist (min_le_right _ _)
            have hd_le1 : |s - 1| ≤ 1 := (lt_of_lt_of_le hdist (min_le_left _ _)).le.trans (by norm_num)
            have hsq_le : (s - 1) ^ 2 ≤ |s - 1| := by
              rw [← sq_abs (s - 1)]; nlinarith [abs_nonneg (s - 1)]
            nlinarith
        · simp only [q5d, not_le.mpr h0pos, not_le.mpr h1lt, ite_false]
          refine (hp t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds h0pos h1lt] with s hs
          simp [q5, not_le.mpr hs.1, not_le.mpr hs.2]

lemma hasDerivAt_q5d (t : ℝ) : HasDerivAt q5d (q5dd t) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4)
      (60 * x - 180 * x ^ 2 + 120 * x ^ 3) x := by
    intro x
    have h1 := ((hasDerivAt_pow 2 x).const_mul (30 : ℝ))
    have h2 := ((hasDerivAt_pow 3 x).const_mul (60 : ℝ))
    have h3 := ((hasDerivAt_pow 4 x).const_mul (30 : ℝ))
    exact ((h1.sub h2).add h3).congr_deriv (by norm_num; ring)
  by_cases h0 : t < 0
  · simp only [q5dd, h0.le, ite_true]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with s (hs : s < 0)
    simp [q5d, hs.le]
  · push Not at h0
    rcases h0.eq_or_lt with rfl | h0pos
    · simp only [q5dd, le_refl, ite_true]
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min 1 (ε / 100), lt_min zero_lt_one (by positivity), fun s hs hdist => ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      have hqd0 : q5d 0 = 0 := by simp [q5d]
      rw [slope_def_field, hqd0, sub_zero, sub_zero]
      by_cases hs0 : s ≤ 0
      · simp [q5d, hs0, hε]
      · push Not at hs0
        have hs1 : s < 1 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hdist (min_le_left _ _))
        simp only [q5d, not_le.mpr hs0, not_le.mpr hs1, ite_false]
        have hdiv : (30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4) / s = s * (30 * (1 - s) ^ 2) := by
          field_simp [hs0.ne']; ring
        rw [hdiv, abs_mul, abs_of_pos hs0, abs_of_nonneg (by positivity)]
        have hle : 30 * (1 - s) ^ 2 ≤ 30 := by nlinarith
        have hs_lt : s < ε / 100 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hdist (min_le_right _ _))
        nlinarith
    · by_cases h1 : 1 < t
      · simp only [q5dd, not_le.mpr h0pos, h1.le, ite_false, ite_true]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1] with s (hs : 1 < s)
        simp [q5d, not_le.mpr (lt_trans zero_lt_one hs), hs.le]
      · push Not at h1
        rcases h1.eq_or_lt with rfl | h1lt
        · simp only [q5dd, show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ite_false, ite_true]
          rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 100), lt_min (by norm_num) (by positivity), fun s hs hdist => ?_⟩
          rw [Real.dist_eq] at hdist
          rw [Real.dist_eq, sub_zero]
          have hqd1 : q5d 1 = 0 := by simp [q5d]
          rw [slope_def_field, hqd1, sub_zero]
          by_cases hs1 : 1 ≤ s
          · have hs0 : ¬(s ≤ 0) := by linarith
            simp [q5d, hs0, hs1, hε]
          · push Not at hs1
            have hs0 : 0 < s := by
              have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
              linarith
            simp only [q5d, not_le.mpr hs0, not_le.mpr hs1, ite_false]
            have hne : s - 1 ≠ 0 := by linarith
            have hdiv : (30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4) / (s - 1) =
                (s - 1) * (30 * s ^ 2) := by
              field_simp [hne]; ring
            rw [hdiv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 30 * s ^ 2)]
            have hle : 30 * s ^ 2 ≤ 30 := by nlinarith
            have hd_lt : |s - 1| < ε / 100 := lt_of_lt_of_le hdist (min_le_right _ _)
            nlinarith [abs_nonneg (s - 1)]
        · simp only [q5dd, not_le.mpr h0pos, not_le.mpr h1lt, ite_false]
          refine (hp t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds h0pos h1lt] with s hs
          simp [q5d, not_le.mpr hs.1, not_le.mpr hs.2]

lemma continuous_q5dd : Continuous q5dd := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h0 : t < 0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds h0) fun s hs => by
        simp [q5dd, (mem_Iio.mp hs).le])
  · push Not at h0
    rcases h0.eq_or_lt with rfl | h0pos
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 400), lt_min zero_lt_one (by positivity), fun s hs => ?_⟩
      rw [Real.dist_eq, sub_zero] at hs
      have hqdd0 : q5dd 0 = 0 := by simp [q5dd]
      rw [Real.dist_eq, hqdd0, sub_zero]
      by_cases hs0 : s ≤ 0
      · simp [q5dd, hs0, hε]
      · push Not at hs0
        have hs1 : s < 1 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hs (min_le_left _ _))
        simp only [q5dd, not_le.mpr hs0, not_le.mpr hs1, ite_false]
        have hs_lt : s < ε / 400 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hs (min_le_right _ _))
        have hbd : |60 * s - 180 * s ^ 2 + 120 * s ^ 3| ≤ 360 * s := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
        linarith
    · by_cases h1 : 1 < t
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h1) fun s hs => by
            have hs1 : 1 < s := mem_Ioi.mp hs
            simp [q5dd, not_le.mpr (lt_trans zero_lt_one hs1), hs1.le])
      · push Not at h1
        rcases h1.eq_or_lt with rfl | h1lt
        · rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 400), lt_min (by norm_num) (by positivity), fun s hs => ?_⟩
          rw [Real.dist_eq] at hs
          have hqdd1 : q5dd 1 = 0 := by simp [q5dd]
          rw [Real.dist_eq, hqdd1, sub_zero]
          by_cases hs1 : 1 ≤ s
          · have hs0 : ¬(s ≤ 0) := by linarith
            simp [q5dd, hs0, hs1, hε]
          · push Not at hs1
            have hs0 : 0 < s := by
              have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1
              linarith
            simp only [q5dd, not_le.mpr hs0, not_le.mpr hs1, ite_false]
            have hf : 60 * s - 180 * s ^ 2 + 120 * s ^ 3 = (s - 1) * (60 * s * (2 * s - 1)) := by ring
            rw [hf, abs_mul]
            have hpoly : |60 * s * (2 * s - 1)| ≤ 60 := by
              rw [abs_le]; constructor <;> nlinarith
            have hd_lt : |s - 1| < ε / 400 := lt_of_lt_of_le hs (min_le_right _ _)
            nlinarith [abs_nonneg (s - 1)]
        · exact (show Continuous (fun s : ℝ => 60 * s - 180 * s ^ 2 + 120 * s ^ 3) by fun_prop).continuousAt.congr
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0pos h1lt) fun s hs => by
              simp [q5dd, not_le.mpr hs.1, not_le.mpr hs.2])

lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h1 : deriv (fun y => f (y + T)) x = deriv f (x + T) := by
    simpa [one_mul] using deriv_comp_add_const f T x
  have h2 : (fun y => f (y + T)) = f := funext hf
  rw [h2] at h1
  exact h1.symm

lemma periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k f) T
  | 0 => by simpa using hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact periodic_deriv (periodic_iteratedDeriv hf k)

lemma periodic_ode_energy_zero {T α β : ℝ} {v : ℝ → ℝ}
    (hv_sm : ContDiff ℝ 4 v) (hv_per : Function.Periodic v T)
    (hode : ∀ x : ℝ, iteratedDeriv 4 v x + 2 * iteratedDeriv 2 v x +
      α * max (v x) 0 - β * max (-(v x)) 0 = 0) :
    ∫ x in (0 : ℝ)..T, ((iteratedDeriv 2 v x) ^ 2 - 2 * (iteratedDeriv 1 v x) ^ 2 +
      α * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) = 0 := by
  have hd_k : ∀ k : ℕ, k ≤ 3 → ∀ x : ℝ,
      HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v x) x := by
    intro k hk x
    rw [iteratedDeriv_succ]
    have hlt : (k : WithTop ℕ∞) < (4 : WithTop ℕ∞) := by
      have : k < 4 := by omega
      exact_mod_cast this
    exact (hv_sm.differentiable_iteratedDeriv k hlt x).hasDerivAt
  have hcont_k : ∀ k : ℕ, k ≤ 4 → Continuous (iteratedDeriv k v) := fun k hk =>
    hv_sm.continuous_iteratedDeriv k (by exact_mod_cast hk)
  -- IBP 1: `∫_0^T v'''' * v = -∫_0^T v''' * v' = ∫_0^T (v'')²`
  have hibp1 : ∫ x in (0 : ℝ)..T, iteratedDeriv 4 v x * v x =
      -(∫ x in (0 : ℝ)..T, iteratedDeriv 3 v x * iteratedDeriv 1 v x) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := v) (u' := iteratedDeriv 1 v) (v := iteratedDeriv 3 v) (v' := iteratedDeriv 4 v)
      (a := 0) (b := T)
      (fun x _ => by simpa using hd_k 0 (by omega) x)
      (fun x _ => hd_k 3 (by omega) x)
      ((hcont_k 1 (by omega)).intervalIntegrable _ _)
      ((hcont_k 4 (by omega)).intervalIntegrable _ _)
    have hper0 : v T = v 0 := by simpa using hv_per 0
    have hper3 : iteratedDeriv 3 v T = iteratedDeriv 3 v 0 := by
      simpa using periodic_iteratedDeriv hv_per 3 0
    rw [hper0, hper3, sub_self, zero_sub] at h
    simpa [mul_comm] using h
  have hibp2 : ∫ x in (0 : ℝ)..T, iteratedDeriv 3 v x * iteratedDeriv 1 v x =
      -(∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x) ^ 2) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := iteratedDeriv 1 v) (u' := iteratedDeriv 2 v)
      (v := iteratedDeriv 2 v) (v' := iteratedDeriv 3 v)
      (a := 0) (b := T)
      (fun x _ => hd_k 1 (by omega) x)
      (fun x _ => hd_k 2 (by omega) x)
      ((hcont_k 2 (by omega)).intervalIntegrable _ _)
      ((hcont_k 3 (by omega)).intervalIntegrable _ _)
    have hper1 : iteratedDeriv 1 v T = iteratedDeriv 1 v 0 := by
      simpa using periodic_iteratedDeriv hv_per 1 0
    have hper2 : iteratedDeriv 2 v T = iteratedDeriv 2 v 0 := by
      simpa using periodic_iteratedDeriv hv_per 2 0
    rw [hper1, hper2, sub_self, zero_sub] at h
    have hsq : (fun x => iteratedDeriv 2 v x * iteratedDeriv 2 v x) = fun x => (iteratedDeriv 2 v x) ^ 2 := by
      ext x; ring
    rw [hsq] at h
    simpa [mul_comm] using h
  have hibp3 : ∫ x in (0 : ℝ)..T, iteratedDeriv 2 v x * v x =
      -(∫ x in (0 : ℝ)..T, (iteratedDeriv 1 v x) ^ 2) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := v) (u' := iteratedDeriv 1 v) (v := iteratedDeriv 1 v) (v' := iteratedDeriv 2 v)
      (a := 0) (b := T)
      (fun x _ => by simpa using hd_k 0 (by omega) x)
      (fun x _ => hd_k 1 (by omega) x)
      ((hcont_k 1 (by omega)).intervalIntegrable _ _)
      ((hcont_k 2 (by omega)).intervalIntegrable _ _)
    have hper0 : v T = v 0 := by simpa using hv_per 0
    have hper1 : iteratedDeriv 1 v T = iteratedDeriv 1 v 0 := by
      simpa using periodic_iteratedDeriv hv_per 1 0
    rw [hper0, hper1, sub_self, zero_sub] at h
    have hsq : (fun x => iteratedDeriv 1 v x * iteratedDeriv 1 v x) = fun x => (iteratedDeriv 1 v x) ^ 2 := by
      ext x; ring
    rw [hsq] at h
    simpa [mul_comm] using h
  have hzero : ∫ x in (0 : ℝ)..T,
      (iteratedDeriv 4 v x * v x + 2 * (iteratedDeriv 2 v x * v x) +
        α * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) = 0 := by
    have hpt : ∀ x : ℝ, iteratedDeriv 4 v x * v x + 2 * (iteratedDeriv 2 v x * v x) +
        α * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2 = 0 := by
      intro x
      have h0 := hode x
      have h1 := max_mul_self (v x)
      have h2 := neg_max_neg_mul_self (v x)
      have hmul : (iteratedDeriv 4 v x + 2 * iteratedDeriv 2 v x +
          α * max (v x) 0 - β * max (-(v x)) 0) * v x = 0 := by rw [h0, zero_mul]
      linear_combination hmul - α * h1 - β * h2
    simp_rw [hpt, intervalIntegral.integral_zero]
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 T :=
    fun _ hf => hf.intervalIntegrable _ _
  have hv_cont : Continuous v := hv_sm.continuous
  have h1c : Continuous (fun x => iteratedDeriv 4 v x * v x) := (hcont_k 4 (by omega)).mul hv_cont
  have h2c : Continuous (fun x => 2 * (iteratedDeriv 2 v x * v x)) :=
    continuous_const.mul ((hcont_k 2 (by omega)).mul hv_cont)
  have h3c : Continuous (fun x => α * (max (v x) 0) ^ 2) :=
    continuous_const.mul ((hv_cont.max continuous_const).pow 2)
  have h4c : Continuous (fun x => β * (max (-(v x)) 0) ^ 2) :=
    continuous_const.mul ((hv_cont.neg.max continuous_const).pow 2)
  have hzero' : (∫ x in (0 : ℝ)..T, (iteratedDeriv 4 v x * v x)) +
      2 * (∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x * v x)) +
      (∫ x in (0 : ℝ)..T, α * (max (v x) 0) ^ 2) +
      (∫ x in (0 : ℝ)..T, β * (max (-(v x)) 0) ^ 2) = 0 := by
    have ha := intervalIntegral.integral_add (hc _ ((h1c.add h2c).add h3c)) (hc _ h4c)
    have hb := intervalIntegral.integral_add (hc _ (h1c.add h2c)) (hc _ h3c)
    have hc' := intervalIntegral.integral_add (hc _ h1c) (hc _ h2c)
    have hd : ∫ x in (0 : ℝ)..T, 2 * (iteratedDeriv 2 v x * v x) =
        2 * ∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x * v x) :=
      intervalIntegral.integral_const_mul 2 _
    dsimp only [Pi.add_apply] at ha hb hc'
    linarith
  rw [hibp1, hibp2, neg_neg, hibp3] at hzero'
  have h2a : Continuous (fun x => (iteratedDeriv 2 v x) ^ 2) := (hcont_k 2 (by omega)).pow 2
  have h1a : Continuous (fun x => 2 * (iteratedDeriv 1 v x) ^ 2) :=
    continuous_const.mul ((hcont_k 1 (by omega)).pow 2)
  have he1 := intervalIntegral.integral_add (hc _ ((h2a.sub h1a).add h3c)) (hc _ h4c)
  have he2 := intervalIntegral.integral_add (hc _ (h2a.sub h1a)) (hc _ h3c)
  have he3 := intervalIntegral.integral_sub (hc _ h2a) (hc _ h1a)
  have he4 : ∫ x in (0 : ℝ)..T, 2 * (iteratedDeriv 1 v x) ^ 2 =
      2 * ∫ x in (0 : ℝ)..T, (iteratedDeriv 1 v x) ^ 2 :=
    intervalIntegral.integral_const_mul 2 _
  dsimp only [Pi.add_apply, Pi.sub_apply] at he1 he2 he3
  linarith

lemma betaHatSet_le_sSup_betaStarSet {q : ℝ} (hq : 1 < q) {β : ℝ} (hβ : β ∈ betaHatSet q) :
    β ≤ sSup (betaStarSet q) := by
  rcases hβ with ⟨hβ_pos, T, hT, v, hv_sm, hv_per, hv_ne, hode⟩
  have hbdd : BddAbove (betaStarSet q) := ⟨1, fun _ hb => betaStarSet_le_one hq hb⟩
  -- It suffices to show `β - ε ≤ sSup (betaStarSet q)` for every `0 < ε < β`
  by_contra hlt
  push Not at hlt
  set ε : ℝ := min (β / 2) ((β - sSup (betaStarSet q)) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_β : ε < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_gt : sSup (betaStarSet q) < β - ε := by
    have : ε ≤ (β - sSup (betaStarSet q)) / 2 := min_le_right _ _
    linarith
  -- Bounds on periodic `v`, `v'`, `v''`
  have hv_cont : Continuous v := hv_sm.continuous
  have hv1_cont : Continuous (iteratedDeriv 1 v) := hv_sm.continuous_iteratedDeriv 1 (by norm_cast)
  have hv2_cont : Continuous (iteratedDeriv 2 v) := hv_sm.continuous_iteratedDeriv 2 (by norm_cast)
  have hper_bd : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f T → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
    intro f hf hfp
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    let k : ℤ := ⌊x / T⌋
    have hshift : f x = f (x - k * T) := by
      have := hfp.int_mul k (x - k * T)
      simpa [zsmul_eq_mul, sub_add_cancel] using this
    have hmem : x - k * T ∈ Icc 0 T := by
      have h1 : (k : ℝ) ≤ x / T := Int.floor_le (x / T)
      have h2 : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x / T)
      constructor
      · have := (le_div_iff₀ hT).mp h1; linarith
      · have := (div_lt_iff₀ hT).mp h2; linarith
    rw [hshift]
    have hle : |f (x - k * T)| ≤ M := by simpa [Real.norm_eq_abs] using hM (x - k * T) hmem
    exact hle.trans (le_max_left _ _)
  rcases hper_bd v hv_cont hv_per with ⟨M0, hM0, hbd0⟩
  rcases hper_bd (iteratedDeriv 1 v) hv1_cont (periodic_iteratedDeriv hv_per 1) with ⟨M1, hM1, hbd1⟩
  rcases hper_bd (iteratedDeriv 2 v) hv2_cont (periodic_iteratedDeriv hv_per 2) with ⟨M2, hM2, hbd2⟩
  -- Positive denominator `Mden = ∫_0^T (q (v⁺)² + (v⁻)²) > 0`
  let Mden : ℝ := ∫ x in (0 : ℝ)..T, (q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2)
  have hMden_pos : 0 < Mden := by
    have hv_sq_pos : 0 < ∫ x in (0 : ℝ)..T, v x ^ 2 := by
      have hex : ∃ x₀ ∈ Icc 0 T, v x₀ ≠ 0 := by
        have : ∃ y : ℝ, v y ≠ 0 := Function.ne_iff.mp hv_ne
        rcases this with ⟨y, hy⟩
        let k : ℤ := ⌊y / T⌋
        refine ⟨y - k * T, ?_, ?_⟩
        · have h1 := Int.floor_le (y / T)
          have h2 := Int.lt_floor_add_one (y / T)
          exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
        · have hsh : v y = v (y - k * T) := by
            simpa [zsmul_eq_mul, sub_add_cancel] using hv_per.int_mul k (y - k * T)
          rwa [← hsh]
      rcases hex with ⟨x₀, hx₀, hvx₀⟩
      exact intervalIntegral.integral_pos hT (hv_cont.pow 2).continuousOn
        (fun x _ => sq_nonneg (v x)) ⟨x₀, hx₀, sq_pos_of_ne_zero hvx₀⟩
    have hge : ∫ x in (0 : ℝ)..T, v x ^ 2 ≤ Mden := by
      apply intervalIntegral.integral_mono_on hT.le ((hv_cont.pow 2).intervalIntegrable _ _)
        (((continuous_const.mul ((hv_cont.max continuous_const).pow 2)).add
          ((hv_cont.neg.max continuous_const).pow 2)).intervalIntegrable _ _)
      intro x _
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      have hm := max_sq_add_max_neg_sq (v x)
      have hqmul : (max (v x) 0) ^ 2 ≤ q * (max (v x) 0) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hq.le (sq_nonneg (max (v x) 0))
      linarith
    linarith
  -- Uniform bound `C₀` on the two unit ramp transition intervals `[-1, 0]` and `[N * T, N * T + 1]`
  let C₀ : ℝ := (M2 + 60 * M1 + 180 * M0) ^ 2 + q * β * M0 ^ 2 + β * M0 ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  -- Choose `N ≥ 1` large enough that `2 * C₀ / (N * Mden) < ε`
  let N : ℕ := ⌈(2 * C₀ + 1) / (ε * Mden)⌉₊ + 1
  -- Pick `N'` also so `N' * T ≥ 1` (just increase `N` by `⌈1 / T⌉₊`)
  let N' : ℕ := N + ⌈1 / T⌉₊ + 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN'T : 1 ≤ (N' : ℝ) * T := by
    have h1 : 1 / T ≤ (⌈1 / T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ (⌈1 / T⌉₊ : ℝ) * T := (div_le_iff₀ hT).mp h1
    have h3 : (⌈1 / T⌉₊ : ℝ) ≤ (N' : ℝ) := by dsimp [N']; push_cast; linarith
    nlinarith
  have hN'_gt : 2 * C₀ / ((N' : ℝ) * Mden) < ε := by
    have h1 : (2 * C₀ + 1) / (ε * Mden) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
    have h2 : (N : ℝ) ≤ (N' : ℝ) := by dsimp [N']; push_cast; linarith
    have h3 : 2 * C₀ + 1 ≤ (N' : ℝ) * (ε * Mden) := by
      have := (div_le_iff₀ (mul_pos hε_pos hMden_pos)).mp (h1.trans h2)
      linarith
    rw [div_lt_iff₀ (mul_pos hN'_pos hMden_pos)]
    linarith
  -- Define compactly supported `C²` cutoff `η(x) = q5(x + 1) * q5(N' * T + 1 - x)`
  let L : ℝ := (N' : ℝ) * T
  have hL : 1 ≤ L := hN'T
  let η : ℝ → ℝ := fun x => q5 (x + 1) * q5 (L + 1 - x)
  let η1 : ℝ → ℝ := fun x => q5d (x + 1) * q5 (L + 1 - x) - q5 (x + 1) * q5d (L + 1 - x)
  let η2 : ℝ → ℝ := fun x =>
    q5dd (x + 1) * q5 (L + 1 - x) - 2 * q5d (x + 1) * q5d (L + 1 - x) + q5 (x + 1) * q5dd (L + 1 - x)
  have hη_d : ∀ x : ℝ, HasDerivAt η (η1 x) x := by
    intro x
    have ha1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    have h1 : HasDerivAt (fun t => q5 (t + 1)) (q5d (x + 1)) x := by
      simpa [Function.comp_def, mul_one] using (hasDerivAt_q5 (x + 1)).comp x ha1
    have ha2 : HasDerivAt (fun t : ℝ => L + 1 - t) (-1) x := (hasDerivAt_id x).const_sub (L + 1)
    have h2 : HasDerivAt (fun t => q5 (L + 1 - t)) (-q5d (L + 1 - x)) x := by
      simpa [Function.comp_def, mul_neg, mul_one] using (hasDerivAt_q5 (L + 1 - x)).comp x ha2
    exact (h1.mul h2).congr_deriv (by dsimp only [η1]; ring)
  have hη1_d : ∀ x : ℝ, HasDerivAt η1 (η2 x) x := by
    intro x
    have hl : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    have hr : HasDerivAt (fun t : ℝ => L + 1 - t) (-1) x := (hasDerivAt_id x).const_sub (L + 1)
    have ha1 : HasDerivAt (fun t => q5 (t + 1)) (q5d (x + 1)) x := by
      simpa [Function.comp_def, mul_one] using (hasDerivAt_q5 (x + 1)).comp x hl
    have ha2 : HasDerivAt (fun t => q5d (t + 1)) (q5dd (x + 1)) x := by
      simpa [Function.comp_def, mul_one] using (hasDerivAt_q5d (x + 1)).comp x hl
    have hb1 : HasDerivAt (fun t => q5 (L + 1 - t)) (-q5d (L + 1 - x)) x := by
      simpa [Function.comp_def, mul_neg, mul_one] using (hasDerivAt_q5 (L + 1 - x)).comp x hr
    have hb2 : HasDerivAt (fun t => q5d (L + 1 - t)) (-q5dd (L + 1 - x)) x := by
      simpa [Function.comp_def, mul_neg, mul_one] using (hasDerivAt_q5d (L + 1 - x)).comp x hr
    exact ((ha2.mul hb1).sub (ha1.mul hb2)).congr_deriv (by dsimp only [η2]; ring)
  have hη_zero : ∀ x : ℝ, x ∉ Icc (-1) (L + 1) → η x = 0 ∧ η1 x = 0 ∧ η2 x = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have hx1 : x + 1 ≤ 0 := by linarith
      have h0 : q5 (x + 1) = 0 := by simp [q5, hx1]
      have h1 : q5d (x + 1) = 0 := by simp [q5d, hx1]
      have h2 : q5dd (x + 1) = 0 := by simp [q5dd, hx1]
      simp [η, η1, η2, h0, h1, h2]
    · have hx2 : L + 1 - x ≤ 0 := by linarith
      have h0 : q5 (L + 1 - x) = 0 := by simp [q5, hx2]
      have h1 : q5d (L + 1 - x) = 0 := by simp [q5d, hx2]
      have h2 : q5dd (L + 1 - x) = 0 := by simp [q5dd, hx2]
      simp [η, η1, η2, h0, h1, h2]
  have hη_one : ∀ x ∈ Icc 0 L, η x = 1 ∧ η1 x = 0 ∧ η2 x = 0 := by
    intro x hx
    have h1 : 1 ≤ x + 1 := by linarith [hx.1]
    have h2 : 1 ≤ L + 1 - x := by linarith [hx.2]
    have h1' : ¬(x + 1 ≤ 0) := by linarith
    have h2' : ¬(L + 1 - x ≤ 0) := by linarith
    have ha0 : q5 (x + 1) = 1 := by simp [q5, h1, h1']
    have ha1 : q5d (x + 1) = 0 := by simp [q5d, h1, h1']
    have ha2 : q5dd (x + 1) = 0 := by simp [q5dd, h1, h1']
    have hb0 : q5 (L + 1 - x) = 1 := by simp [q5, h2, h2']
    have hb1 : q5d (L + 1 - x) = 0 := by simp [q5d, h2, h2']
    have hb2 : q5dd (L + 1 - x) = 0 := by simp [q5dd, h2, h2']
    simp [η, η1, η2, ha0, ha1, ha2, hb0, hb1, hb2]
  have hη_bd : ∀ x : ℝ, |η x| ≤ 1 ∧ |η1 x| ≤ 30 ∧ |η2 x| ≤ 180 := by
    intro x
    by_cases hx0 : x ≤ 0
    · have h2 : 1 ≤ L + 1 - x := by linarith
      have h2' : ¬(L + 1 - x ≤ 0) := by linarith
      have hb := q5_bounds (x + 1)
      have hq0 : q5 (L + 1 - x) = 1 := by simp [q5, h2, h2']
      have hq1 : q5d (L + 1 - x) = 0 := by simp [q5d, h2, h2']
      have hq2 : q5dd (L + 1 - x) = 0 := by simp [q5dd, h2, h2']
      simp only [η, η1, η2, hq0, hq1, hq2, mul_one, mul_zero, sub_zero, add_zero]
      exact hb
    · push Not at hx0
      have h1 : 1 ≤ x + 1 := by linarith
      have h1' : ¬(x + 1 ≤ 0) := by linarith
      have hb := q5_bounds (L + 1 - x)
      have hq0 : q5 (x + 1) = 1 := by simp [q5, h1, h1']
      have hq1 : q5d (x + 1) = 0 := by simp [q5d, h1, h1']
      have hq2 : q5dd (x + 1) = 0 := by simp [q5dd, h1, h1']
      dsimp only [η, η1, η2]
      rw [hq0, hq1, hq2]
      refine ⟨by simpa using hb.1, by simpa [abs_neg] using hb.2.1, by simpa using hb.2.2⟩
  -- Define `w = η * v`, `w1 = w'`, `w2 = w''`
  let w : ℝ → ℝ := fun x => η x * v x
  let w1 : ℝ → ℝ := fun x => η1 x * v x + η x * iteratedDeriv 1 v x
  let w2 : ℝ → ℝ := fun x => η2 x * v x + 2 * η1 x * iteratedDeriv 1 v x + η x * iteratedDeriv 2 v x
  have hv_d0 : ∀ x : ℝ, HasDerivAt v (iteratedDeriv 1 v x) x := fun x => by
    rw [iteratedDeriv_one]
    exact (hv_sm.differentiable (by norm_cast) x).hasDerivAt
  have hv_d1 : ∀ x : ℝ, HasDerivAt (iteratedDeriv 1 v) (iteratedDeriv 2 v x) x := fun x => by
    rw [show iteratedDeriv 2 v x = deriv (iteratedDeriv 1 v) x from
      congrFun (iteratedDeriv_succ (n := 1) (f := v)) x]
    have hlt : ((1 : ℕ) : WithTop ℕ∞) < (4 : WithTop ℕ∞) := by norm_cast
    exact (hv_sm.differentiable_iteratedDeriv 1 hlt x).hasDerivAt
  have hw_d : ∀ x : ℝ, HasDerivAt w (w1 x) x := fun x => (hη_d x).mul (hv_d0 x)
  have hw1_d : ∀ x : ℝ, HasDerivAt w1 (w2 x) x := fun x =>
    (((hη1_d x).mul (hv_d0 x)).add ((hη_d x).mul (hv_d1 x))).congr_deriv (by dsimp only [w2]; ring)
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη_d x).continuousAt
  have hη1_cont : Continuous η1 := continuous_iff_continuousAt.mpr fun x => (hη1_d x).continuousAt
  have hη2_cont : Continuous η2 := by
    have hq5_c : Continuous q5 := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_q5 x).continuousAt
    have hq5d_c : Continuous q5d := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_q5d x).continuousAt
    dsimp [η2]
    exact (((continuous_q5dd.comp (by fun_prop)).mul (hq5_c.comp (by fun_prop))).sub
      ((continuous_const.mul (hq5d_c.comp (by fun_prop))).mul (hq5d_c.comp (by fun_prop)))).add
      ((hq5_c.comp (by fun_prop)).mul (continuous_q5dd.comp (by fun_prop)))
  have hw_cont : Continuous w := hη_cont.mul hv_cont
  have hw1_cont : Continuous w1 := (hη1_cont.mul hv_cont).add (hη_cont.mul hv1_cont)
  have hw2_cont : Continuous w2 :=
    ((hη2_cont.mul hv_cont).add ((continuous_const.mul hη1_cont).mul hv1_cont)).add (hη_cont.mul hv2_cont)
  have hmemLp_supp : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc (-1) (L + 1) → g x = 0) →
      MemLp g 2 volume := by
    intro g hg hgz
    have heq : g = (Icc (-1) (L + 1)).indicator g := by
      ext x; by_cases hx : x ∈ Icc (-1) (L + 1) <;> simp [hx, hgz]
    rw [heq]
    have hint : Integrable ((Icc (-1) (L + 1)).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hg.continuousOn.integrableOn_Icc
    rw [memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
    have hsq : (fun x => ((Icc (-1) (L + 1)).indicator g x) ^ 2) =
        (Icc (-1) (L + 1)).indicator (fun x => g x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc (-1) (L + 1) <;> simp [hx]
    rw [hsq, integrable_indicator_iff measurableSet_Icc]
    exact (hg.pow 2).continuousOn.integrableOn_Icc
  have hw_H2 : IsH2 w w1 w2 :=
    ⟨hmemLp_supp w hw_cont (fun x hx => by simp [w, (hη_zero x hx).1]),
     hmemLp_supp w1 hw1_cont (fun x hx => by simp [w1, (hη_zero x hx).1, (hη_zero x hx).2.1]),
     hmemLp_supp w2 hw2_cont (fun x hx => by
       simp [w2, (hη_zero x hx).1, (hη_zero x hx).2.1, (hη_zero x hx).2.2]),
     fun a b => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hw_d x) (hw1_cont.intervalIntegrable _ _),
     fun a b => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hw1_d x) (hw2_cont.intervalIntegrable _ _)⟩
  -- Split `J (q * β) β w w1 w2` over `[-1, 0]`, `[0, L]`, `[L, L + 1]`
  let F : ℝ → ℝ := fun x =>
    (w2 x) ^ 2 - 2 * (w1 x) ^ 2 + q * β * (max (w x) 0) ^ 2 + β * (max (-(w x)) 0) ^ 2
  have hF_cont : Continuous F :=
    (((hw2_cont.pow 2).sub (continuous_const.mul (hw1_cont.pow 2))).add
      (continuous_const.mul ((hw_cont.max continuous_const).pow 2))).add
      (continuous_const.mul ((hw_cont.neg.max continuous_const).pow 2))
  have hF_zero : ∀ x, x ∉ Icc (-1) (L + 1) → F x = 0 := by
    intro x hx
    have hz := hη_zero x hx
    simp [F, w, w1, w2, hz.1, hz.2.1, hz.2.2]
  have hF_bd : ∀ x : ℝ, F x ≤ C₀ := by
    intro x
    have hb := hη_bd x
    have hw_b : |w x| ≤ M0 := by
      dsimp [w]; rw [abs_mul]
      calc |η x| * |v x| ≤ 1 * M0 := mul_le_mul hb.1 (hbd0 x) (abs_nonneg _) zero_le_one
        _ = M0 := one_mul _
    have hw2_b : |w2 x| ≤ M2 + 60 * M1 + 180 * M0 := by
      dsimp [w2]
      calc |η2 x * v x + 2 * η1 x * iteratedDeriv 1 v x + η x * iteratedDeriv 2 v x|
          ≤ |η2 x * v x + 2 * η1 x * iteratedDeriv 1 v x| + |η x * iteratedDeriv 2 v x| := abs_add_le _ _
        _ ≤ |η2 x * v x| + |2 * η1 x * iteratedDeriv 1 v x| + |η x * iteratedDeriv 2 v x| := by
            linarith [abs_add_le (η2 x * v x) (2 * η1 x * iteratedDeriv 1 v x)]
        _ = |η2 x| * |v x| + 2 * |η1 x| * |iteratedDeriv 1 v x| + |η x| * |iteratedDeriv 2 v x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ 180 * M0 + 2 * 30 * M1 + 1 * M2 := by
            have h1 := mul_le_mul hb.2.2 (hbd0 x) (abs_nonneg _) (by norm_num)
            have h2 := mul_le_mul hb.2.1 (hbd1 x) (abs_nonneg _) (by norm_num)
            have h3 := mul_le_mul hb.1 (hbd2 x) (abs_nonneg _) zero_le_one
            linarith
        _ = M2 + 60 * M1 + 180 * M0 := by ring
    have hsq2 : w2 x ^ 2 ≤ (M2 + 60 * M1 + 180 * M0) ^ 2 := by
      rw [← sq_abs (w2 x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hw2_b 2
    have hsqp : (max (w x) 0) ^ 2 ≤ M0 ^ 2 := by
      have : (max (w x) 0) ^ 2 ≤ w x ^ 2 := by
        linarith [max_sq_add_max_neg_sq (w x), sq_nonneg (max (-(w x)) 0)]
      have : w x ^ 2 ≤ M0 ^ 2 := by
        rw [← sq_abs (w x)]; exact pow_le_pow_left₀ (abs_nonneg _) hw_b 2
      linarith
    have hsqn : (max (-(w x)) 0) ^ 2 ≤ M0 ^ 2 := by
      have : (max (-(w x)) 0) ^ 2 ≤ w x ^ 2 := by
        linarith [max_sq_add_max_neg_sq (w x), sq_nonneg (max (w x) 0)]
      have : w x ^ 2 ≤ M0 ^ 2 := by
        rw [← sq_abs (w x)]; exact pow_le_pow_left₀ (abs_nonneg _) hw_b 2
      linarith
    dsimp [F, C₀]
    have hqβ : 0 < q * β := mul_pos (by linarith) hβ_pos
    nlinarith [sq_nonneg (w1 x), hqβ, hβ_pos]
  have hF_mid : ∫ x in (0 : ℝ)..L, F x = 0 := by
    let Fv : ℝ → ℝ := fun x =>
      (iteratedDeriv 2 v x) ^ 2 - 2 * (iteratedDeriv 1 v x) ^ 2 +
        q * β * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2
    have hEq : EqOn F Fv (Icc 0 L) := fun x hx => by
      have h1 := hη_one x hx
      simp [F, Fv, w, w1, w2, h1.1, h1.2.1, h1.2.2]
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le (by linarith)]; exact hEq)]
    have hFv_per : Function.Periodic Fv T := fun x => by
      dsimp [Fv]
      rw [hv_per x, periodic_iteratedDeriv hv_per 1 x, periodic_iteratedDeriv hv_per 2 x]
    have hFv_cont : Continuous Fv :=
      (((hv2_cont.pow 2).sub (continuous_const.mul (hv1_cont.pow 2))).add
        (continuous_const.mul ((hv_cont.max continuous_const).pow 2))).add
        (continuous_const.mul ((hv_cont.neg.max continuous_const).pow 2))
    have hsum : ∀ m : ℕ, ∫ x in (0 : ℝ)..((m : ℝ) * T), Fv x = (m : ℝ) * ∫ x in (0 : ℝ)..T, Fv x := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul,
          ← intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) * T)
            (hFv_cont.intervalIntegrable _ _) (hFv_cont.intervalIntegrable _ _), ih]
        have hshift : ∫ x in ((k : ℝ) * T)..((k : ℝ) * T + T), Fv x = ∫ x in (0 : ℝ)..T, Fv x := by
          simpa using hFv_per.intervalIntegral_add_eq ((k : ℝ) * T) 0
        rw [hshift]; ring
    rw [show L = (N' : ℝ) * T from rfl, hsum N', periodic_ode_energy_zero hv_sm hv_per hode, mul_zero]
  have hJ_le : J (q * β) β w w1 w2 ≤ 2 * C₀ := by
    have heq : F = (Icc (-1) (L + 1)).indicator F := by
      ext x; by_cases hx : x ∈ Icc (-1) (L + 1) <;> simp [hx, hF_zero]
    have hJeq : J (q * β) β w w1 w2 = ∫ x in (-1 : ℝ)..(L + 1), F x := by
      change ∫ x : ℝ, F x = _
      conv_lhs => rw [heq]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
    rw [hJeq,
      ← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := L + 1)
        (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := L) (c := L + 1)
        (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _),
      hF_mid, zero_add]
    have hleft : ∫ x in (-1 : ℝ)..0, F x ≤ C₀ := by
      have := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 0) (μ := volume) (by norm_num)
        (hF_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hF_bd x)
      simpa using this
    have hright : ∫ x in L..(L + 1), F x ≤ C₀ := by
      have := intervalIntegral.integral_mono_on (a := L) (b := L + 1) (μ := volume) (by linarith)
        (hF_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hF_bd x)
      simpa using this
    linarith
  -- Lower bound denominator `D_w ≥ N' * Mden`
  let Dw_fn : ℝ → ℝ := fun x => q * (max (w x) 0) ^ 2 + (max (-(w x)) 0) ^ 2
  have hDw_cont : Continuous Dw_fn :=
    (continuous_const.mul ((hw_cont.max continuous_const).pow 2)).add
      ((hw_cont.neg.max continuous_const).pow 2)
  have hDw_int : Integrable Dw_fn volume := by
    have heq : Dw_fn = (Icc (-1) (L + 1)).indicator Dw_fn := by
      ext x; by_cases hx : x ∈ Icc (-1) (L + 1)
      · simp [hx]
      · simp [hx, Dw_fn, w, (hη_zero x hx).1]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hDw_cont.continuousOn.integrableOn_Icc
  let Dw : ℝ := ∫ x : ℝ, Dw_fn x
  have hDw_ge : (N' : ℝ) * Mden ≤ Dw := by
    let Dv : ℝ → ℝ := fun x => q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2
    have hDv_per : Function.Periodic Dv T := fun x => by dsimp [Dv]; rw [hv_per x]
    have hDv_cont : Continuous Dv :=
      (continuous_const.mul ((hv_cont.max continuous_const).pow 2)).add
        ((hv_cont.neg.max continuous_const).pow 2)
    have hsum : ∀ m : ℕ, ∫ x in (0 : ℝ)..((m : ℝ) * T), Dv x = (m : ℝ) * Mden := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul,
          ← intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) * T)
            (hDv_cont.intervalIntegrable _ _) (hDv_cont.intervalIntegrable _ _), ih]
        have hshift : ∫ x in ((k : ℝ) * T)..((k : ℝ) * T + T), Dv x = Mden := by
          simpa [Mden] using hDv_per.intervalIntegral_add_eq ((k : ℝ) * T) 0
        rw [hshift]; ring
    have hEq_mid : ∫ x in (0 : ℝ)..L, Dw_fn x = (N' : ℝ) * Mden := by
      have h1 : EqOn Dw_fn Dv (Icc 0 L) := fun x hx => by simp [Dw_fn, Dv, w, (hη_one x hx).1]
      rw [intervalIntegral.integral_congr (by rw [uIcc_of_le (by linarith)]; exact h1),
        show L = (N' : ℝ) * T from rfl, hsum N']
    rw [← hEq_mid, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hDw_int (ae_of_all _ fun x => by dsimp [Dw_fn]; positivity)
  have hDw_pos : 0 < Dw := lt_of_lt_of_le (mul_pos hN'_pos hMden_pos) hDw_ge
  have hw_ne : ¬ (w =ᵐ[volume] 0) := by
    intro h0
    have hzero : Dw = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      simp [Dw_fn, hx]
    linarith
  -- Construct `β' ∈ betaStarSet q` with `β - ε < β'`
  let β' : ℝ := β - J (q * β) β w w1 w2 / Dw
  have hβ'_gt : β - ε < β' := by
    dsimp [β']
    have h1 : J (q * β) β w w1 w2 / Dw ≤ 2 * C₀ / ((N' : ℝ) * Mden) := by
      calc J (q * β) β w w1 w2 / Dw
          ≤ (2 * C₀) / Dw := div_le_div_of_nonneg_right hJ_le hDw_pos.le
        _ ≤ (2 * C₀) / ((N' : ℝ) * Mden) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hN'_pos hMden_pos) hDw_ge
    linarith
  have hβ'_pos : 0 < β' := by linarith
  have hβ'_mem : β' ∈ betaStarSet q := by
    refine ⟨hβ'_pos, w, w1, w2, hw_H2, hw_ne, ?_⟩
    have hJ_int := integrable_J_integrand (α := q * β) (β := β) hw_H2
    have hdiff : (fun x : ℝ => (w2 x) ^ 2 - 2 * (w1 x) ^ 2 +
        q * β' * (max (w x) 0) ^ 2 + β' * (max (-(w x)) 0) ^ 2) =
        fun x => ((w2 x) ^ 2 - 2 * (w1 x) ^ 2 +
          q * β * (max (w x) 0) ^ 2 + β * (max (-(w x)) 0) ^ 2) +
          (β' - β) * Dw_fn x := by
      ext x; dsimp [Dw_fn]; ring
    change ∫ x : ℝ, ((w2 x) ^ 2 - 2 * (w1 x) ^ 2 +
      q * β' * (max (w x) 0) ^ 2 + β' * (max (-(w x)) 0) ^ 2) = 0
    rw [hdiff, integral_add hJ_int (hDw_int.const_mul _), integral_const_mul]
    change J (q * β) β w w1 w2 + (β' - β) * Dw = 0
    dsimp [β']
    field_simp [hDw_pos.ne']
    ring
  have hle_sup : β' ≤ sSup (betaStarSet q) := le_csSup hbdd hβ'_mem
  linarith

/-! ### Section 3: Weighted Fourier space `IsAdm` and `IsH2` truncation -/

noncomputable def freq (T : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / T

/-- Admissible real-valued `T`-periodic `H²` functions represented by their Fourier coefficients. -/
def IsAdm (T : ℝ) (c : ℤ → ℂ) : Prop :=
  (∀ k : ℤ, c (-k) = star (c k)) ∧
  Summable (fun k : ℤ => (1 + freq T k ^ 4) * ‖c k‖ ^ 2)

noncomputable def evalC (T : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, c k * fourier k (x : AddCircle T)

noncomputable def evalU (T : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (evalC T c x).re

noncomputable def energyE (T : ℝ) (c : ℤ → ℂ) : ℝ :=
  T * ∑' k : ℤ, (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2

noncomputable def quadQ (T q : ℝ) (c : ℤ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (q * (max (evalU T c x) 0) ^ 2 + (max (-(evalU T c x)) 0) ^ 2)

lemma freq_neg (T : ℝ) (k : ℤ) : freq T (-k) = -freq T k := by
  simp [freq]; ring

lemma summable_inv_int_sq :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => if (n : ℤ) = 0 then (0 : ℝ) else 1 / ((n : ℤ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine hbase.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    split_ifs <;> simp
  refine ⟨hnat, hnat.congr fun n => ?_⟩
  simp

lemma summable_inv_freq_sq {T : ℝ} (hT : 0 < T) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / freq T k ^ 2) := by
  have heq : (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / freq T k ^ 2) =
      fun k : ℤ => (T / (2 * Real.pi)) ^ 2 * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false, freq]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hT0 : T ≠ 0 := hT.ne'
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      field_simp [hpi, hT0, hk']
  rw [heq]
  exact summable_inv_int_sq.mul_left _

lemma summable_inv_freq_four {T : ℝ} (hT : 0 < T) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / freq T k ^ 4) := by
  have hbase := summable_inv_freq_sq hT
  have hbound : Summable (fun k : ℤ => (T / (2 * Real.pi)) ^ 2 *
      (if k = 0 then (0 : ℝ) else 1 / freq T k ^ 2)) := hbase.mul_left _
  refine hbound.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hfreq_ge : 2 * Real.pi / T ≤ |freq T k| := by
      dsimp [freq]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hT]
      have : 2 * Real.pi ≤ 2 * Real.pi * |(k : ℝ)| := by
        simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      exact div_le_div_of_nonneg_right this hT.le
    have hsq_ge : (2 * Real.pi / T) ^ 2 ≤ freq T k ^ 2 := by
      rw [← sq_abs (freq T k)]
      exact pow_le_pow_left₀ (by positivity) hfreq_ge 2
    have hsq_pos : 0 < freq T k ^ 2 := lt_of_lt_of_le (by positivity) hsq_ge
    have hinv : 1 / freq T k ^ 2 ≤ (T / (2 * Real.pi)) ^ 2 := by
      rw [div_le_iff₀ hsq_pos]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg (T / (2 * Real.pi)))
      have h1' : (T / (2 * Real.pi)) ^ 2 * (2 * Real.pi / T) ^ 2 = 1 := by
        field_simp [hT.ne', Real.pi_pos.ne']
      linarith
    have hrew : 1 / freq T k ^ 4 = (1 / freq T k ^ 2) * (1 / freq T k ^ 2) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hinv (by positivity)

lemma isAdm_summable_sq {T : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => ‖c k‖ ^ 2) :=
  hc.2.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
    nlinarith [sq_nonneg (freq T k ^ 2), sq_nonneg ‖c k‖])

lemma isAdm_summable_w4_sq {T : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => freq T k ^ 4 * ‖c k‖ ^ 2) :=
  hc.2.of_nonneg_of_le (fun _ => by positivity) (fun k => by
    nlinarith [sq_nonneg ‖c k‖])

lemma isAdm_summable_w2_sq {T : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => freq T k ^ 2 * ‖c k‖ ^ 2) :=
  hc.2.of_nonneg_of_le (fun _ => by positivity) (fun k => by
    have h1 : freq T k ^ 2 ≤ 1 + freq T k ^ 4 := by nlinarith [sq_nonneg (freq T k ^ 2 - 1)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

lemma isAdm_summable_energy {T : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2) := by
  have heq : (fun k : ℤ => (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2) =
      fun k => freq T k ^ 4 * ‖c k‖ ^ 2 - 2 * (freq T k ^ 2 * ‖c k‖ ^ 2) := by
    ext k; ring
  rw [heq]
  exact (isAdm_summable_w4_sq hc).sub ((isAdm_summable_w2_sq hc).mul_left 2)

lemma isAdm_summable_shifted {T : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => (freq T k ^ 2 - 1) ^ 2 * ‖c k‖ ^ 2) := by
  have heq : (fun k : ℤ => (freq T k ^ 2 - 1) ^ 2 * ‖c k‖ ^ 2) =
      fun k => (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2 + ‖c k‖ ^ 2 := by
    ext k; ring
  rw [heq]
  exact (isAdm_summable_energy hc).add (isAdm_summable_sq hc)

lemma isAdm_summable_norm {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => ‖c k‖) := by
  have hdom : Summable (fun k : ℤ => (1 + freq T k ^ 4) * ‖c k‖ ^ 2 +
      (if k = 0 then (1 : ℝ) else 1 / freq T k ^ 4)) := by
    have h1 : Summable (fun k : ℤ => (if k = 0 then (1 : ℝ) else 0) +
        (if k = 0 then (0 : ℝ) else 1 / freq T k ^ 4)) :=
      (summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp [Finset.mem_singleton.not.mp hk]).add (summable_inv_freq_four hT)
    have h1' : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 1 / freq T k ^ 4) := by
      have heq : (fun k : ℤ => if k = 0 then (1 : ℝ) else 1 / freq T k ^ 4) =
          fun k => (if k = 0 then (1 : ℝ) else 0) + (if k = 0 then (0 : ℝ) else 1 / freq T k ^ 4) := by
        ext k; split_ifs <;> ring
      rw [heq]; exact h1
    exact hc.2.add h1'
  refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, freq, Int.cast_zero, mul_zero, zero_div]
    nlinarith [sq_nonneg (‖c 0‖ - 1)]
  · simp only [hk, ite_false]
    have hfreq_ne : freq T k ≠ 0 := by
      dsimp [freq]
      exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)) hT.ne'
    have hsq := sq_nonneg (freq T k ^ 2 * ‖c k‖ - 1 / freq T k ^ 2)
    have hexp : (freq T k ^ 2 * ‖c k‖ - 1 / freq T k ^ 2) ^ 2 =
        freq T k ^ 4 * ‖c k‖ ^ 2 - 2 * ‖c k‖ + 1 / freq T k ^ 4 := by
      field_simp [hfreq_ne]; ring
    linarith [hsq, hexp, sq_nonneg ‖c k‖, norm_nonneg (c k)]

lemma isAdm_summable_freq_norm {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) :
    Summable (fun k : ℤ => |freq T k| * ‖c k‖) := by
  have hdom : Summable (fun k : ℤ => freq T k ^ 4 * ‖c k‖ ^ 2 +
      (if k = 0 then (0 : ℝ) else 1 / freq T k ^ 2)) :=
    (isAdm_summable_w4_sq hc).add (summable_inv_freq_sq hT)
  refine hdom.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [freq]
  · simp only [hk, ite_false]
    have hfreq_ne : |freq T k| ≠ 0 := abs_ne_zero.mpr (by
      dsimp [freq]; exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)) hT.ne')
    have hsq := sq_nonneg (freq T k ^ 2 * ‖c k‖ - 1 / |freq T k|)
    have h1 : (1 / |freq T k|) ^ 2 = 1 / freq T k ^ 2 := by rw [div_pow, one_pow, sq_abs]
    have h2 : freq T k ^ 2 * ‖c k‖ * (1 / |freq T k|) = |freq T k| * ‖c k‖ := by
      rw [← sq_abs (freq T k)]; field_simp [hfreq_ne]
    nlinarith [sq_nonneg (freq T k ^ 2 * ‖c k‖), h1, h2]

lemma evalC_eq_ofReal_evalU {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) (x : ℝ) :
    evalC T c x = (evalU T c x : ℂ) := by
  have hsum : Summable (fun k : ℤ => c k * fourier k (x : AddCircle T)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun k : ℤ => ‖c k * fourier k (x : AddCircle T)‖) = fun k => ‖c k‖ := by
      ext k
      rw [norm_mul, fourier_coe_apply]
      have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
          (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm]
    exact isAdm_summable_norm hT hc
  have hconj : star (evalC T c x) = evalC T c x := by
    dsimp only [evalC]
    rw [Complex.star_def, Complex.conj_tsum]
    have hpt : (fun k : ℤ => (starRingEnd ℂ) (c k * fourier k (x : AddCircle T))) =
        fun k => c (-k) * fourier (-k) (x : AddCircle T) := by
      ext k
      rw [map_mul, ← Complex.star_def, ← hc.1 k, fourier_neg]
      rfl
    rw [hpt]
    exact (Equiv.neg ℤ).tsum_eq (fun k => c k * fourier k (x : AddCircle T))
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

lemma continuous_evalC {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) :
    Continuous (evalC T c) := by
  refine continuous_tsum (u := fun k => ‖c k‖) ?_ (isAdm_summable_norm hT hc) ?_
  · intro k
    exact continuous_const.mul ((map_continuous (fourier (T := T) k)).comp (AddCircle.continuous_mk' T))
  · intro k x
    rw [norm_mul, fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma continuous_evalU {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) :
    Continuous (evalU T c) :=
  Complex.continuous_re.comp (continuous_evalC hT hc)

lemma periodic_evalU {T : ℝ} (c : ℤ → ℂ) : Function.Periodic (evalU T c) T := by
  intro x
  dsimp only [evalU, evalC]
  congr 1; congr 1; ext k
  rw [AddCircle.coe_add_period]

lemma fourierCoeffOn_evalU {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) (k : ℤ) :
    fourierCoeffOn hT (fun x => (evalU T c x : ℂ)) k = c k := by
  have : Fact (0 < T) := ⟨hT⟩
  have heq : (fun x : ℝ => (evalU T c x : ℂ)) = evalC T c :=
    funext fun x => (evalC_eq_ofReal_evalU hT hc x).symm
  rw [heq, fourierCoeffOn_eq_integral, sub_zero]
  have hrew : (fun x : ℝ => fourier (-k) (x : AddCircle T) • evalC T c x) =
      fun x : ℝ => ∑' n : ℤ, fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T)) := by
    ext x; dsimp only [evalC]; rw [smul_eq_mul, tsum_mul_left]
  rw [hrew, intervalIntegral.integral_of_le hT.le]
  have htsum : ∫ x in Ioc 0 T, ∑' n : ℤ,
        fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T)) =
      ∑' n : ℤ, ∫ x in Ioc 0 T,
        fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T)) := by
    refine integral_tsum (fun n => ?_) ?_
    · exact (((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)).mul
        (continuous_const.mul ((map_continuous (fourier (T := T) n)).comp
          (AddCircle.continuous_mk' T)))).aestronglyMeasurable
    · have hnorm_term : ∀ n : ℤ, ∫⁻ x in Ioc 0 T,
          ‖fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T))‖ₑ =
          ENNReal.ofReal T * ‖c n‖ₑ := by
        intro n
        have hconst : ∀ x : ℝ,
            ‖fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T))‖ₑ = ‖c n‖ₑ := by
          intro x
          have h1 : ‖fourier (-k) (x : AddCircle T)‖ = 1 := by
            rw [fourier_coe_apply]
            have harg : (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑T : ℂ) =
                (((2 * Real.pi * ((-k : ℤ) : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖fourier n (x : AddCircle T)‖ = 1 := by
            rw [fourier_coe_apply]
            have harg : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T : ℂ) =
                (((2 * Real.pi * (n : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
          congr 1; ext
          change ‖fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T))‖ = ‖c n‖
          rw [norm_mul, norm_mul, h1, h2, one_mul, mul_one]
        simp_rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      simp_rw [hnorm_term, ENNReal.tsum_mul_left]
      apply ne_of_lt
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      calc ∑' n : ℤ, ‖c n‖ₑ
          = ∑' n : ℤ, ENNReal.ofReal ‖c n‖ := by
              congr 1; ext n; rw [ofReal_norm]
        _ = ENNReal.ofReal (∑' n : ℤ, ‖c n‖) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _)
                (isAdm_summable_norm hT hc)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  rw [htsum, Complex.real_smul, ← tsum_mul_left]
  have hterm : ∀ n : ℤ,
      ((1 / T : ℝ) : ℂ) * ∫ x in Ioc 0 T, fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T)) =
        c n * (Pi.single n (1 : ℂ) : ℤ → ℂ) k := by
    intro n
    have hpull : (fun x : ℝ => fourier (-k) (x : AddCircle T) * (c n * fourier n (x : AddCircle T))) =
        fun x : ℝ => c n * (fourier (-k) (x : AddCircle T) * fourier n (x : AddCircle T)) := by
      ext x; ring
    rw [hpull, integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      show (((1 / T : ℝ) : ℂ) * (c n * _)) =
        c n * ((1 / T : ℝ) • ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) •
          fourier n (x : AddCircle T)) by simp [Complex.real_smul, smul_eq_mul]; ring]
    congr 1
    have hfc := fourierCoeff_fourier (T := T) n
    have hval := congrFun hfc k
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add] at hval
    exact hval
  simp_rw [hterm]
  rw [tsum_eq_single k]
  · simp
  · intro n hn; simp [Pi.single_eq_of_ne (Ne.symm hn)]

lemma parseval_evalU {T : ℝ} (hT : 0 < T) {c : ℤ → ℂ} (hc : IsAdm T c) :
    T * ∑' k : ℤ, ‖c k‖ ^ 2 = ∫ x in (0 : ℝ)..T, (evalU T c x) ^ 2 := by
  have hL2 : MemLp (fun x : ℝ => (evalU T c x : ℂ)) 2 (volume.restrict (Ioc 0 T)) := by
    have hcont : Continuous (fun x : ℝ => (evalU T c x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_evalU hT hc)
    rcases isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hp := tsum_sq_fourierCoeffOn hT hL2
  simp_rw [fourierCoeffOn_evalU hT hc, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    smul_eq_mul] at hp
  rw [hp]
  field_simp [hT.ne']

noncomputable def scaledCutoff (r x : ℝ) : ℝ :=
  q5 (x / r + 2) * q5 (2 - x / r)

noncomputable def scaledCutoff1 (r x : ℝ) : ℝ :=
  (1 / r) * (q5d (x / r + 2) * q5 (2 - x / r) - q5 (x / r + 2) * q5d (2 - x / r))

noncomputable def scaledCutoff2 (r x : ℝ) : ℝ :=
  (1 / r ^ 2) * (q5dd (x / r + 2) * q5 (2 - x / r) -
    2 * q5d (x / r + 2) * q5d (2 - x / r) + q5 (x / r + 2) * q5dd (2 - x / r))

lemma hasDerivAt_scaledCutoff (r x : ℝ) :
    HasDerivAt (scaledCutoff r) (scaledCutoff1 r x) x := by
  have hl : HasDerivAt (fun t : ℝ => t / r + 2) (1 / r) x := by
    simpa using ((hasDerivAt_id x).div_const r).add_const (2 : ℝ)
  have hr' : HasDerivAt (fun t : ℝ => 2 - t / r) (-(1 / r)) x := by
    simpa using ((hasDerivAt_id x).div_const r).const_sub (2 : ℝ)
  have h1 : HasDerivAt (fun t => q5 (t / r + 2)) (q5d (x / r + 2) * (1 / r)) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5 (x / r + 2)).comp x hl
  have h2 : HasDerivAt (fun t => q5 (2 - t / r)) (q5d (2 - x / r) * (-(1 / r))) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5 (2 - x / r)).comp x hr'
  exact (h1.mul h2).congr_deriv (by dsimp only [scaledCutoff1]; ring)

lemma hasDerivAt_scaledCutoff1 (r x : ℝ) :
    HasDerivAt (scaledCutoff1 r) (scaledCutoff2 r x) x := by
  have hl : HasDerivAt (fun t : ℝ => t / r + 2) (1 / r) x := by
    simpa using ((hasDerivAt_id x).div_const r).add_const (2 : ℝ)
  have hr' : HasDerivAt (fun t : ℝ => 2 - t / r) (-(1 / r)) x := by
    simpa using ((hasDerivAt_id x).div_const r).const_sub (2 : ℝ)
  have ha1 : HasDerivAt (fun t => q5 (t / r + 2)) (q5d (x / r + 2) * (1 / r)) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5 (x / r + 2)).comp x hl
  have ha2 : HasDerivAt (fun t => q5d (t / r + 2)) (q5dd (x / r + 2) * (1 / r)) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5d (x / r + 2)).comp x hl
  have hb1 : HasDerivAt (fun t => q5 (2 - t / r)) (q5d (2 - x / r) * (-(1 / r))) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5 (2 - x / r)).comp x hr'
  have hb2 : HasDerivAt (fun t => q5d (2 - t / r)) (q5dd (2 - x / r) * (-(1 / r))) x := by
    simpa [Function.comp_def] using (hasDerivAt_q5d (2 - x / r)).comp x hr'
  exact (((ha2.mul hb1).sub (ha1.mul hb2)).const_mul (1 / r)).congr_deriv (by
    dsimp only [scaledCutoff2]; ring)

lemma continuous_scaledCutoff2 (r : ℝ) : Continuous (scaledCutoff2 r) := by
  have hq5_c : Continuous q5 := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_q5 x).continuousAt
  have hq5d_c : Continuous q5d := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_q5d x).continuousAt
  have h1 : Continuous (fun x : ℝ => x / r + 2) := (continuous_id.div_const _).add continuous_const
  have h2 : Continuous (fun x : ℝ => 2 - x / r) := continuous_const.sub (continuous_id.div_const _)
  exact continuous_const.mul ((((continuous_q5dd.comp h1).mul (hq5_c.comp h2)).sub
    ((continuous_const.mul (hq5d_c.comp h1)).mul (hq5d_c.comp h2))).add
    ((hq5_c.comp h1).mul (continuous_q5dd.comp h2)))

lemma scaledCutoff_one {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    scaledCutoff r x = 1 ∧ scaledCutoff1 r x = 0 ∧ scaledCutoff2 r x = 0 := by
  have hle : -r ≤ x ∧ x ≤ r := abs_le.mp hx
  have hdiv1 : 1 ≤ x / r + 2 := by
    have : -1 ≤ x / r := (le_div_iff₀ hr).mpr (by linarith)
    linarith
  have hdiv2 : 1 ≤ 2 - x / r := by
    have : x / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    linarith
  have h1' : ¬(x / r + 2 ≤ 0) := by linarith
  have h2' : ¬(2 - x / r ≤ 0) := by linarith
  have ha0 : q5 (x / r + 2) = 1 := by simp [q5, hdiv1, h1']
  have ha1 : q5d (x / r + 2) = 0 := by simp [q5d, hdiv1, h1']
  have ha2 : q5dd (x / r + 2) = 0 := by simp [q5dd, hdiv1, h1']
  have hb0 : q5 (2 - x / r) = 1 := by simp [q5, hdiv2, h2']
  have hb1 : q5d (2 - x / r) = 0 := by simp [q5d, hdiv2, h2']
  have hb2 : q5dd (2 - x / r) = 0 := by simp [q5dd, hdiv2, h2']
  simp [scaledCutoff, scaledCutoff1, scaledCutoff2, ha0, ha1, ha2, hb0, hb1, hb2]

lemma scaledCutoff_zero {r x : ℝ} (hr : 0 < r) (hx : 2 * r ≤ |x|) :
    scaledCutoff r x = 0 ∧ scaledCutoff1 r x = 0 ∧ scaledCutoff2 r x = 0 := by
  rcases le_abs.mp hx with hpos | hneg
  · have h2 : 2 - x / r ≤ 0 := by
      have : 2 ≤ x / r := (le_div_iff₀ hr).mpr (by linarith)
      linarith
    have hb0 : q5 (2 - x / r) = 0 := by simp [q5, h2]
    have hb1 : q5d (2 - x / r) = 0 := by simp [q5d, h2]
    have hb2 : q5dd (2 - x / r) = 0 := by simp [q5dd, h2]
    simp [scaledCutoff, scaledCutoff1, scaledCutoff2, hb0, hb1, hb2]
  · have h1 : x / r + 2 ≤ 0 := by
      have : x / r ≤ -2 := (div_le_iff₀ hr).mpr (by linarith)
      linarith
    have ha0 : q5 (x / r + 2) = 0 := by simp [q5, h1]
    have ha1 : q5d (x / r + 2) = 0 := by simp [q5d, h1]
    have ha2 : q5dd (x / r + 2) = 0 := by simp [q5dd, h1]
    simp [scaledCutoff, scaledCutoff1, scaledCutoff2, ha0, ha1, ha2]

lemma scaledCutoff_bounds {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    |scaledCutoff r x| ≤ 1 ∧ |scaledCutoff1 r x| ≤ 60 ∧ |scaledCutoff2 r x| ≤ 2160 := by
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ha := q5_bounds (x / r + 2)
  have hb := q5_bounds (2 - x / r)
  have hinv1 : 1 / r ≤ 1 := by rw [div_le_iff₀ hrp]; linarith
  have hinv2 : 1 / r ^ 2 ≤ 1 := by rw [div_le_iff₀ (sq_pos_of_pos hrp)]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [scaledCutoff]; rw [abs_mul]
    calc |q5 (x / r + 2)| * |q5 (2 - x / r)| ≤ 1 * 1 :=
          mul_le_mul ha.1 hb.1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · dsimp only [scaledCutoff1]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r)]
    have hsub : |q5d (x / r + 2) * q5 (2 - x / r) - q5 (x / r + 2) * q5d (2 - x / r)| ≤ 60 := by
      calc _ ≤ |q5d (x / r + 2) * q5 (2 - x / r)| + |q5 (x / r + 2) * q5d (2 - x / r)| := abs_sub _ _
        _ = |q5d (x / r + 2)| * |q5 (2 - x / r)| + |q5 (x / r + 2)| * |q5d (2 - x / r)| := by
              rw [abs_mul, abs_mul]
        _ ≤ 30 * 1 + 1 * 30 := by
              have h1 := mul_le_mul ha.2.1 hb.1 (abs_nonneg _) (by norm_num)
              have h2 := mul_le_mul ha.1 hb.2.1 (abs_nonneg _) zero_le_one
              linarith
        _ = 60 := by ring
    calc (1 / r) * _ ≤ 1 * 60 := mul_le_mul hinv1 hsub (abs_nonneg _) zero_le_one
      _ = 60 := one_mul _
  · dsimp only [scaledCutoff2]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r ^ 2)]
    have htri : |q5dd (x / r + 2) * q5 (2 - x / r) -
        2 * q5d (x / r + 2) * q5d (2 - x / r) + q5 (x / r + 2) * q5dd (2 - x / r)| ≤ 2160 := by
      have h1 := mul_le_mul ha.2.2 hb.1 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul ha.1 hb.2.2 (abs_nonneg _) zero_le_one
      have h4 : |q5dd (x / r + 2) * q5 (2 - x / r) -
          2 * q5d (x / r + 2) * q5d (2 - x / r)| ≤ 180 + 1800 := by
        calc _ ≤ |q5dd (x / r + 2) * q5 (2 - x / r)| + |2 * q5d (x / r + 2) * q5d (2 - x / r)| := abs_sub _ _
          _ = |q5dd (x / r + 2)| * |q5 (2 - x / r)| + 2 * |q5d (x / r + 2)| * |q5d (2 - x / r)| := by
                rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ 180 * 1 + 2 * (30 * 30) := by linarith
          _ = 180 + 1800 := by ring
      calc _ ≤ |q5dd (x / r + 2) * q5 (2 - x / r) - 2 * q5d (x / r + 2) * q5d (2 - x / r)| +
              |q5 (x / r + 2) * q5dd (2 - x / r)| := abs_add_le _ _
        _ ≤ (180 + 1800) + |q5 (x / r + 2)| * |q5dd (2 - x / r)| := by rw [abs_mul]; linarith
        _ ≤ (180 + 1800) + 1 * 180 := by linarith
        _ = 2160 := by ring
    calc (1 / r ^ 2) * _ ≤ 1 * 2160 := mul_le_mul hinv2 htri (abs_nonneg _) zero_le_one
      _ = 2160 := one_mul _

lemma exists_compact_h2_neg {q β ε : ℝ} (hq : 1 < q)
    (hβ : β ∈ betaStarSet q) (hε : 0 < ε) (hεβ : ε < β) :
    ∃ (T : ℝ) (_ : 0 < T) (u₀ u₁ u₂ : ℝ → ℝ),
      MemLp u₀ 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp u₁ 2 (volume.restrict (Ioc 0 T)) ∧
      MemLp u₂ 2 (volume.restrict (Ioc 0 T)) ∧
      u₀ 0 = 0 ∧ u₀ T = 0 ∧ u₁ 0 = 0 ∧ u₁ T = 0 ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ x in s..t, u₁ x = u₀ t - u₀ s) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ x in s..t, u₂ x = u₁ t - u₁ s) ∧
      0 < ∫ x in (0 : ℝ)..T, (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2) ∧
      (∫ x in (0 : ℝ)..T, (u₂ x ^ 2 - 2 * u₁ x ^ 2)) +
        (β - ε) * (∫ x in (0 : ℝ)..T, (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2)) < 0 := by
  rcases hβ with ⟨hβ_pos, v, v₁, v₂, hv, hv_ne, hJ0⟩
  have hv0_int : Integrable (fun x => v x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.1.aestronglyMeasurable).mp hv.1
  have hv1_int : Integrable (fun x => v₁ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.1.aestronglyMeasurable).mp hv.2.1
  have hv2_int : Integrable (fun x => v₂ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.2.2.1.aestronglyMeasurable).mp hv.2.2.1
  have hpos_int : Integrable (fun x => (max (v x) 0) ^ 2) volume := by
    refine hv0_int.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (-(v x)) 0)]
  have hneg_int : Integrable (fun x => (max (-(v x)) 0) ^ 2) volume := by
    refine hv0_int.mono' (((continuous_neg.max continuous_const).comp_aestronglyMeasurable
      hv.1.aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [max_sq_add_max_neg_sq (v x), sq_nonneg (max (v x) 0)]
  let Dv_fn : ℝ → ℝ := fun x => q * (max (v x) 0) ^ 2 + (max (-(v x)) 0) ^ 2
  have hDv_int : Integrable Dv_fn volume := (hpos_int.const_mul q).add hneg_int
  let Dv : ℝ := ∫ x : ℝ, Dv_fn x
  have hDv_pos : 0 < Dv := by
    have hv_sq_pos : 0 < ∫ x : ℝ, v x ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∫ x : ℝ, v x ^ 2 := integral_nonneg fun x => sq_nonneg (v x)
      rcases hnn.eq_or_lt with h0 | hpos
      · exfalso
        have hae : (fun x : ℝ => v x ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hv0_int).mp h0.symm
        apply hv_ne
        filter_upwards [hae] with x hx
        simpa using sq_eq_zero_iff.mp hx
      · exact hpos
    have hge : ∫ x : ℝ, v x ^ 2 ≤ Dv := by
      apply integral_mono hv0_int hDv_int
      intro x
      dsimp only [Dv_fn]
      have hm := max_sq_add_max_neg_sq (v x)
      have hqmul : (max (v x) 0) ^ 2 ≤ q * (max (v x) 0) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hq.le (sq_nonneg (max (v x) 0))
      linarith
    linarith
  let β₁ : ℝ := β - ε
  have hβ₁_pos : 0 < β₁ := by linarith
  have hJβ₁_neg : J (q * β₁) β₁ v v₁ v₂ < 0 := by
    have hJ_int := integrable_J_integrand (α := q * β) (β := β) hv
    have hdiff : (fun x : ℝ => (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
        q * β₁ * (max (v x) 0) ^ 2 + β₁ * (max (-(v x)) 0) ^ 2) =
        fun x => ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
          q * β * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2) - ε * Dv_fn x := by
      ext x; dsimp [Dv_fn, β₁]; ring
    have heq : J (q * β₁) β₁ v v₁ v₂ = J (q * β) β v v₁ v₂ - ε * Dv := by
      change ∫ x : ℝ, _ = (∫ x : ℝ, _) - ε * Dv
      rw [hdiff, integral_sub hJ_int (hDv_int.const_mul ε), integral_const_mul]
    rw [heq, show J (q * β) β v v₁ v₂ = 0 from hJ0, zero_sub]
    linarith [mul_pos hε hDv_pos]
  -- Scaled `C²` quintic cutoff `ψ_n = scaledCutoff (n + 1)`
  let rOf : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr_ge : ∀ n : ℕ, 1 ≤ rOf n := fun n => by dsimp [rOf]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_pos : ∀ n : ℕ, 0 < rOf n := fun n => lt_of_lt_of_le zero_lt_one (hr_ge n)
  let ψ : ℕ → ℝ → ℝ := fun n => scaledCutoff (rOf n)
  let ψ1 : ℕ → ℝ → ℝ := fun n => scaledCutoff1 (rOf n)
  let ψ2 : ℕ → ℝ → ℝ := fun n => scaledCutoff2 (rOf n)
  have hψ_d : ∀ n x, HasDerivAt (ψ n) (ψ1 n x) x := fun n x => hasDerivAt_scaledCutoff (rOf n) x
  have hψ1_d : ∀ n x, HasDerivAt (ψ1 n) (ψ2 n x) x := fun n x => hasDerivAt_scaledCutoff1 (rOf n) x
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n =>
    continuous_iff_continuousAt.mpr fun x => (hψ_d n x).continuousAt
  have hψ1_cont : ∀ n, Continuous (ψ1 n) := fun n =>
    continuous_iff_continuousAt.mpr fun x => (hψ1_d n x).continuousAt
  have hψ2_cont : ∀ n, Continuous (ψ2 n) := fun n => continuous_scaledCutoff2 (rOf n)
  have hψ_one : ∀ n x, |x| ≤ rOf n → ψ n x = 1 ∧ ψ1 n x = 0 ∧ ψ2 n x = 0 :=
    fun n _ hx => scaledCutoff_one (hr_pos n) hx
  have hψ_zero : ∀ n x, 2 * rOf n ≤ |x| → ψ n x = 0 ∧ ψ1 n x = 0 ∧ ψ2 n x = 0 :=
    fun n _ hx => scaledCutoff_zero (hr_pos n) hx
  have hψ_bd : ∀ n x, |ψ n x| ≤ 1 ∧ |ψ1 n x| ≤ 60 ∧ |ψ2 n x| ≤ 2160 :=
    fun n x => scaledCutoff_bounds (hr_ge n) x
  -- Truncated functions `w_n, w1_n, w2_n`
  let wn : ℕ → ℝ → ℝ := fun n x => ψ n x * v x
  let w1n : ℕ → ℝ → ℝ := fun n x => ψ1 n x * v x + ψ n x * v₁ x
  let w2n : ℕ → ℝ → ℝ := fun n x => ψ2 n x * v x + 2 * ψ1 n x * v₁ x + ψ n x * v₂ x
  let Fn : ℕ → ℝ → ℝ := fun n x =>
    (w2n n x) ^ 2 - 2 * (w1n n x) ^ 2 +
      q * β₁ * (max (wn n x) 0) ^ 2 + β₁ * (max (-(wn n x)) 0) ^ 2
  let Qn : ℕ → ℝ → ℝ := fun n x =>
    q * (max (wn n x) 0) ^ 2 + (max (-(wn n x)) 0) ^ 2
  let F0 : ℝ → ℝ := fun x =>
    (v₂ x) ^ 2 - 2 * (v₁ x) ^ 2 +
      q * β₁ * (max (v x) 0) ^ 2 + β₁ * (max (-(v x)) 0) ^ 2
  -- Dominating function `Cdom * (v^2 + v₁^2 + v₂^2)`
  let Cdom : ℝ := 3 * 2160 ^ 2 + 3 * 120 ^ 2 + 3 + 4 * 60 ^ 2 + 4 + (q + 1) * β₁ + q + 1
  let dom : ℝ → ℝ := fun x => Cdom * (v x ^ 2 + v₁ x ^ 2 + v₂ x ^ 2)
  have hdom_int : Integrable dom volume :=
    ((hv0_int.add hv1_int).add hv2_int).const_mul Cdom
  have hFn_meas : ∀ n, AEStronglyMeasurable (Fn n) volume := fun n => by
    have hwm : AEStronglyMeasurable (wn n) volume :=
      (hψ_cont n).aestronglyMeasurable.mul hv.1.aestronglyMeasurable
    have hw1m : AEStronglyMeasurable (w1n n) volume :=
      ((hψ1_cont n).aestronglyMeasurable.mul hv.1.aestronglyMeasurable).add
        ((hψ_cont n).aestronglyMeasurable.mul hv.2.1.aestronglyMeasurable)
    have hw2m : AEStronglyMeasurable (w2n n) volume :=
      (((hψ2_cont n).aestronglyMeasurable.mul hv.1.aestronglyMeasurable).add
        ((continuous_const.mul (hψ1_cont n)).aestronglyMeasurable.mul hv.2.1.aestronglyMeasurable)).add
        ((hψ_cont n).aestronglyMeasurable.mul hv.2.2.1.aestronglyMeasurable)
    exact (((hw2m.pow 2).sub ((hw1m.pow 2).const_mul 2)).add
      (((continuous_id.max continuous_const).comp_aestronglyMeasurable hwm |>.pow 2).const_mul _)).add
      (((continuous_neg.max continuous_const).comp_aestronglyMeasurable hwm |>.pow 2).const_mul _)
  have hQn_meas : ∀ n, AEStronglyMeasurable (Qn n) volume := fun n => by
    have hwm : AEStronglyMeasurable (wn n) volume :=
      (hψ_cont n).aestronglyMeasurable.mul hv.1.aestronglyMeasurable
    exact (((continuous_id.max continuous_const).comp_aestronglyMeasurable hwm |>.pow 2).const_mul q).add
      ((continuous_neg.max continuous_const).comp_aestronglyMeasurable hwm |>.pow 2)
  have hbounds_sq : ∀ n x,
      wn n x ^ 2 ≤ v x ^ 2 ∧
      w1n n x ^ 2 ≤ 2 * 60 ^ 2 * v x ^ 2 + 2 * v₁ x ^ 2 ∧
      w2n n x ^ 2 ≤ 3 * 2160 ^ 2 * v x ^ 2 + 3 * 120 ^ 2 * v₁ x ^ 2 + 3 * v₂ x ^ 2 := by
    intro n x
    have hb := hψ_bd n x
    have h0 : ψ n x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb.1 2).trans (by norm_num)
    have h1 : ψ1 n x ^ 2 ≤ 60 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb.2.1 2
    have h2 : ψ2 n x ^ 2 ≤ 2160 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb.2.2 2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [wn]; rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right h0 (sq_nonneg (v x))
    · dsimp only [w1n]
      have hcs : (ψ1 n x * v x + ψ n x * v₁ x) ^ 2 ≤
          2 * (ψ1 n x * v x) ^ 2 + 2 * (ψ n x * v₁ x) ^ 2 := by
        linarith [sq_nonneg (ψ1 n x * v x - ψ n x * v₁ x)]
      have he1 : (ψ1 n x * v x) ^ 2 ≤ 60 ^ 2 * v x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg (v x))
      have he2 : (ψ n x * v₁ x) ^ 2 ≤ v₁ x ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right h0 (sq_nonneg (v₁ x))
      linarith
    · dsimp only [w2n]
      have hcs : (ψ2 n x * v x + 2 * ψ1 n x * v₁ x + ψ n x * v₂ x) ^ 2 ≤
          3 * (ψ2 n x * v x) ^ 2 + 3 * (2 * ψ1 n x * v₁ x) ^ 2 + 3 * (ψ n x * v₂ x) ^ 2 := by
        linarith [sq_nonneg (ψ2 n x * v x - 2 * ψ1 n x * v₁ x),
          sq_nonneg (ψ2 n x * v x - ψ n x * v₂ x),
          sq_nonneg (2 * ψ1 n x * v₁ x - ψ n x * v₂ x)]
      have he1 : (ψ2 n x * v x) ^ 2 ≤ 2160 ^ 2 * v x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg (v x))
      have he2 : (2 * ψ1 n x * v₁ x) ^ 2 ≤ 120 ^ 2 * v₁ x ^ 2 := by
        rw [show (2 * ψ1 n x * v₁ x) ^ 2 = 4 * (ψ1 n x ^ 2 * v₁ x ^ 2) by ring,
          show (120 : ℝ) ^ 2 * v₁ x ^ 2 = 4 * (60 ^ 2 * v₁ x ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg (v₁ x))) (by norm_num)
      have he3 : (ψ n x * v₂ x) ^ 2 ≤ v₂ x ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right h0 (sq_nonneg (v₂ x))
      linarith
  have hFn_dom : ∀ n, ∀ᵐ x ∂volume, ‖Fn n x‖ ≤ dom x := fun n => ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    have hs := hbounds_sq n x
    have hmp : (max (wn n x) 0) ^ 2 ≤ v x ^ 2 := by
      linarith [max_sq_add_max_neg_sq (wn n x), sq_nonneg (max (-(wn n x)) 0), hs.1]
    have hmn : (max (-(wn n x)) 0) ^ 2 ≤ v x ^ 2 := by
      linarith [max_sq_add_max_neg_sq (wn n x), sq_nonneg (max (wn n x) 0), hs.1]
    have hqβ : 0 ≤ q * β₁ := by positivity
    have hterm_p : q * β₁ * (max (wn n x) 0) ^ 2 ≤ q * β₁ * v x ^ 2 :=
      mul_le_mul_of_nonneg_left hmp hqβ
    have hterm_n : β₁ * (max (-(wn n x)) 0) ^ 2 ≤ β₁ * v x ^ 2 :=
      mul_le_mul_of_nonneg_left hmn hβ₁_pos.le
    have hpos_sum : (w2n n x) ^ 2 + 2 * (w1n n x) ^ 2 +
        q * β₁ * (max (wn n x) 0) ^ 2 + β₁ * (max (-(wn n x)) 0) ^ 2 ≤ dom x := by
      have hC0 : 3 * 2160 ^ 2 + 4 * 60 ^ 2 + q * β₁ + β₁ ≤ Cdom := by dsimp [Cdom]; linarith
      have hC1 : 3 * 120 ^ 2 + 4 ≤ Cdom := by dsimp [Cdom]; linarith [hqβ, hβ₁_pos, hq]
      have hC2 : 3 ≤ Cdom := by dsimp [Cdom]; linarith [hqβ, hβ₁_pos, hq]
      have hm0 := mul_le_mul_of_nonneg_right hC0 (sq_nonneg (v x))
      have hm1 := mul_le_mul_of_nonneg_right hC1 (sq_nonneg (v₁ x))
      have hm2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg (v₂ x))
      dsimp only [dom]
      linarith [hs.2.1, hs.2.2, hterm_p, hterm_n]
    rw [abs_le]
    dsimp only [Fn]
    constructor <;>
      linarith [sq_nonneg (w2n n x), sq_nonneg (w1n n x),
        mul_nonneg hqβ (sq_nonneg (max (wn n x) 0)),
        mul_nonneg hβ₁_pos.le (sq_nonneg (max (-(wn n x)) 0))]
  have hQn_dom : ∀ n, ∀ᵐ x ∂volume, ‖Qn n x‖ ≤ dom x := fun n => ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (by dsimp [Qn]; positivity)]
    have hs := hbounds_sq n x
    have hmp : (max (wn n x) 0) ^ 2 ≤ v x ^ 2 := by
      linarith [max_sq_add_max_neg_sq (wn n x), sq_nonneg (max (-(wn n x)) 0), hs.1]
    have hmn : (max (-(wn n x)) 0) ^ 2 ≤ v x ^ 2 := by
      linarith [max_sq_add_max_neg_sq (wn n x), sq_nonneg (max (wn n x) 0), hs.1]
    have htp : q * (max (wn n x) 0) ^ 2 ≤ q * v x ^ 2 :=
      mul_le_mul_of_nonneg_left hmp (by linarith)
    have hC0 : q + 1 ≤ Cdom := by dsimp [Cdom]; nlinarith [hq, hβ₁_pos]
    have hCnn : 0 ≤ Cdom := by linarith
    have hm0 := mul_le_mul_of_nonneg_right hC0 (sq_nonneg (v x))
    dsimp only [Qn, dom]
    linarith [mul_nonneg hCnn (sq_nonneg (v₁ x)), mul_nonneg hCnn (sq_nonneg (v₂ x))]
  have hFn_lim : ∀ᵐ x ∂volume, Tendsto (fun n => Fn n x) atTop (𝓝 (F0 x)) := ae_of_all _ fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ⌈|x|⌉₊] with n hn
    have hx : |x| ≤ rOf n := by
      have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|x|⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [rOf]; linarith
    have h1 := hψ_one n x hx
    simp [Fn, F0, wn, w1n, w2n, h1.1, h1.2.1, h1.2.2]
  have hQn_lim : ∀ᵐ x ∂volume, Tendsto (fun n => Qn n x) atTop (𝓝 (Dv_fn x)) := ae_of_all _ fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ⌈|x|⌉₊] with n hn
    have hx : |x| ≤ rOf n := by
      have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|x|⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [rOf]; linarith
    have h1 := hψ_one n x hx
    simp [Qn, Dv_fn, wn, h1.1]
  have hF_tend := tendsto_integral_of_dominated_convergence dom hFn_meas hdom_int hFn_dom hFn_lim
  have hQ_tend := tendsto_integral_of_dominated_convergence dom hQn_meas hdom_int hQn_dom hQn_lim
  have hevF : ∀ᶠ n in atTop, ∫ x : ℝ, Fn n x < 0 := hF_tend.eventually (Iio_mem_nhds hJβ₁_neg)
  have hevQ : ∀ᶠ n in atTop, 0 < ∫ x : ℝ, Qn n x := hQ_tend.eventually (Ioi_mem_nhds hDv_pos)
  rcases (hevF.and hevQ).exists with ⟨n, hFn_neg, hQn_pos⟩
  -- Shift `wn n, w1n n, w2n n` from `[-2r, 2r]` to `[0, 4r]`
  let r : ℝ := rOf n
  have hr : 0 < r := hr_pos n
  let T : ℝ := 4 * r
  have hT : 0 < T := by positivity
  let u₀ : ℝ → ℝ := fun x => wn n (x - 2 * r)
  let u₁ : ℝ → ℝ := fun x => w1n n (x - 2 * r)
  let u₂ : ℝ → ℝ := fun x => w2n n (x - 2 * r)
  -- `u₀, u₁, u₂` vanish outside `[0, T]` and satisfy `u₀ 0 = u₀ T = u₁ 0 = u₁ T = 0`
  have hu_zero : ∀ x : ℝ, x ≤ 0 ∨ T ≤ x → u₀ x = 0 ∧ u₁ x = 0 ∧ u₂ x = 0 := by
    intro x hx
    have habs : 2 * r ≤ |x - 2 * r| := by
      rcases hx with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by dsimp [T] at hge; linarith)]; dsimp [T] at hge; linarith
    have hz := hψ_zero n (x - 2 * r) habs
    simp [u₀, u₁, u₂, wn, w1n, w2n, hz.1, hz.2.1, hz.2.2]
  have hu0_0 : u₀ 0 = 0 := (hu_zero 0 (Or.inl le_rfl)).1
  have hu0_T : u₀ T = 0 := (hu_zero T (Or.inr le_rfl)).1
  have hu1_0 : u₁ 0 = 0 := (hu_zero 0 (Or.inl le_rfl)).2.1
  have hu1_T : u₁ T = 0 := (hu_zero T (Or.inr le_rfl)).2.1
  -- FTC for `u₀, u₁` and `u₁, u₂` on `[0, T]` via `ibp_of_ftc_both`
  have hshift_ftc : ∀ (f f₁ : ℝ → ℝ),
      IntegrableOn f₁ (Ioc (-2 * r) (2 * r)) volume →
      (∀ a b, ∫ x in a..b, f₁ x = f b - f a) →
      ∀ (g g₁ : ℝ → ℝ), (∀ x, HasDerivAt g (g₁ x) x) → Continuous g₁ →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ x in s..t, (g₁ (x - 2 * r) * f (x - 2 * r) + g (x - 2 * r) * f₁ (x - 2 * r)) =
          g (t - 2 * r) * f (t - 2 * r) - g (s - 2 * r) * f (s - 2 * r) := by
    intro f f₁ hf₁_int hftc_f g g₁ hgd hg1c s t hs hst ht
    have hch := intervalIntegral.integral_comp_sub_right
      (fun y => g y * f₁ y + g₁ y * f y) (2 * r) (a := s) (b := t)
    have hcomm : (fun x => g₁ (x - 2 * r) * f (x - 2 * r) + g (x - 2 * r) * f₁ (x - 2 * r)) =
        fun x => g (x - 2 * r) * f₁ (x - 2 * r) + g₁ (x - 2 * r) * f (x - 2 * r) := by
      ext x; ring
    rw [hcomm, hch]
    have hsub_ioc : Ioc (s - 2 * r) (t - 2 * r) ⊆ Ioc (-2 * r) (2 * r) := by
      intro y hy; exact ⟨by linarith [hy.1], by dsimp [T] at ht; linarith [hy.2]⟩
    have hibp := ibp_of_ftc_both (a := s - 2 * r) (b := t - 2 * r) (by linarith)
      (hg1c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hf₁_int.mono_set hsub_ioc)
      (fun a b _ _ _ => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hgd x) (hg1c.intervalIntegrable _ _))
      (fun a b _ _ _ => hftc_f a b)
    simpa [smul_eq_mul] using hibp
  have hv0_ioc : IntegrableOn v (Ioc (-2 * r) (2 * r)) volume :=
    (hv.1.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hv1_ioc : IntegrableOn v₁ (Ioc (-2 * r) (2 * r)) volume :=
    (hv.2.1.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hv2_ioc : IntegrableOn v₂ (Ioc (-2 * r) (2 * r)) volume :=
    (hv.2.2.1.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hu0_ftc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ x in s..t, u₁ x = u₀ t - u₀ s :=
    hshift_ftc v v₁ hv1_ioc hv.2.2.2.1 (ψ n) (ψ1 n) (hψ_d n) (hψ1_cont n)
  have hu1_ftc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ x in s..t, u₂ x = u₁ t - u₁ s := by
    intro s t hs hst ht
    have hA := hshift_ftc v v₁ hv1_ioc hv.2.2.2.1 (ψ1 n) (ψ2 n) (hψ1_d n) (hψ2_cont n) s t hs hst ht
    have hB := hshift_ftc v₁ v₂ hv2_ioc hv.2.2.2.2 (ψ n) (ψ1 n) (hψ_d n) (hψ1_cont n) s t hs hst ht
    have hcont_v : ContinuousOn v (Icc (-2 * r) (2 * r)) := by
      have hprim : ContinuousOn (fun x => ∫ y in (-2 * r)..x, v₁ y) (Icc (-2 * r) (2 * r)) :=
        (intervalIntegral.continuousOn_primitive_interval (a := -2 * r) (b := 2 * r) (by
          rw [uIcc_of_le (by linarith)]; exact hv1_ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
          (by rw [uIcc_of_le (by linarith)])
      exact (continuousOn_const.add hprim).congr fun x _ => by
        change v x = v (-2 * r) + ∫ y in (-2 * r)..x, v₁ y
        rw [hv.2.2.2.1 (-2 * r) x]; ring
    have hcont_v1 : ContinuousOn v₁ (Icc (-2 * r) (2 * r)) := by
      have hprim : ContinuousOn (fun x => ∫ y in (-2 * r)..x, v₂ y) (Icc (-2 * r) (2 * r)) :=
        (intervalIntegral.continuousOn_primitive_interval (a := -2 * r) (b := 2 * r) (by
          rw [uIcc_of_le (by linarith)]; exact hv2_ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
          (by rw [uIcc_of_le (by linarith)])
      exact (continuousOn_const.add hprim).congr fun x _ => by
        change v₁ x = v₁ (-2 * r) + ∫ y in (-2 * r)..x, v₂ y
        rw [hv.2.2.2.2 (-2 * r) x]; ring
    have hsub_icc : Icc (s - 2 * r) (t - 2 * r) ⊆ Icc (-2 * r) (2 * r) := fun y hy =>
      ⟨by linarith [hy.1], by dsimp [T] at ht; linarith [hy.2]⟩
    have hintA : IntervalIntegrable
        (fun x => ψ2 n (x - 2 * r) * v (x - 2 * r) + ψ1 n (x - 2 * r) * v₁ (x - 2 * r)) volume s t := by
      have hcomp_v : ContinuousOn (fun x => v (x - 2 * r)) (Icc s t) :=
        hcont_v.comp (continuous_id.sub continuous_const).continuousOn fun x hx =>
          hsub_icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcomp_v1 : ContinuousOn (fun x => v₁ (x - 2 * r)) (Icc s t) :=
        hcont_v1.comp (continuous_id.sub continuous_const).continuousOn fun x hx =>
          hsub_icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ((((hψ2_cont n).comp (continuous_id.sub continuous_const)).continuousOn.mul hcomp_v).add
        (((hψ1_cont n).comp (continuous_id.sub continuous_const)).continuousOn.mul
          hcomp_v1)).intervalIntegrable_of_Icc hst
    have hintB : IntervalIntegrable
        (fun x => ψ1 n (x - 2 * r) * v₁ (x - 2 * r) + ψ n (x - 2 * r) * v₂ (x - 2 * r)) volume s t := by
      have hcomp_v1 : ContinuousOn (fun x => v₁ (x - 2 * r)) (Icc s t) :=
        hcont_v1.comp (continuous_id.sub continuous_const).continuousOn fun x hx =>
          hsub_icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 : IntervalIntegrable (fun x => ψ1 n (x - 2 * r) * v₁ (x - 2 * r)) volume s t :=
        (((hψ1_cont n).comp (continuous_id.sub continuous_const)).continuousOn.mul
          hcomp_v1).intervalIntegrable_of_Icc hst
      have h2 : IntervalIntegrable (fun x => ψ n (x - 2 * r) * v₂ (x - 2 * r)) volume s t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
        have hv2_sh : IntegrableOn (fun x => v₂ (x - 2 * r)) (Ioc s t) volume := by
          have hsub_set : Ioc s t ⊆ Ioc 0 T := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hmp := measurePreserving_sub_right volume (2 * r)
          have hfull : IntegrableOn (fun x => v₂ (x - 2 * r)) (Ioc 0 T) volume :=
            ((hv.2.2.1.comp_measurePreserving hmp).mono_measure Measure.restrict_le_self).integrable one_le_two
          exact hfull.mono_set hsub_set
        refine hv2_sh.norm.mono' (((hψ_cont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
          hv2_sh.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |ψ n (x - 2 * r)| * |v₂ (x - 2 * r)| ≤ 1 * |v₂ (x - 2 * r)| :=
              mul_le_mul_of_nonneg_right (hψ_bd n (x - 2 * r)).1 (abs_nonneg _)
          _ = |v₂ (x - 2 * r)| := one_mul _
      exact h1.add h2
    have hsum_fn : u₂ = fun x =>
        (ψ2 n (x - 2 * r) * v (x - 2 * r) + ψ1 n (x - 2 * r) * v₁ (x - 2 * r)) +
        (ψ1 n (x - 2 * r) * v₁ (x - 2 * r) + ψ n (x - 2 * r) * v₂ (x - 2 * r)) := by
      ext x; dsimp only [u₂, w2n]; ring
    rw [hsum_fn, intervalIntegral.integral_add hintA hintB, hA, hB]
    dsimp only [u₁, w1n]; ring
  -- L² membership of `u₀, u₁, u₂` on `Ioc 0 T`
  have hmp := measurePreserving_sub_right volume (2 * r)
  have hv0_sh_m : AEStronglyMeasurable (fun x => v (x - 2 * r)) volume :=
    hv.1.aestronglyMeasurable.comp_measurePreserving hmp
  have hv1_sh_m : AEStronglyMeasurable (fun x => v₁ (x - 2 * r)) volume :=
    hv.2.1.aestronglyMeasurable.comp_measurePreserving hmp
  have hv2_sh_m : AEStronglyMeasurable (fun x => v₂ (x - 2 * r)) volume :=
    hv.2.2.1.aestronglyMeasurable.comp_measurePreserving hmp
  have hψ0_sh_m : AEStronglyMeasurable (fun x => ψ n (x - 2 * r)) volume :=
    ((hψ_cont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hψ1_sh_m : AEStronglyMeasurable (fun x => ψ1 n (x - 2 * r)) volume :=
    ((hψ1_cont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hψ2_sh_m : AEStronglyMeasurable (fun x => ψ2 n (x - 2 * r)) volume :=
    ((hψ2_cont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hu0_L2 : MemLp u₀ 2 (volume.restrict (Ioc 0 T)) := by
    have hreal : MemLp u₀ 2 volume := by
      have hm : AEStronglyMeasurable u₀ volume := hψ0_sh_m.mul hv0_sh_m
      rw [memLp_two_iff_integrable_sq hm]
      refine (hv0_int.comp_sub_right (2 * r)).mono' (hm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hbounds_sq n (x - 2 * r)).1
    exact hreal.mono_measure Measure.restrict_le_self
  have hu1_L2 : MemLp u₁ 2 (volume.restrict (Ioc 0 T)) := by
    have hreal : MemLp u₁ 2 volume := by
      have hm : AEStronglyMeasurable u₁ volume := (hψ1_sh_m.mul hv0_sh_m).add (hψ0_sh_m.mul hv1_sh_m)
      rw [memLp_two_iff_integrable_sq hm]
      refine (((hv0_int.const_mul (2 * 60 ^ 2)).add (hv1_int.const_mul 2)).comp_sub_right (2 * r)).mono'
        (hm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hbounds_sq n (x - 2 * r)).2.1
    exact hreal.mono_measure Measure.restrict_le_self
  have hu2_L2 : MemLp u₂ 2 (volume.restrict (Ioc 0 T)) := by
    have hreal : MemLp u₂ 2 volume := by
      have hm : AEStronglyMeasurable u₂ volume :=
        ((hψ2_sh_m.mul hv0_sh_m).add ((hψ1_sh_m.const_mul 2).mul hv1_sh_m)).add (hψ0_sh_m.mul hv2_sh_m)
      rw [memLp_two_iff_integrable_sq hm]
      refine ((((hv0_int.const_mul (3 * 2160 ^ 2)).add (hv1_int.const_mul (3 * 120 ^ 2))).add
        (hv2_int.const_mul 3)).comp_sub_right (2 * r)).mono' (hm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hbounds_sq n (x - 2 * r)).2.2
    exact hreal.mono_measure Measure.restrict_le_self
  have hu1_ioc : IntegrableOn u₁ (Ioc 0 T) volume := hu1_L2.integrable one_le_two
  have hu0_cont : ContinuousOn u₀ (Icc 0 T) := by
    have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, u₁ y) (Icc 0 T) :=
      (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (by
        rw [uIcc_of_le hT.le]; exact hu1_ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
        (by rw [uIcc_of_le hT.le])
    exact (continuousOn_const.add hprim).congr fun x hx => by
      change u₀ x = u₀ 0 + ∫ y in (0 : ℝ)..x, u₁ y
      rw [hu0_ftc 0 x le_rfl hx.1 hx.2]; ring
  have hQ_eq : ∫ x in (0 : ℝ)..T, (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2) =
      ∫ x : ℝ, Qn n x := by
    have hsh : ∫ x : ℝ, Qn n x = ∫ x : ℝ, Qn n (x - 2 * r) :=
      (integral_sub_right_eq_self (Qn n) (2 * r)).symm
    rw [hsh]
    have hind : (fun x : ℝ => Qn n (x - 2 * r)) =
        (Ioc 0 T).indicator (fun x => q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2) := by
      ext x
      by_cases hx : x ∈ Ioc 0 T
      · simp [hx, Qn, u₀]
      · have hx' := hx
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
        have hz : u₀ x = 0 := by
          rcases hx' with hle | hgt
          · exact (hu_zero x (Or.inl hle)).1
          · exact (hu_zero x (Or.inr hgt.le)).1
        simp [Qn, Set.indicator_of_notMem hx, show wn n (x - 2 * r) = 0 from hz]
    conv_rhs => rw [hind]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hT.le]
  have hsum_eq : (∫ x in (0 : ℝ)..T, (u₂ x ^ 2 - 2 * u₁ x ^ 2)) +
      β₁ * (∫ x in (0 : ℝ)..T, (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2)) =
      ∫ x : ℝ, Fn n x := by
    have hshF : ∫ x : ℝ, Fn n x = ∫ x : ℝ, Fn n (x - 2 * r) :=
      (integral_sub_right_eq_self (Fn n) (2 * r)).symm
    rw [hshF]
    have hindF : (fun x : ℝ => Fn n (x - 2 * r)) =
        (Ioc 0 T).indicator (fun x => (u₂ x ^ 2 - 2 * u₁ x ^ 2) +
          β₁ * (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2)) := by
      ext x
      by_cases hx : x ∈ Ioc 0 T
      · simp only [Set.indicator_of_mem hx, Fn, u₀, u₁, u₂]; ring
      · have hx' := hx
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
        have hz := hu_zero x (by rcases hx' with hle | hgt; exact Or.inl hle; exact Or.inr hgt.le)
        simp [Fn, Set.indicator_of_notMem hx,
          show wn n (x - 2 * r) = 0 from hz.1,
          show w1n n (x - 2 * r) = 0 from hz.2.1,
          show w2n n (x - 2 * r) = 0 from hz.2.2]
    rw [hindF, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have hE_int : IntervalIntegrable (fun x => u₂ x ^ 2 - 2 * u₁ x ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have h1 := (memLp_two_iff_integrable_sq hu1_L2.aestronglyMeasurable).mp hu1_L2
      have h2 := (memLp_two_iff_integrable_sq hu2_L2.aestronglyMeasurable).mp hu2_L2
      exact h2.sub (h1.const_mul 2)
    have hQ_int : IntervalIntegrable (fun x => q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2) volume 0 T := by
      have hp : ContinuousOn (fun x => max (u₀ x) 0) (Icc 0 T) :=
        (continuous_id.max continuous_const).comp_continuousOn hu0_cont
      have hn : ContinuousOn (fun x => max (-(u₀ x)) 0) (Icc 0 T) :=
        (continuous_neg.max continuous_const).comp_continuousOn hu0_cont
      exact ((continuousOn_const.mul (hp.pow 2)).add (hn.pow 2)).intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_add hE_int (hQ_int.const_mul β₁), intervalIntegral.integral_const_mul]
  exact ⟨T, hT, u₀, u₁, u₂, hu0_L2, hu1_L2, hu2_L2, hu0_0, hu0_T, hu1_0, hu1_T,
    hu0_ftc, hu1_ftc, hQ_eq.symm ▸ hQn_pos, hsum_eq.symm ▸ hFn_neg⟩

lemma exists_adm_neg_of_betaStarSet {q β ε : ℝ} (hq : 1 < q)
    (hβ : β ∈ betaStarSet q) (hε : 0 < ε) (hεβ : ε < β) :
    ∃ (T : ℝ) (_ : 0 < T) (c : ℤ → ℂ),
      IsAdm T c ∧ 0 < quadQ T q c ∧ energyE T c + (β - ε) * quadQ T q c < 0 := by
  rcases exists_compact_h2_neg hq hβ hε hεβ with
    ⟨T, hT, u₀, u₁, u₂, hu0_R, hu1_R, hu2_R, hu0_0, hu0_T, hu1_0, hu1_T,
      hu0_ftc, hu1_ftc, hQ_pos, hsum_neg⟩
  have hu0_L2 : MemLp (fun x : ℝ => (u₀ x : ℂ)) 2 (volume.restrict (Ioc 0 T)) :=
    Complex.ofRealCLM.comp_memLp' hu0_R
  have hu1_L2 : MemLp (fun x : ℝ => (u₁ x : ℂ)) 2 (volume.restrict (Ioc 0 T)) :=
    Complex.ofRealCLM.comp_memLp' hu1_R
  have hu2_L2 : MemLp (fun x : ℝ => (u₂ x : ℂ)) 2 (volume.restrict (Ioc 0 T)) :=
    Complex.ofRealCLM.comp_memLp' hu2_R
  let c : ℤ → ℂ := fun k => fourierCoeffOn hT (fun x => (u₀ x : ℂ)) k
  have hc_herm : ∀ k : ℤ, c (-k) = star (c k) := by
    intro k
    dsimp only [c]
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero, neg_neg]
    rw [Complex.star_def, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    have hconj_int : (starRingEnd ℂ) (∫ x in Ioc 0 T, fourier (-k) (x : AddCircle T) • (u₀ x : ℂ)) =
        ∫ x in Ioc 0 T, (starRingEnd ℂ) (fourier (-k) (x : AddCircle T) • (u₀ x : ℂ)) :=
      (Complex.conjCLE.integral_comp_comm
        (fun x : ℝ => fourier (-k) (x : AddCircle T) • (u₀ x : ℂ))).symm
    rw [hconj_int]
    congr 1; ext x
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg]
  have hfc_deriv : ∀ (f f₁ : ℝ → ℝ),
      IntegrableOn f₁ (Ioc 0 T) volume →
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ x in s..t, f₁ x = f t - f s) →
      f 0 = 0 → f T = 0 → ∀ k : ℤ,
      fourierCoeffOn hT (fun x => (f₁ x : ℂ)) k =
        (Complex.I * (freq T k : ℂ)) * fourierCoeffOn hT (fun x => (f x : ℂ)) k := by
    intro f f₁ hf₁_ioc hftc hf0 hfT k
    let e : ℝ → ℂ := fun x => fourier (-k) (x : AddCircle T)
    let e₁ : ℝ → ℂ := fun x => -(Complex.I * (freq T k : ℂ)) * e x
    have he_d : ∀ x : ℝ, HasDerivAt e (e₁ x) x := fun x => by
      have hd := hasDerivAt_fourier_neg T k x
      exact hd.congr_deriv (by dsimp only [e₁, e, freq]; push_cast; ring)
    have he1_cont : Continuous e₁ :=
      continuous_const.mul ((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T))
    have hibp := ibp_of_ftc_both (a := 0) (b := T) hT.le hf₁_ioc
      (he1_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hftc
      (fun s t _ _ _ => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => he_d x) (he1_cont.intervalIntegrable _ _))
    rw [hf0, hfT, zero_smul, zero_smul, sub_self] at hibp
    have hf_cont : ContinuousOn f (Icc 0 T) := by
      have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, f₁ y) (Icc 0 T) :=
        (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (by
          rw [uIcc_of_le hT.le]; exact hf₁_ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
          (by rw [uIcc_of_le hT.le])
      exact (continuousOn_const.add hprim).congr fun x hx => by
        change f x = f 0 + ∫ y in (0 : ℝ)..x, f₁ y
        rw [hftc 0 x le_rfl hx.1 hx.2]; ring
    have hint1 : IntervalIntegrable (fun x => f x • e₁ x) volume 0 T :=
      (hf_cont.smul he1_cont.continuousOn).intervalIntegrable_of_Icc hT.le
    have hint2 : IntervalIntegrable (fun x => f₁ x • e x) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have he_c : Continuous e := (map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)
      refine hf₁_ioc.norm.mono' (hf₁_ioc.aestronglyMeasurable.smul he_c.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖e x‖ = 1 := by
        dsimp only [e]; rw [fourier_coe_apply]
        have harg : (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑T : ℂ) =
            (((2 * Real.pi * ((-k : ℤ) : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
    rw [intervalIntegral.integral_add hint1 hint2] at hibp
    have hterm1 : ∫ x in (0 : ℝ)..T, f x • e₁ x =
        -(Complex.I * (freq T k : ℂ)) * ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (f x : ℂ) := by
      have heq : (fun x : ℝ => f x • e₁ x) =
          fun x : ℝ => (-(Complex.I * (freq T k : ℂ))) * (fourier (-k) (x : AddCircle T) • (f x : ℂ)) := by
        ext x; dsimp only [e₁, e]; rw [Complex.real_smul, smul_eq_mul]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have hterm2 : ∫ x in (0 : ℝ)..T, f₁ x • e x =
        ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (f₁ x : ℂ) := by
      congr 1; ext x; dsimp only [e]; rw [Complex.real_smul, smul_eq_mul]; ring
    rw [hterm1, hterm2] at hibp
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero,
      Complex.real_smul, Complex.real_smul]
    have hmain : ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (f₁ x : ℂ) =
        (Complex.I * (freq T k : ℂ)) * ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (f x : ℂ) := by
      linear_combination hibp
    rw [hmain]; ring
  have hu1_ioc : IntegrableOn u₁ (Ioc 0 T) volume := hu1_R.integrable one_le_two
  have hu2_ioc : IntegrableOn u₂ (Ioc 0 T) volume := hu2_R.integrable one_le_two
  have hc1 : ∀ k : ℤ, fourierCoeffOn hT (fun x => (u₁ x : ℂ)) k = (Complex.I * (freq T k : ℂ)) * c k :=
    hfc_deriv u₀ u₁ hu1_ioc hu0_ftc hu0_0 hu0_T
  have hc2 : ∀ k : ℤ, fourierCoeffOn hT (fun x => (u₂ x : ℂ)) k = -((freq T k : ℂ) ^ 2) * c k := by
    intro k
    rw [hfc_deriv u₁ u₂ hu2_ioc hu1_ftc hu1_0 hu1_T k, hc1 k]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (freq T k : ℂ) ^ 2 * c k * hI2
  have hp0 := hasSum_sq_fourierCoeffOn hT hu0_L2
  have hp1 := hasSum_sq_fourierCoeffOn hT hu1_L2
  have hp2 := hasSum_sq_fourierCoeffOn hT hu2_L2
  have hnorm1 : (fun k : ℤ => ‖fourierCoeffOn hT (fun x => (u₁ x : ℂ)) k‖ ^ 2) =
      fun k => freq T k ^ 2 * ‖c k‖ ^ 2 := by
    ext k; rw [hc1 k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm2 : (fun k : ℤ => ‖fourierCoeffOn hT (fun x => (u₂ x : ℂ)) k‖ ^ 2) =
      fun k => freq T k ^ 4 * ‖c k‖ ^ 2 := by
    ext k; rw [hc2 k, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, (by decide : Even 4).pow_abs]
  rw [hnorm1] at hp1
  rw [hnorm2] at hp2
  have hc_adm : IsAdm T c := by
    refine ⟨hc_herm, ?_⟩
    have heq : (fun k : ℤ => (1 + freq T k ^ 4) * ‖c k‖ ^ 2) =
        fun k => ‖c k‖ ^ 2 + freq T k ^ 4 * ‖c k‖ ^ 2 := by ext k; ring
    rw [heq]
    exact hp0.summable.add hp2.summable
  have hu0_cont : ContinuousOn u₀ (Icc 0 T) := by
    have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, u₁ y) (Icc 0 T) :=
      (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (by
        rw [uIcc_of_le hT.le]; exact hu1_ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono
        (by rw [uIcc_of_le hT.le])
    exact (continuousOn_const.add hprim).congr fun x hx => by
      change u₀ x = u₀ 0 + ∫ y in (0 : ℝ)..x, u₁ y
      rw [hu0_ftc 0 x le_rfl hx.1 hx.2]; ring
  have : Fact (0 < T) := ⟨hT⟩
  let fC : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T 0 (fun x => (u₀ x : ℂ)),
     AddCircle.liftIco_zero_continuous (by simp [hu0_0, hu0_T])
       (Complex.continuous_ofReal.comp_continuousOn hu0_cont)⟩
  have hfC_coeff : ∀ k : ℤ, fourierCoeff fC k = c k := fun k => by
    change fourierCoeff (AddCircle.liftIco T 0 (fun x => (u₀ x : ℂ))) k = _
    simpa [c] using fourierCoeff_liftIco_eq (T := T) (a := 0) (fun x => (u₀ x : ℂ)) k
  have hfC_sum : Summable (fourierCoeff fC) := by
    refine Summable.of_norm ?_
    simp_rw [hfC_coeff]
    exact isAdm_summable_norm hT hc_adm
  have heval_eq : ∀ x ∈ Ico 0 T, evalU T c x = u₀ x := by
    intro x hx
    have hpt := has_pointwise_sum_fourier_series_of_summable hfC_sum (x : AddCircle T)
    have hval : fC (x : AddCircle T) = (u₀ x : ℂ) := by
      change AddCircle.liftIco T 0 (fun x => (u₀ x : ℂ)) (x : AddCircle T) = (u₀ x : ℂ)
      exact AddCircle.liftIco_zero_coe_apply hx
    rw [hval] at hpt
    have htsum_eq : evalC T c x = (u₀ x : ℂ) := by
      dsimp only [evalC]
      have heq_fn : (fun k : ℤ => c k * fourier k (x : AddCircle T)) =
          fun k => fourierCoeff fC k • fourier k (x : AddCircle T) := by
        ext k; rw [hfC_coeff k, smul_eq_mul]
      rw [heq_fn]
      exact hpt.tsum_eq
    dsimp only [evalU]; rw [htsum_eq]; simp
  have hE_eq : energyE T c = ∫ x in (0 : ℝ)..T, (u₂ x ^ 2 - 2 * u₁ x ^ 2) := by
    dsimp only [energyE]
    have hrew : (fun k : ℤ => (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2) =
        fun k => freq T k ^ 4 * ‖c k‖ ^ 2 - 2 * (freq T k ^ 2 * ‖c k‖ ^ 2) := by
      ext k; ring
    rw [hrew, hp2.summable.tsum_sub (hp1.summable.mul_left 2), tsum_mul_left,
      hp2.tsum_eq, hp1.tsum_eq]
    simp only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1_int : IntervalIntegrable (fun x => u₁ x ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (memLp_two_iff_integrable_sq hu1_R.aestronglyMeasurable).mp hu1_R
    have h2_int : IntervalIntegrable (fun x => u₂ x ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (memLp_two_iff_integrable_sq hu2_R.aestronglyMeasurable).mp hu2_R
    rw [intervalIntegral.integral_sub h2_int (h1_int.const_mul 2), intervalIntegral.integral_const_mul]
    field_simp [hT.ne']
  have hQ_eq : quadQ T q c = ∫ x in (0 : ℝ)..T, (q * (max (u₀ x) 0) ^ 2 + (max (-(u₀ x)) 0) ^ 2) := by
    dsimp only [quadQ]
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro x hx
    dsimp only
    rw [heval_eq x (Ioo_subset_Ico_self hx)]
  exact ⟨T, hT, c, hc_adm, hQ_eq.symm ▸ hQ_pos, by rw [hE_eq, hQ_eq]; exact hsum_neg⟩

/-! ### Section 4: Direct method in weighted Fourier space via Cantor diagonalization -/

noncomputable def scaleC (t : ℝ) (c : ℤ → ℂ) : ℤ → ℂ := fun k => (t : ℂ) * c k

lemma isAdm_scaleC {T t : ℝ} {c : ℤ → ℂ} (hc : IsAdm T c) : IsAdm T (scaleC t c) := by
  refine ⟨fun k => ?_, ?_⟩
  · dsimp only [scaleC]
    rw [hc.1 k, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def]
  · have heq : (fun k : ℤ => (1 + freq T k ^ 4) * ‖scaleC t c k‖ ^ 2) =
        fun k => t ^ 2 * ((1 + freq T k ^ 4) * ‖c k‖ ^ 2) := by
      ext k; dsimp only [scaleC]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [heq]
    exact hc.2.mul_left _

lemma evalU_scaleC {T t : ℝ} {c : ℤ → ℂ} (x : ℝ) :
    evalU T (scaleC t c) x = t * evalU T c x := by
  dsimp only [evalU, evalC, scaleC]
  have heq : (fun k : ℤ => (t : ℂ) * c k * fourier k (x : AddCircle T)) =
      fun k => (t : ℂ) * (c k * fourier k (x : AddCircle T)) := by ext k; ring
  rw [heq, tsum_mul_left]
  simp [Complex.mul_re]

lemma energyE_scaleC {T t : ℝ} {c : ℤ → ℂ} :
    energyE T (scaleC t c) = t ^ 2 * energyE T c := by
  dsimp only [energyE, scaleC]
  have heq : (fun k : ℤ => (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖(t : ℂ) * c k‖ ^ 2) =
      fun k => t ^ 2 * ((freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2) := by
    ext k; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [heq, tsum_mul_left]; ring

lemma quadQ_scaleC {T q t : ℝ} (ht : 0 ≤ t) {c : ℤ → ℂ} :
    quadQ T q (scaleC t c) = t ^ 2 * quadQ T q c := by
  dsimp only [quadQ]
  have heq : (fun x : ℝ => q * (max (evalU T (scaleC t c) x) 0) ^ 2 +
      (max (-(evalU T (scaleC t c) x)) 0) ^ 2) =
      fun x => t ^ 2 * (q * (max (evalU T c x) 0) ^ 2 + (max (-(evalU T c x)) 0) ^ 2) := by
    ext x
    rw [evalU_scaleC, ← mul_neg, ← mul_zero t, ← mul_max_of_nonneg _ _ ht,
      ← mul_max_of_nonneg _ _ ht]
    ring
  rw [heq, intervalIntegral.integral_const_mul]

lemma l2_le_quadQ {T q : ℝ} (hT : 0 < T) (hq : 1 < q) {c : ℤ → ℂ} (hc : IsAdm T c) :
    T * ∑' k : ℤ, ‖c k‖ ^ 2 ≤ quadQ T q c := by
  rw [parseval_evalU hT hc]
  dsimp only [quadQ]
  have hcont := continuous_evalU hT hc
  apply intervalIntegral.integral_mono_on hT.le ((hcont.pow 2).intervalIntegrable _ _)
    (((continuous_const.mul ((hcont.max continuous_const).pow 2)).add
      ((hcont.neg.max continuous_const).pow 2)).intervalIntegrable _ _)
  intro x _
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  have hm := max_sq_add_max_neg_sq (evalU T c x)
  have hqmul : (max (evalU T c x) 0) ^ 2 ≤ q * (max (evalU T c x) 0) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hq.le (sq_nonneg (max (evalU T c x) 0))
  linarith

lemma energyE_add_quadQ_nonneg {T q : ℝ} (hT : 0 < T) (hq : 1 < q) {c : ℤ → ℂ} (hc : IsAdm T c) :
    0 ≤ energyE T c + quadQ T q c := by
  have hl2 := l2_le_quadQ hT hq hc
  have hsum : energyE T c + T * ∑' k : ℤ, ‖c k‖ ^ 2 =
      T * ∑' k : ℤ, (freq T k ^ 2 - 1) ^ 2 * ‖c k‖ ^ 2 := by
    dsimp only [energyE]
    rw [← mul_add, ← (isAdm_summable_energy hc).tsum_add (isAdm_summable_sq hc)]
    congr 1; congr 1; ext k; ring
  have hnn : 0 ≤ T * ∑' k : ℤ, (freq T k ^ 2 - 1) ^ 2 * ‖c k‖ ^ 2 :=
    mul_nonneg hT.le (tsum_nonneg fun k => by positivity)
  linarith

lemma isAdm_coercive {T q : ℝ} (hT : 0 < T) (hq : 1 < q) {c : ℤ → ℂ} (hc : IsAdm T c) :
    (1 / 2 : ℝ) * (T * ∑' k : ℤ, (1 + freq T k ^ 4) * ‖c k‖ ^ 2) ≤
      energyE T c + (5 / 2 : ℝ) * quadQ T q c := by
  have hl2 := l2_le_quadQ hT hq hc
  have hdiff : (1 / 2 : ℝ) * ∑' k : ℤ, (1 + freq T k ^ 4) * ‖c k‖ ^ 2 ≤
      (∑' k : ℤ, (freq T k ^ 4 - 2 * freq T k ^ 2) * ‖c k‖ ^ 2) +
        (5 / 2 : ℝ) * ∑' k : ℤ, ‖c k‖ ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (isAdm_summable_energy hc).tsum_add ((isAdm_summable_sq hc).mul_left (5 / 2))]
    refine Summable.tsum_le_tsum (fun k => ?_) (hc.2.mul_left _)
      ((isAdm_summable_energy hc).add ((isAdm_summable_sq hc).mul_left _))
    have h1 : (1 / 2 : ℝ) * (1 + freq T k ^ 4) ≤ (freq T k ^ 4 - 2 * freq T k ^ 2) + (5 / 2) := by
      nlinarith [sq_nonneg (freq T k ^ 2 - 2)]
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖c k‖)
    linarith
  have hTmul := mul_le_mul_of_nonneg_left hdiff hT.le
  dsimp only [energyE]
  linarith

lemma quadQ_eq_zero_imp_zero {T q : ℝ} (hT : 0 < T) (hq : 1 < q) {c : ℤ → ℂ} (hc : IsAdm T c)
    (hQ0 : quadQ T q c = 0) : ∀ k : ℤ, c k = 0 := by
  have hl2 := l2_le_quadQ hT hq hc
  have htsum_le : ∑' k : ℤ, ‖c k‖ ^ 2 ≤ 0 := by nlinarith
  have htsum_nn : 0 ≤ ∑' k : ℤ, ‖c k‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have htsum_0 : ∑' k : ℤ, ‖c k‖ ^ 2 = 0 := le_antisymm htsum_le htsum_nn
  intro k
  have hle : ‖c k‖ ^ 2 ≤ ∑' j : ℤ, ‖c j‖ ^ 2 :=
    (isAdm_summable_sq hc).le_tsum k (fun _ _ => sq_nonneg _)
  have hsq0 : ‖c k‖ ^ 2 = 0 := le_antisymm (htsum_0 ▸ hle) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Cantor diagonalization for uniformly bounded sequences `a : ℕ → ℤ → ℂ`. -/
lemma cantor_diag_int {R : ℝ} (a : ℕ → ℤ → ℂ) (hbd : ∀ m k, ‖a m k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (c : ℤ → ℂ), StrictMono φ ∧
      ∀ k : ℤ, Tendsto (fun m => a (φ m) k) atTop (𝓝 (c k)) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hstep : ∀ (j : ℕ) (s : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (z : ℂ), StrictMono ψ ∧ Tendsto (fun m => a (s (ψ m)) (e j)) atTop (𝓝 z) := by
    intro j s
    have hmem : ∀ m : ℕ, a (s m) (e j) ∈ Metric.closedBall (0 : ℂ) R := fun m => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hbd (s m) (e j)
    rcases hcomp.tendsto_subseq hmem with ⟨z, _, ψ, hψ, hlim⟩
    exact ⟨ψ, z, hψ, hlim⟩
  -- Build nested subsequences `S j` and their limits `L j` recursively
  let recPair : ℕ → (ℕ → ℕ) × ℂ := fun j =>
    Nat.recOn j (id, 0) fun k prev =>
      let ψ := Classical.choose (hstep k prev.1)
      let z := Classical.choose (Classical.choose_spec (hstep k prev.1))
      (prev.1 ∘ ψ, z)
  let S : ℕ → ℕ → ℕ := fun j => (recPair j).1
  let L : ℕ → ℂ := fun j => (recPair (j + 1)).2
  have hS_step : ∀ j : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ S (j + 1) = S j ∘ ψ ∧
      Tendsto (fun m => a (S (j + 1) m) (e j)) atTop (𝓝 (L j)) := by
    intro j
    let hsp := Classical.choose_spec (Classical.choose_spec (hstep j (S j)))
    exact ⟨Classical.choose (hstep j (S j)), hsp.1, rfl, hsp.2⟩
  have hS_sm : ∀ j : ℕ, StrictMono (S j) := by
    intro j
    induction j with
    | zero => exact strictMono_id
    | succ k ih =>
      rcases hS_step k with ⟨ψ, hψ, heq, _⟩
      rw [heq]; exact ih.comp hψ
  have hS_sub : ∀ (j d : ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧ S (j + d) = S j ∘ τ := by
    intro j d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases ih with ⟨τ, hτ, heq⟩
      rcases hS_step (j + k) with ⟨ψ, hψ, heq', _⟩
      refine ⟨τ ∘ ψ, hτ.comp hψ, ?_⟩
      rw [← Nat.add_assoc, heq', heq]; rfl
  let φ : ℕ → ℕ := fun m => S (m + 1) m
  have hφ_sm : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    dsimp only [φ]
    rcases hS_step (m + 1) with ⟨ψ, hψ, heq, _⟩
    rw [heq, Function.comp_apply]
    have hle : m + 1 ≤ ψ (m + 1) := hψ.id_le (m + 1)
    exact (hS_sm (m + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hle)
  refine ⟨φ, fun k => L (e.symm k), hφ_sm, fun k => ?_⟩
  let j : ℕ := e.symm k
  have hej : e j = k := e.apply_symm_apply k
  rw [← hej]
  rcases hS_step j with ⟨_, _, _, hlim⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  rcases hlim ε hε with ⟨N, hN⟩
  refine ⟨max N j, fun m hm => ?_⟩
  have hmj : j ≤ m := (le_max_right N j).trans hm
  have hmN : N ≤ m := (le_max_left N j).trans hm
  rcases hS_sub (j + 1) (m - j) with ⟨τ, hτ, heq⟩
  have hidx : j + 1 + (m - j) = m + 1 := by omega
  have hφ_eq : φ m = S (j + 1) (τ m) := by
    dsimp only [φ]; rw [← hidx, heq]; rfl
  rw [hφ_eq]
  simpa [Equiv.symm_apply_apply] using hN (τ m) (hmN.trans (hτ.id_le m))

lemma isAdm_of_pointwise_limit {T B : ℝ} {a : ℕ → ℤ → ℂ} {c : ℤ → ℂ}
    (ha : ∀ m, IsAdm T (a m))
    (hB : ∀ m, ∑' k : ℤ, (1 + freq T k ^ 4) * ‖a m k‖ ^ 2 ≤ B)
    (hlim : ∀ k : ℤ, Tendsto (fun m => a m k) atTop (𝓝 (c k))) :
    IsAdm T c ∧ ∑' k : ℤ, (1 + freq T k ^ 4) * ‖c k‖ ^ 2 ≤ B := by
  have hherm : ∀ k : ℤ, c (-k) = star (c k) := by
    intro k
    have h1 : Tendsto (fun m => a m (-k)) atTop (𝓝 (c (-k))) := hlim (-k)
    have h2 : Tendsto (fun m => star (a m k)) atTop (𝓝 (star (c k))) :=
      continuous_star.continuousAt.tendsto.comp (hlim k)
    have heq : (fun m => a m (-k)) = fun m => star (a m k) := funext fun m => (ha m).1 k
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hfin : ∀ F : Finset ℤ, ∑ k ∈ F, (1 + freq T k ^ 4) * ‖c k‖ ^ 2 ≤ B := by
    intro F
    have hsum_tend : Tendsto (fun m => ∑ k ∈ F, (1 + freq T k ^ 4) * ‖a m k‖ ^ 2) atTop
        (𝓝 (∑ k ∈ F, (1 + freq T k ^ 4) * ‖c k‖ ^ 2)) := by
      refine tendsto_finsetSum F fun k _ => ?_
      exact (((hlim k).norm).pow 2).const_mul _
    refine le_of_tendsto hsum_tend (Eventually.of_forall fun m => ?_)
    exact ((ha m).2.sum_le_tsum F (fun _ _ => by positivity)).trans (hB m)
  have hsum : Summable (fun k : ℤ => (1 + freq T k ^ 4) * ‖c k‖ ^ 2) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨⟨hherm, hsum⟩, hsum.tsum_le_of_sum_le hfin⟩

lemma tendsto_evalU_uniform {T B : ℝ} (hT : 0 < T) (hB_nn : 0 ≤ B)
    {a : ℕ → ℤ → ℂ} {c : ℤ → ℂ}
    (ha : ∀ m, IsAdm T (a m)) (hc : IsAdm T c)
    (hBa : ∀ m, ∑' k : ℤ, (1 + freq T k ^ 4) * ‖a m k‖ ^ 2 ≤ B)
    (hBc : ∑' k : ℤ, (1 + freq T k ^ 4) * ‖c k‖ ^ 2 ≤ B)
    (hlim : ∀ k : ℤ, Tendsto (fun m => a m k) atTop (𝓝 (c k))) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x : ℝ, |evalU T (a m) x - evalU T c x| < ε := by
  intro ε hε
  let δ : ℝ := ε / (8 * (B + 1))
  have hδ : 0 < δ := by positivity
  let G : ℤ → ℝ := fun k => if k = 0 then 0 else 1 / freq T k ^ 4
  have hG_sum : Summable G := summable_inv_freq_four hT
  have hG_nn : ∀ k, 0 ≤ G k := fun k => by dsimp only [G]; split_ifs <;> positivity
  -- Pick finite `F` with `0 ∈ F` and tail of `G` outside `F` `< ε * δ / 2`
  have htail_exists : ∃ F : Finset ℤ, (0 : ℤ) ∈ F ∧
      (∑' k : ℤ, G k) - ∑ k ∈ F, G k < ε * δ / 2 := by
    have hhs : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, G k) atTop (𝓝 (∑' k : ℤ, G k)) :=
      hG_sum.hasSum
    rcases (Metric.tendsto_atTop.mp hhs) (ε * δ / 2) (by positivity) with ⟨F₀, hF₀⟩
    refine ⟨insert 0 F₀, Finset.mem_insert_self _ _, ?_⟩
    have hdist := hF₀ (insert 0 F₀) (Finset.subset_insert _ _)
    rw [Real.dist_eq] at hdist
    have hle : ∑ k ∈ insert 0 F₀, G k ≤ ∑' k : ℤ, G k := hG_sum.sum_le_tsum _ (fun k _ => hG_nn k)
    linarith [(abs_lt.mp hdist).1]
  rcases htail_exists with ⟨F, h0F, hF_tail⟩
  -- For any `d` with `IsAdm T d` and `∑' (1 + ω⁴) ‖d‖² ≤ B`, bound tail `∑_{k ∈ (F : Set ℤ)ᶜ} ‖d k‖`
  have htail_bd : ∀ d : ℤ → ℂ, IsAdm T d →
      ∑' k : ℤ, (1 + freq T k ^ 4) * ‖d k‖ ^ 2 ≤ B →
      ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖d k‖ ≤
        δ * B + (1 / (4 * δ)) * ((∑' k : ℤ, G k) - ∑ k ∈ F, G k) := by
    intro d hd hBd
    have hsum_d : Summable (fun k : ((F : Set ℤ)ᶜ : Set ℤ) => ‖d k‖) :=
      (isAdm_summable_norm hT hd).subtype _
    have hsum_w : Summable (fun k : ((F : Set ℤ)ᶜ : Set ℤ) => δ * ((1 + freq T k ^ 4) * ‖d k‖ ^ 2)) :=
      (hd.2.mul_left δ).subtype _
    have hsum_G : Summable (fun k : ((F : Set ℤ)ᶜ : Set ℤ) => (1 / (4 * δ)) * G k) :=
      (hG_sum.mul_left _).subtype _
    have hpt : ∀ k : ((F : Set ℤ)ᶜ : Set ℤ),
        ‖d k‖ ≤ δ * ((1 + freq T k ^ 4) * ‖d k‖ ^ 2) + (1 / (4 * δ)) * G k := by
      intro ⟨k, hkF⟩
      have hk0 : k ≠ 0 := fun h => hkF (by simp [h, h0F])
      have hfreq_ne : freq T k ≠ 0 := by
        dsimp [freq]
        exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk0)) hT.ne'
      have hsq : 0 ≤ (2 * δ * freq T k ^ 2 * ‖d k‖ - 1 / freq T k ^ 2) ^ 2 := sq_nonneg _
      have hexp : (2 * δ * freq T k ^ 2 * ‖d k‖ - 1 / freq T k ^ 2) ^ 2 / (4 * δ) =
          δ * (freq T k ^ 4 * ‖d k‖ ^ 2) - ‖d k‖ + (1 / (4 * δ)) * (1 / freq T k ^ 4) := by
        field_simp [hδ.ne', hfreq_ne]; ring
      have hdiv_nn : 0 ≤ (2 * δ * freq T k ^ 2 * ‖d k‖ - 1 / freq T k ^ 2) ^ 2 / (4 * δ) :=
        div_nonneg hsq (by positivity)
      have hGk : G k = 1 / freq T k ^ 4 := by simp [G, hk0]
      rw [hGk]
      linarith [mul_nonneg hδ.le (sq_nonneg ‖d k‖)]
    have hle1 : ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖d k‖ ≤
        (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), δ * ((1 + freq T k ^ 4) * ‖d k‖ ^ 2)) +
        (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (1 / (4 * δ)) * G k) := by
      rw [← hsum_w.tsum_add hsum_G]
      exact hsum_d.tsum_le_tsum hpt (hsum_w.add hsum_G)
    have hle_w : ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), δ * ((1 + freq T k ^ 4) * ‖d k‖ ^ 2) ≤ δ * B := by
      rw [tsum_mul_left]
      have hsub : ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (1 + freq T k ^ 4) * ‖d k‖ ^ 2 ≤
          ∑' k : ℤ, (1 + freq T k ^ 4) * ‖d k‖ ^ 2 := by
        have hcomp := hd.2.sum_add_tsum_compl (s := F)
        have hnn : 0 ≤ ∑ k ∈ F, (1 + freq T k ^ 4) * ‖d k‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      exact mul_le_mul_of_nonneg_left (hsub.trans hBd) hδ.le
    have heq_G : ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (1 / (4 * δ)) * G k =
        (1 / (4 * δ)) * ((∑' k : ℤ, G k) - ∑ k ∈ F, G k) := by
      rw [tsum_mul_left]
      congr 1
      linarith [hG_sum.sum_add_tsum_compl (s := F)]
    linarith
  -- Choose `M` so finite sum on `F` is `< ε / 2`
  have hfin_tend : Tendsto (fun m => ∑ k ∈ F, ‖a m k - c k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ∑ k ∈ F, ‖a m k - c k‖) atTop (𝓝 (∑ k ∈ F, (0 : ℝ))) :=
      tendsto_finsetSum F fun k _ => by
        simpa using ((hlim k).sub_const (c k)).norm
    simpa using h1
  rw [Metric.tendsto_atTop] at hfin_tend
  rcases hfin_tend (ε / 2) (by linarith) with ⟨M, hM⟩
  refine ⟨M, fun m hm x => ?_⟩
  have hfm : ∑ k ∈ F, ‖a m k - c k‖ < ε / 2 := by
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
    exact this
  have hnorm_four : ∀ k : ℤ, ‖fourier k (x : AddCircle T)‖ = 1 := fun k => by
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsum_a : Summable (fun k : ℤ => a m k * fourier k (x : AddCircle T)) := by
    refine Summable.of_norm ?_
    have heq : (fun k : ℤ => ‖a m k * fourier k (x : AddCircle T)‖) = fun k => ‖a m k‖ := by
      ext k; rw [norm_mul, hnorm_four, mul_one]
    rw [heq]; exact isAdm_summable_norm hT (ha m)
  have hsum_c : Summable (fun k : ℤ => c k * fourier k (x : AddCircle T)) := by
    refine Summable.of_norm ?_
    have heq : (fun k : ℤ => ‖c k * fourier k (x : AddCircle T)‖) = fun k => ‖c k‖ := by
      ext k; rw [norm_mul, hnorm_four, mul_one]
    rw [heq]; exact isAdm_summable_norm hT hc
  have hsum_diff : Summable (fun k : ℤ => (a m k - c k) * fourier k (x : AddCircle T)) := by
    have heq : (fun k : ℤ => (a m k - c k) * fourier k (x : AddCircle T)) =
        fun k => a m k * fourier k (x : AddCircle T) - c k * fourier k (x : AddCircle T) := by
      ext k; ring
    rw [heq]; exact hsum_a.sub hsum_c
  have hdiff_eq : evalC T (a m) x - evalC T c x =
      (∑ k ∈ F, (a m k - c k) * fourier k (x : AddCircle T)) +
      (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (a m k - c k) * fourier k (x : AddCircle T)) := by
    dsimp only [evalC]
    rw [← hsum_a.tsum_sub hsum_c]
    have heq : (fun k : ℤ => a m k * fourier k (x : AddCircle T) - c k * fourier k (x : AddCircle T)) =
        fun k => (a m k - c k) * fourier k (x : AddCircle T) := by ext k; ring
    rw [heq, ← hsum_diff.sum_add_tsum_compl (s := F)]
  have hre_le : |evalU T (a m) x - evalU T c x| ≤ ‖evalC T (a m) x - evalC T c x‖ := by
    dsimp only [evalU]
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hpart1 : ‖∑ k ∈ F, (a m k - c k) * fourier k (x : AddCircle T)‖ ≤ ∑ k ∈ F, ‖a m k - c k‖ := by
    calc ‖∑ k ∈ F, (a m k - c k) * fourier k (x : AddCircle T)‖
        ≤ ∑ k ∈ F, ‖(a m k - c k) * fourier k (x : AddCircle T)‖ := norm_sum_le _ _
      _ = ∑ k ∈ F, ‖a m k - c k‖ := by
            congr 1; ext k; rw [norm_mul, hnorm_four, mul_one]
  have hpart2 : ‖∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (a m k - c k) * fourier k (x : AddCircle T)‖ ≤
      (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖a m k‖) + (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖c k‖) := by
    have hsn1 : Summable (fun k : ((F : Set ℤ)ᶜ : Set ℤ) => ‖(a m k - c k) * fourier k (x : AddCircle T)‖) :=
      ((isAdm_summable_norm hT (ha m)).add (isAdm_summable_norm hT hc)).subtype _ |>.of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, hnorm_four, mul_one]; exact norm_sub_le _ _)
    calc ‖∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (a m k - c k) * fourier k (x : AddCircle T)‖
        ≤ ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖(a m k - c k) * fourier k (x : AddCircle T)‖ :=
            norm_tsum_le_tsum_norm hsn1
      _ ≤ ∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (‖a m k‖ + ‖c k‖) :=
            hsn1.tsum_le_tsum (fun k => by rw [norm_mul, hnorm_four, mul_one]; exact norm_sub_le _ _)
              (((isAdm_summable_norm hT (ha m)).subtype _).add ((isAdm_summable_norm hT hc).subtype _))
      _ = (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖a m k‖) + (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), ‖c k‖) :=
            ((isAdm_summable_norm hT (ha m)).subtype _).tsum_add ((isAdm_summable_norm hT hc).subtype _)
  have ht1 := htail_bd (a m) (ha m) (hBa m)
  have ht2 := htail_bd c hc hBc
  have hδB : 2 * δ * B < ε / 4 := by
    dsimp only [δ]
    have hB1 : (B + 1 : ℝ) ≠ 0 := by positivity
    rw [show 2 * (ε / (8 * (B + 1))) * B = ε * B / (4 * (B + 1)) by field_simp [hB1]; ring]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 1))]
    nlinarith
  have hδG : 2 * ((1 / (4 * δ)) * ((∑' k : ℤ, G k) - ∑ k ∈ F, G k)) < ε / 4 := by
    have hmul : 2 * (1 / (4 * δ)) * (ε * δ / 2) = ε / 4 := by field_simp [hδ.ne']
    have hlt := mul_lt_mul_of_pos_left hF_tail (by positivity : (0 : ℝ) < 2 * (1 / (4 * δ)))
    linarith
  have htri := norm_add_le (∑ k ∈ F, (a m k - c k) * fourier k (x : AddCircle T))
    (∑' k : ((F : Set ℤ)ᶜ : Set ℤ), (a m k - c k) * fourier k (x : AddCircle T))
  rw [← hdiff_eq] at htri
  linarith

/-- Direct method: existence of a normalized minimizer `c_star` in `IsAdm T`. -/
lemma exists_minimizer_adm {T q β₁ : ℝ} (hT : 0 < T) (hq : 1 < q) (hβ₁ : 0 < β₁)
    {c₀ : ℤ → ℂ} (hc₀ : IsAdm T c₀) (hQ₀ : 0 < quadQ T q c₀)
    (hneg : energyE T c₀ + β₁ * quadQ T q c₀ < 0) :
    ∃ (β_T : ℝ) (c_star : ℤ → ℂ),
      β₁ < β_T ∧ β_T ≤ 1 ∧ IsAdm T c_star ∧ quadQ T q c_star = 1 ∧
      energyE T c_star = -β_T ∧
      ∀ c : ℤ → ℂ, IsAdm T c → 0 ≤ energyE T c + β_T * quadQ T q c := by
  let S : Set ℝ := {y : ℝ | ∃ c : ℤ → ℂ, IsAdm T c ∧ quadQ T q c = 1 ∧ energyE T c = y}
  have hS_bdd : BddBelow S := ⟨-1, by
    rintro y ⟨c, hc, hQ1, rfl⟩
    linarith [energyE_add_quadQ_nonneg hT hq hc]⟩
  -- Normalize `c₀` to show `S` is nonempty and `sInf S < -β₁`
  let t₀ : ℝ := (Real.sqrt (quadQ T q c₀))⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr (Real.sqrt_pos.mpr hQ₀)
  let c₀' : ℤ → ℂ := scaleC t₀ c₀
  have hc₀'_adm : IsAdm T c₀' := isAdm_scaleC hc₀
  have hc₀'_Q : quadQ T q c₀' = 1 := by
    rw [quadQ_scaleC ht₀_pos.le]
    dsimp only [t₀]
    rw [inv_pow, Real.sq_sqrt hQ₀.le, inv_mul_cancel₀ hQ₀.ne']
  have hc₀'_E : energyE T c₀' < -β₁ := by
    rw [energyE_scaleC]
    dsimp only [t₀]
    rw [inv_pow, Real.sq_sqrt hQ₀.le, inv_mul_lt_iff₀ hQ₀]
    linarith
  have hS_ne : S.Nonempty := ⟨energyE T c₀', c₀', hc₀'_adm, hc₀'_Q, rfl⟩
  let M : ℝ := sInf S
  have hM_lt : M < -β₁ := lt_of_le_of_lt (csInf_le hS_bdd ⟨c₀', hc₀'_adm, hc₀'_Q, rfl⟩) hc₀'_E
  have hM_ge : -1 ≤ M := le_csInf hS_ne fun y hy => by
    rcases hy with ⟨c, hc, hQ1, rfl⟩
    linarith [energyE_add_quadQ_nonneg hT hq hc]
  -- Extract minimizing sequence `a : ℕ → ℤ → ℂ` with `quadQ = 1` and `energyE → M`
  have hseq : ∀ m : ℕ, ∃ c : ℤ → ℂ, IsAdm T c ∧ quadQ T q c = 1 ∧
      energyE T c < min 0 (M + 1 / ((m : ℝ) + 1)) := by
    intro m
    have hlt : M < min 0 (M + 1 / ((m : ℝ) + 1)) :=
      lt_min (by linarith) (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
    rcases exists_lt_of_csInf_lt hS_ne hlt with ⟨y, ⟨c, hc, hQ1, rfl⟩, hy⟩
    exact ⟨c, hc, hQ1, hy⟩
  choose a ha_adm ha_Q ha_E using hseq
  -- Coercivity gives uniform `H²` bound `∑' (1 + ω⁴) ‖a m k‖² ≤ 5 / T`
  let B : ℝ := 5 / T
  have hB_nn : 0 ≤ B := by positivity
  have ha_B : ∀ m : ℕ, ∑' k : ℤ, (1 + freq T k ^ 4) * ‖a m k‖ ^ 2 ≤ B := by
    intro m
    have hc := isAdm_coercive hT hq (ha_adm m)
    have hE0 : energyE T (a m) < 0 := lt_of_lt_of_le (ha_E m) (min_le_left _ _)
    rw [ha_Q m] at hc
    dsimp only [B]
    rw [le_div_iff₀ hT]
    linarith
  have ha_coord_bd : ∀ m k, ‖a m k‖ ≤ B + 1 := by
    intro m k
    have hle : (1 + freq T k ^ 4) * ‖a m k‖ ^ 2 ≤ B :=
      ((ha_adm m).2.le_tsum k (fun _ _ => by positivity)).trans (ha_B m)
    have hsq : ‖a m k‖ ^ 2 ≤ B := by
      have : ‖a m k‖ ^ 2 ≤ (1 + freq T k ^ 4) * ‖a m k‖ ^ 2 := by
        nlinarith [sq_nonneg (freq T k ^ 2), sq_nonneg ‖a m k‖]
      linarith
    nlinarith [sq_nonneg (‖a m k‖ - 1), norm_nonneg (a m k)]
  -- Cantor diagonalization extracts convergent subsequence `b m := a (φ m) → c_star`
  rcases cantor_diag_int a ha_coord_bd with ⟨φ, c_star, hφ_sm, hlim⟩
  let b : ℕ → ℤ → ℂ := fun m => a (φ m)
  have hb_adm : ∀ m, IsAdm T (b m) := fun m => ha_adm (φ m)
  have hb_Q : ∀ m, quadQ T q (b m) = 1 := fun m => ha_Q (φ m)
  have hb_B : ∀ m, ∑' k : ℤ, (1 + freq T k ^ 4) * ‖b m k‖ ^ 2 ≤ B := fun m => ha_B (φ m)
  have hb_E_tend : Tendsto (fun m => energyE T (b m)) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun m : ℕ => M + 1 / ((m : ℝ) + 1)) atTop (𝓝 M) by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun m => csInf_le hS_bdd ⟨b m, hb_adm m, hb_Q m, rfl⟩)
      (fun m => by
        have h1 : energyE T (b m) < M + 1 / ((φ m : ℝ) + 1) :=
          lt_of_lt_of_le (ha_E (φ m)) (min_le_right _ _)
        have h2 : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
          have : m ≤ φ m := hφ_sm.id_le m
          exact_mod_cast Nat.add_le_add_right this 1
        have h3 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) h2
        linarith)
  rcases isAdm_of_pointwise_limit hb_adm hb_B hlim with ⟨hc_adm, hc_B⟩
  have hunif := tendsto_evalU_uniform hT hB_nn hb_adm hc_adm hb_B hc_B hlim
  -- Uniform bound on `|evalU T c_star x|` on `ℝ`
  have hMc_exists : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ x : ℝ, |evalU T c_star x| ≤ Mc := by
    refine ⟨∑' k : ℤ, ‖c_star k‖, tsum_nonneg fun _ => norm_nonneg _, fun x => ?_⟩
    have hnorm_four : ∀ k : ℤ, ‖fourier k (x : AddCircle T)‖ = 1 := fun k => by
      rw [fourier_coe_apply]
      have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
          (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hsn : Summable (fun k : ℤ => ‖c_star k * fourier k (x : AddCircle T)‖) := by
      have heq : (fun k : ℤ => ‖c_star k * fourier k (x : AddCircle T)‖) = fun k => ‖c_star k‖ := by
        ext k; rw [norm_mul, hnorm_four, mul_one]
      rw [heq]; exact isAdm_summable_norm hT hc_adm
    calc |evalU T c_star x| ≤ ‖evalC T c_star x‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' k : ℤ, ‖c_star k * fourier k (x : AddCircle T)‖ := norm_tsum_le_tsum_norm hsn
      _ = ∑' k : ℤ, ‖c_star k‖ := by congr 1; ext k; rw [norm_mul, hnorm_four, mul_one]
  rcases hMc_exists with ⟨Mc, hMc_nn, hMc⟩
  -- `quadQ T q (b m) → quadQ T q c_star`, hence `quadQ T q c_star = 1`
  have hQ_tend : Tendsto (fun m => quadQ T q (b m)) atTop (𝓝 (quadQ T q c_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min 1 (ε / (2 * T * (q + 1) * (2 * Mc + 1) + 1))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    rcases hunif η hη_pos with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    dsimp only [quadQ]
    have hcont_b := continuous_evalU hT (hb_adm m)
    have hcont_c := continuous_evalU hT hc_adm
    have hint_b : IntervalIntegrable (fun x => q * (max (evalU T (b m) x) 0) ^ 2 +
        (max (-(evalU T (b m) x)) 0) ^ 2) volume 0 T :=
      ((continuous_const.mul ((hcont_b.max continuous_const).pow 2)).add
        ((hcont_b.neg.max continuous_const).pow 2)).intervalIntegrable _ _
    have hint_c : IntervalIntegrable (fun x => q * (max (evalU T c_star x) 0) ^ 2 +
        (max (-(evalU T c_star x)) 0) ^ 2) volume 0 T :=
      ((continuous_const.mul ((hcont_c.max continuous_const).pow 2)).add
        ((hcont_c.neg.max continuous_const).pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint_b hint_c]
    have hpt : ∀ x ∈ Icc (0 : ℝ) T,
        ‖(q * (max (evalU T (b m) x) 0) ^ 2 + (max (-(evalU T (b m) x)) 0) ^ 2) -
          (q * (max (evalU T c_star x) 0) ^ 2 + (max (-(evalU T c_star x)) 0) ^ 2)‖ ≤
          (q + 1) * (2 * Mc + 1) * η := by
      intro x _
      rw [Real.norm_eq_abs]
      have hd : |evalU T (b m) x - evalU T c_star x| < η := hN m hm x
      have hη1 : η ≤ 1 := min_le_left _ _
      have hbx : |evalU T (b m) x| ≤ Mc + 1 := by
        have := abs_sub_abs_le_abs_sub (evalU T (b m) x) (evalU T c_star x)
        linarith [hMc x]
      have hlip_p : |(max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2| ≤
          (2 * Mc + 1) * η := by
        have h1 : |max (evalU T (b m) x) 0 - max (evalU T c_star x) 0| ≤
            |evalU T (b m) x - evalU T c_star x| := abs_max_sub_max_le_abs _ _ _
        have h2 : |max (evalU T (b m) x) 0 + max (evalU T c_star x) 0| ≤ 2 * Mc + 1 := by
          have ha : max (evalU T (b m) x) 0 ≤ Mc + 1 := max_le ((le_abs_self _).trans hbx) (by linarith)
          have hb : max (evalU T c_star x) 0 ≤ Mc := max_le ((le_abs_self _).trans (hMc x)) hMc_nn
          rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]; linarith
        rw [show (max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2 =
            (max (evalU T (b m) x) 0 + max (evalU T c_star x) 0) *
            (max (evalU T (b m) x) 0 - max (evalU T c_star x) 0) by ring, abs_mul]
        exact mul_le_mul h2 (h1.trans hd.le) (abs_nonneg _) (by linarith)
      have hlip_n : |(max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2| ≤
          (2 * Mc + 1) * η := by
        have h1 : |max (-(evalU T (b m) x)) 0 - max (-(evalU T c_star x)) 0| ≤
            |evalU T (b m) x - evalU T c_star x| := by
          calc _ ≤ |-(evalU T (b m) x) - -(evalU T c_star x)| := abs_max_sub_max_le_abs _ _ _
            _ = |evalU T (b m) x - evalU T c_star x| := by rw [← abs_neg]; congr 1; ring
        have h2 : |max (-(evalU T (b m) x)) 0 + max (-(evalU T c_star x)) 0| ≤ 2 * Mc + 1 := by
          have ha : max (-(evalU T (b m) x)) 0 ≤ Mc + 1 :=
            max_le ((neg_le_abs _).trans hbx) (by linarith)
          have hb : max (-(evalU T c_star x)) 0 ≤ Mc :=
            max_le ((neg_le_abs _).trans (hMc x)) hMc_nn
          rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]; linarith
        rw [show (max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2 =
            (max (-(evalU T (b m) x)) 0 + max (-(evalU T c_star x)) 0) *
            (max (-(evalU T (b m) x)) 0 - max (-(evalU T c_star x)) 0) by ring, abs_mul]
        exact mul_le_mul h2 (h1.trans hd.le) (abs_nonneg _) (by linarith)
      have hrew : (q * (max (evalU T (b m) x) 0) ^ 2 + (max (-(evalU T (b m) x)) 0) ^ 2) -
          (q * (max (evalU T c_star x) 0) ^ 2 + (max (-(evalU T c_star x)) 0) ^ 2) =
          q * ((max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2) +
          ((max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2) := by ring
      rw [hrew]
      calc |q * ((max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2) +
              ((max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2)|
          ≤ |q * ((max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2)| +
            |(max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2| := abs_add_le _ _
        _ = q * |(max (evalU T (b m) x) 0) ^ 2 - (max (evalU T c_star x) 0) ^ 2| +
            |(max (-(evalU T (b m) x)) 0) ^ 2 - (max (-(evalU T c_star x)) 0) ^ 2| := by
              rw [abs_mul, abs_of_pos (by linarith)]
        _ ≤ q * ((2 * Mc + 1) * η) + (2 * Mc + 1) * η := by
              linarith [mul_le_mul_of_nonneg_left hlip_p (by linarith : (0 : ℝ) ≤ q)]
        _ = (q + 1) * (2 * Mc + 1) * η := by ring
    have hnbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := (q + 1) * (2 * Mc + 1) * η)
      (fun x hx => hpt x (by rw [uIoc_of_le hT.le] at hx; exact Ioc_subset_Icc_self hx))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnbd
    have hη_bd : η ≤ ε / (2 * T * (q + 1) * (2 * Mc + 1) + 1) := min_le_right _ _
    have hfin_lt : (q + 1) * (2 * Mc + 1) * η * T < ε := by
      have hpos : 0 < 2 * T * (q + 1) * (2 * Mc + 1) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hη_bd (by positivity : 0 ≤ (q + 1) * (2 * Mc + 1) * T)
      have hlt2 : (q + 1) * (2 * Mc + 1) * T * (ε / (2 * T * (q + 1) * (2 * Mc + 1) + 1)) < ε := by
        rw [show (q + 1) * (2 * Mc + 1) * T * (ε / (2 * T * (q + 1) * (2 * Mc + 1) + 1)) =
            (T * (q + 1) * (2 * Mc + 1)) * ε / (2 * T * (q + 1) * (2 * Mc + 1) + 1) by ring,
          div_lt_iff₀ hpos]
        have : 0 < T * (q + 1) * (2 * Mc + 1) := by positivity
        nlinarith
      linarith
    linarith
  have hc_Q : quadQ T q c_star = 1 :=
    tendsto_nhds_unique hQ_tend (by simp [hb_Q])
  -- `L²` norm also converges: `T ∑' ‖b m k‖² → T ∑' ‖c_star k‖²`
  have hL2_tend : Tendsto (fun m => T * ∑' k : ℤ, ‖b m k‖ ^ 2) atTop
      (𝓝 (T * ∑' k : ℤ, ‖c_star k‖ ^ 2)) := by
    simp_rw [parseval_evalU hT (hb_adm _), parseval_evalU hT hc_adm]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min 1 (ε / (2 * T * (2 * Mc + 1) + 1))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    rcases hunif η hη_pos with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have hb2 : IntervalIntegrable (fun x => evalU T (b m) x ^ 2) volume 0 T :=
      ((continuous_evalU hT (hb_adm m)).pow 2).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun x => evalU T c_star x ^ 2) volume 0 T :=
      ((continuous_evalU hT hc_adm).pow 2).intervalIntegrable _ _
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hb2 hc2]
    have hpt : ∀ x ∈ Icc (0 : ℝ) T,
        ‖evalU T (b m) x ^ 2 - evalU T c_star x ^ 2‖ ≤ (2 * Mc + 1) * η := by
      intro x _
      rw [Real.norm_eq_abs, show evalU T (b m) x ^ 2 - evalU T c_star x ^ 2 =
        (evalU T (b m) x + evalU T c_star x) * (evalU T (b m) x - evalU T c_star x) by ring, abs_mul]
      have hd : |evalU T (b m) x - evalU T c_star x| < η := hN m hm x
      have hη1 : η ≤ 1 := min_le_left _ _
      have hbx : |evalU T (b m) x| ≤ Mc + 1 := by
        have := abs_sub_abs_le_abs_sub (evalU T (b m) x) (evalU T c_star x)
        linarith [hMc x]
      have hsum_bd : |evalU T (b m) x + evalU T c_star x| ≤ 2 * Mc + 1 := by
        calc |evalU T (b m) x + evalU T c_star x| ≤ |evalU T (b m) x| + |evalU T c_star x| := abs_add_le _ _
          _ ≤ (Mc + 1) + Mc := by linarith [hMc x]
          _ = 2 * Mc + 1 := by ring
      exact mul_le_mul hsum_bd hd.le (abs_nonneg _) (by linarith)
    have hnbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := (2 * Mc + 1) * η)
      (fun x hx => hpt x (by rw [uIoc_of_le hT.le] at hx; exact Ioc_subset_Icc_self hx))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnbd
    have hη_bd : η ≤ ε / (2 * T * (2 * Mc + 1) + 1) := min_le_right _ _
    have hpos : 0 < 2 * T * (2 * Mc + 1) + 1 := by positivity
    have hlt2 : (2 * Mc + 1) * η * T < ε := by
      have hmul := mul_le_mul_of_nonneg_left hη_bd (by positivity : 0 ≤ (2 * Mc + 1) * T)
      have hlt3 : (2 * Mc + 1) * T * (ε / (2 * T * (2 * Mc + 1) + 1)) < ε := by
        rw [show (2 * Mc + 1) * T * (ε / (2 * T * (2 * Mc + 1) + 1)) =
            (T * (2 * Mc + 1)) * ε / (2 * T * (2 * Mc + 1) + 1) by ring, div_lt_iff₀ hpos]
        have : 0 < T * (2 * Mc + 1) := by positivity
        nlinarith
      linarith
    linarith
  -- Lower semicontinuity of `energyE`: `energyE T c_star ≤ M`, hence `= M`
  have hshift_eq : ∀ d : ℤ → ℂ, IsAdm T d →
      T * ∑' k : ℤ, (freq T k ^ 2 - 1) ^ 2 * ‖d k‖ ^ 2 =
        energyE T d + T * ∑' k : ℤ, ‖d k‖ ^ 2 := by
    intro d hd
    dsimp only [energyE]
    rw [← mul_add, ← (isAdm_summable_energy hd).tsum_add (isAdm_summable_sq hd)]
    congr 1; congr 1; ext k; ring
  have hc_shift_le : T * ∑' k : ℤ, (freq T k ^ 2 - 1) ^ 2 * ‖c_star k‖ ^ 2 ≤
      M + T * ∑' k : ℤ, ‖c_star k‖ ^ 2 := by
    have hfin : ∀ F : Finset ℤ, T * ∑ k ∈ F, (freq T k ^ 2 - 1) ^ 2 * ‖c_star k‖ ^ 2 ≤
        M + T * ∑' k : ℤ, ‖c_star k‖ ^ 2 := by
      intro F
      have ht1 : Tendsto (fun m => T * ∑ k ∈ F, (freq T k ^ 2 - 1) ^ 2 * ‖b m k‖ ^ 2) atTop
          (𝓝 (T * ∑ k ∈ F, (freq T k ^ 2 - 1) ^ 2 * ‖c_star k‖ ^ 2)) :=
        (tendsto_finsetSum F fun k _ => (((hlim k).norm).pow 2).const_mul _).const_mul T
      have ht2 : Tendsto (fun m => energyE T (b m) + T * ∑' k : ℤ, ‖b m k‖ ^ 2) atTop
          (𝓝 (M + T * ∑' k : ℤ, ‖c_star k‖ ^ 2)) := hb_E_tend.add hL2_tend
      refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun m => ?_)
      dsimp only
      rw [← hshift_eq (b m) (hb_adm m)]
      exact mul_le_mul_of_nonneg_left
        ((isAdm_summable_shifted (hb_adm m)).sum_le_tsum F (fun _ _ => by positivity)) hT.le
    have hfin_div : ∀ F : Finset ℤ, ∑ k ∈ F, (freq T k ^ 2 - 1) ^ 2 * ‖c_star k‖ ^ 2 ≤
        (M + T * ∑' k : ℤ, ‖c_star k‖ ^ 2) / T := fun F =>
      (le_div_iff₀ hT).mpr (by linarith [hfin F])
    have hts := (isAdm_summable_shifted hc_adm).tsum_le_of_sum_le hfin_div
    have hmul := mul_le_mul_of_nonneg_left hts hT.le
    rw [mul_div_cancel₀ _ hT.ne'] at hmul
    exact hmul
  have hc_E_le : energyE T c_star ≤ M := by
    rw [hshift_eq c_star hc_adm] at hc_shift_le; linarith
  have hc_E_ge : M ≤ energyE T c_star := csInf_le hS_bdd ⟨c_star, hc_adm, hc_Q, rfl⟩
  have hc_E_eq : energyE T c_star = M := le_antisymm hc_E_le hc_E_ge
  let β_T : ℝ := -M
  refine ⟨β_T, c_star, by dsimp [β_T]; linarith, by dsimp [β_T]; linarith,
    hc_adm, hc_Q, by dsimp [β_T]; linarith, fun c hc => ?_⟩
  have hQ_nn : 0 ≤ quadQ T q c :=
    intervalIntegral.integral_nonneg hT.le fun x _ => by positivity
  rcases hQ_nn.eq_or_lt with hQ0 | hQpos
  · have hc0 := quadQ_eq_zero_imp_zero hT hq hc hQ0.symm
    have hE0 : energyE T c = 0 := by
      dsimp only [energyE]
      simp [hc0]
    rw [hE0, ← hQ0]; ring_nf; exact le_rfl
  · let t : ℝ := (Real.sqrt (quadQ T q c))⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hQpos)
    have hQ1 : quadQ T q (scaleC t c) = 1 := by
      rw [quadQ_scaleC ht_pos.le]
      dsimp only [t]
      rw [inv_pow, Real.sq_sqrt hQpos.le, inv_mul_cancel₀ hQpos.ne']
    have hge : M ≤ energyE T (scaleC t c) := csInf_le hS_bdd ⟨scaleC t c, isAdm_scaleC hc, hQ1, rfl⟩
    rw [energyE_scaleC] at hge
    dsimp only [t] at hge
    rw [inv_pow, Real.sq_sqrt hQpos.le, le_inv_mul_iff₀ hQpos] at hge
    dsimp only [β_T]
    linarith

/-! ### Section 5: Euler–Lagrange equation and finite-difference bootstrap to `C⁴` -/

lemma hasDerivAt_max_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0) ^ 2) (2 * max s 0) s := by
  by_cases hpos : 0 < s
  · rw [max_eq_left hpos.le]
    refine ((hasDerivAt_pow 2 s).congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x)
    simp [max_eq_left hx.le]
  · push Not at hpos
    rcases hpos.lt_or_eq with hneg | rfl
    · rw [max_eq_right hneg.le, mul_zero]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with x (hx : x < 0)
      simp [max_eq_right hx.le]
    · simp only [max_self, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun x hx hdist => ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      rw [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, sub_zero]
      by_cases hx0 : x ≤ 0
      · simp [max_eq_right hx0, hε]
      · push Not at hx0
        rw [max_eq_left hx0.le, sq, mul_div_cancel_right₀ _ hx0.ne']
        exact hdist

lemma hasDerivAt_quad_pt (q u φ t : ℝ) :
    HasDerivAt (fun s : ℝ => q * (max (u + s * φ) 0) ^ 2 + (max (-(u + s * φ)) 0) ^ 2)
      (2 * (q * max (u + t * φ) 0 - max (-(u + t * φ)) 0) * φ) t := by
  have ha1 : HasDerivAt (fun s : ℝ => u + s * φ) φ t := by
    simpa using ((hasDerivAt_id t).mul_const φ).const_add u
  have ha2 : HasDerivAt (fun s : ℝ => -(u + s * φ)) (-φ) t := ha1.neg
  have h1 : HasDerivAt (fun s : ℝ => (max (u + s * φ) 0) ^ 2)
      (2 * max (u + t * φ) 0 * φ) t := by
    simpa [Function.comp_def] using (hasDerivAt_max_sq (u + t * φ)).comp t ha1
  have h2 : HasDerivAt (fun s : ℝ => (max (-(u + s * φ)) 0) ^ 2)
      (2 * max (-(u + t * φ)) 0 * (-φ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_max_sq (-(u + t * φ))).comp t ha2
  exact ((h1.const_mul q).add h2).congr_deriv (by ring)

lemma isAdm_add_scale {T t : ℝ} {c δ : ℤ → ℂ} (hc : IsAdm T c) (hδ : IsAdm T δ) :
    IsAdm T (fun n => c n + (t : ℂ) * δ n) := by
  refine ⟨fun n => ?_, ?_⟩
  · dsimp only
    rw [hc.1 n, hδ.1 n, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, ← Complex.star_def]
  · have hdom : Summable (fun n : ℤ => 2 * ((1 + freq T n ^ 4) * ‖c n‖ ^ 2) +
        (2 * t ^ 2) * ((1 + freq T n ^ 4) * ‖δ n‖ ^ 2)) :=
      (hc.2.mul_left 2).add (hδ.2.mul_left (2 * t ^ 2))
    refine hdom.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    have htri : ‖c n + (t : ℂ) * δ n‖ ^ 2 ≤ 2 * ‖c n‖ ^ 2 + 2 * t ^ 2 * ‖δ n‖ ^ 2 := by
      have h1 : ‖c n + (t : ℂ) * δ n‖ ≤ ‖c n‖ + |t| * ‖δ n‖ := by
        calc ‖c n + (t : ℂ) * δ n‖ ≤ ‖c n‖ + ‖(t : ℂ) * δ n‖ := norm_add_le _ _
          _ = ‖c n‖ + |t| * ‖δ n‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖c n + (t : ℂ) * δ n‖ ^ 2 ≤ (‖c n‖ + |t| * ‖δ n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖c n‖ + |t| * ‖δ n‖) ^ 2 ≤ 2 * ‖c n‖ ^ 2 + 2 * (|t| * ‖δ n‖) ^ 2 := by
        linarith [sq_nonneg (‖c n‖ - |t| * ‖δ n‖)]
      rw [mul_pow, sq_abs] at h3
      linarith
    have hw : 0 ≤ 1 + freq T n ^ 4 := by positivity
    have hm := mul_le_mul_of_nonneg_left htri hw
    linarith

lemma evalU_add_scale {T t : ℝ} (hT : 0 < T) {c δ : ℤ → ℂ} (hc : IsAdm T c) (hδ : IsAdm T δ)
    (x : ℝ) :
    evalU T (fun n => c n + (t : ℂ) * δ n) x = evalU T c x + t * evalU T δ x := by
  have hnorm_four : ∀ k : ℤ, ‖fourier k (x : AddCircle T)‖ = 1 := fun k => by
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsum_c : Summable (fun k : ℤ => c k * fourier k (x : AddCircle T)) := by
    refine Summable.of_norm ?_
    have heq : (fun k : ℤ => ‖c k * fourier k (x : AddCircle T)‖) = fun k => ‖c k‖ := by
      ext k; rw [norm_mul, hnorm_four, mul_one]
    rw [heq]; exact isAdm_summable_norm hT hc
  have hsum_d : Summable (fun k : ℤ => ((t : ℂ) * δ k) * fourier k (x : AddCircle T)) := by
    refine Summable.of_norm ?_
    have heq : (fun k : ℤ => ‖((t : ℂ) * δ k) * fourier k (x : AddCircle T)‖) =
        fun k => |t| * ‖δ k‖ := by
      ext k; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_four, mul_one]
    rw [heq]; exact (isAdm_summable_norm hT hδ).mul_left |t|
  dsimp only [evalU, evalC]
  have hrew : (fun k : ℤ => (c k + (t : ℂ) * δ k) * fourier k (x : AddCircle T)) =
      fun k => c k * fourier k (x : AddCircle T) + ((t : ℂ) * δ k) * fourier k (x : AddCircle T) := by
    ext k; ring
  rw [hrew, hsum_c.tsum_add hsum_d]
  have hpull : (fun k : ℤ => ((t : ℂ) * δ k) * fourier k (x : AddCircle T)) =
      fun k => (t : ℂ) * (δ k * fourier k (x : AddCircle T)) := by ext k; ring
  rw [hpull, tsum_mul_left, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma hasDerivAt_quadQ_pert {T q : ℝ} (hT : 0 < T) (hq : 1 < q) {c δ : ℤ → ℂ}
    (hc : IsAdm T c) (hδ : IsAdm T δ) :
    HasDerivAt (fun t : ℝ => quadQ T q (fun n => c n + (t : ℂ) * δ n))
      (2 * ∫ x in (0 : ℝ)..T, (q * max (evalU T c x) 0 - max (-(evalU T c x)) 0) * evalU T δ x) 0 := by
  let u : ℝ → ℝ := evalU T c
  let φ : ℝ → ℝ := evalU T δ
  have hu_cont : Continuous u := continuous_evalU hT hc
  have hφ_cont : Continuous φ := continuous_evalU hT hδ
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hu_cont.continuousOn with ⟨Mu, hMu⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hφ_cont.continuousOn with ⟨Mφ, hMφ⟩
  let Mu' : ℝ := max Mu 0
  let Mφ' : ℝ := max Mφ 0
  have hMu' : ∀ x ∈ Icc 0 T, |u x| ≤ Mu' := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hMu x hx : |u x| ≤ Mu).trans (le_max_left _ _)
  have hMφ' : ∀ x ∈ Icc 0 T, |φ x| ≤ Mφ' := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hMφ x hx : |φ x| ≤ Mφ).trans (le_max_left _ _)
  let F : ℝ → ℝ → ℝ := fun t x =>
    q * (max (u x + t * φ x) 0) ^ 2 + (max (-(u x + t * φ x)) 0) ^ 2
  let F' : ℝ → ℝ → ℝ := fun t x =>
    2 * (q * max (u x + t * φ x) 0 - max (-(u x + t * φ x)) 0) * φ x
  let B : ℝ := 2 * (q + 1) * (Mu' + Mφ') * Mφ'
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := T) (μ := volume) (F := F) (F' := F') (x₀ := 0)
    (s := Metric.ball 0 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => by
      have hcF : Continuous (F t) :=
        (continuous_const.mul (((hu_cont.add (continuous_const.mul hφ_cont)).max continuous_const).pow 2)).add
          ((((hu_cont.add (continuous_const.mul hφ_cont)).neg).max continuous_const).pow 2)
      exact hcF.aestronglyMeasurable)
    (by
      have hcF0 : Continuous (F 0) :=
        (continuous_const.mul (((hu_cont.add (continuous_const.mul hφ_cont)).max continuous_const).pow 2)).add
          ((((hu_cont.add (continuous_const.mul hφ_cont)).neg).max continuous_const).pow 2)
      exact hcF0.intervalIntegrable _ _)
    (by
      have hcF'0 : Continuous (F' 0) :=
        (continuous_const.mul ((continuous_const.mul
          ((hu_cont.add (continuous_const.mul hφ_cont)).max continuous_const)).sub
          (((hu_cont.add (continuous_const.mul hφ_cont)).neg).max continuous_const))).mul hφ_cont
      exact hcF'0.aestronglyMeasurable)
    (ae_of_all _ fun x hx t ht => by
      rw [uIoc_of_le hT.le] at hx
      have hxI : x ∈ Icc 0 T := Ioc_subset_Icc_self hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.norm_eq_abs]
      dsimp only [F', B]
      have hux := hMu' x hxI
      have hφx := hMφ' x hxI
      have hval : |u x + t * φ x| ≤ Mu' + Mφ' := by
        calc |u x + t * φ x| ≤ |u x| + |t * φ x| := abs_add_le _ _
          _ = |u x| + |t| * |φ x| := by rw [abs_mul]
          _ ≤ Mu' + 1 * Mφ' := by
                have := mul_le_mul ht.le hφx (abs_nonneg _) zero_le_one
                linarith
          _ = Mu' + Mφ' := by ring
      have hmp : |max (u x + t * φ x) 0| ≤ Mu' + Mφ' := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans hval) (by linarith [le_max_right Mu 0, le_max_right Mφ 0])
      have hmn : |max (-(u x + t * φ x)) 0| ≤ Mu' + Mφ' := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans hval) (by linarith [le_max_right Mu 0, le_max_right Mφ 0])
      have hmid : |q * max (u x + t * φ x) 0 - max (-(u x + t * φ x)) 0| ≤ (q + 1) * (Mu' + Mφ') := by
        calc _ ≤ |q * max (u x + t * φ x) 0| + |max (-(u x + t * φ x)) 0| := abs_sub _ _
          _ = q * |max (u x + t * φ x) 0| + |max (-(u x + t * φ x)) 0| := by
                rw [abs_mul, abs_of_pos (by linarith)]
          _ ≤ q * (Mu' + Mφ') + (Mu' + Mφ') := by
                linarith [mul_le_mul_of_nonneg_left hmp (by linarith : (0 : ℝ) ≤ q)]
          _ = (q + 1) * (Mu' + Mφ') := by ring
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hmul1 : 2 * |q * max (u x + t * φ x) 0 - max (-(u x + t * φ x)) 0| * |φ x| ≤
          2 * ((q + 1) * (Mu' + Mφ')) * Mφ' := by
        have h1 : 2 * |q * max (u x + t * φ x) 0 - max (-(u x + t * φ x)) 0| ≤
            2 * ((q + 1) * (Mu' + Mφ')) := by linarith
        exact mul_le_mul h1 hφx (abs_nonneg _) (by
          have : 0 ≤ Mu' + Mφ' := add_nonneg (le_max_right _ _) (le_max_right _ _)
          positivity)
      linarith)
    intervalIntegrable_const
    (ae_of_all _ fun x _ t _ => hasDerivAt_quad_pt q (u x) (φ x) t)
  have hfun : (fun t : ℝ => quadQ T q (fun n => c n + (t : ℂ) * δ n)) =
      fun t => ∫ x in (0 : ℝ)..T, F t x := by
    ext t; dsimp only [quadQ, F, u, φ]
    congr 1; ext x; rw [evalU_add_scale hT hc hδ x]
  have hval : ∫ x in (0 : ℝ)..T, F' 0 x =
      2 * ∫ x in (0 : ℝ)..T, (q * max (u x) 0 - max (-(u x)) 0) * φ x := by
    have heq : (fun x => F' 0 x) = fun x => 2 * ((q * max (u x) 0 - max (-(u x)) 0) * φ x) := by
      ext x; dsimp only [F']; simp; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hfun]
  exact hderiv.2.congr_deriv hval

lemma euler_lagrange_coeff {T q β_T : ℝ} (hT : 0 < T) (hq : 1 < q) (_ : 0 < β_T)
    {c_star : ℤ → ℂ} (hc : IsAdm T c_star) (hQ1 : quadQ T q c_star = 1)
    (hE : energyE T c_star = -β_T)
    (hmin : ∀ c : ℤ → ℂ, IsAdm T c → 0 ≤ energyE T c + β_T * quadQ T q c) :
    ∀ k : ℤ,
      ((freq T k ^ 4 - 2 * freq T k ^ 2 : ℝ) : ℂ) * c_star k +
        fourierCoeffOn hT (fun x =>
          ((q * β_T * max (evalU T c_star x) 0 - β_T * max (-(evalU T c_star x)) 0 : ℝ) : ℂ)) k = 0 := by
  let g : ℝ → ℝ := fun x => q * β_T * max (evalU T c_star x) 0 - β_T * max (-(evalU T c_star x)) 0
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_evalU hT hc).max continuous_const)).sub
      (continuous_const.mul (((continuous_evalU hT hc).neg).max continuous_const))
  have hnorm_four : ∀ (k : ℤ) (x : ℝ), ‖fourier k (x : AddCircle T)‖ = 1 := fun k x => by
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  -- Helper: from `F(t) = energyE(c + t δ) + β_T * quadQ(c + t δ)` having derivative `D` at `0`, `D = 0`
  have hcrit : ∀ (δ : ℤ → ℂ) (dE : ℝ), IsAdm T δ →
      HasDerivAt (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δ n)) dE 0 →
      dE + 2 * ∫ x in (0 : ℝ)..T, g x * evalU T δ x = 0 := by
    intro δ dE hδ hdE
    have hdQ := (hasDerivAt_quadQ_pert hT hq hc hδ).const_mul β_T
    have hdF := hdE.add hdQ
    have hloc : IsLocalMin (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δ n) +
        β_T * quadQ T q (fun n => c_star n + (t : ℂ) * δ n)) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      have h0 : energyE T (fun n => c_star n + ((0 : ℝ) : ℂ) * δ n) +
          β_T * quadQ T q (fun n => c_star n + ((0 : ℝ) : ℂ) * δ n) = 0 := by
        simp [hE, hQ1]
      rw [h0]
      exact hmin _ (isAdm_add_scale hc hδ)
    have h0 := hloc.hasDerivAt_eq_zero hdF
    have hQeq : β_T * (2 * ∫ x in (0 : ℝ)..T,
        (q * max (evalU T c_star x) 0 - max (-(evalU T c_star x)) 0) * evalU T δ x) =
        2 * ∫ x in (0 : ℝ)..T, g x * evalU T δ x := by
      rw [show β_T * (2 * ∫ x in (0 : ℝ)..T,
          (q * max (evalU T c_star x) 0 - max (-(evalU T c_star x)) 0) * evalU T δ x) =
          2 * (β_T * ∫ x in (0 : ℝ)..T,
          (q * max (evalU T c_star x) 0 - max (-(evalU T c_star x)) 0) * evalU T δ x) by ring,
        ← intervalIntegral.integral_const_mul]
      congr 1; congr 1; ext x; dsimp only [g]; ring
    linarith
  -- Helper for real/imag parts of `fourierCoeffOn hT g k`
  have hg_re : ∀ k : ℤ, (fourierCoeffOn hT (fun x => (g x : ℂ)) k).re =
      (1 / T) * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).re := by
    intro k
    rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hint : IntervalIntegrable (fun x : ℝ => fourier (-k) (x : AddCircle T) • (g x : ℂ)) volume 0 T :=
      (((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)).smul
        (Complex.continuous_ofReal.comp hg_cont)).intervalIntegrable _ _
    have hcomm : (∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (g x : ℂ)).re =
        ∫ x in (0 : ℝ)..T, (fourier (-k) (x : AddCircle T) • (g x : ℂ)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hcomm]
    congr 1; ext x
    simp [smul_eq_mul, Complex.mul_re]; ring
  have hg_im : ∀ k : ℤ, (fourierCoeffOn hT (fun x => (g x : ℂ)) k).im =
      (1 / T) * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).im := by
    intro k
    rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    have hint : IntervalIntegrable (fun x : ℝ => fourier (-k) (x : AddCircle T) • (g x : ℂ)) volume 0 T :=
      (((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)).smul
        (Complex.continuous_ofReal.comp hg_cont)).intervalIntegrable _ _
    have hcomm : (∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (g x : ℂ)).im =
        ∫ x in (0 : ℝ)..T, (fourier (-k) (x : AddCircle T) • (g x : ℂ)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint).symm
    rw [hcomm]
    congr 1; ext x
    simp [smul_eq_mul, Complex.mul_im]; ring
  intro k
  by_cases hk : k = 0
  · subst hk
    let δ₀ : ℤ → ℂ := fun n => if n = 0 then 1 else 0
    have hδ₀ : IsAdm T δ₀ := by
      refine ⟨fun n => ?_, summable_of_ne_finset_zero (s := {0}) fun n hn => by
        simp [δ₀, Finset.mem_singleton.not.mp hn]⟩
      by_cases hn : n = 0 <;> simp [δ₀, hn]
    have hE_const : (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δ₀ n)) =
        fun _ => energyE T c_star := by
      ext t; dsimp only [energyE]
      congr 1; congr 1; ext n
      by_cases hn : n = 0
      · subst hn; simp [freq]
      · simp [δ₀, hn]
    have hdE : HasDerivAt (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δ₀ n)) 0 0 := by
      rw [hE_const]; exact hasDerivAt_const 0 _
    have hzero := hcrit δ₀ 0 hδ₀ hdE
    have heval : ∀ x : ℝ, evalU T δ₀ x = 1 := fun x => by
      dsimp only [evalU, evalC]
      rw [tsum_eq_single (0 : ℤ) (fun n hn => by simp [δ₀, hn])]
      simp [δ₀]
    simp_rw [heval, mul_one] at hzero
    have hg0_int : ∫ x in (0 : ℝ)..T, g x = 0 := by linarith
    apply Complex.ext
    · simp only [freq, Int.cast_zero, mul_zero, zero_div, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow two_ne_zero, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.zero_re]
      rw [hg_re 0]; simp [hg0_int]
    · simp only [freq, Int.cast_zero, mul_zero, zero_div, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow two_ne_zero, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.zero_im]
      rw [hg_im 0]; simp
  · -- Nonzero mode `k ≠ 0`
    have hk_ne_neg : k ≠ -k := by omega
    let ak : ℝ := freq T k ^ 4 - 2 * freq T k ^ 2
    have ha_neg : freq T (-k) ^ 4 - 2 * freq T (-k) ^ 2 = ak := by
      dsimp only [ak]; rw [freq_neg]; ring
    -- Real perturbation `δR`: `1` at `k` and `-k`
    let δR : ℤ → ℂ := fun n => if n = k then 1 else if n = -k then 1 else 0
    have hδR : IsAdm T δR := by
      refine ⟨fun n => ?_, summable_of_ne_finset_zero (s := {k, -k}) fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δR, hn.1, hn.2]⟩
      by_cases h1 : n = k
      · subst h1; simp [δR, hk_ne_neg.symm]
      · by_cases h2 : n = -k
        · subst h2; simp [δR]
        · have h1' : -n ≠ k := fun h => h2 (by omega)
          have h2' : -n ≠ -k := fun h => h1 (by omega)
          simp [δR, h1, h2, h1', h2']
    have hER : ∀ t : ℝ, energyE T (fun n => c_star n + (t : ℂ) * δR n) =
        energyE T c_star + 4 * T * ak * (c_star k).re * t + 2 * T * ak * t ^ 2 := by
      intro t
      have hdiff_sum : Summable (fun n : ℤ =>
          (freq T n ^ 4 - 2 * freq T n ^ 2) *
            (‖c_star n + (t : ℂ) * δR n‖ ^ 2 - ‖c_star n‖ ^ 2)) :=
        summable_of_ne_finset_zero (s := {k, -k}) fun n hn => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          simp [δR, hn.1, hn.2]
      have hsub : energyE T (fun n => c_star n + (t : ℂ) * δR n) - energyE T c_star =
          T * ∑' n : ℤ, (freq T n ^ 4 - 2 * freq T n ^ 2) *
            (‖c_star n + (t : ℂ) * δR n‖ ^ 2 - ‖c_star n‖ ^ 2) := by
        dsimp only [energyE]
        rw [← mul_sub, ← (isAdm_summable_energy (isAdm_add_scale hc hδR)).tsum_sub
          (isAdm_summable_energy hc)]
        congr 1; congr 1; ext n; ring
      rw [tsum_eq_sum (s := ({k, -k} : Finset ℤ)) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δR, hn.1, hn.2]),
        Finset.sum_pair hk_ne_neg] at hsub
      have hn1 : ‖c_star k + (t : ℂ)‖ ^ 2 - ‖c_star k‖ ^ 2 = 2 * (c_star k).re * t + t ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      have hn2 : ‖c_star (-k) + (t : ℂ)‖ ^ 2 - ‖c_star (-k)‖ ^ 2 = 2 * (c_star k).re * t + t ^ 2 := by
        rw [hc.1 k, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      have hdk : δR k = 1 := by simp [δR]
      have hdmk : δR (-k) = 1 := by simp [δR, hk_ne_neg.symm]
      rw [hdk, hdmk, mul_one, ha_neg, hn1, hn2] at hsub
      dsimp only [ak] at hsub ⊢
      linarith
    have hdER : HasDerivAt (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δR n))
        (4 * T * ak * (c_star k).re) 0 := by
      have heq : (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δR n)) =
          fun t => energyE T c_star + 4 * T * ak * (c_star k).re * t + 2 * T * ak * t ^ 2 :=
        funext hER
      rw [heq]
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (4 * T * ak * (c_star k).re)).const_add
        (energyE T c_star)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * T * ak)
      exact (h1.add h2).congr_deriv (by norm_num)
    have hevalR : ∀ x : ℝ, evalU T δR x = 2 * (fourier (-k) (x : AddCircle T)).re := fun x => by
      dsimp only [evalU, evalC]
      rw [tsum_eq_sum (s := ({k, -k} : Finset ℤ)) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δR, hn.1, hn.2]),
        Finset.sum_pair hk_ne_neg]
      have hdk : δR k = 1 := by simp [δR]
      have hdmk : δR (-k) = 1 := by simp [δR, hk_ne_neg.symm]
      rw [hdk, hdmk, one_mul, one_mul, Complex.add_re, fourier_neg, Complex.conj_re]; ring
    have hzeroR := hcrit δR (4 * T * ak * (c_star k).re) hδR hdER
    simp_rw [hevalR] at hzeroR
    have hre_eq : ak * (c_star k).re + (fourierCoeffOn hT (fun x => (g x : ℂ)) k).re = 0 := by
      rw [hg_re k]
      have hpull : ∫ x in (0 : ℝ)..T, g x * (2 * (fourier (-k) (x : AddCircle T)).re) =
          2 * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).re := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hpull] at hzeroR
      have hT0 : T ≠ 0 := hT.ne'
      have hmul : 4 * T * (ak * (c_star k).re +
          (1 / T) * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).re) = 0 := by
        have : 4 * T * (1 / T) = 4 := by field_simp [hT0]
        linear_combination hzeroR + (∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).re) * this
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    -- Imaginary perturbation `δI`: `I` at `k` and `-I` at `-k`
    let δI : ℤ → ℂ := fun n => if n = k then Complex.I else if n = -k then -Complex.I else 0
    have hδI : IsAdm T δI := by
      refine ⟨fun n => ?_, summable_of_ne_finset_zero (s := {k, -k}) fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δI, hn.1, hn.2]⟩
      by_cases h1 : n = k
      · subst h1; simp [δI, hk_ne_neg.symm]
      · by_cases h2 : n = -k
        · subst h2; simp [δI, hk_ne_neg.symm]
        · have h1' : -n ≠ k := fun h => h2 (by omega)
          have h2' : -n ≠ -k := fun h => h1 (by omega)
          simp [δI, h1, h2, h1', h2']
    have hEI : ∀ t : ℝ, energyE T (fun n => c_star n + (t : ℂ) * δI n) =
        energyE T c_star + 4 * T * ak * (c_star k).im * t + 2 * T * ak * t ^ 2 := by
      intro t
      have hsub : energyE T (fun n => c_star n + (t : ℂ) * δI n) - energyE T c_star =
          T * ∑' n : ℤ, (freq T n ^ 4 - 2 * freq T n ^ 2) *
            (‖c_star n + (t : ℂ) * δI n‖ ^ 2 - ‖c_star n‖ ^ 2) := by
        dsimp only [energyE]
        rw [← mul_sub, ← (isAdm_summable_energy (isAdm_add_scale hc hδI)).tsum_sub
          (isAdm_summable_energy hc)]
        congr 1; congr 1; ext n; ring
      rw [tsum_eq_sum (s := ({k, -k} : Finset ℤ)) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δI, hn.1, hn.2]),
        Finset.sum_pair hk_ne_neg] at hsub
      have hn1 : ‖c_star k + (t : ℂ) * Complex.I‖ ^ 2 - ‖c_star k‖ ^ 2 =
          2 * (c_star k).im * t + t ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      have hn2 : ‖c_star (-k) + (t : ℂ) * (-Complex.I)‖ ^ 2 - ‖c_star (-k)‖ ^ 2 =
          2 * (c_star k).im * t + t ^ 2 := by
        rw [hc.1 k, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      have hdk : δI k = Complex.I := by simp [δI]
      have hdmk : δI (-k) = -Complex.I := by simp [δI, hk_ne_neg.symm]
      rw [hdk, hdmk, ha_neg, hn1, hn2] at hsub
      dsimp only [ak] at hsub ⊢
      linarith
    have hdEI : HasDerivAt (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δI n))
        (4 * T * ak * (c_star k).im) 0 := by
      have heq : (fun t : ℝ => energyE T (fun n => c_star n + (t : ℂ) * δI n)) =
          fun t => energyE T c_star + 4 * T * ak * (c_star k).im * t + 2 * T * ak * t ^ 2 :=
        funext hEI
      rw [heq]
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (4 * T * ak * (c_star k).im)).const_add
        (energyE T c_star)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * T * ak)
      exact (h1.add h2).congr_deriv (by norm_num)
    have hevalI : ∀ x : ℝ, evalU T δI x = 2 * (fourier (-k) (x : AddCircle T)).im := fun x => by
      dsimp only [evalU, evalC]
      rw [tsum_eq_sum (s := ({k, -k} : Finset ℤ)) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [δI, hn.1, hn.2]),
        Finset.sum_pair hk_ne_neg]
      have hdk : δI k = Complex.I := by simp [δI]
      have hdmk : δI (-k) = -Complex.I := by simp [δI, hk_ne_neg.symm]
      rw [hdk, hdmk, Complex.add_re, fourier_neg]
      simp [Complex.mul_re]; ring
    have hzeroI := hcrit δI (4 * T * ak * (c_star k).im) hδI hdEI
    simp_rw [hevalI] at hzeroI
    have him_eq : ak * (c_star k).im + (fourierCoeffOn hT (fun x => (g x : ℂ)) k).im = 0 := by
      rw [hg_im k]
      have hpull : ∫ x in (0 : ℝ)..T, g x * (2 * (fourier (-k) (x : AddCircle T)).im) =
          2 * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).im := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hpull] at hzeroI
      have hT0 : T ≠ 0 := hT.ne'
      have hmul : 4 * T * (ak * (c_star k).im +
          (1 / T) * ∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).im) = 0 := by
        have : 4 * T * (1 / T) = 4 := by field_simp [hT0]
        linear_combination hzeroI + (∫ x in (0 : ℝ)..T, g x * (fourier (-k) (x : AddCircle T)).im) * this
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      exact hre_eq
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      exact him_eq

/-- 5-line finite-difference bootstrap: any `T`-periodic Lipschitz function `g : ℝ → ℝ` has
`Summable (fun k => freq T k ^ 2 * ‖fourierCoeffOn hT g k‖ ^ 2)`. -/
lemma summable_freq_sq_fourierCoeff_of_lipschitz {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hg_per : Function.Periodic g T)
    (hg_lip : ∀ x y : ℝ, |g y - g x| ≤ L * |y - x|) :
    Summable (fun k : ℤ => freq T k ^ 2 * ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2) := by
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg_lip x y
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hfin : ∀ F : Finset ℤ,
      ∑ k ∈ F, freq T k ^ 2 * ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2 ≤ L ^ 2 := by
    intro F
    -- For every `h > 0`, finite-difference Parseval gives bound `≤ L²`
    have hstep : ∀ h : ℝ, 0 < h →
        ∑ k ∈ F, ‖(fourier k (h : AddCircle T) - 1) / (h : ℂ)‖ ^ 2 *
          ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2 ≤ L ^ 2 := by
      intro h hh
      let Δ : ℝ → ℂ := fun x => (((g (x + h) - g x) / h : ℝ) : ℂ)
      have hΔ_bd : ∀ x : ℝ, ‖Δ x‖ ≤ L := fun x => by
        dsimp only [Δ]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh, div_le_iff₀ hh]
        simpa [add_sub_cancel_left, abs_of_pos hh] using hg_lip x (x + h)
      have hΔ_cont : Continuous Δ :=
        Complex.continuous_ofReal.comp
          (((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).div_const h)
      have hΔ_L2 : MemLp Δ 2 (volume.restrict (Ioc 0 T)) :=
        MemLp.of_bound hΔ_cont.aestronglyMeasurable L (ae_of_all _ hΔ_bd)
      have hcoeff : ∀ k : ℤ,
          fourierCoeffOn hT Δ k =
            ((fourier k (h : AddCircle T) - 1) / (h : ℂ)) *
              fourierCoeffOn hT (fun x => (g x : ℂ)) k := by
        intro k
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero]
        have hrew : (fun x : ℝ => fourier (-k) (x : AddCircle T) • Δ x) =
            fun x : ℝ => (1 / (h : ℂ)) *
              (fourier (-k) (x : AddCircle T) • (g (x + h) : ℂ) -
                fourier (-k) (x : AddCircle T) • (g x : ℂ)) := by
          ext x; dsimp only [Δ]; rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]; push_cast; ring
        have hint1 : IntervalIntegrable (fun x : ℝ => fourier (-k) (x : AddCircle T) • (g (x + h) : ℂ))
            volume 0 T :=
          (((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)).smul
            (Complex.continuous_ofReal.comp (hg_cont.comp (continuous_id.add continuous_const)))).intervalIntegrable _ _
        have hint2 : IntervalIntegrable (fun x : ℝ => fourier (-k) (x : AddCircle T) • (g x : ℂ))
            volume 0 T :=
          (((map_continuous (fourier (T := T) (-k))).comp (AddCircle.continuous_mk' T)).smul
            (Complex.continuous_ofReal.comp hg_cont)).intervalIntegrable _ _
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
        -- Shift integral `∫_0^T fourier(-k) x * g(x + h) = fourier k h * ∫_0^T fourier(-k) y * g y`
        have hshift : ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (g (x + h) : ℂ) =
            fourier k (h : AddCircle T) * ∫ y in (0 : ℝ)..T, fourier (-k) (y : AddCircle T) • (g y : ℂ) := by
          have hch : ∫ x in (0 : ℝ)..T, fourier (-k) (x : AddCircle T) • (g (x + h) : ℂ) =
              ∫ y in (0 + h)..(T + h), fourier (-k) ((y - h : ℝ) : AddCircle T) • (g y : ℂ) := by
            have := intervalIntegral.integral_comp_add_right
              (fun y => fourier (-k) ((y - h : ℝ) : AddCircle T) • (g y : ℂ)) h (a := 0) (b := T)
            simpa [add_sub_cancel_right] using this
          have hper_fn : Function.Periodic (fun y : ℝ => fourier (-k) ((y - h : ℝ) : AddCircle T) • (g y : ℂ)) T := by
            intro y
            dsimp only
            have h1 : ((y + T - h : ℝ) : AddCircle T) = ((y - h : ℝ) : AddCircle T) := by
              rw [show y + T - h = (y - h) + T by ring, AddCircle.coe_add_period]
            rw [h1, hg_per y]
          rw [hch, zero_add, add_comm T h, hper_fn.intervalIntegral_add_eq h 0, zero_add]
          have hfac : (fun y : ℝ => fourier (-k) ((y - h : ℝ) : AddCircle T) • (g y : ℂ)) =
              fun y : ℝ => fourier k (h : AddCircle T) * (fourier (-k) (y : AddCircle T) • (g y : ℂ)) := by
            ext y
            rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
              ← mul_assoc, ← Complex.exp_add]
            congr 1; congr 1; push_cast; ring
          rw [hfac, intervalIntegral.integral_const_mul]
        rw [hshift, Complex.real_smul, Complex.real_smul]
        ring
      have hp := hasSum_sq_fourierCoeffOn hT hΔ_L2
      have hsum_le : ∑ k ∈ F, ‖fourierCoeffOn hT Δ k‖ ^ 2 ≤
          T⁻¹ * ∫ x in (0 : ℝ)..T, ‖Δ x‖ ^ 2 := by
        have h1 := hp.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
        rw [hp.tsum_eq, sub_zero, smul_eq_mul] at h1
        exact h1
      have hint_bd : ∫ x in (0 : ℝ)..T, ‖Δ x‖ ^ 2 ≤ T * L ^ 2 := by
        have h1 := intervalIntegral.integral_mono_on (a := 0) (b := T) (μ := volume) hT.le
          ((hΔ_cont.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
          (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hΔ_bd x) 2)
        simpa [mul_comm] using h1
      have hdiv_bd : T⁻¹ * ∫ x in (0 : ℝ)..T, ‖Δ x‖ ^ 2 ≤ L ^ 2 := by
        have := mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hT.le)
        rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at this
        exact this
      have heq_sum : ∑ k ∈ F, ‖(fourier k (h : AddCircle T) - 1) / (h : ℂ)‖ ^ 2 *
            ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2 =
          ∑ k ∈ F, ‖fourierCoeffOn hT Δ k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcoeff k, norm_mul, mul_pow]
      linarith
    -- Pass to the limit `h → 0+` using `hasDerivAt_fourier T k 0`
    have hlim_k : ∀ k : ℤ,
        Tendsto (fun h : ℝ => ‖(fourier k (h : AddCircle T) - 1) / (h : ℂ)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (freq T k ^ 2)) := by
      intro k
      have hd := hasDerivAt_fourier T k 0
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hd' := hd.mono_left (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
      have hslope : ∀ h : ℝ, h ≠ 0 →
          slope (fun y : ℝ => fourier k (y : AddCircle T)) 0 h =
            (fourier k (h : AddCircle T) - 1) / (h : ℂ) := by
        intro h hh
        have h0 : fourier k ((0 : ℝ) : AddCircle T) = 1 := by simp
        rw [slope_def_module, sub_zero, Complex.real_smul, h0, div_eq_inv_mul, Complex.ofReal_inv]
      have hd_div : Tendsto (fun h : ℝ => (fourier k (h : AddCircle T) - 1) / (h : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (2 * ↑Real.pi * Complex.I * ↑k / ↑T * fourier k ((0 : ℝ) : AddCircle T))) := by
        refine hd'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact hslope h hh.ne'
      have hnorm_lim := (hd_div.norm).pow 2
      have hval : ‖2 * ↑Real.pi * Complex.I * ↑k / ↑T * fourier k ((0 : ℝ) : AddCircle T)‖ ^ 2 =
          freq T k ^ 2 := by
        have h0 : fourier k ((0 : ℝ) : AddCircle T) = 1 := by simp
        rw [h0, mul_one, show (2 * ↑Real.pi * Complex.I * ↑k / ↑T : ℂ) =
          Complex.I * ((freq T k : ℝ) : ℂ) by dsimp only [freq]; push_cast; ring,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rwa [hval] at hnorm_lim
    have hsum_lim : Tendsto (fun h : ℝ => ∑ k ∈ F,
          ‖(fourier k (h : AddCircle T) - 1) / (h : ℂ)‖ ^ 2 *
            ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ k ∈ F, freq T k ^ 2 * ‖fourierCoeffOn hT (fun x => (g x : ℂ)) k‖ ^ 2)) :=
      tendsto_finsetSum F fun k _ => (hlim_k k).mul_const _
    refine le_of_tendsto hsum_lim ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact hstep h hh
  exact summable_of_sum_le (fun _ => by positivity) hfin

/-- Bootstrap from the Fourier Euler–Lagrange equation to a classical `C⁴` periodic solution
in `periodicFucikSpectrum T`. -/
lemma minimizer_in_betaHatSet {T q β_T : ℝ} (hT : 0 < T) (hq : 1 < q) (hβ : 0 < β_T)
    {c_star : ℤ → ℂ} (hc : IsAdm T c_star) (hQ1 : quadQ T q c_star = 1)
    (hE : energyE T c_star = -β_T)
    (hmin : ∀ c : ℤ → ℂ, IsAdm T c → 0 ≤ energyE T c + β_T * quadQ T q c) :
    β_T ∈ betaHatSet q := by
  let u : ℝ → ℝ := evalU T c_star
  let g : ℝ → ℝ := fun x => q * β_T * max (u x) 0 - β_T * max (-(u x)) 0
  let gk : ℤ → ℂ := fun k => fourierCoeffOn hT (fun x => (g x : ℂ)) k
  have hEL : ∀ k : ℤ, ((freq T k ^ 4 - 2 * freq T k ^ 2 : ℝ) : ℂ) * c_star k + gk k = 0 :=
    euler_lagrange_coeff hT hq hβ hc hQ1 hE hmin
  have hnorm_four : ∀ (k : ℤ) (x : ℝ), ‖fourier k (x : AddCircle T)‖ = 1 := fun k x => by
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑T : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x / T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  -- Step 1: `u` is Lipschitz with constant `Lu = ∑' k, |freq T k| * ‖c_star k‖`
  let Lu : ℝ := ∑' k : ℤ, |freq T k| * ‖c_star k‖
  have hLu_nn : 0 ≤ Lu := tsum_nonneg fun _ => by positivity
  have hu_lip : ∀ x y : ℝ, |u y - u x| ≤ Lu * |y - x| := by
    let dC : ℝ → ℂ := fun t =>
      ∑' k : ℤ, c_star k * ((Complex.I * (freq T k : ℂ)) * fourier k (t : AddCircle T))
    have hdC_deriv : ∀ t : ℝ, HasDerivAt (evalC T c_star) (dC t) t := fun t => by
      dsimp only [evalC, dC]
      refine hasDerivAt_tsum (F := ℂ) (y₀ := (0 : ℝ))
        (g := fun (k : ℤ) (y : ℝ) => c_star k * fourier k (y : AddCircle T))
        (g' := fun (k : ℤ) (y : ℝ) => c_star k * ((Complex.I * (freq T k : ℂ)) * fourier k (y : AddCircle T)))
        (u := fun k => |freq T k| * ‖c_star k‖)
        (isAdm_summable_freq_norm hT hc) (fun k y => ?_) (fun k y => ?_) ?_ t
      · have hd := (hasDerivAt_fourier T k y).const_mul (c_star k)
        exact hd.congr_deriv (by dsimp only [freq]; push_cast; ring)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_four, mul_one, mul_comm]
      · refine Summable.of_norm ?_
        have heq : (fun k : ℤ => ‖c_star k * fourier k ((0 : ℝ) : AddCircle T)‖) =
            fun k => ‖c_star k‖ := by ext k; rw [norm_mul, hnorm_four, mul_one]
        rw [heq]; exact isAdm_summable_norm hT hc
    have hdC_cont : Continuous dC := by
      refine continuous_tsum (u := fun k => |freq T k| * ‖c_star k‖) (fun k => ?_)
        (isAdm_summable_freq_norm hT hc) (fun k y => ?_)
      · exact continuous_const.mul (continuous_const.mul
          ((map_continuous (fourier (T := T) k)).comp (AddCircle.continuous_mk' T)))
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_four, mul_one, mul_comm]
    have hdC_bd : ∀ t : ℝ, ‖dC t‖ ≤ Lu := fun t => by
      have hsn : Summable (fun k : ℤ =>
          ‖c_star k * ((Complex.I * (freq T k : ℂ)) * fourier k (t : AddCircle T))‖) := by
        have heq : (fun k : ℤ =>
            ‖c_star k * ((Complex.I * (freq T k : ℂ)) * fourier k (t : AddCircle T))‖) =
            fun k => |freq T k| * ‖c_star k‖ := by
          ext k; rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, hnorm_four, mul_one, mul_comm]
        rw [heq]; exact isAdm_summable_freq_norm hT hc
      calc ‖dC t‖ ≤ ∑' k : ℤ, ‖c_star k * ((Complex.I * (freq T k : ℂ)) * fourier k (t : AddCircle T))‖ :=
            norm_tsum_le_tsum_norm hsn
        _ = Lu := by
            dsimp only [Lu]; congr 1; ext k
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, hnorm_four, mul_one, mul_comm]
    intro x y
    have hftc : ∫ t in x..y, dC t = evalC T c_star y - evalC T c_star x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdC_deriv t)
        (hdC_cont.intervalIntegrable _ _)
    have hnbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := Lu)
      (fun t _ => hdC_bd t)
    rw [hftc] at hnbd
    have hre : |u y - u x| ≤ ‖evalC T c_star y - evalC T c_star x‖ := by
      dsimp only [u, evalU]; rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    linarith
  -- Step 2: `g` is `T`-periodic and `(q + 1) * β_T * Lu`-Lipschitz
  have hg_per : Function.Periodic g T := fun x => by
    dsimp only [g, u]; rw [periodic_evalU c_star x]
  have hg_lip : ∀ x y : ℝ, |g y - g x| ≤ ((q + 1) * β_T * Lu) * |y - x| := by
    intro x y
    have h1 : |max (u y) 0 - max (u x) 0| ≤ |u y - u x| := abs_max_sub_max_le_abs _ _ _
    have h2 : |max (-(u y)) 0 - max (-(u x)) 0| ≤ |u y - u x| := by
      calc _ ≤ |-(u y) - -(u x)| := abs_max_sub_max_le_abs _ _ _
        _ = |u y - u x| := by rw [← abs_neg]; congr 1; ring
    have hrew : g y - g x =
        q * β_T * (max (u y) 0 - max (u x) 0) - β_T * (max (-(u y)) 0 - max (-(u x)) 0) := by
      dsimp only [g]; ring
    rw [hrew]
    calc _ ≤ |q * β_T * (max (u y) 0 - max (u x) 0)| + |β_T * (max (-(u y)) 0 - max (-(u x)) 0)| :=
            abs_sub _ _
      _ = q * β_T * |max (u y) 0 - max (u x) 0| + β_T * |max (-(u y)) 0 - max (-(u x)) 0| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q), abs_of_pos hβ]
      _ ≤ q * β_T * |u y - u x| + β_T * |u y - u x| := by
            have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q * β_T)
            have hb := mul_le_mul_of_nonneg_left h2 hβ.le
            linarith
      _ = (q + 1) * β_T * |u y - u x| := by ring
      _ ≤ (q + 1) * β_T * (Lu * |y - x|) :=
            mul_le_mul_of_nonneg_left (hu_lip x y) (by positivity)
      _ = ((q + 1) * β_T * Lu) * |y - x| := by ring
  -- Step 3: Finite-difference bootstrap gives `Summable (freq^2 * ‖gk‖^2)` ⇒ `Summable ‖gk‖` ⇒ `Summable (freq^4 * ‖c_star‖)`
  have hgk_w2 : Summable (fun k : ℤ => freq T k ^ 2 * ‖gk k‖ ^ 2) :=
    summable_freq_sq_fourierCoeff_of_lipschitz hT (by positivity) hg_per hg_lip
  have hgk_norm : Summable (fun k : ℤ => ‖gk k‖) := by
    have hdom : Summable (fun k : ℤ => freq T k ^ 2 * ‖gk k‖ ^ 2 +
        ((if k = 0 then ‖gk 0‖ else 0) + (if k = 0 then 0 else 1 / freq T k ^ 2))) :=
      hgk_w2.add ((summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp [Finset.mem_singleton.not.mp hk]).add (summable_inv_freq_sq hT))
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    by_cases hk : k = 0
    · subst hk; simp [freq]
    · simp only [hk, ite_false, zero_add]
      have hfreq_ne : freq T k ≠ 0 := by
        dsimp [freq]
        exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)) hT.ne'
      have hsq := sq_nonneg (|freq T k| * ‖gk k‖ - 1 / |freq T k|)
      have hexp : (|freq T k| * ‖gk k‖ - 1 / |freq T k|) ^ 2 =
          freq T k ^ 2 * ‖gk k‖ ^ 2 - 2 * ‖gk k‖ + 1 / freq T k ^ 2 := by
        have habs : |freq T k| ≠ 0 := abs_ne_zero.mpr hfreq_ne
        have h1 : (|freq T k| * ‖gk k‖) ^ 2 = freq T k ^ 2 * ‖gk k‖ ^ 2 := by rw [mul_pow, sq_abs]
        have h2 : (1 / |freq T k|) ^ 2 = 1 / freq T k ^ 2 := by rw [div_pow, one_pow, sq_abs]
        have h3 : 2 * (|freq T k| * ‖gk k‖) * (1 / |freq T k|) = 2 * ‖gk k‖ := by
          field_simp [habs]
        linarith [show (|freq T k| * ‖gk k‖ - 1 / |freq T k|) ^ 2 =
          (|freq T k| * ‖gk k‖) ^ 2 - 2 * (|freq T k| * ‖gk k‖) * (1 / |freq T k|) +
            (1 / |freq T k|) ^ 2 by ring]
      linarith [norm_nonneg (gk k)]
  have hc_w4_norm : Summable (fun k : ℤ => freq T k ^ 4 * ‖c_star k‖) := by
    let K : ℤ := ⌈T / Real.pi⌉ + 1
    let F : Finset ℤ := Finset.Icc (-K) K
    have hdom : Summable (fun k : ℤ =>
        (if k ∈ F then freq T k ^ 4 * ‖c_star k‖ else 0) + 2 * ‖gk k‖) :=
      (summable_of_ne_finset_zero (s := F) fun k hk => by simp [hk]).add (hgk_norm.mul_left 2)
    refine hdom.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    by_cases hkF : k ∈ F
    · simp only [hkF, ite_true]; linarith [norm_nonneg (gk k)]
    · simp only [hkF, ite_false, zero_add]
      have hk_gt : (K : ℝ) < |(k : ℝ)| := by
        simp only [F, Finset.mem_Icc, not_and_or, not_le] at hkF
        rcases hkF with hlt | hgt
        · have : (K : ℝ) < -(k : ℝ) := by exact_mod_cast (show K < -k by omega)
          linarith [neg_le_abs (k : ℝ)]
        · have : (K : ℝ) < (k : ℝ) := by exact_mod_cast hgt
          linarith [le_abs_self (k : ℝ)]
      have hfreq_ge2 : 2 ≤ |freq T k| := by
        dsimp only [freq]
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hT,
          le_div_iff₀ hT]
        have h1 : T / Real.pi ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith [Int.le_ceil (T / Real.pi)]
        have h2 : T ≤ Real.pi * (K : ℝ) := by
          have := (div_le_iff₀ Real.pi_pos).mp h1; linarith
        nlinarith [Real.pi_pos]
      have hsq_ge4 : 4 ≤ freq T k ^ 2 := by
        rw [← sq_abs (freq T k)]; nlinarith
      have hden_ge : (1 / 2 : ℝ) * freq T k ^ 4 ≤ freq T k ^ 4 - 2 * freq T k ^ 2 := by
        nlinarith [sq_nonneg (freq T k)]
      have hgk_eq : ‖gk k‖ = |freq T k ^ 4 - 2 * freq T k ^ 2| * ‖c_star k‖ := by
        have heq : gk k = -(((freq T k ^ 4 - 2 * freq T k ^ 2 : ℝ) : ℂ) * c_star k) := by
          linear_combination hEL k
        rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hgk_eq, abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (1 / 2) * freq T k ^ 4 by positivity])]
      have hmul := mul_le_mul_of_nonneg_right hden_ge (norm_nonneg (c_star k))
      linarith
  have hc_pow_norm : ∀ m : ℕ, m ≤ 4 → Summable (fun k : ℤ => |freq T k| ^ m * ‖c_star k‖) := by
    intro m hm
    refine ((isAdm_summable_norm hT hc).add hc_w4_norm).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hpow_le : |freq T k| ^ m ≤ 1 + freq T k ^ 4 := by
      by_cases h1 : |freq T k| ≤ 1
      · have : |freq T k| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
        linarith [pow_nonneg (sq_nonneg (freq T k)) 2, show freq T k ^ 4 = (freq T k ^ 2) ^ 2 by ring]
      · push Not at h1
        have h2 : |freq T k| ^ m ≤ |freq T k| ^ 4 := pow_le_pow_right₀ h1.le hm
        rw [(by decide : Even 4).pow_abs] at h2
        linarith
    have hmul := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (c_star k))
    linarith
  -- Step 4: Four term-by-term differentiations prove `ContDiff ℝ 4 u` and identify `iteratedDeriv m u`
  let D : ℕ → ℝ → ℂ := fun m x =>
    ∑' k : ℤ, ((Complex.I * (freq T k : ℂ)) ^ m * c_star k) * fourier k (x : AddCircle T)
  have hD_deriv : ∀ m : ℕ, m ≤ 3 → ∀ x : ℝ, HasDerivAt (D m) (D (m + 1) x) x := by
    intro m hm x
    dsimp only [D]
    refine hasDerivAt_tsum (F := ℂ) (y₀ := (0 : ℝ))
      (g := fun (k : ℤ) (y : ℝ) => ((Complex.I * (freq T k : ℂ)) ^ m * c_star k) * fourier k (y : AddCircle T))
      (g' := fun (k : ℤ) (y : ℝ) => ((Complex.I * (freq T k : ℂ)) ^ (m + 1) * c_star k) * fourier k (y : AddCircle T))
      (u := fun k => |freq T k| ^ (m + 1) * ‖c_star k‖)
      (hc_pow_norm (m + 1) (by omega)) (fun k y => ?_) (fun k y => ?_) ?_ x
    · have hd := (hasDerivAt_fourier T k y).const_mul ((Complex.I * (freq T k : ℂ)) ^ m * c_star k)
      exact hd.congr_deriv (by
        rw [pow_succ]; dsimp only [freq]; push_cast; ring)
    · rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hnorm_four, mul_one]
    · refine Summable.of_norm ?_
      have heq : (fun k : ℤ => ‖((Complex.I * (freq T k : ℂ)) ^ m * c_star k) *
          fourier k ((0 : ℝ) : AddCircle T)‖) = fun k => |freq T k| ^ m * ‖c_star k‖ := by
        ext k
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_four, mul_one]
      rw [heq]; exact hc_pow_norm m (by omega)
  have hD_cont : ∀ m : ℕ, m ≤ 4 → Continuous (D m) := fun m hm => by
    refine continuous_tsum (u := fun k => |freq T k| ^ m * ‖c_star k‖) (fun k => ?_)
      (hc_pow_norm m hm) (fun k x => ?_)
    · exact continuous_const.mul ((map_continuous (fourier (T := T) k)).comp (AddCircle.continuous_mk' T))
    · rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hnorm_four, mul_one]
  have hu_re_deriv : ∀ m : ℕ, m ≤ 3 → ∀ x : ℝ,
      HasDerivAt (fun y => (D m y).re) ((D (m + 1) x).re) x := fun m hm x =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hD_deriv m hm x)
  have hu_iter : ∀ m : ℕ, m ≤ 4 → iteratedDeriv m u = fun x => (D m x).re := by
    intro m hm
    induction m with
    | zero => ext x; simp [u, evalU, evalC, D]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      ext x
      exact (hu_re_deriv k (by omega) x).deriv
  have hu_sm : ContDiff ℝ 4 u := by
    rw [show (4 : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) by norm_cast,
      contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [hu_iter m hm]
      exact Complex.continuous_re.comp (hD_cont m hm)
    · rw [hu_iter m (by omega)]
      exact fun x => (hu_re_deriv m (by omega) x).differentiableAt
  -- Step 5: Pointwise Fourier reconstruction of `g` gives exact ODE `u'''' + 2 u'' + g = 0`
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_evalU hT hc).max continuous_const)).sub
      (continuous_const.mul (((continuous_evalU hT hc).neg).max continuous_const))
  have : Fact (0 < T) := ⟨hT⟩
  let gC : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T 0 (fun x => (g x : ℂ)),
     AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm)
       (Complex.continuous_ofReal.comp hg_cont).continuousOn⟩
  have hgC_coeff : ∀ k : ℤ, fourierCoeff gC k = gk k := fun k => by
    change fourierCoeff (AddCircle.liftIco T 0 (fun x => (g x : ℂ))) k = _
    simpa [gk] using fourierCoeff_liftIco_eq (T := T) (a := 0) (fun x => (g x : ℂ)) k
  have hgC_sum : Summable (fourierCoeff gC) := by
    refine Summable.of_norm ?_
    simp_rw [hgC_coeff]; exact hgk_norm
  have hg_fourier : ∀ x : ℝ, (∑' k : ℤ, gk k * fourier k (x : AddCircle T)).re = g x := by
    intro x
    let n : ℤ := ⌊x / T⌋
    let y : ℝ := x - (n : ℝ) * T
    have hy_ico : y ∈ Ico 0 T := by
      have h1 : (n : ℝ) ≤ x / T := Int.floor_le (x / T)
      have h2 : x / T < (n : ℝ) + 1 := Int.lt_floor_add_one (x / T)
      exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith,
             by have := (div_lt_iff₀ hT).mp h2; linarith⟩
    have hx_eq_y : (x : AddCircle T) = (y : AddCircle T) :=
      QuotientAddGroup.eq.mpr ⟨-n, by dsimp only [y]; rw [zsmul_eq_mul]; push_cast; ring⟩
    have hg_xy : g x = g y := by
      simpa [zsmul_eq_mul, y, sub_add_cancel] using hg_per.int_mul n y
    have hpt := has_pointwise_sum_fourier_series_of_summable hgC_sum (y : AddCircle T)
    have hval : gC (y : AddCircle T) = (g y : ℂ) := by
      change AddCircle.liftIco T 0 (fun z => (g z : ℂ)) (y : AddCircle T) = (g y : ℂ)
      exact AddCircle.liftIco_zero_coe_apply hy_ico
    rw [hval] at hpt
    have heq_fn : (fun k : ℤ => gk k * fourier k (x : AddCircle T)) =
        fun k => fourierCoeff gC k • fourier k (y : AddCircle T) := by
      ext k; rw [hgC_coeff k, hx_eq_y, smul_eq_mul]
    rw [heq_fn, hpt.tsum_eq, hg_xy]; simp
  have hode : ∀ x : ℝ,
      iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x +
        (q * β_T) * max (u x) 0 - β_T * max (-(u x)) 0 = 0 := by
    intro x
    rw [hu_iter 4 le_rfl, hu_iter 2 (by omega)]
    have hsum4 : Summable (fun k : ℤ => ((Complex.I * (freq T k : ℂ)) ^ 4 * c_star k) *
        fourier k (x : AddCircle T)) := by
      refine Summable.of_norm ?_
      have heq : (fun k : ℤ => ‖((Complex.I * (freq T k : ℂ)) ^ 4 * c_star k) *
          fourier k (x : AddCircle T)‖) = fun k => |freq T k| ^ 4 * ‖c_star k‖ := by
        ext k; rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, hnorm_four, mul_one]
      rw [heq]; exact hc_pow_norm 4 le_rfl
    have hsum2 : Summable (fun k : ℤ => (2 : ℂ) * (((Complex.I * (freq T k : ℂ)) ^ 2 * c_star k) *
        fourier k (x : AddCircle T))) := by
      refine Summable.of_norm ?_
      have heq : (fun k : ℤ => ‖(2 : ℂ) * (((Complex.I * (freq T k : ℂ)) ^ 2 * c_star k) *
          fourier k (x : AddCircle T))‖) = fun k => 2 * (|freq T k| ^ 2 * ‖c_star k‖) := by
        ext k; rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, hnorm_four, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [heq]; exact (hc_pow_norm 2 (by omega)).mul_left 2
    have hcomb : (D 4 x).re + 2 * (D 2 x).re = -(g x) := by
      have hre2 : (D 4 x).re + 2 * (D 2 x).re = (D 4 x + (2 : ℂ) * D 2 x).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre2]
      dsimp only [D]
      rw [← tsum_mul_left, ← hsum4.tsum_add hsum2]
      have hpt : (fun k : ℤ => ((Complex.I * (freq T k : ℂ)) ^ 4 * c_star k) * fourier k (x : AddCircle T) +
          (2 : ℂ) * (((Complex.I * (freq T k : ℂ)) ^ 2 * c_star k) * fourier k (x : AddCircle T))) =
          fun k => -(gk k * fourier k (x : AddCircle T)) := by
        ext k
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
        have hfactor : ((Complex.I * (freq T k : ℂ)) ^ 4 * c_star k) +
            (2 : ℂ) * ((Complex.I * (freq T k : ℂ)) ^ 2 * c_star k) =
            ((freq T k ^ 4 - 2 * freq T k ^ 2 : ℝ) : ℂ) * c_star k := by
          rw [mul_pow, mul_pow, hI4, hI2]; push_cast; ring
        have hneg_gk : ((freq T k ^ 4 - 2 * freq T k ^ 2 : ℝ) : ℂ) * c_star k = -gk k := by
          linear_combination hEL k
        linear_combination (fourier k (x : AddCircle T)) * (hfactor.trans hneg_gk)
      rw [hpt, tsum_neg, Complex.neg_re, hg_fourier x]
    dsimp only [g] at hcomb
    linarith
  have hu_ne : u ≠ 0 := by
    intro h0
    have hQ0 : quadQ T q c_star = 0 := by
      dsimp only [quadQ]
      have hpt : ∀ x : ℝ, q * (max (evalU T c_star x) 0) ^ 2 +
          (max (-(evalU T c_star x)) 0) ^ 2 = 0 := fun x => by
        have hx : evalU T c_star x = 0 := congrFun h0 x
        simp [hx]
      simp_rw [hpt, intervalIntegral.integral_zero]
    linarith
  exact ⟨hβ, T, hT, u, hu_sm, periodic_evalU c_star, hu_ne, hode⟩

/-! ### Section 6: Final assembly (`β*(q) = β̂(q)`) -/

lemma betaStarSet_le_sSup_betaHatSet {q : ℝ} (hq : 1 < q) {β : ℝ} (hβ : β ∈ betaStarSet q) :
    β ≤ sSup (betaHatSet q) := by
  have hbdd_hat : BddAbove (betaHatSet q) := ⟨sSup (betaStarSet q), fun _ hb =>
    betaHatSet_le_sSup_betaStarSet hq hb⟩
  by_contra hlt
  push Not at hlt
  have hβ_pos : 0 < β := hβ.1
  let ε : ℝ := min (β / 2) ((β - sSup (betaHatSet q)) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hεβ : ε < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_gt : sSup (betaHatSet q) < β - ε := by
    have : ε ≤ (β - sSup (betaHatSet q)) / 2 := min_le_right _ _
    linarith
  rcases exists_adm_neg_of_betaStarSet hq hβ hε_pos hεβ with ⟨T, hT, c₀, hc₀, hQ₀, hneg⟩
  rcases exists_minimizer_adm hT hq (by linarith) hc₀ hQ₀ hneg with
    ⟨β_T, c_star, hβ_gt, _, hc_adm, hQ1, hE, hmin⟩
  have hmem : β_T ∈ betaHatSet q :=
    minimizer_in_betaHatSet hT hq (by linarith) hc_adm hQ1 hE hmin
  have hle : β_T ≤ sSup (betaHatSet q) := le_csSup hbdd_hat hmem
  linarith

theorem main_proof :
    ∀ q : ℝ, 1 < q → ∃ b : ℝ, IsLUB (betaStarSet q) b ∧ IsLUB (betaHatSet q) b := by
  intro q hq
  have hstar_ne : (betaStarSet q).Nonempty := betaStarSet_nonempty hq
  have hstar_bdd : BddAbove (betaStarSet q) := ⟨1, fun _ hb => betaStarSet_le_one hq hb⟩
  have hhat_ne : (betaHatSet q).Nonempty := by
    rcases hstar_ne with ⟨β, hβ⟩
    rcases exists_adm_neg_of_betaStarSet hq hβ (by linarith [hβ.1] : 0 < β / 2)
      (by linarith [hβ.1] : β / 2 < β) with ⟨T, hT, c₀, hc₀, hQ₀, hneg⟩
    rcases exists_minimizer_adm hT hq (by linarith [hβ.1]) hc₀ hQ₀ hneg with
      ⟨β_T, c_star, hβ_gt, _, hc_adm, hQ1, hE, hmin⟩
    exact ⟨β_T, minimizer_in_betaHatSet hT hq (by linarith [hβ.1]) hc_adm hQ1 hE hmin⟩
  have hhat_bdd : BddAbove (betaHatSet q) :=
    ⟨sSup (betaStarSet q), fun _ hb => betaHatSet_le_sSup_betaStarSet hq hb⟩
  have hsup_le1 : sSup (betaHatSet q) ≤ sSup (betaStarSet q) :=
    csSup_le hhat_ne fun _ hb => betaHatSet_le_sSup_betaStarSet hq hb
  have hsup_le2 : sSup (betaStarSet q) ≤ sSup (betaHatSet q) :=
    csSup_le hstar_ne fun _ hb => betaStarSet_le_sSup_betaHatSet hq hb
  have hsup_eq : sSup (betaStarSet q) = sSup (betaHatSet q) := le_antisymm hsup_le2 hsup_le1
  refine ⟨sSup (betaStarSet q), isLUB_csSup hstar_ne hstar_bdd, ?_⟩
  rw [hsup_eq]
  exact isLUB_csSup hhat_ne hhat_bdd

end Arxiv241207500Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_07500.main :=
  Arxiv241207500Proof.main_proof
