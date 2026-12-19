import OMAStatements.S_mo_154151
import Mathlib

/-! Proof of mo-154151 (random arcs on a circle). The covered length of `n` uniform points is a
sum of `min (2ε) gap` over the circular gaps (cov_sorted); sorting the points (box_lint) and the
difference map (cell_to_corner) give the gap law as a weighted integral over the corner simplex;
normalized exponentials give the same integral (claimB, with a size-bias symmetry). -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

noncomputable section
namespace OMA.P_mo_154151
open OMA.S_mo_154151

section exps

/-- exponential density -/
def r (x : ℝ) : ℝ≥0∞ := if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0

def expG : Measure ℝ := volume.withDensity r

def nu (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => expG

def rho {m : ℕ} (z : Fin m → ℝ) : ℝ≥0∞ := ∏ i, r (z i)

theorem r_meas : Measurable r := by
  unfold r
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem rho_meas (m : ℕ) : Measurable (rho (m := m)) := by
  unfold rho
  exact Finset.measurable_prod _ fun i _ => r_meas.comp (measurable_pi_apply i)

instance expG_sfinite : SFinite expG := by unfold expG; infer_instance

instance expG_sigma : SigmaFinite expG := by
  unfold expG
  exact SigmaFinite.withDensity_of_ne_top' (fun x => by unfold r; split_ifs <;> simp)

instance nu_sigma (m : ℕ) : SigmaFinite (nu m) := by unfold nu; infer_instance

noncomputable abbrev eqv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

lemma eqv_symm_apply (d : ℕ) (t : ℝ) (y : Fin d → ℝ) :
    (eqv d).symm (t, y) = Fin.cons t y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [eqv, MeasurableEquiv.piFinSuccAbove_symm_apply]

def corner (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ s}

lemma corner_meas (d : ℕ) (s : ℝ) : MeasurableSet (corner d s) := by
  have : corner d s = (⋂ i, {t : Fin d → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ s} := by
    ext t; simp [corner]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

lemma rho_cons {m : ℕ} (x : ℝ) (y : Fin m → ℝ) : rho (Fin.cons x y : Fin (m+1) → ℝ) = r x * rho y := by
  simp [rho, Fin.prod_univ_succ]

theorem nu_lint (m : ℕ) (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂nu m = ∫⁻ z, f z * rho z := by
  induction m with
  | zero =>
    have h1 : nu 0 = Measure.dirac (fun i => Fin.elim0 i) := by
      unfold nu; exact Measure.pi_of_empty _ _
    have h2 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => Fin.elim0 i) := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    rw [h1, h2]
    simp [lintegral_dirac, rho]
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => expG) 0
    have hvp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have hfm : Measurable fun p : ℝ × (Fin m → ℝ) => f ((eqv m).symm p) :=
      hf.comp (eqv m).symm.measurable
    have e1 : ∫⁻ z, f z ∂nu (m+1) = ∫⁻ p, f ((eqv m).symm p) ∂(expG.prod (nu m)) := by
      have := hmp.lintegral_comp_emb (eqv m).measurableEmbedding (fun p => f ((eqv m).symm p))
      simp only [MeasurableEquiv.symm_apply_apply] at this
      exact this
    have e2 : ∫⁻ z, f z * rho z = ∫⁻ p, f ((eqv m).symm p) * rho ((eqv m).symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      have := hvp.lintegral_comp_emb (eqv m).measurableEmbedding
        (fun p => f ((eqv m).symm p) * rho ((eqv m).symm p))
      simp only [MeasurableEquiv.symm_apply_apply] at this
      exact this
    have hgm : Measurable fun p : ℝ × (Fin m → ℝ) => f ((eqv m).symm p) * rho ((eqv m).symm p) :=
      hfm.mul ((rho_meas _).comp (eqv m).symm.measurable)
    rw [e1, e2, lintegral_prod _ hfm.aemeasurable, lintegral_prod _ hgm.aemeasurable]
    unfold expG
    rw [lintegral_withDensity_eq_lintegral_mul _ r_meas
      (Measurable.lintegral_prod_right' hfm)]
    congr 1; ext x
    simp only [Pi.mul_apply]
    have hx : Measurable fun y : Fin m → ℝ => f ((eqv m).symm (x, y)) :=
      hfm.comp measurable_prodMk_left
    rw [ih (fun y => f ((eqv m).symm (x, y))) hx]
    calc r x * ∫⁻ z, f ((eqv m).symm (x, z)) * rho z
        = ∫⁻ z, r x * (f ((eqv m).symm (x, z)) * rho z) :=
          (lintegral_const_mul _ (hx.mul (rho_meas m))).symm
      _ = _ := by
          congr 1; ext y
          simp only [eqv_symm_apply, rho_cons]
          ring

lemma rho_of_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    rho y = ENNReal.ofReal (Real.exp (-∑ i, y i)) := by
  unfold rho r
  simp only [hy, if_true]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

lemma rho_of_neg {m : ℕ} {y : Fin m → ℝ} (hy : ¬ ∀ i, 0 ≤ y i) : rho y = 0 := by
  simp only [not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  unfold rho
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by unfold r; rw [if_neg (by linarith)])

/-- scaling a lintegral on `Fin m → ℝ` -/
lemma lint_smul {m : ℕ} (H : (Fin m → ℝ) → ℝ≥0∞) (hH : Measurable H) {c : ℝ} (hc : 0 < c) :
    ∫⁻ y, H (c • y) = ENNReal.ofReal ((c ^ m)⁻¹) * ∫⁻ t, H t := by
  rw [← lintegral_map hH (measurable_const_smul c), Measure.map_addHaar_smul _ hc.ne',
    lintegral_smul_measure, Module.finrank_fin_fun, abs_of_pos (by positivity)]
  rfl

theorem claimB (m : ℕ) {L : ℝ} (hL : 0 < L) (F : (Fin (m+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F ((L / ∑ i, z i) • z) ∂nu (m+1) =
      ENNReal.ofReal (m.factorial / L^m) *
        ∫⁻ t in corner m L, F (Fin.cons (L - ∑ i, t i) t) := by
  set G : (Fin m → ℝ) → ℝ≥0∞ := fun t => F (Fin.cons (L - ∑ i, t i) t) with hGdef
  have hG : Measurable G := hF.comp (by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; exact measurable_pi_apply j)
  set K := ∫⁻ t in corner m L, G t with hK
  have hsm : Measurable fun z : Fin (m+1) → ℝ => (L / ∑ i, z i) • z := by fun_prop
  have hΦ : Measurable fun z : Fin (m+1) → ℝ => F ((L / ∑ i, z i) • z) * rho z :=
    (hF.comp hsm).mul (rho_meas _)
  rw [nu_lint _ (fun z => F ((L / ∑ i, z i) • z)) (hF.comp hsm)]
  have hvp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  have e2 : ∫⁻ z, F ((L / ∑ i, z i) • z) * rho z =
      ∫⁻ p, F ((L / ∑ i, ((eqv m).symm p) i) • (eqv m).symm p) * rho ((eqv m).symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    have := hvp.lintegral_comp_emb (eqv m).measurableEmbedding
      (fun p => F ((L / ∑ i, ((eqv m).symm p) i) • (eqv m).symm p) * rho ((eqv m).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at this
    exact this
  have hΦ2 : Measurable fun p : ℝ × (Fin m → ℝ) =>
      F ((L / ∑ i, ((eqv m).symm p) i) • (eqv m).symm p) * rho ((eqv m).symm p) :=
    hΦ.comp (eqv m).symm.measurable
  rw [e2, lintegral_prod_symm _ hΦ2.aemeasurable]
  simp only [eqv_symm_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, rho_cons]
  -- the integrand after substitution
  set H : (Fin m → ℝ) → ℝ → ℝ≥0∞ := fun y s =>
    (corner m s).indicator (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (Real.exp (-s)) *
      F ((L / s) • (Fin.cons (s - ∑ i, y i) y : Fin (m+1) → ℝ)) with hHdef
  have inner : ∀ y : Fin m → ℝ,
      ∫⁻ x, F ((L / (x + ∑ i, y i)) • (Fin.cons x y : Fin (m+1) → ℝ)) * (r x * rho y) =
        ∫⁻ s, H y s := by
    intro y
    by_cases hy : ∀ i, 0 ≤ y i
    · rw [← lintegral_add_right_eq_self _ (-∑ i, y i)]
      congr 1; ext s
      simp only [hHdef, rho_of_nonneg hy]
      have hsum : s + -∑ i, y i + ∑ i, y i = s := by ring
      rw [hsum]
      by_cases hs : ∑ i, y i ≤ s
      · rw [indicator_of_mem (show y ∈ corner m s from ⟨hy, hs⟩)]
        unfold r
        rw [if_pos (by linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp only [one_mul]
        have : -(s + -∑ i, y i) + -∑ i, y i = -s := by ring
        rw [this, mul_comm]
        congr 2
      · rw [indicator_of_notMem (show y ∉ corner m s from fun h => hs h.2)]
        unfold r
        rw [if_neg (by linarith)]
        simp
    · simp only [rho_of_neg hy, mul_zero, lintegral_zero, hHdef]
      symm
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s => ?_)
      rw [indicator_of_notMem (show y ∉ corner m s from fun h => hy h.1)]
      simp
  simp_rw [inner]
  have hHm : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {p : (Fin m → ℝ) × ℝ | p.1 ∈ corner m p.2} := by
      have : {p : (Fin m → ℝ) × ℝ | p.1 ∈ corner m p.2} =
          (⋂ i, {p : (Fin m → ℝ) × ℝ | 0 ≤ p.1 i}) ∩ {p | ∑ i, p.1 i ≤ p.2} := by
        ext p; simp [corner]
      rw [this]
      exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))
    have h1 : Measurable fun p : (Fin m → ℝ) × ℝ =>
        (corner m p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1 := by
      have : (fun p : (Fin m → ℝ) × ℝ => (corner m p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1) =
          {p : (Fin m → ℝ) × ℝ | p.1 ∈ corner m p.2}.indicator (fun _ => 1) := by
        ext p; by_cases h : p.1 ∈ corner m p.2 <;> simp [h]
      rw [this]; exact measurable_const.indicator hset
    have h3 : Measurable fun p : (Fin m → ℝ) × ℝ =>
        F ((L / p.2) • (Fin.cons (p.2 - ∑ i, p.1 i) p.1 : Fin (m+1) → ℝ)) := by
      refine hF.comp ?_
      refine Measurable.smul (f := fun p : (Fin m → ℝ) × ℝ => L / p.2)
        (g := fun p : (Fin m → ℝ) × ℝ => (Fin.cons (p.2 - ∑ i, p.1 i) p.1 : Fin (m+1) → ℝ))
        (by fun_prop) (measurable_pi_iff.mpr fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop
    exact (h1.mul (by fun_prop : Measurable fun p : (Fin m → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-p.2)))).mul h3
  rw [lintegral_lintegral_swap hHm.aemeasurable]
  -- compute the inner integral for each s ≠ 0
  have hin : ∀ s : ℝ, s ≠ 0 → ∫⁻ y, H y s =
      (Ioi (0:ℝ)).indicator (fun s => ENNReal.ofReal (Real.exp (-s) * (s / L) ^ m)) s * K := by
    intro s hs0
    rcases lt_or_gt_of_ne hs0 with hs | hs
    · rw [indicator_of_notMem (show s ∉ Ioi (0:ℝ) from fun h => (lt_asymm hs h)), zero_mul]
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
      simp only [hHdef]
      rw [indicator_of_notMem (show y ∉ corner m s from fun h => by
        have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => h.1 i); linarith [h.2])]
      simp
    · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs)]
      have hc : 0 < L / s := div_pos hL hs
      have hpt : ∀ y, H y s = ENNReal.ofReal (Real.exp (-s)) *
          (corner m L).indicator G ((L / s) • y) := by
        intro y
        simp only [hHdef]
        have hmem : y ∈ corner m s ↔ (L / s) • y ∈ corner m L := by
          simp only [corner, mem_setOf_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun i => mul_nonneg hc.le (h1 i), by
              calc L / s * ∑ i, y i ≤ L / s * s := by gcongr
                _ = L := by field_simp⟩
          · rintro ⟨h1, h2⟩
            refine ⟨fun i => nonneg_of_mul_nonneg_right (h1 i) hc, ?_⟩
            have : L / s * ∑ i, y i ≤ L / s * s := by
              calc L / s * ∑ i, y i ≤ L := h2
                _ = L / s * s := by field_simp
            exact le_of_mul_le_mul_left this hc
        by_cases hy : y ∈ corner m s
        · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
          simp only [one_mul, hGdef]
          have hv : (L / s) • (Fin.cons (s - ∑ i, y i) y : Fin (m+1) → ℝ) =
              Fin.cons (L - ∑ i, ((L / s) • y) i) ((L / s) • y) := by
            ext i; refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul, ← Finset.mul_sum]
              field_simp
            · simp
          rw [hv]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hmem.mpr h))]
          simp
      simp_rw [hpt]
      have hmeas : Measurable fun y : Fin m → ℝ => (corner m L).indicator G ((L / s) • y) :=
        (hG.indicator (corner_meas m L)).comp (measurable_const_smul _)
      calc ∫⁻ y, ENNReal.ofReal (Real.exp (-s)) * (corner m L).indicator G ((L / s) • y)
          = ENNReal.ofReal (Real.exp (-s)) * ∫⁻ y, (corner m L).indicator G ((L / s) • y) :=
            lintegral_const_mul _ hmeas
        _ = ENNReal.ofReal (Real.exp (-s)) *
              (ENNReal.ofReal (((L / s) ^ m)⁻¹) * ∫⁻ t, (corner m L).indicator G t) := by
            rw [lint_smul _ (hG.indicator (corner_meas m L)) hc]
        _ = _ := by
            rw [lintegral_indicator (corner_meas m L), ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_pow, div_pow, inv_div]
  rw [lintegral_congr_ae (by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with s hs using hin s hs)]
  rw [lintegral_mul_const _ ((by fun_prop : Measurable fun s : ℝ =>
    ENNReal.ofReal (Real.exp (-s) * (s / L) ^ m)).indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi]
  -- Gamma integral
  have hgam : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s) * (s / L) ^ m) =
      ENNReal.ofReal (m.factorial / L ^ m) := by
    have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * (s / L) ^ m) (Ioi 0) := by
      have := (Real.GammaIntegral_convergent (show (0:ℝ) < m + 1 by positivity)).mul_const
        ((L ^ m)⁻¹)
      refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
      show Real.exp (-s) * s ^ ((m:ℝ) + 1 - 1) * (L ^ m)⁻¹ = Real.exp (-s) * (s / L) ^ m
      rw [show ((m:ℝ) + 1 - 1) = ((m:ℕ):ℝ) by ring, Real.rpow_natCast, div_pow]
      field_simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        have : (0:ℝ) < s := hs
        positivity)]
    congr 1
    have hg := Real.Gamma_eq_integral (show (0:ℝ) < m + 1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at hg
    rw [show ((m:ℝ) + 1 - 1) = (m:ℕ) by ring] at hg
    simp_rw [Real.rpow_natCast] at hg
    have : (fun s : ℝ => Real.exp (-s) * (s / L) ^ m) =
        fun s => (Real.exp (-s) * s ^ m) * (L ^ m)⁻¹ := by
      ext s; rw [div_pow]; field_simp
    rw [this, integral_mul_const, ← hg]
    field_simp
  rw [hgam, mul_comm]

end exps

section gaps
open intervalIntegral

/-- FTC with one kink. -/
theorem ftck {f f' : ℝ → ℝ} (k a b : ℝ) (hf : Continuous f)
    (h1 : ∀ x, x < k → HasDerivAt f (f' x) x) (h2 : ∀ x, k < x → HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) : ∫ x in a..b, f' x = f b - f a :=
  integral_eq_of_hasDerivAt_off_countable f f' (Set.countable_singleton k) hf.continuousOn
    (fun x hx => by
      rcases lt_or_gt_of_ne (show x ≠ k from hx.2) with h | h
      · exact h1 x h
      · exact h2 x h) hi

theorem hd_of_lt {f g : ℝ → ℝ} {g' x k : ℝ} (hx : x < k) (hfg : ∀ y, y < k → f y = g y)
    (hg : HasDerivAt g g' x) : HasDerivAt f g' x :=
  hg.congr_of_eventuallyEq (by
    filter_upwards [eventually_lt_nhds hx] with y hy using hfg y hy)

theorem hd_of_gt {f g : ℝ → ℝ} {g' x k : ℝ} (hx : k < x) (hfg : ∀ y, k < y → f y = g y)
    (hg : HasDerivAt g g' x) : HasDerivAt f g' x :=
  hg.congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hx] with y hy using hfg y hy)

theorem I1g (x a b : ℝ) :
    ∫ c in a..b, (if x ≤ c then (1:ℝ) else 0) = max (b - x) 0 - max (a - x) 0 := by
  have hmono : Monotone fun c : ℝ => if x ≤ c then (1:ℝ) else 0 := by
    intro c d hcd; dsimp only; split_ifs <;> linarith
  refine ftck (f := fun c => max (c - x) 0) x a b (by fun_prop) (fun y hy => ?_) (fun y hy => ?_)
    (hmono.intervalIntegrable)
  · rw [if_neg (by linarith)]
    exact hd_of_lt (g := fun _ => (0:ℝ)) hy (fun z hz => max_eq_right (by linarith))
      (hasDerivAt_const _ _)
  · rw [if_pos hy.le]
    exact hd_of_gt (g := fun z => z - x) hy (fun z hz => max_eq_left (by linarith))
      ((hasDerivAt_id y).sub_const x)

theorem I2g (y a b : ℝ) :
    ∫ c in a..b, (if c ≤ y then (1:ℝ) else 0) = max (y - a) 0 - max (y - b) 0 := by
  have hanti : Antitone fun c : ℝ => if c ≤ y then (1:ℝ) else 0 := by
    intro c d hcd; dsimp only; split_ifs <;> linarith
  have := ftck (f := fun c => - max (y - c) 0) (f' := fun c => if c ≤ y then (1:ℝ) else 0)
    y a b (by fun_prop) (fun z hz => ?_) (fun z hz => ?_) hanti.intervalIntegrable
  · rw [this]; ring
  · rw [if_pos hz.le]
    exact hd_of_lt (g := fun z => z - y) hz (fun w hw => by rw [max_eq_left (by linarith)]; ring)
      ((hasDerivAt_id z).sub_const y)
  · rw [if_neg (by linarith)]
    exact hd_of_gt (g := fun _ => (0:ℝ)) hz (fun w hw => by rw [max_eq_right (by linarith)]; ring)
      (hasDerivAt_const _ _)

/-- covered length of a gap `[a, b]` whose two ends carry arcs of radius `ε` -/
theorem gapint {a b ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε) :
    ∫ y in a..b, (if min (y - a) (b - y) < ε then (1:ℝ) else 0) = min (2 * ε) (b - a) := by
  set c := (a + b) / 2 with hc
  have hac : a ≤ c := by rw [hc]; linarith
  have hcb : c ≤ b := by rw [hc]; linarith
  have hint : ∀ u v : ℝ, IntervalIntegrable
      (fun y => if min (y - a) (b - y) < ε then (1:ℝ) else 0) volume u v := by
    intro u v
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
    · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
      exact measurableSet_lt (by fun_prop) measurable_const
    · exact Eventually.of_forall fun y => by
        simp only [Real.norm_eq_abs]; split_ifs <;> norm_num
  rw [← integral_add_adjacent_intervals (hint a c) (hint c b)]
  have e1 : ∫ y in a..c, (if min (y - a) (b - y) < ε then (1:ℝ) else 0) =
      ∫ y in a..c, ((1:ℝ) - if a + ε ≤ y then (1:ℝ) else 0) := by
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hac] at hy
    have : min (y - a) (b - y) = y - a := min_eq_left (by rw [hc] at hy; linarith [hy.2])
    rw [this]
    by_cases h : y - a < ε
    · rw [if_pos h, if_neg (by linarith)]; ring
    · rw [if_neg h, if_pos (by linarith)]; ring
  have e2 : ∫ y in c..b, (if min (y - a) (b - y) < ε then (1:ℝ) else 0) =
      ∫ y in c..b, ((1:ℝ) - if y ≤ b - ε then (1:ℝ) else 0) := by
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hcb] at hy
    have : min (y - a) (b - y) = b - y := min_eq_right (by rw [hc] at hy; linarith [hy.1])
    rw [this]
    by_cases h : b - y < ε
    · rw [if_pos h, if_neg (by linarith)]; ring
    · rw [if_neg h, if_pos (by linarith)]; ring
  have m1 : Monotone fun y : ℝ => if a + ε ≤ y then (1:ℝ) else 0 := by
    intro u v huv; dsimp only; split_ifs <;> linarith
  have m2 : Antitone fun y : ℝ => if y ≤ b - ε then (1:ℝ) else 0 := by
    intro u v huv; dsimp only; split_ifs <;> linarith
  rw [e1, e2, integral_sub intervalIntegrable_const m1.intervalIntegrable,
    integral_sub intervalIntegrable_const m2.intervalIntegrable, I1g, I2g]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [max_eq_right (show a - (a + ε) ≤ 0 by linarith), max_eq_right (show b - ε - b ≤ 0 by linarith)]
  rw [hc]
  rcases le_total (2 * ε) (b - a) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ind_ii (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {y | P y}) (u v : ℝ) :
    IntervalIntegrable (fun y => if P y then (1:ℝ) else 0) volume u v := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
  · exact (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      simp only [Real.norm_eq_abs]; split_ifs <;> norm_num

lemma gap_ch {n : ℕ} (x : Fin n → ℝ) (L ε u v y : ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxL : ∀ i, x i < L)
    (hu0 : 0 ≤ u) (hvL : v ≤ L) (huy : u ≤ y) (hyv : y ≤ v) (hsplit : ∀ i, x i ≤ u ∨ v ≤ x i)
    (iu iv : Fin n) (hiu : x iu = u) (hiv : x iv = v) :
    (∃ i, min |y - x i| (L - |y - x i|) < ε) ↔ min (y - u) (v - y) < ε := by
  constructor
  · rintro ⟨i, hi⟩
    rcases hsplit i with h | h
    · rw [abs_of_nonneg (show 0 ≤ y - x i by linarith)] at hi
      rcases min_lt_iff.mp hi with h1 | h1
      · exact min_lt_iff.mpr (Or.inl (by linarith))
      · exact min_lt_iff.mpr (Or.inr (by linarith [hx0 i]))
    · rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ x i - y by linarith)] at hi
      rcases min_lt_iff.mp hi with h1 | h1
      · exact min_lt_iff.mpr (Or.inr (by linarith))
      · exact min_lt_iff.mpr (Or.inl (by linarith [hxL i]))
  · intro h
    rcases min_lt_iff.mp h with h1 | h1
    · exact ⟨iu, by rw [hiu, abs_of_nonneg (by linarith)]; exact min_lt_iff.mpr (Or.inl h1)⟩
    · exact ⟨iv, by
        rw [hiv, abs_sub_comm, abs_of_nonneg (by linarith)]; exact min_lt_iff.mpr (Or.inl h1)⟩

lemma wrap_hi {n : ℕ} (x : Fin n → ℝ) (L ε a b y : ℝ) (hmax : ∀ i, x i ≤ a)
    (hmin : ∀ i, b ≤ x i) (ia ib : Fin n) (hia : x ia = a) (hib : x ib = b) (hay : a ≤ y) :
    (∃ i, min |y - x i| (L - |y - x i|) < ε) ↔ min (y - a) (L + b - y) < ε := by
  constructor
  · rintro ⟨i, hi⟩
    rw [abs_of_nonneg (show 0 ≤ y - x i by linarith [hmax i])] at hi
    rcases min_lt_iff.mp hi with h1 | h1
    · exact min_lt_iff.mpr (Or.inl (by linarith [hmax i]))
    · exact min_lt_iff.mpr (Or.inr (by linarith [hmin i]))
  · intro h
    rcases min_lt_iff.mp h with h1 | h1
    · exact ⟨ia, by rw [hia, abs_of_nonneg (by linarith)]; exact min_lt_iff.mpr (Or.inl h1)⟩
    · refine ⟨ib, ?_⟩
      rw [hib, abs_of_nonneg (show 0 ≤ y - b by linarith [hmin ia, hmax ia])]
      exact min_lt_iff.mpr (Or.inr (by linarith))

lemma wrap_lo {n : ℕ} (x : Fin n → ℝ) (L ε a b y : ℝ) (hmax : ∀ i, x i ≤ a)
    (hmin : ∀ i, b ≤ x i) (ia ib : Fin n) (hia : x ia = a) (hib : x ib = b) (hyb : y ≤ b) :
    (∃ i, min |y - x i| (L - |y - x i|) < ε) ↔ min (b - y) (y + L - a) < ε := by
  constructor
  · rintro ⟨i, hi⟩
    rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ x i - y by linarith [hmin i])] at hi
    rcases min_lt_iff.mp hi with h1 | h1
    · exact min_lt_iff.mpr (Or.inl (by linarith [hmin i]))
    · exact min_lt_iff.mpr (Or.inr (by linarith [hmax i]))
  · intro h
    rcases min_lt_iff.mp h with h1 | h1
    · exact ⟨ib, by
        rw [hib, abs_sub_comm, abs_of_nonneg (by linarith)]; exact min_lt_iff.mpr (Or.inl h1)⟩
    · refine ⟨ia, ?_⟩
      rw [hia, abs_sub_comm, abs_of_nonneg (show 0 ≤ a - y by linarith [hmin ia, hmax ia])]
      exact min_lt_iff.mpr (Or.inr (by linarith))

/-- covered length of arcs around sorted points -/
theorem cov_sorted {m : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (x : Fin (m+1) → ℝ)
    (hmono : Monotone x) (h0 : 0 ≤ x 0) (hlast : x (Fin.last m) < L) :
    coveredLength L ε x = min (2 * ε) (L - x (Fin.last m) + x 0) +
      ∑ k : Fin m, min (2 * ε) (x k.succ - x k.castSucc) := by
  classical
  set P : ℝ → Prop := fun y => ∃ i, min |y - x i| (L - |y - x i|) < ε with hPdef
  have hPm : MeasurableSet {y : ℝ | P y} := by
    simp only [hPdef, setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt (by fun_prop) measurable_const
  set χ : ℝ → ℝ := fun y => if P y then (1:ℝ) else 0 with hχ
  have hχi : ∀ u v, IntervalIntegrable χ volume u v := ind_ii P hPm
  have hx0 : ∀ i, 0 ≤ x i := fun i => h0.trans (hmono (Fin.zero_le i))
  have hxL : ∀ i, x i < L := fun i => (hmono (Fin.le_last i)).trans_lt hlast
  have hmax : ∀ i, x i ≤ x (Fin.last m) := fun i => hmono (Fin.le_last i)
  have hmin : ∀ i, x 0 ≤ x i := fun i => hmono (Fin.zero_le i)
  -- step 1: as an interval integral
  have e0 : coveredLength L ε x = ∫ y in (0:ℝ)..L, χ y := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]
    have : χ = {y | P y}.indicator 1 := by
      ext y; simp only [hχ, indicator, mem_setOf_eq, Pi.one_apply]
    rw [this, integral_indicator_one hPm, coveredLength, measureReal_restrict_apply hPm]
    congr 1; ext y; simp only [mem_inter_iff, mem_setOf_eq, hPdef]; tauto
  -- step 2: split
  rw [e0, ← integral_add_adjacent_intervals (hχi 0 (x 0)) (hχi (x 0) L),
    ← integral_add_adjacent_intervals (hχi (x 0) (x (Fin.last m))) (hχi (x (Fin.last m)) L)]
  -- interior gaps
  set a : ℕ → ℝ := fun k => if h : k < m + 1 then x ⟨k, h⟩ else x (Fin.last m) with ha
  have ha0 : a 0 = x 0 := by simp [ha]
  have ham : a m = x (Fin.last m) := by simp [ha, Fin.last]
  have hint : ∫ y in (x 0)..(x (Fin.last m)), χ y =
      ∑ k : Fin m, min (2 * ε) (x k.succ - x k.castSucc) := by
    rw [← ha0, ← ham, ← sum_integral_adjacent_intervals (fun k _ => hχi _ _),
      ← Fin.sum_univ_eq_sum_range (fun k => ∫ y in a k..a (k+1), χ y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : a k = x k.castSucc := by
      simp only [ha, dif_pos (show (k:ℕ) < m+1 by omega)]; rfl
    have hk2 : a (k + 1) = x k.succ := by
      simp only [ha, dif_pos (show (k:ℕ) + 1 < m+1 by omega)]; rfl
    rw [hk1, hk2]
    have hle : x k.castSucc ≤ x k.succ := hmono (Fin.castSucc_le_succ k)
    rw [← gapint hle hε]
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hle] at hy
    simp only [hχ]
    rw [if_congr (gap_ch x L ε _ _ y hx0 hxL (hx0 _) (hxL _).le hy.1 hy.2 (fun i => ?_)
      k.castSucc k.succ rfl rfl) rfl rfl]
    rcases le_or_gt i k.castSucc with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono (Fin.castSucc_lt_iff_succ_le.mp h))
  rw [hint]
  -- wrap
  set g : ℝ → ℝ := fun y => if min (y - x (Fin.last m)) ((L + x 0) - y) < ε then (1:ℝ) else 0
    with hg
  have hgi : ∀ u v, IntervalIntegrable g volume u v :=
    ind_ii _ (measurableSet_lt (by fun_prop) measurable_const)
  have w1 : ∫ y in (x (Fin.last m))..L, χ y = ∫ y in (x (Fin.last m))..L, g y := by
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le (hxL _).le] at hy
    simp only [hχ, hg]
    rw [if_congr (wrap_hi x L ε _ _ y hmax hmin (Fin.last m) 0 rfl rfl hy.1) rfl rfl]
  have w2 : ∫ y in (0:ℝ)..(x 0), χ y = ∫ y in L..(x 0 + L), g y := by
    have hsh := integral_comp_add_right (f := g) (a := 0) (b := x 0) L
    rw [zero_add] at hsh
    rw [← hsh]
    refine integral_congr (fun y hy => ?_)
    rw [uIcc_of_le h0] at hy
    simp only [hχ, hg]
    rw [if_congr (wrap_lo x L ε _ _ y hmax hmin (Fin.last m) 0 rfl rfl hy.2) rfl rfl]
    rw [min_comm]; congr 2 <;> ring
  rw [w1, w2]
  have hw : (∫ y in L..(x 0 + L), g y) + ∫ y in (x (Fin.last m))..L, g y =
      min (2 * ε) (L - x (Fin.last m) + x 0) := by
    rw [add_comm, integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
    have := gapint (show x (Fin.last m) ≤ x 0 + L by linarith [hxL (Fin.last m)]) hε
    simp only [hg] at this ⊢
    rw [show L + x 0 = x 0 + L by ring, this]
    congr 1; ring
  linarith [hw]

end gaps

section cells

def cellL (L : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i < L) ∧ ∀ i j, e i ≤ e j → x i ≤ x j}

def box (L : ℝ) (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ fun _ => Ico 0 L

lemma cellL_meas (L : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) : MeasurableSet (cellL L e) := by
  have : cellL L e = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i} ∩ {x | x i < L}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : e i ≤ e j), {x : Fin n → ℝ | x i ≤ x j} := by
    ext x; simp [cellL]
  rw [this]
  refine (MeasurableSet.iInter fun i => (measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

lemma box_eq_iUnion (L : ℝ) (n : ℕ) : box L n = ⋃ e : Equiv.Perm (Fin n), cellL L e := by
  ext x
  constructor
  · intro hx
    refine mem_iUnion.2 ⟨(Tuple.sort x)⁻¹, fun i => ?_, fun i j hij => ?_⟩
    · have := hx i (mem_univ i); exact ⟨this.1, this.2⟩
    · have hm := Tuple.monotone_sort x hij
      simpa using hm
  · intro hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    exact fun i _ => ⟨(he.1 i).1, (he.1 i).2⟩

lemma perm_eq_of_lt {d : ℕ} (e e' : Equiv.Perm (Fin d)) (h : ∀ i j, e i < e j → e' i < e' j) :
    e = e' := by
  have hg : StrictMono (fun a => e' (e.symm a)) := by
    intro a b hab
    apply h
    simpa using hab
  have hs : Function.Surjective (fun a => e' (e.symm a)) := fun b => ⟨e (e'.symm b), by simp⟩
  have key : ∀ a, e' (e.symm a) = a := by
    intro a
    have h1 := Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective _ hg hs) a
    exact Fin.ext h1
  ext i
  have := key (e i)
  simp only [Equiv.symm_apply_apply] at this
  rw [this]

lemma diag_null {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    volume {x : Fin d → ℝ | x i = x j} = 0 := by
  set ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j with hℓ
  have hs : {x : Fin d → ℝ | x i = x j} = (LinearMap.ker ℓ : Set (Fin d → ℝ)) := by
    ext x; simp [hℓ, sub_eq_zero]
  rw [hs]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single i (1:ℝ) : Fin d → ℝ) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
  simp [hℓ, Pi.single_apply, hij] at this

lemma cell_inter_null (L : ℝ) {d : ℕ} {e e' : Equiv.Perm (Fin d)} (hne : e ≠ e') :
    volume (cellL L e ∩ cellL L e') = 0 := by
  have hex : ∃ i j, e i < e j ∧ ¬ e' i < e' j := by
    by_contra hcon
    apply hne
    apply perm_eq_of_lt
    intro i j hij
    by_contra h'
    exact hcon ⟨i, j, hij, h'⟩
  obtain ⟨i, j, h1, h2⟩ := hex
  have hij : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  apply measure_mono_null _ (diag_null hij)
  intro x hx
  exact le_antisymm (hx.1.2 i j h1.le) (hx.2.2 j i (not_lt.1 h2))

lemma piCL_apply {d : ℕ} (e : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (a : Fin d) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e x) a = x (e.symm a) := by
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]

lemma cell_eq_preimage (L : ℝ) {d : ℕ} (e : Equiv.Perm (Fin d)) :
    cellL L e = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ⁻¹' cellL L 1 := by
  ext x
  simp only [cellL, mem_preimage, mem_setOf_eq, piCL_apply, Equiv.Perm.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => h1 _, fun a b hab => h2 _ _ (by simpa using hab)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by simpa using h1 (e i), fun i j hij => by simpa using h2 (e i) (e j) hij⟩

/-- sorting: a symmetric integrand over the box is `n!` times its integral over one cell -/
theorem box_lint (L : ℝ) {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsym : ∀ (e : Equiv.Perm (Fin n)) x, f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = f x) :
    ∫⁻ x in box L n, f x = (n.factorial : ℝ≥0∞) * ∫⁻ x in cellL L 1, f x := by
  rw [box_eq_iUnion, lintegral_iUnion₀ (fun e => (cellL_meas L e).nullMeasurableSet)
    (fun e e' hne => cell_inter_null L hne) f, tsum_fintype]
  have hc : ∀ e : Equiv.Perm (Fin n), ∫⁻ x in cellL L e, f x = ∫⁻ x in cellL L 1, f x := by
    intro e
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
    rw [cell_eq_preimage L e]
    have := hmp.setLIntegral_comp_preimage (cellL_meas L 1) hf
    rw [← this]
    refine setLIntegral_congr_fun ((cellL_meas L 1).preimage hmp.measurable) (fun x _ => ?_)
    exact (hsym e x).symm
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

lemma tele {m : ℕ} (x : Fin (m+1) → ℝ) :
    x 0 + ∑ k : Fin m, (x k.succ - x k.castSucc) = x (Fin.last m) := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => x i.castSucc)
    simp only [Fin.castSucc_zero] at this
    have e : ∀ k : Fin m, x k.castSucc.succ - x k.castSucc.castSucc =
        x k.succ.castSucc - x k.castSucc.castSucc := by
      intro k; rw [Fin.succ_castSucc]
    simp only [e]
    rw [← add_assoc, this]
    simp [Fin.succ_last]

def Sfun {m : ℕ} (x : Fin (m+1) → ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (x 0) (fun k : Fin m => x k.succ - x k.castSucc)

def Slin (m : ℕ) : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ) where
  toFun := Sfun
  map_add' x y := by
    ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [Sfun] <;> ring
  map_smul' c x := by
    ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [Sfun] <;> ring

lemma Slin_apply {m : ℕ} (x : Fin (m+1) → ℝ) : Slin m x = Sfun x := rfl

lemma Slin_det (m : ℕ) : LinearMap.det (Slin m) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [LinearMap.toMatrix'_apply, Slin_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Sfun]
    · simp [Sfun, Fin.ext_iff]
  · intro i j hij
    change i < j at hij
    rw [LinearMap.toMatrix'_apply, Slin_apply]
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> intro hij
    · simp only [Sfun, Fin.cons_zero]
      exact Pi.single_eq_of_ne (ne_of_lt hij) _
    · simp only [Sfun, Fin.cons_succ]
      rw [Pi.single_eq_of_ne (ne_of_lt hij),
        Pi.single_eq_of_ne (ne_of_lt (Fin.castSucc_lt_succ.trans hij)), sub_zero]

lemma Slin_mp (m : ℕ) : MeasurePreserving (Slin m) volume volume := by
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Slin m) (by rw [Slin_det]; norm_num)
  rw [Slin_det] at this
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
  exact ⟨(Slin m).continuous_of_finiteDimensional.measurable, this⟩

/-- the cumulative-sum change of variables: one sorted cell -> corner with weight `L - Σ t` -/
theorem cell_to_corner {L : ℝ} {m : ℕ} (Φ : (Fin m → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ x in cellL L (1 : Equiv.Perm (Fin (m+1))), Φ (fun k : Fin m => x k.succ - x k.castSucc) =
      ∫⁻ t in corner m L, ENNReal.ofReal (L - ∑ i, t i) * Φ t := by
  set Q : Set (Fin (m+1) → ℝ) :=
    {y | 0 ≤ y 0 ∧ (∀ k : Fin m, 0 ≤ y k.succ) ∧ y 0 + ∑ k : Fin m, y k.succ < L} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = {y : Fin (m+1) → ℝ | 0 ≤ y 0} ∩ ((⋂ k : Fin m, {y | 0 ≤ y k.succ}) ∩
        {y | y 0 + ∑ k : Fin m, y k.succ < L}) := by
      ext y; simp [hQ]
    rw [this]
    exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_pi_apply _)).inter
        (measurableSet_lt (by fun_prop) measurable_const))
  have hΦt : Measurable fun y : Fin (m+1) → ℝ => Φ (Fin.tail y) :=
    hΦ.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
  have hmem : ∀ x : Fin (m+1) → ℝ, x ∈ cellL L 1 ↔ Sfun x ∈ Q := by
    intro x
    simp only [cellL, Equiv.Perm.one_apply, mem_setOf_eq, hQ, Sfun, Fin.cons_zero, Fin.cons_succ]
    rw [tele x]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(h1 0).1, fun k => sub_nonneg.mpr (h2 _ _ (Fin.castSucc_le_succ k)),
        (h1 (Fin.last m)).2⟩
    · rintro ⟨h1, h2, h3⟩
      have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr fun k => sub_nonneg.mp (h2 k)
      exact ⟨fun i => ⟨h1.trans (hmono (Fin.zero_le i)), (hmono (Fin.le_last i)).trans_lt h3⟩,
        fun i j hij => hmono hij⟩
  have htail : ∀ x : Fin (m+1) → ℝ,
      Fin.tail (Sfun x) = fun k : Fin m => x k.succ - x k.castSucc := by
    intro x; ext k; simp [Sfun, Fin.tail]
  rw [← lintegral_indicator (cellL_meas L 1)]
  have hpt : ∀ x, (cellL L 1).indicator (fun x : Fin (m+1) → ℝ =>
      Φ (fun k : Fin m => x k.succ - x k.castSucc)) x =
      Q.indicator (fun y => Φ (Fin.tail y)) (Slin m x) := by
    intro x
    rw [Slin_apply]
    by_cases hx : x ∈ cellL L 1
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mp hx), htail]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hmem x).mpr h))]
  simp_rw [hpt]
  rw [(Slin_mp m).lintegral_comp (hΦt.indicator hQm)]
  -- split off the first coordinate
  have hvp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  have hsplit := hvp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).measurableEmbedding
    (fun p => Q.indicator (fun y => Φ (Fin.tail y))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at hsplit
  rw [hsplit]
  have hm2 : Measurable fun p : ℝ × (Fin m → ℝ) => Q.indicator (fun y => Φ (Fin.tail y))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p) :=
    (hΦt.indicator hQm).comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable
  rw [show (volume : Measure (ℝ × (Fin m → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod_symm _ hm2.aemeasurable]
  rw [← lintegral_indicator (corner_meas m L)]
  congr 1; ext t
  have hcons : ∀ a : ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (a, t) =
      (Fin.cons a t : Fin (m+1) → ℝ) := by
    intro a; ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [hcons]
  by_cases ht : ∀ i, 0 ≤ t i
  · have hfun : (fun a : ℝ => Q.indicator (fun y => Φ (Fin.tail y)) (Fin.cons a t : Fin (m+1) → ℝ)) =
        (Ico 0 (L - ∑ i, t i)).indicator (fun _ => Φ t) := by
      ext a
      by_cases ha : 0 ≤ a ∧ a < L - ∑ i, t i
      · rw [indicator_of_mem (show (Fin.cons a t : Fin (m+1) → ℝ) ∈ Q from
          ⟨by simpa using ha.1, fun k => by simpa using ht k, by simp; linarith [ha.2]⟩),
          indicator_of_mem (show a ∈ Ico 0 (L - ∑ i, t i) from ha)]
        simp [Fin.tail]
      · rw [indicator_of_notMem (show a ∉ Ico 0 (L - ∑ i, t i) from ha),
          indicator_of_notMem (fun h : (Fin.cons a t : Fin (m+1) → ℝ) ∈ Q => ha ⟨by simpa using h.1,
            by have := h.2.2; simp at this; linarith⟩)]
    rw [hfun, lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      sub_zero, mul_comm]
    by_cases hs : ∑ i, t i ≤ L
    · rw [indicator_of_mem (show t ∈ corner m L from ⟨ht, hs⟩)]
    · rw [indicator_of_notMem (fun h : t ∈ corner m L => hs h.2),
        ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
  · rw [indicator_of_notMem (fun h : t ∈ corner m L => ht h.1)]
    apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a => ?_)
    rw [indicator_of_notMem (fun h : (Fin.cons a t : Fin (m+1) → ℝ) ∈ Q =>
      ht fun k => by simpa using h.2.1 k)]
    rfl

end cells

section assembly

variable {L ε : ℝ}

lemma expG_eq : expG = exponentialGap := rfl

lemma nu_eq (n : ℕ) : nu n = Measure.pi fun _ : Fin n => exponentialGap := rfl

instance unif_fin (L : ℝ) : IsFiniteMeasure (uniformPosition L) := by
  unfold uniformPosition
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico,
    smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma mu_eq (n : ℕ) (L : ℝ) :
    Measure.pi (fun _ : Fin n => uniformPosition L) =
      ENNReal.ofReal (1 / L) ^ n • volume.restrict (box L n) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), box,
    ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [uniformPosition, Measure.smul_apply, Measure.restrict_apply (hs _), smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma cov_meas (n : ℕ) (L ε : ℝ) : Measurable (coveredLength (n := n) L ε) := by
  have hS : MeasurableSet {q : (Fin n → ℝ) × ℝ |
      q.2 ∈ Ico 0 L ∧ ∃ i : Fin n, min |q.2 - q.1 i| (L - |q.2 - q.1 i|) < ε} := by
    have : {q : (Fin n → ℝ) × ℝ |
        q.2 ∈ Ico 0 L ∧ ∃ i : Fin n, min |q.2 - q.1 i| (L - |q.2 - q.1 i|) < ε} =
        (Prod.snd ⁻¹' Ico 0 L) ∩
          ⋃ i, {q : (Fin n → ℝ) × ℝ | min |q.2 - q.1 i| (L - |q.2 - q.1 i|) < ε} := by
      ext q; simp
    rw [this]
    exact (measurableSet_Ico.preimage measurable_snd).inter
      (MeasurableSet.iUnion fun i => measurableSet_lt (by fun_prop) measurable_const)
  have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS
  exact (ENNReal.measurable_toReal.comp this :)

lemma cov_perm (n : ℕ) (L ε : ℝ) (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    coveredLength L ε (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = coveredLength L ε x := by
  unfold coveredLength
  congr 2
  ext y
  simp only [mem_setOf_eq, piCL_apply]
  constructor
  · rintro ⟨h1, i, hi⟩; exact ⟨h1, e.symm i, hi⟩
  · rintro ⟨h1, i, hi⟩; exact ⟨h1, e i, by simpa using hi⟩

/-- covered length as a function of the gap coordinates -/
def Hg (ε L : ℝ) {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  min (2 * ε) (L - ∑ i, t i) + ∑ k, min (2 * ε) (t k)

lemma Hg_meas (ε L : ℝ) (m : ℕ) : Measurable (Hg ε L (m := m)) := by
  unfold Hg; fun_prop

theorem unif_side (m : ℕ) (hL : 0 < L) (hε : 0 ≤ ε) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p, φ (coveredLength L ε p) ∂(Measure.pi fun _ : Fin (m+1) => uniformPosition L) =
      ENNReal.ofReal (1 / L) ^ (m+1) * ((m+1).factorial : ℝ≥0∞) *
        ∫⁻ t in corner m L, ENNReal.ofReal (L - ∑ i, t i) * φ (Hg ε L t) := by
  rw [mu_eq, lintegral_smul_measure, smul_eq_mul,
    box_lint L (fun x => φ (coveredLength L ε x)) (hφ.comp (cov_meas _ L ε))
      (fun e x => by simp only [cov_perm]),
    mul_assoc]
  congr 2
  rw [← cell_to_corner (L := L) (fun t => φ (Hg ε L t)) (hφ.comp (Hg_meas ε L m))]
  refine setLIntegral_congr_fun (cellL_meas L 1) (fun x hx => ?_)
  have hmono : Monotone x := fun i j hij => hx.2 i j (by simpa using hij)
  rw [cov_sorted hL hε x hmono (hx.1 0).1 (hx.1 (Fin.last m)).2]
  congr 1
  unfold Hg
  have := tele x
  congr 2
  linarith

lemma nu_ae_pos (m : ℕ) : ∀ᵐ z ∂nu (m+1), (∀ i, 0 ≤ z i) ∧ 0 < ∑ i, z i := by
  classical
  set B : Set (Fin (m+1) → ℝ) := {z | ¬ ((∀ i, 0 ≤ z i) ∧ 0 < ∑ i, z i)} with hB
  have hBm : MeasurableSet B := by
    have : B = ({z : Fin (m+1) → ℝ | ∀ i, 0 ≤ z i} ∩ {z | 0 < ∑ i, z i})ᶜ := by
      ext z; simp [hB]
    rw [this]
    refine MeasurableSet.compl ((?_ : MeasurableSet {z : Fin (m+1) → ℝ | ∀ i, 0 ≤ z i}).inter
      (measurableSet_lt measurable_const (by fun_prop)))
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  rw [ae_iff]
  change nu (m+1) B = 0
  rw [← lintegral_indicator_one hBm, nu_lint _ _ (measurable_one.indicator hBm)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [Measure.ae_ne (volume : Measure (Fin (m+1) → ℝ)) 0] with z hz
  by_cases hzB : z ∈ B
  · rw [indicator_of_mem hzB]
    by_cases hp : ∀ i, 0 ≤ z i
    · exfalso
      apply hz
      have hs : ∑ i, z i ≤ 0 := by
        by_contra h; exact hzB ⟨hp, lt_of_not_ge h⟩
      have h0 : ∀ i ∈ Finset.univ, z i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp
          (le_antisymm hs (Finset.sum_nonneg fun i _ => hp i))
      ext i; exact h0 i (Finset.mem_univ i)
    · simp [rho_of_neg hp]
  · rw [indicator_of_notMem hzB]; simp

lemma G_perm (n : ℕ) (L ε : ℝ) (e : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    lengthFromGaps L ε (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e z) = lengthFromGaps L ε z := by
  unfold lengthFromGaps
  simp only [piCL_apply]
  rw [Equiv.sum_comp e.symm (fun j => z j)]
  exact Equiv.sum_comp e.symm (fun i => min (2 * ε) (L * z i / ∑ j, z j))

lemma G_meas (n : ℕ) (L ε : ℝ) : Measurable (lengthFromGaps (n := n) L ε) := by
  unfold lengthFromGaps; fun_prop

lemma sum_perm (n : ℕ) (e : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    ∑ i, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e z) i = ∑ i, z i := by
  simp only [piCL_apply]; exact Equiv.sum_comp e.symm z

theorem exp_side (m : ℕ) (hL : 0 < L) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, φ (lengthFromGaps L ε z) ∂nu (m+1) =
      ((m+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (m.factorial / L^m) *
        ∫⁻ t in corner m L, ENNReal.ofReal ((L - ∑ i, t i) / L) * φ (Hg ε L t) := by
  have hf : ∀ k : Fin (m+1), Measurable fun z : Fin (m+1) → ℝ =>
      ENNReal.ofReal (z k / ∑ i, z i) * φ (lengthFromGaps L ε z) := fun k =>
    (by fun_prop : Measurable fun z : Fin (m+1) → ℝ => ENNReal.ofReal (z k / ∑ i, z i)).mul
      (hφ.comp (G_meas _ L ε))
  have step1 : ∫⁻ z, φ (lengthFromGaps L ε z) ∂nu (m+1) =
      ∑ k : Fin (m+1), ∫⁻ z, ENNReal.ofReal (z k / ∑ i, z i) * φ (lengthFromGaps L ε z) ∂nu (m+1) := by
    rw [← lintegral_finsetSum _ (fun k _ => hf k)]
    apply lintegral_congr_ae
    filter_upwards [nu_ae_pos m] with z hz
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hz.1 k) hz.2.le),
      ← Finset.sum_div, div_self hz.2.ne', ENNReal.ofReal_one, one_mul]
  have step2 : ∀ k : Fin (m+1),
      ∫⁻ z, ENNReal.ofReal (z k / ∑ i, z i) * φ (lengthFromGaps L ε z) ∂nu (m+1) =
      ∫⁻ z, ENNReal.ofReal (z 0 / ∑ i, z i) * φ (lengthFromGaps L ε z) ∂nu (m+1) := by
    intro k
    set e : Equiv.Perm (Fin (m+1)) := Equiv.swap 0 k with he
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) (nu (m+1)) (nu (m+1)) :=
      measurePreserving_piCongrLeft (fun _ : Fin (m+1) => expG) e
    rw [← hmp.lintegral_comp (hf 0)]
    congr 1; ext z
    rw [sum_perm, G_perm, piCL_apply]
    congr 3
    try simp [he, Equiv.swap_apply_left]
  rw [step1, Finset.sum_congr rfl (fun k _ => step2 k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  -- claimB with F g = ofReal (g 0 / L) * φ (Σ min (2ε) (g k))
  set F : (Fin (m+1) → ℝ) → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (g 0 / L) * φ (∑ k, min (2 * ε) (g k)) with hF
  have hFm : Measurable F := by
    simp only [hF]
    exact (by fun_prop : Measurable fun g : Fin (m+1) → ℝ => ENNReal.ofReal (g 0 / L)).mul
      (hφ.comp (by fun_prop))
  have hB := claimB m hL F hFm
  have hpt : ∀ z : Fin (m+1) → ℝ, F ((L / ∑ i, z i) • z) =
      ENNReal.ofReal (z 0 / ∑ i, z i) * φ (lengthFromGaps L ε z) := by
    intro z
    simp only [hF, Pi.smul_apply, smul_eq_mul, lengthFromGaps]
    congr 2
    · field_simp
    · congr 1; ext k; congr 1; ring
  simp_rw [hpt] at hB
  rw [hB, mul_assoc]
  congr 2
  refine setLIntegral_congr_fun (corner_meas m L) (fun t _ => ?_)
  simp only [hF, Fin.cons_zero, Hg, Fin.sum_univ_succ, Fin.cons_succ]

theorem partA (n : ℕ) (hL : 0 < L) (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε) =
      (Measure.pi fun _ : Fin n => exponentialGap).map (lengthFromGaps L ε) := by
  cases n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac' (cov_meas _ L ε),
      Measure.map_dirac' (G_meas _ L ε)]
    congr 1
    simp [coveredLength, lengthFromGaps]
  | succ m =>
    ext S hS
    rw [Measure.map_apply (cov_meas _ L ε) hS, Measure.map_apply (G_meas _ L ε) hS,
      ← lintegral_indicator_one (hS.preimage (cov_meas _ L ε)),
      ← lintegral_indicator_one (hS.preimage (G_meas _ L ε)), ← nu_eq]
    have e1 : ∀ p : Fin (m+1) → ℝ, (coveredLength L ε ⁻¹' S).indicator 1 p =
        S.indicator (1 : ℝ → ℝ≥0∞) (coveredLength L ε p) := fun p => rfl
    have e2 : ∀ z : Fin (m+1) → ℝ, (lengthFromGaps L ε ⁻¹' S).indicator 1 z =
        S.indicator (1 : ℝ → ℝ≥0∞) (lengthFromGaps L ε z) := fun z => rfl
    simp_rw [e1, e2]
    rw [unif_side m hL hε _ (measurable_one.indicator hS), exp_side m hL _ (measurable_one.indicator hS)]
    have hint : ∫⁻ t in corner m L, ENNReal.ofReal ((L - ∑ i, t i) / L) *
          S.indicator 1 (Hg ε L t) =
        ENNReal.ofReal (1 / L) * ∫⁻ t in corner m L, ENNReal.ofReal (L - ∑ i, t i) *
          S.indicator 1 (Hg ε L t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (corner_meas m L) (fun t ht => ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    rw [hint, ← mul_assoc]
    congr 1
    rw [Nat.factorial_succ, ← ENNReal.ofReal_pow (by positivity)]
    rw [show (((m+1) * m.factorial : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((m:ℝ)+1) * m.factorial) by
        rw [← ENNReal.ofReal_natCast]; push_cast; ring_nf,
      show ((m+1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m:ℝ)+1) by
        rw [← ENNReal.ofReal_natCast]; push_cast; ring_nf]
    rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ (1 / L) ^ (m + 1) by positivity),
      ← ENNReal.ofReal_mul (show (0:ℝ) ≤ (m:ℝ) + 1 by positivity),
      ← ENNReal.ofReal_mul (show (0:ℝ) ≤ ((m:ℝ) + 1) * (m.factorial / L ^ m) by positivity)]
    congr 1
    rw [div_pow, one_pow, pow_succ]
    field_simp

end assembly

section volumes

lemma expG_univ : expG Set.univ = 1 := by
  rw [expG, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : r = (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-x))) := by
    ext x; unfold r; by_cases h : 0 ≤ x <;> simp [h]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici 0) := by
    have := (exp_neg_integrableOn_Ioi 0 one_pos).congr_set_ae Ioi_ae_eq_Ici.symm
    simpa using this
  rw [this, lintegral_indicator measurableSet_Ici, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (Real.exp_pos _).le), integral_Ici_eq_integral_Ioi,
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

lemma nu_univ (n : ℕ) : nu n Set.univ = 1 := by
  rw [nu, ← Set.pi_univ, Measure.pi_pi]
  simp [expG_univ]

lemma corner_vol (m : ℕ) {s : ℝ} (hs : 0 < s) :
    volume (corner m s) = ENNReal.ofReal (s ^ m / m.factorial) := by
  have h := claimB m hs (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    nu_univ] at h
  have hc : ENNReal.ofReal (s ^ m / m.factorial) * ENNReal.ofReal (m.factorial / s ^ m) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [div_mul_div_comm, mul_comm (s ^ m), div_self (by positivity), ENNReal.ofReal_one]
  calc volume (corner m s) = 1 * volume (corner m s) := (one_mul _).symm
    _ = ENNReal.ofReal (s ^ m / m.factorial) *
        (ENNReal.ofReal (m.factorial / s ^ m) * volume (corner m s)) := by rw [← hc, mul_assoc]
    _ = ENNReal.ofReal (s ^ m / m.factorial) := by rw [← h, mul_one]

lemma coord_null {m : ℕ} (j : Fin m) : volume {h : Fin m → ℝ | h j = 0} = 0 := by
  set ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j with hℓ
  have hs : {h : Fin m → ℝ | h j = 0} = (LinearMap.ker ℓ : Set (Fin m → ℝ)) := by
    ext x; simp [hℓ]
  rw [hs]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single j (1:ℝ) : Fin m → ℝ) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
  simp [hℓ] at this

lemma sum_null {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : volume {h : Fin m → ℝ | ∑ i, h i = s} = 0 := by
  set ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i with hℓ
  have hℓa : ∀ h, ℓ h = ∑ i, h i := by intro h; simp [hℓ]
  set i0 : Fin m := ⟨0, hm⟩
  set p : Fin m → ℝ := Pi.single i0 s with hp
  have hps : ∑ i, p i = s := by simp [hp]
  have hset : {h : Fin m → ℝ | ∑ i, h i = s} =
      (fun h => h + (-p)) ⁻¹' (LinearMap.ker ℓ : Set (Fin m → ℝ)) := by
    ext h
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hℓa,
      Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, hps]
    constructor <;> intro h1 <;> linarith
  rw [hset, measure_preimage_add_right]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single i0 (1:ℝ) : Fin m → ℝ) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
  simp [hℓa] at this

/-- volume of the part of the corner where the gaps in `J` exceed `a` -/
theorem key_vol {m : ℕ} (hm : 1 ≤ m) {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (J : Finset (Fin (m+1))) :
    volume {t ∈ corner m L | ∀ k ∈ J, a < (Fin.cons (L - ∑ i, t i) t : Fin (m+1) → ℝ) k} =
      ENNReal.ofReal (max 0 (L - J.card * a) ^ m / m.factorial) := by
  classical
  set v : Fin m → ℝ := fun j => if j.succ ∈ J then a else 0 with hv
  set c0 : ℝ := if (0 : Fin (m+1)) ∈ J then a else 0 with hc0
  have hcard : (J.card : ℝ) * a = c0 + ∑ j, v j := by
    have : (J.card : ℝ) = ∑ k : Fin (m+1), if k ∈ J then (1:ℝ) else 0 := by
      rw [Finset.sum_boole]; simp
    rw [this, Fin.sum_univ_succ, add_mul, Finset.sum_mul]
    simp only [hc0, hv]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
  set s := L - J.card * a with hsdef
  set A := {t ∈ corner m L | ∀ k ∈ J, a < (Fin.cons (L - ∑ i, t i) t : Fin (m+1) → ℝ) k}
    with hA
  set A2 := (fun h => h + v) ⁻¹' A with hA2
  have hvol : volume A = volume A2 := by
    rw [hA2, measure_preimage_add_right]
  have hmemA2 : ∀ h : Fin m → ℝ, h ∈ A2 ↔
      (∀ j, 0 ≤ h j + v j) ∧ ∑ j, (h j + v j) ≤ L ∧
        ((0 : Fin (m+1)) ∈ J → a < L - ∑ j, (h j + v j)) ∧ ∀ j, j.succ ∈ J → a < h j + v j := by
    intro h
    simp only [hA2, hA, corner, mem_preimage, mem_setOf_eq, Pi.add_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h0 => by simpa using h3 0 h0, fun j hj => by simpa using h3 j.succ hj⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, fun k hk => ?_⟩
      revert hk
      refine Fin.cases (fun h0 => by simpa using h3 h0) (fun j hj => by simpa using h4 j hj) k
  have hsub : A2 ⊆ corner m s := by
    intro h hh
    obtain ⟨h1, h2, h3, h4⟩ := (hmemA2 h).mp hh
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j.succ ∈ J
      · have := h4 j hj; simp only [hv, if_pos hj] at this; linarith
      · have := h1 j; simp only [hv, if_neg hj] at this; linarith
    · rw [hsdef, hcard]
      rw [Finset.sum_add_distrib] at h2 h3
      by_cases h0 : (0 : Fin (m+1)) ∈ J
      · have := h3 h0; simp only [hc0, if_pos h0]; linarith
      · simp only [hc0, if_neg h0]; linarith
  have hnull : corner m s \ A2 ⊆ (⋃ j, {h : Fin m → ℝ | h j = 0}) ∪ {h | ∑ i, h i = s} := by
    intro h ⟨hc, hnA⟩
    by_contra hN
    simp only [mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists] at hN
    apply hnA
    have hpos : ∀ j, 0 < h j := fun j => lt_of_le_of_ne (hc.1 j) (fun e => hN.1 j e.symm)
    have hlt : ∑ i, h i < s := lt_of_le_of_ne hc.2 hN.2
    have hvn : ∀ j, 0 ≤ v j := fun j => by simp only [hv]; split_ifs <;> linarith
    have hc0n : 0 ≤ c0 := by simp only [hc0]; split_ifs <;> linarith
    rw [hsdef, hcard] at hlt
    refine (hmemA2 h).mpr ⟨fun j => by linarith [hpos j, hvn j], ?_, fun h0 => ?_, fun j hj => ?_⟩
    · rw [Finset.sum_add_distrib]; linarith
    · rw [Finset.sum_add_distrib]; simp only [hc0, if_pos h0] at hlt; linarith
    · simp only [hv, if_pos hj]; linarith [hpos j]
  have hNnull : volume ((⋃ j, {h : Fin m → ℝ | h j = 0}) ∪ {h | ∑ i, h i = s}) = 0 :=
    measure_union_null (measure_iUnion_null fun j => coord_null j) (sum_null hm s)
  have heq : volume A2 = volume (corner m s) := by
    apply le_antisymm (measure_mono hsub)
    calc volume (corner m s) ≤ volume (A2 ∪ (corner m s \ A2)) :=
          measure_mono (fun x hx => by by_cases h : x ∈ A2 <;> simp [h, hx])
      _ ≤ volume A2 + volume (corner m s \ A2) := measure_union_le _ _
      _ = volume A2 := by rw [measure_mono_null hnull hNnull, add_zero]
  rw [hvol, heq]
  rcases lt_or_ge 0 s with hs | hs
  · rw [corner_vol m hs, max_eq_right hs.le]
  · rw [max_eq_left hs, zero_pow (by omega), zero_div, ENNReal.ofReal_zero]
    apply measure_mono_null (t := {h : Fin m → ℝ | h ⟨0, hm⟩ = 0}) _ (coord_null _)
    intro h hh
    have h0 : ∀ i ∈ Finset.univ, h i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hh.1 i)).mp
        (le_antisymm (hh.2.trans hs) (Finset.sum_nonneg fun i _ => hh.1 i))
    exact h0 _ (Finset.mem_univ _)

end volumes

section stevens

variable {L ε : ℝ}

/-- inclusion–exclusion for a finite measure -/
theorem incl_excl {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsFiniteMeasure μ] (P : ι → α → Prop) [∀ k, DecidablePred (P k)]
    (hP : ∀ k, MeasurableSet {x | P k x}) :
    μ.real {x | ∀ k, ¬ P k x} =
      ∑ J ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ) ^ J.card * μ.real {x | ∀ k ∈ J, P k x} := by
  classical
  have hmeasJ : ∀ J : Finset ι, MeasurableSet {x | ∀ k ∈ J, P k x} := by
    intro J
    have : {x | ∀ k ∈ J, P k x} = ⋂ k ∈ J, {x | P k x} := by ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter J fun k _ => hP k
  have hmeasN : MeasurableSet {x | ∀ k, ¬ P k x} := by
    have : {x | ∀ k, ¬ P k x} = ⋂ k, {x | P k x}ᶜ := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun k => (hP k).compl
  have hreal : ∀ S : Set α, MeasurableSet S → μ.real S = ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂μ :=
    fun S hS => (integral_indicator_one hS).symm
  have hint : ∀ J : Finset ι, Integrable ({x | ∀ k ∈ J, P k x}.indicator (fun _ => (1:ℝ))) μ :=
    fun J => (integrable_const (1:ℝ)).indicator (hmeasJ J)
  rw [hreal _ hmeasN]
  simp_rw [hreal _ (hmeasJ _)]
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun J _ => (hint J).const_mul _)]
  congr 1; ext x
  have hpt : ∀ S : Set α, S.indicator (fun _ => (1:ℝ)) x = if x ∈ S then 1 else 0 := by
    intro S; by_cases h : x ∈ S <;> simp [h]
  simp only [hpt, mem_setOf_eq]
  have h1 : (if ∀ k, ¬ P k x then (1:ℝ) else 0) =
      ∏ k, ((-1) * (if P k x then (1:ℝ) else 0) + 1) := by
    rw [show (if ∀ k, ¬ P k x then (1:ℝ) else 0) = ∏ k, (if ¬ P k x then (1:ℝ) else 0) by
      rw [Finset.prod_boole]; simp]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : P k x <;> simp [h]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
  congr

theorem partC (m : ℕ) (hm : 1 ≤ m) (hL : 0 < L) (hε : 0 ≤ ε) :
    ((Measure.pi fun _ : Fin (m+1) => uniformPosition L).map (coveredLength L ε)).real {L} =
      ∑ j ∈ Finset.range (m + 1 + 1),
        (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * max 0 (1 - (j : ℝ) * (2 * ε / L)) ^ (m + 1 - 1) := by
  classical
  rw [partA _ hL hε, ← nu_eq, measureReal_def,
    Measure.map_apply (G_meas _ L ε) (measurableSet_singleton L)]
  set g : (Fin m → ℝ) → Fin (m+1) → ℝ := fun t => Fin.cons (L - ∑ i, t i) t with hg
  set S' : Set (Fin (m+1) → ℝ) := {y | ∑ k, min (2 * ε) (y k) = L} with hS'
  have hS'm : MeasurableSet S' := measurableSet_eq_fun (by fun_prop) measurable_const
  have hgm : Measurable g := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hg, Fin.cons_zero]; fun_prop
    · simp only [hg, Fin.cons_succ]; exact measurable_pi_apply j
  have hB := claimB m hL (S'.indicator 1) (measurable_one.indicator hS'm)
  have hpt : ∀ z : Fin (m+1) → ℝ, S'.indicator (1 : (Fin (m+1) → ℝ) → ℝ≥0∞) ((L / ∑ i, z i) • z) =
      (lengthFromGaps L ε ⁻¹' {L}).indicator 1 z := by
    intro z
    have heq : ∑ x, min (2 * ε) ((L / ∑ i, z i) * z x) = lengthFromGaps L ε z := by
      unfold lengthFromGaps
      exact Finset.sum_congr rfl (fun x _ => by rw [div_mul_eq_mul_div])
    have : ((L / ∑ i, z i) • z ∈ S') ↔ z ∈ lengthFromGaps L ε ⁻¹' {L} := by
      simp only [hS', mem_setOf_eq, mem_preimage, mem_singleton_iff, Pi.smul_apply, smul_eq_mul]
      rw [heq]
    by_cases h : z ∈ lengthFromGaps L ε ⁻¹' {L}
    · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.mp h'))]
  simp_rw [hpt] at hB
  rw [lintegral_indicator_one ((G_meas _ L ε) (measurableSet_singleton L))] at hB
  rw [hB]
  -- the integral over the corner is the volume of `B`
  have hcm := corner_meas m L
  have hiff : ∀ t ∈ corner m L, g t ∈ S' ↔ ∀ k, ¬ (2 * ε < g t k) := by
    intro t ht
    have hsum : ∑ k, g t k = L := by simp [hg, Fin.sum_univ_succ]
    simp only [hS', mem_setOf_eq, not_lt]
    constructor
    · intro h k
      by_contra hk
      rw [not_le] at hk
      have : ∑ j, min (2 * ε) (g t j) < ∑ j, g t j :=
        Finset.sum_lt_sum (fun j _ => min_le_right _ _)
          ⟨k, Finset.mem_univ k, by rw [min_eq_left hk.le]; exact hk⟩
      linarith
    · intro h
      rw [← hsum]
      exact Finset.sum_congr rfl fun k _ => min_eq_right (h k)
  have hBset : ∫⁻ t in corner m L, S'.indicator 1 (Fin.cons (L - ∑ i, t i) t) =
      volume {t ∈ corner m L | ∀ k, ¬ (2 * ε < g t k)} := by
    have e1 : (fun t => S'.indicator (1 : (Fin (m+1) → ℝ) → ℝ≥0∞)
        (Fin.cons (L - ∑ i, t i) t : Fin (m+1) → ℝ)) = (g ⁻¹' S').indicator 1 := by
      ext t; rfl
    rw [e1, lintegral_indicator_one (hS'm.preimage hgm), Measure.restrict_apply (hS'm.preimage hgm)]
    congr 1; ext t
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (hiff t h2).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hiff t h1).mpr h2, h1⟩
  rw [hBset, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  haveI : IsFiniteMeasure (volume.restrict (corner m L)) :=
    isFiniteMeasure_restrict.mpr (by rw [corner_vol m hL]; exact ENNReal.ofReal_ne_top)
  have hP : ∀ k, MeasurableSet {t : Fin m → ℝ | 2 * ε < g t k} := fun k =>
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp hgm)
  have hIE := incl_excl (volume.restrict (corner m L)) (fun k t => 2 * ε < g t k) hP
  have hNm : MeasurableSet {t : Fin m → ℝ | ∀ k, ¬ (2 * ε < g t k)} := by
    have : {t : Fin m → ℝ | ∀ k, ¬ (2 * ε < g t k)} = ⋂ k, {t | 2 * ε < g t k}ᶜ := by
      ext t; simp
    rw [this]; exact MeasurableSet.iInter fun k => (hP k).compl
  have hl : (volume {t ∈ corner m L | ∀ k, ¬ (2 * ε < g t k)}).toReal =
      (volume.restrict (corner m L)).real {t | ∀ k, ¬ (2 * ε < g t k)} := by
    rw [measureReal_restrict_apply hNm, measureReal_def]
    congr 2; ext t; simp only [mem_inter_iff, mem_setOf_eq]; tauto
  have hJ : ∀ J : Finset (Fin (m+1)),
      (volume.restrict (corner m L)).real {t | ∀ k ∈ J, 2 * ε < g t k} =
        max 0 (L - J.card * (2 * ε)) ^ m / m.factorial := by
    intro J
    have hJm : MeasurableSet {t : Fin m → ℝ | ∀ k ∈ J, 2 * ε < g t k} := by
      have : {t : Fin m → ℝ | ∀ k ∈ J, 2 * ε < g t k} = ⋂ k ∈ J, {t | 2 * ε < g t k} := by
        ext t; simp
      rw [this]; exact Finset.measurableSet_biInter J fun k _ => hP k
    rw [measureReal_restrict_apply hJm, measureReal_def]
    have hk := key_vol hm hL (show (0:ℝ) ≤ 2 * ε by positivity) J
    have hset : {t : Fin m → ℝ | ∀ k ∈ J, 2 * ε < g t k} ∩ corner m L =
        {t ∈ corner m L | ∀ k ∈ J, 2 * ε < (Fin.cons (L - ∑ i, t i) t : Fin (m+1) → ℝ) k} := by
      ext t; simp only [mem_inter_iff, mem_setOf_eq, hg]; tauto
    rw [hset, hk, ENNReal.toReal_ofReal (by positivity)]
  rw [hl, hIE, Finset.mul_sum]
  simp_rw [hJ]
  have halg : ∀ J : Finset (Fin (m+1)),
      (m.factorial : ℝ) / L ^ m * ((-1) ^ J.card * (max 0 (L - J.card * (2 * ε)) ^ m / m.factorial)) =
        (fun j : ℕ => (-1 : ℝ) ^ j * max 0 (1 - (j : ℝ) * (2 * ε / L)) ^ m) J.card := by
    intro J
    simp only
    have hmax : max 0 (L - J.card * (2 * ε)) / L = max 0 (1 - (J.card : ℝ) * (2 * ε / L)) := by
      rw [← max_div_div_right hL.le, zero_div]
      congr 1; field_simp
    rw [← hmax, div_pow]
    field_simp
  rw [Finset.sum_congr rfl (fun J _ => halg J),
    Finset.sum_powerset_apply_card (fun j : ℕ => (-1 : ℝ) ^ j * max 0 (1 - (j : ℝ) * (2 * ε / L)) ^ m),
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, show m + 1 - 1 = m by omega]
  ring

end stevens

section mean

variable {L ε : ℝ}

lemma unif_prob (hL : 0 < L) : IsProbabilityMeasure (uniformPosition L) := by
  refine ⟨?_⟩
  rw [uniformPosition, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ico, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_zero]
  rw [one_div, inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

lemma cd_meas (x : ℝ) : MeasurableSet {p : ℝ | min |x - p| (L - |x - p|) < ε} :=
  measurableSet_lt (by fun_prop) measurable_const

/-- the arc of points within circular distance `ε` of `x` -/
lemma arc_vol (hL : 0 < L) (hε : 0 ≤ ε) {x : ℝ} (hx : x ∈ Ico 0 L) :
    volume ({p : ℝ | min |x - p| (L - |x - p|) < ε} ∩ Ico 0 L) =
      ENNReal.ofReal (min (2 * ε) L) := by
  have h := cov_sorted (m := 0) hL hε (fun _ => x) (fun _ _ _ => le_rfl) hx.1 hx.2
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  rw [show L - x + x = L by ring] at h
  unfold coveredLength at h
  have hset : {y ∈ Ico 0 L | ∃ i : Fin 1, min |y - x| (L - |y - x|) < ε} =
      {p : ℝ | min |x - p| (L - |x - p|) < ε} ∩ Ico 0 L := by
    ext y; simp only [mem_setOf_eq, mem_inter_iff, exists_const, abs_sub_comm y x]; tauto
  rw [hset] at h
  rw [← h, measureReal_def, ENNReal.ofReal_toReal]
  exact (measure_mono inter_subset_right).trans_lt (by simp) |>.ne

lemma unif_far (hL : 0 < L) (hε : 0 ≤ ε) {x : ℝ} (hx : x ∈ Ico 0 L) :
    uniformPosition L {p : ℝ | min |x - p| (L - |x - p|) < ε}ᶜ =
      ENNReal.ofReal (1 - min (2 * ε) L / L) := by
  haveI := unif_prob hL
  rw [prob_compl_eq_one_sub (cd_meas x), uniformPosition, Measure.smul_apply,
    Measure.restrict_apply (cd_meas x), arc_vol hL hε hx, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; field_simp

theorem mean_n (n : ℕ) (hL : 0 < L) (hε : 0 ≤ ε) :
    ∫⁻ y, ENNReal.ofReal y ∂((Measure.pi fun _ : Fin n => uniformPosition L).map
        (coveredLength L ε)) =
      ENNReal.ofReal (L * (1 - (1 - min (2 * ε) L / L) ^ n)) := by
  haveI := unif_prob hL
  set μ := Measure.pi fun _ : Fin n => uniformPosition L with hμ
  rw [lintegral_map (by fun_prop) (cov_meas n L ε)]
  set T : Set ((Fin n → ℝ) × ℝ) :=
    {q | q.2 ∈ Ico 0 L ∧ ∃ i : Fin n, min |q.2 - q.1 i| (L - |q.2 - q.1 i|) < ε} with hT
  have hTm : MeasurableSet T := by
    have : T = (Prod.snd ⁻¹' Ico 0 L) ∩
        ⋃ i, {q : (Fin n → ℝ) × ℝ | min |q.2 - q.1 i| (L - |q.2 - q.1 i|) < ε} := by
      ext q; simp [hT]
    rw [this]
    exact (measurableSet_Ico.preimage measurable_snd).inter
      (MeasurableSet.iUnion fun i => measurableSet_lt (by fun_prop) measurable_const)
  have h1 : ∀ p : Fin n → ℝ, ENNReal.ofReal (coveredLength L ε p) =
      volume (Prod.mk p ⁻¹' T) := by
    intro p
    unfold coveredLength
    rw [measureReal_def, ENNReal.ofReal_toReal]
    · rfl
    · exact ((measure_mono (fun y hy => hy.1 : {y ∈ Ico 0 L | ∃ i : Fin n,
        min |y - p i| (L - |y - p i|) < ε} ⊆ Ico 0 L)).trans_lt (by simp)).ne
  simp_rw [h1]
  rw [← Measure.prod_apply hTm, Measure.prod_apply_symm hTm]
  have h2 : ∀ x : ℝ, μ ((fun p => (p, x)) ⁻¹' T) =
      (Ico 0 L).indicator (fun _ => 1 - ENNReal.ofReal (1 - min (2 * ε) L / L) ^ n) x := by
    intro x
    by_cases hx : x ∈ Ico 0 L
    · rw [indicator_of_mem hx]
      have hset : (fun p => (p, x)) ⁻¹' T =
          (Set.pi univ fun _ : Fin n => {p : ℝ | min |x - p| (L - |x - p|) < ε}ᶜ)ᶜ := by
        ext p
        simp only [hT, mem_preimage, mem_setOf_eq, mem_compl_iff, Set.mem_pi, mem_univ,
          true_implies, not_forall, not_not]
        constructor
        · rintro ⟨_, i, hi⟩; exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨hx, i, hi⟩
      rw [hset, hμ, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => (cd_meas x).compl),
        Measure.pi_pi]
      simp only [unif_far hL hε hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [indicator_of_notMem hx]
      have : (fun p => (p, x)) ⁻¹' T = ∅ := by
        ext p; simp only [hT, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx h.1
      rw [this, measure_empty]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_zero]
  have hq0 : 0 ≤ 1 - min (2 * ε) L / L := by
    rw [sub_nonneg, div_le_one hL]; exact min_le_right _ _
  have hq1 : 1 - min (2 * ε) L / L ≤ 1 := by
    have : 0 ≤ min (2 * ε) L / L := div_nonneg (le_min (by positivity) hL.le) hL.le
    linarith
  rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by
      have : (1 - min (2 * ε) L / L) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
      linarith), mul_comm]

theorem partB (hL : 0 < L) (hε : 0 ≤ ε) :
    (∫ x, x ∂poissonCoverage L ε) = L * (1 - Real.exp (-min L (2 * ε))) := by
  set q := 1 - min (2 * ε) L / L with hq
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, div_le_one hL]; exact min_le_right _ _
  have hq1 : q ≤ 1 := by
    have : 0 ≤ min (2 * ε) L / L := div_nonneg (le_min (by positivity) hL.le) hL.le
    rw [hq]; linarith
  have hnn : ∀ᵐ x ∂poissonCoverage L ε, 0 ≤ x := by
    unfold poissonCoverage
    rw [Measure.ae_sum_iff]
    intro n
    refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff (cov_meas n L ε).aemeasurable (measurableSet_Ici : MeasurableSet {x : ℝ | 0 ≤ x})]
    exact Eventually.of_forall fun p => (measureReal_nonneg : (0:ℝ) ≤ _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn aestronglyMeasurable_id]
  unfold poissonCoverage
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, mean_n _ hL hε, ← hq]
  have hLn : ((Real.toNNReal L : NNReal) : ℝ) = L := Real.coe_toNNReal L hL.le
  simp_rw [ProbabilityTheory.poissonMeasure_singleton, hLn, smul_eq_mul]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-L) * L ^ n / n.factorial) *
      ENNReal.ofReal (L * (1 - q ^ n)) =
      ENNReal.ofReal (L * Real.exp (-L) * (L ^ n / n.factorial - (L * q) ^ n / n.factorial)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow]; field_simp
  simp_rw [hterm]
  have hs1 : HasSum (fun n : ℕ => L ^ n / n.factorial) (Real.exp L) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L
  have hs2 : HasSum (fun n : ℕ => (L * q) ^ n / n.factorial) (Real.exp (L * q)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (L * q)
  have hs := (hs1.sub hs2).mul_left (L * Real.exp (-L))
  have hnn2 : ∀ n : ℕ, 0 ≤ L * Real.exp (-L) * (L ^ n / n.factorial - (L * q) ^ n / n.factorial) := by
    intro n
    have : (L * q) ^ n ≤ L ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have : (L * q) ^ n / n.factorial ≤ L ^ n / n.factorial :=
      div_le_div_of_nonneg_right this (by positivity)
    have : 0 ≤ L ^ n / n.factorial - (L * q) ^ n / n.factorial := by linarith
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hs.summable, hs.tsum_eq,
    ENNReal.toReal_ofReal (by
      have := hs.nonneg hnn2
      exact this)]
  have hmin : L * q = L - min L (2 * ε) := by
    rw [hq, min_comm]; field_simp
  rw [hmin, Real.exp_sub]
  simp only [Real.exp_neg]
  field_simp

end mean

theorem main_proof : ∀ L ε : ℝ, 0 < L → 0 ≤ ε →
      (∀ n : ℕ,
        (Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε) =
          (Measure.pi fun _ : Fin n => exponentialGap).map (lengthFromGaps L ε)) ∧
      (∫ x, x ∂poissonCoverage L ε) = L * (1 - Real.exp (-min L (2 * ε))) ∧
      ∀ n : ℕ, 2 ≤ n →
        ((Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε)).real {L} =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ j * (n.choose j : ℝ) * max 0 (1 - (j : ℝ) * (2 * ε / L)) ^ (n - 1) := by
  intro L ε hL hε
  refine ⟨fun n => partA n hL hε, partB hL hε, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact partC m (by omega) hL hε


end OMA.P_mo_154151

theorem OMA.solution : type_of% @OMA.S_mo_154151.main := by
  exact OMA.P_mo_154151.main_proof
