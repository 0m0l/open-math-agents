import OMAStatements.S_mo_195091
import Mathlib

open Filter MeasureTheory OMA.S_mo_195091

private lemma normSq_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ normSq n x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hasDerivAt_heatK_t (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    HasDerivAt (fun s => heatK n s x)
      ((-(n : ℝ) / (2 * t) + normSq n x / (4 * t ^ 2)) * heatK n t x) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t :=
    ((hasDerivAt_id' t).const_mul (4 * Real.pi)).congr_deriv (by ring)
  have hpre : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-((n : ℝ) / 2)))
      ((-((n : ℝ) / 2)) * (4 * Real.pi * t) ^ (-((n : ℝ) / 2) - 1) * (4 * Real.pi)) t :=
    (hlin.rpow_const (p := -((n : ℝ) / 2)) (Or.inl h4pt.ne')).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ => -normSq n x / (4 * s)) (normSq n x / (4 * t ^ 2)) t := by
    have hd : HasDerivAt (fun s : ℝ => 4 * s) 4 t :=
      ((hasDerivAt_id' t).const_mul 4).congr_deriv (by ring)
    exact ((hasDerivAt_const t (-normSq n x)).div hd (by positivity)).congr_deriv (by
      field_simp [ht.ne']; ring)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-normSq n x / (4 * s)))
      (Real.exp (-normSq n x / (4 * t)) * (normSq n x / (4 * t ^ 2))) t :=
    harg.exp
  refine (hpre.mul hexp).congr_deriv ?_
  have hrp : (4 * Real.pi * t) ^ (-((n : ℝ) / 2) - 1) * (4 * Real.pi) =
      (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) / t := by
    have hsplit : (4 * Real.pi * t) ^ (-((n : ℝ) / 2) - 1) =
        (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * (4 * Real.pi * t)⁻¹ := by
      rw [← Real.rpow_neg_one (4 * Real.pi * t), ← Real.rpow_add h4pt]; rfl
    rw [hsplit]; field_simp [hpi.ne', ht.ne']
  unfold heatK
  calc (-((n : ℝ) / 2)) * (4 * Real.pi * t) ^ (-((n : ℝ) / 2) - 1) * (4 * Real.pi) *
          Real.exp (-normSq n x / (4 * t)) +
        (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          (Real.exp (-normSq n x / (4 * t)) * (normSq n x / (4 * t ^ 2)))
      = (-((n : ℝ) / 2)) * ((4 * Real.pi * t) ^ (-((n : ℝ) / 2) - 1) * (4 * Real.pi)) *
          Real.exp (-normSq n x / (4 * t)) +
        (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          (Real.exp (-normSq n x / (4 * t)) * (normSq n x / (4 * t ^ 2))) := by ring
    _ = (-((n : ℝ) / 2)) * ((4 * Real.pi * t) ^ (-((n : ℝ) / 2)) / t) *
          Real.exp (-normSq n x / (4 * t)) +
        (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          (Real.exp (-normSq n x / (4 * t)) * (normSq n x / (4 * t ^ 2))) := by rw [hrp]
    _ = (-(n : ℝ) / (2 * t) + normSq n x / (4 * t ^ 2)) *
          ((4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * Real.exp (-normSq n x / (4 * t))) := by
        field_simp [ht.ne']

private lemma hasDerivAt_normSq_coord (n : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => normSq n (Function.update x j s)) (2 * x j) (x j) := by
  have hfn : (fun s : ℝ => normSq n (Function.update x j s)) =
      fun s => (∑ k ∈ Finset.univ.erase j, x k ^ 2) + s ^ 2 := by
    ext s; simp only [normSq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hs : ∑ k ∈ Finset.univ.erase j, (Function.update x j s k) ^ 2 =
        ∑ k ∈ Finset.univ.erase j, x k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hs]; ring
  rw [hfn]
  exact (((hasDerivAt_id' (x j)).pow 2).const_add _).congr_deriv (by ring)

private lemma lap_heatK (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    lap n (heatK n t) x = (-(n : ℝ) / (2 * t) + normSq n x / (4 * t ^ 2)) * heatK n t x := by
  have hpd1 : ∀ j : Fin n, pDeriv n j (heatK n t) = fun y => -(y j / (2 * t)) * heatK n t y := by
    intro j; ext y
    have harg : HasDerivAt (fun s : ℝ => -normSq n (Function.update y j s) / (4 * t))
        (-(y j / (2 * t))) (y j) :=
      (((hasDerivAt_normSq_coord n j y).neg).div_const (4 * t)).congr_deriv (by field_simp [ht.ne']; ring)
    have h := (harg.exp).const_mul ((4 * Real.pi * t) ^ (-((n : ℝ) / 2)))
    rw [pDeriv, show (fun s => heatK n t (Function.update y j s)) =
        fun s => (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) *
          Real.exp (-normSq n (Function.update y j s) / (4 * t)) from rfl, h.deriv,
      Function.update_eq_self]
    unfold heatK; ring
  have hpd2 : ∀ j : Fin n, pDeriv n j (pDeriv n j (heatK n t)) x =
      (-(1 / (2 * t)) + x j ^ 2 / (4 * t ^ 2)) * heatK n t x := by
    intro j
    rw [hpd1 j, pDeriv]
    have harg : HasDerivAt (fun s : ℝ => -normSq n (Function.update x j s) / (4 * t))
        (-(x j / (2 * t))) (x j) :=
      (((hasDerivAt_normSq_coord n j x).neg).div_const (4 * t)).congr_deriv (by field_simp [ht.ne']; ring)
    have hk : HasDerivAt (fun s : ℝ => heatK n t (Function.update x j s))
        (-(x j / (2 * t)) * heatK n t x) (x j) :=
      ((harg.exp).const_mul ((4 * Real.pi * t) ^ (-((n : ℝ) / 2)))).congr_deriv (by
        rw [Function.update_eq_self]; unfold heatK; ring)
    have hlin : HasDerivAt (fun s : ℝ => -(Function.update x j s j / (2 * t))) (-(1 / (2 * t))) (x j) := by
      have hfn : (fun s : ℝ => -(Function.update x j s j / (2 * t))) = fun s => -(s / (2 * t)) := by
        ext s; simp
      rw [hfn]
      exact (((hasDerivAt_id' (x j)).div_const (2 * t)).neg).congr_deriv (by ring)
    have hmul := (hlin.mul hk).deriv
    change deriv (fun s => -(Function.update x j s j / (2 * t)) * heatK n t (Function.update x j s)) (x j) = _ at hmul
    rw [hmul, Function.update_self, Function.update_eq_self]
    field_simp [ht.ne']; ring
  rw [lap, Finset.sum_congr rfl fun j _ => hpd2 j, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  change ((n : ℝ) * -(1 / (2 * t)) + normSq n x / (4 * t ^ 2)) * heatK n t x = _
  congr 1; field_simp [ht.ne']

private lemma rpow_neg_half_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * Real.sqrt a = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_195091.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Positivity, L^inf bound, scaling, heat equation, decay
    intro n t lam x ht hlam
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4pt : 0 < 4 * Real.pi * t := by positivity
    have hpre_pos : 0 < (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos h4pt _
    refine ⟨mul_pos hpre_pos (Real.exp_pos _), ?_, ?_, ?_, ?_, ?_⟩
    · have hexp_le : Real.exp (-normSq n x / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (normSq_nonneg n x)) (by positivity))
      calc heatK n t x
          ≤ (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le hpre_pos.le
        _ = (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) := mul_one _
    · simp [heatK, normSq]
    · unfold heatK
      have hns : normSq n (lam • x) = lam ^ 2 * normSq n x := by
        simp only [normSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hpre : (4 * Real.pi * (lam ^ 2 * t)) ^ (-((n : ℝ) / 2)) =
          lam ^ (-(n : ℝ)) * (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) := by
        rw [show 4 * Real.pi * (lam ^ 2 * t) = lam ^ 2 * (4 * Real.pi * t) by ring,
          Real.mul_rpow (sq_nonneg lam) h4pt.le, ← Real.rpow_natCast lam 2,
          ← Real.rpow_mul hlam.le]
        congr 2; push_cast; ring
      have harg : -normSq n (lam • x) / (4 * (lam ^ 2 * t)) = -normSq n x / (4 * t) := by
        rw [hns]; field_simp [hlam.ne', ht.ne']
      rw [hpre, harg]; ring
    · rw [(hasDerivAt_heatK_t n ht x).deriv, lap_heatK n ht x]
    · intro hn
      have hp : 0 < (n : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hpre0 : Tendsto (fun s : ℝ => (4 * Real.pi * s) ^ (-((n : ℝ) / 2))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hp).comp (Filter.tendsto_id.const_mul_atTop (by positivity : 0 < 4 * Real.pi))
      refine squeeze_zero' ?_ ?_ hpre0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hexp_le : Real.exp (-normSq n x / (4 * s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (normSq_nonneg n x)) (by positivity))
        calc heatK n s x
            ≤ (4 * Real.pi * s) ^ (-((n : ℝ) / 2)) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (Real.rpow_pos_of_pos (by positivity) _).le
          _ = (4 * Real.pi * s) ^ (-((n : ℝ) / 2)) := mul_one _
  · -- (2) 1D mass normalization and Chapman-Kolmogorov semigroup identity
    intro s t x hs ht
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨?_, ?_⟩
    · have hfn : (fun y : ℝ => heatK1 t y) = fun y => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * t)) * y ^ 2) := by
        ext y; unfold heatK1; congr 2; ring
      rw [hfn, integral_const_mul, integral_gaussian (1 / (4 * t))]
      rw [show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp [ht.ne']]
      exact rpow_neg_half_mul_sqrt (by positivity)
    · set a : ℝ := (s + t) / (4 * s * t)
      set m : ℝ := t * x / (s + t)
      have ha_pos : 0 < a := by positivity
      have hsq : ∀ y : ℝ, -(x - y) ^ 2 / (4 * s) + -y ^ 2 / (4 * t) =
          -x ^ 2 / (4 * (s + t)) + -a * (y - m) ^ 2 := fun y => by
        dsimp only [a, m]
        have hst : s + t ≠ 0 := by linarith
        field_simp [hs.ne', ht.ne', hst]; ring
      have hfn : (fun y : ℝ => heatK1 s (x - y) * heatK1 t y) =
          fun y => ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-x ^ 2 / (4 * (s + t)))) * Real.exp (-a * (y - m) ^ 2) := by
        ext y; unfold heatK1
        calc (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * s)) *
              ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-y ^ 2 / (4 * t)))
            = (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-(x - y) ^ 2 / (4 * s) + -y ^ 2 / (4 * t)) := by
              rw [Real.exp_add]; ring
          _ = (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-x ^ 2 / (4 * (s + t)) + -a * (y - m) ^ 2) := by rw [hsq y]
          _ = _ := by rw [Real.exp_add]; ring
      rw [hfn, integral_const_mul]
      have hshift : ∫ y : ℝ, Real.exp (-a * (y - m) ^ 2) = Real.sqrt (Real.pi / a) := by
        rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) m]
        exact integral_gaussian a
      rw [hshift]
      have hpre : (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.pi / a) = (4 * Real.pi * (s + t)) ^ (-(1 / 2 : ℝ)) := by
        have hst_pos : 0 < s + t := by linarith
        have h1 : Real.pi / a = (4 * Real.pi * s) * (4 * Real.pi * t) / (4 * Real.pi * (s + t)) := by
          dsimp only [a]; field_simp [hpi.ne', hs.ne', ht.ne', hst_pos.ne']
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
        have hcs := rpow_neg_half_mul_sqrt (show 0 < 4 * Real.pi * s by positivity)
        have hct := rpow_neg_half_mul_sqrt (show 0 < 4 * Real.pi * t by positivity)
        have hsqrt_st : Real.sqrt (4 * Real.pi * (s + t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hinv : (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ = (4 * Real.pi * (s + t)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
        calc (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
              (Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) / Real.sqrt (4 * Real.pi * (s + t)))
            = ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (4 * Real.pi * s)) *
              ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (4 * Real.pi * t)) *
              (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ := by ring
          _ = (4 * Real.pi * (s + t)) ^ (-(1 / 2 : ℝ)) := by rw [hcs, hct, one_mul, one_mul, hinv]
      unfold heatK1
      calc (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-x ^ 2 / (4 * (s + t))) * Real.sqrt (Real.pi / a)
          = ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (Real.pi / a)) * Real.exp (-x ^ 2 / (4 * (s + t))) := by ring
        _ = (4 * Real.pi * (s + t)) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * (s + t))) := by rw [hpre]
  · -- (3) Damped heat kernel / Schrodinger barrier
    intro n c V t x ht
    dsimp only
    have hdt : deriv (fun s => Real.exp (-c * s) * heatK n s x) t =
        -c * (Real.exp (-c * t) * heatK n t x) + Real.exp (-c * t) * deriv (fun s => heatK n s x) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * t)) t :=
        (((hasDerivAt_id' t).const_mul (-c)).exp).congr_deriv (by ring)
      have hk := hasDerivAt_heatK_t n ht x
      have hmul := (he.mul hk).deriv
      change deriv (fun s => Real.exp (-c * s) * heatK n s x) t = _ at hmul
      rw [hmul, hk.deriv]; ring
    have hlap_u : lap n (fun z => Real.exp (-c * t) * heatK n t z) x =
        Real.exp (-c * t) * lap n (heatK n t) x := by
      unfold lap
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : pDeriv n j (fun z => Real.exp (-c * t) * heatK n t z) =
          fun y => Real.exp (-c * t) * pDeriv n j (heatK n t) y := by
        ext y; exact deriv_const_mul_field (Real.exp (-c * t))
      rw [h1]; exact deriv_const_mul_field (Real.exp (-c * t))
    have hpd_eq : deriv (fun s => heatK n s x) t = lap n (heatK n t) x := by
      rw [(hasDerivAt_heatK_t n ht x).deriv, lap_heatK n ht x]
    have hzero : deriv (fun s => Real.exp (-c * s) * heatK n s x) t -
        lap n (fun z => Real.exp (-c * t) * heatK n t z) x +
        c * (Real.exp (-c * t) * heatK n t x) = 0 := by
      rw [hdt, hlap_u, hpd_eq]; ring
    refine ⟨hzero, ?_⟩
    intro hcV
    have hu_nn : 0 ≤ Real.exp (-c * t) * heatK n t x :=
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_pos_of_pos (by positivity [Real.pi_pos]) _).le (Real.exp_pos _).le)
    nlinarith
