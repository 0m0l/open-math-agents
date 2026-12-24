import OMAStatements.S_mo_110994
import Mathlib

namespace OMA.P110994
open OMA.S_mo_110994 MeasureTheory Set

noncomputable def E (m : ℤ) (t : ℝ) : ℂ := Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)

theorem E_cont (m : ℤ) : Continuous (E m) := by unfold E; fun_prop

theorem E_add (m n : ℤ) (t : ℝ) : E (m + n) t = E m t * E n t := by
  unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem E_conj (m : ℤ) (t : ℝ) : (starRingEnd ℂ) (E m t) = E (-m) t := by
  unfold E; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast; ring

theorem integral_E (m : ℤ) : ∫ t in (0:ℝ)..1, E m t = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [E]
  · have hc : (-2 * Real.pi * (m : ℂ) * Complex.I) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have : (fun t : ℝ => E m t) = fun t : ℝ => Complex.exp ((-2 * Real.pi * (m : ℂ) * Complex.I) * t) := by
      funext t; unfold E; congr 1; ring
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (-2 * Real.pi * (m : ℂ) * Complex.I * ((1:ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

theorem ii_shift (f : ℝ → ℂ) (hfi : ∀ a b, IntervalIntegrable f volume a b) (r : ℕ) (hr : 0 < r)
    (j : ℕ) : IntervalIntegrable (fun x => f ((x + (j:ℝ)) / (r:ℝ))) volume 0 1 := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : IntervalIntegrable (fun y => f (y + (j:ℝ) / r)) volume 0 (1 / r) := by
    have := (hfi (0 + (j:ℝ)/r) (1/r + (j:ℝ)/r)).comp_add_right ((j:ℝ)/r)
    simpa using this
  have h2 := h1.comp_mul_left (c := 1 / (r:ℝ))
  have e1 : (0:ℝ) / (1 / (r:ℝ)) = 0 := by simp
  have e2 : (1 / (r:ℝ)) / (1 / (r:ℝ)) = 1 := div_self (by positivity)
  rw [e1, e2] at h2
  refine h2.congr ?_
  intro x _
  simp only
  congr 1
  field_simp

theorem E_ii (m : ℤ) (a b : ℝ) : IntervalIntegrable (E m) MeasureTheory.volume a b :=
  (E_cont m).intervalIntegrable a b

theorem parseval {n : ℕ} (c : Fin n → ℂ) (s : Fin n → ℤ) (hs : Function.Injective s) :
    ∫ x in (0:ℝ)..1, ‖∑ i, c i * E (s i) x‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h1 : ∀ x : ℝ, ((‖∑ i, c i * E (s i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (c i * (starRingEnd ℂ) (c j)) * E (s i - s j) x := by
    intro x
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, E_conj, sub_eq_add_neg, E_add]; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr (fun x _ => h1 x)]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x => ∑ j, c i * (starRingEnd ℂ) (c j) * E (s i - s j) x) (fun i _ =>
    (continuous_finsetSum _ (fun j _ => continuous_const.mul (E_cont _))).intervalIntegrable 0 1)]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum
    (f := fun j x => c i * (starRingEnd ℂ) (c j) * E (s i - s j) x)
    (fun j _ => (E_ii _ 0 1).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_E, sub_eq_zero]
  rw [Finset.sum_eq_single i]
  · simp [Complex.mul_conj']
  · intro j _ hji; rw [if_neg (fun h => hji (hs h).symm)]; simp
  · intro h; exact absurd (Finset.mem_univ i) h

end OMA.P110994

open OMA.S_mo_110994 OMA.P110994 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_110994.main := by
  intro f hper hint ⟨B, hB⟩ r hr
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrpos : (0:ℝ) < r := by exact_mod_cast hr
  have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hfi : ∀ a b, IntervalIntegrable f volume a b := by
    have := hper.intervalIntegrable one_ne_zero (t := 0) (by simpa using hint)
    exact this
  have hcoeffE : ∀ g : ℝ → ℂ, ∀ k : ℤ, coeff g k = ∫ t in (0:ℝ)..1, g t * E k t := fun g k => rfl
  -- cells
  let a : ℕ → ℝ := fun j => (j:ℝ) / r
  have ha0 : a 0 = 0 := by simp [a]
  have har : a r = 1 := by simp [a, div_self hr']
  have hfEi : ∀ (m : ℤ) (x y : ℝ), IntervalIntegrable (fun t => f t * E m t) volume x y :=
    fun m x y => (hfi x y).mul_continuousOn (E_cont m).continuousOn
  -- claim 1
  have claim1 : ∀ k : ℤ, coeff (average f r) k = coeff f ((r : ℤ) * k) := by
    intro k
    rw [hcoeffE, hcoeffE]
    have step : ∀ x : ℝ, average f r x * E k x =
        ∑ j : Fin r, (1 / (r:ℂ)) * (f ((x + (j.val:ℝ)) / r) * E k x) := by
      intro x
      unfold OMA.S_mo_110994.average
      rw [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [intervalIntegral.integral_congr (fun x _ => step x)]
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      ((ii_shift f hfi r hr j.val).mul_continuousOn (E_cont k).continuousOn).const_mul _)]
    have hpiece : ∀ j : ℕ, ∫ x in (0:ℝ)..1, (1 / (r:ℂ)) * (f ((x + (j:ℝ)) / r) * E k x) =
        ∫ t in a j..a (j+1), f t * E ((r:ℤ) * k) t := by
      intro j
      rw [intervalIntegral.integral_const_mul]
      have hφ : ∀ x : ℝ, f ((x + (j:ℝ)) / r) * E k x =
          (fun t => f t * E ((r:ℤ) * k) t) (x / r + (j:ℝ) / r) := by
        intro x
        simp only
        have e1 : (x + (j:ℝ)) / r = x / r + (j:ℝ) / r := by ring
        rw [e1]
        congr 1
        unfold E
        have : Complex.exp (-2 * Real.pi * ((k * j : ℤ) : ℂ) * Complex.I) = 1 := by
          have := Complex.exp_int_mul_two_pi_mul_I (-(k * j))
          rw [← this]; congr 1; push_cast; ring
        rw [← mul_one (Complex.exp (-2 * Real.pi * (k:ℂ) * (x:ℂ) * Complex.I)), ← this,
          ← Complex.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [intervalIntegral.integral_congr (fun x _ => hφ x)]
      rw [intervalIntegral.integral_comp_div_add (fun t => f t * E ((r:ℤ) * k) t) hr' ((j:ℝ) / r)]
      rw [Complex.real_smul]
      have e2 : (0:ℝ) / r + (j:ℝ) / r = a j := by simp [a]
      have e3 : (1:ℝ) / r + (j:ℝ) / r = a (j + 1) := by simp only [a]; push_cast; ring
      rw [e2, e3, ← mul_assoc]
      rw [show (1 / (r:ℂ)) * ((r:ℝ) : ℂ) = 1 by push_cast; exact one_div_mul_cancel hrC, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => hpiece j.val)]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in a j..a (j+1), f t * E ((r:ℤ) * k) t) r]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hfEi _ _ _), ha0, har]
  -- oscillation facts
  have hcell : ∀ j : ℕ, j < r → Icc ((j:ℝ)/r) (((j:ℝ)+1)/r) ⊆ Icc 0 1 := by
    intro j hj y hy
    refine ⟨le_trans (by positivity) hy.1, le_trans hy.2 ?_⟩
    rw [div_le_one hrpos]
    have : (j:ℝ) + 1 ≤ r := by exact_mod_cast hj
    exact this
  have hosc : ∀ j : ℕ, j < r → ∀ x ∈ Icc ((j:ℝ)/r) (((j:ℝ)+1)/r),
      ∀ y ∈ Icc ((j:ℝ)/r) (((j:ℝ)+1)/r),
      ‖f x - f y‖ ≤ oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) := by
    intro j hj x hx y hy
    apply le_csSup
    · refine ⟨2 * B, ?_⟩
      rintro d ⟨x', hx', y', hy', rfl⟩
      have := norm_sub_le (f x') (f y')
      linarith [hB x' (hcell j hj hx'), hB y' (hcell j hj hy')]
    · exact ⟨x, hx, y, hy, rfl⟩
  have hosc0 : ∀ j : ℕ, j < r → 0 ≤ oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) := by
    intro j hj
    have hm : (j:ℝ)/r ∈ Icc ((j:ℝ)/r) (((j:ℝ)+1)/r) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hrpos.le⟩
    have := hosc j hj _ hm _ hm
    simpa using le_trans (norm_nonneg _) this
  have hgap0 : 0 ≤ gap f r := by
    unfold OMA.S_mo_110994.gap
    apply div_nonneg _ hrpos.le
    exact Finset.sum_nonneg (fun j _ => hosc0 j.val j.isLt)
  -- claim 2
  have hc0 : coeff f 0 = ∑ j ∈ Finset.range r, ∫ t in a j..a (j+1), f t := by
    rw [hcoeffE]
    have : (fun t => f t * E 0 t) = f := by funext t; simp [E]
    rw [this, intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hfi _ _), ha0, har]
  have claim2 : ∀ x ∈ Icc (0:ℝ) 1, ‖average f r x - coeff f 0‖ ≤ gap f r := by
    intro x hx
    have hD : ∀ j : ℕ, j < r → ‖f ((x + j) / r) - (r:ℂ) * ∫ t in a j..a (j+1), f t‖ ≤
        oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) := by
      intro j hj
      have hlen : a (j+1) - a j = 1 / r := by simp only [a]; push_cast; field_simp; ring
      have e1 : f ((x + j) / r) - (r:ℂ) * ∫ t in a j..a (j+1), f t =
          (r:ℂ) * ∫ t in a j..a (j+1), (f ((x + j) / r) - f t) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hfi _ _),
          intervalIntegral.integral_const, hlen, mul_sub]
        congr 1
        rw [Complex.real_smul]; push_cast; field_simp
      rw [e1, norm_mul]
      have hpt : (x + j) / r ∈ Icc ((j:ℝ)/r) (((j:ℝ)+1)/r) :=
        ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hrpos.le,
         div_le_div_of_nonneg_right (by linarith [hx.2]) hrpos.le⟩
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := a (j+1))
        (C := oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r)) (f := fun t => f ((x + j) / r) - f t) (by
          intro t ht
          have hle : a j ≤ a (j+1) := by linarith [hlen, one_div_pos.mpr hrpos]
          rw [uIoc_of_le hle] at ht
          apply hosc j hj _ hpt
          refine ⟨ht.1.le, ?_⟩
          have : a (j+1) = ((j:ℝ)+1)/r := by simp only [a]; push_cast; ring
          rw [← this]; exact ht.2)
      rw [hlen, abs_of_pos (one_div_pos.mpr hrpos)] at hb
      calc ‖(r:ℂ)‖ * ‖∫ t in a j..a (j+1), (f ((x + j) / r) - f t)‖
          ≤ r * (oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) * (1 / r)) := by
            rw [Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hb hrpos.le
        _ = oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) := by field_simp
    have e2 : average f r x - coeff f 0 =
        (∑ j ∈ Finset.range r, (f ((x + j) / r) - (r:ℂ) * ∫ t in a j..a (j+1), f t)) / r := by
      rw [hc0, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_cancel_left₀ _ hrC]
      unfold OMA.S_mo_110994.average
      rw [Fin.sum_univ_eq_sum_range (fun j => f ((x + (j:ℝ)) / r)) r]
    rw [e2, norm_div, Complex.norm_natCast]
    unfold OMA.S_mo_110994.gap
    apply div_le_div_of_nonneg_right _ hrpos.le
    calc ‖∑ j ∈ Finset.range r, (f ((x + j) / r) - (r:ℂ) * ∫ t in a j..a (j+1), f t)‖
        ≤ ∑ j ∈ Finset.range r, ‖f ((x + j) / r) - (r:ℂ) * ∫ t in a j..a (j+1), f t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range r, oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r) :=
          Finset.sum_le_sum (fun j hj => hD j (Finset.mem_range.mp hj))
      _ = ∑ j : Fin r, oscillation f ((j.val:ℝ)/r) (((j.val:ℝ)+1)/r) :=
          (Fin.sum_univ_eq_sum_range (fun j => oscillation f ((j:ℝ)/r) (((j:ℝ)+1)/r)) r).symm
  -- claim 4
  have claim4 : ∀ L : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖f x - f y‖ ≤ L * |x - y|) → gap f r ≤ L / (r : ℝ) := by
    intro L hL
    have hL0 : 0 ≤ L := by
      have := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      norm_num at this
      linarith [norm_nonneg (f 0 - f 1)]
    unfold OMA.S_mo_110994.gap
    rw [div_le_div_iff_of_pos_right hrpos]
    calc ∑ j : Fin r, oscillation f ((j.val:ℝ)/r) (((j.val:ℝ)+1)/r) ≤ ∑ _j : Fin r, L / r := by
          apply Finset.sum_le_sum
          intro j _
          apply csSup_le
          · exact ⟨_, (j.val:ℝ)/r, ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hrpos.le⟩,
              (j.val:ℝ)/r, ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hrpos.le⟩, rfl⟩
          · rintro d ⟨x, hx, y, hy, rfl⟩
            have h1 := hL x (hcell j.val j.isLt hx) y (hcell j.val j.isLt hy)
            have h2 : |x - y| ≤ 1 / r := by
              have hw : (((j.val:ℝ)+1)/r) - (j.val:ℝ)/r = 1 / r := by field_simp; ring
              rw [abs_le]
              constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hw]
            calc ‖f x - f y‖ ≤ L * |x - y| := h1
              _ ≤ L * (1 / r) := mul_le_mul_of_nonneg_left h2 hL0
              _ = L / r := by ring
      _ = L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have claim3 : ∀ (n : ℕ) (u v : Fin n → ℂ), ‖compressed f r u v‖ ≤
      gap f r * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    intro n u v
    set c0 := coeff f 0 with hc0def
    let h : ℝ → ℂ := fun x => OMA.S_mo_110994.average f r x - c0
    have hii_avg : IntervalIntegrable (OMA.S_mo_110994.average f r) volume 0 1 := by
      have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin r))
        (fun j _ => ii_shift f hfi r hr j.val)
      rw [Finset.sum_fn] at hs
      have e : OMA.S_mo_110994.average f r =
          fun x => (∑ j : Fin r, f ((x + (j.val:ℝ)) / r)) * (1 / (r:ℂ)) := by
        funext x; unfold OMA.S_mo_110994.average; ring
      rw [e]; exact hs.mul_const _
    have hhi : IntervalIntegrable h volume 0 1 := hii_avg.sub intervalIntegrable_const
    have hentry : ∀ i j : Fin n, ∫ x in (0:ℝ)..1, h x * E ((i.val:ℤ) - (j.val:ℤ)) x =
        coeff f ((r:ℤ) * ((i.val:ℤ) - (j.val:ℤ))) - (if i = j then c0 else 0) := by
      intro i j
      have e : (fun x => h x * E ((i.val:ℤ) - (j.val:ℤ)) x) = fun x =>
          OMA.S_mo_110994.average f r x * E ((i.val:ℤ) - (j.val:ℤ)) x -
            c0 * E ((i.val:ℤ) - (j.val:ℤ)) x := by
        funext x; simp only [h]; ring
      rw [e, intervalIntegral.integral_sub (hii_avg.mul_continuousOn (E_cont _).continuousOn)
        ((E_ii _ 0 1).const_mul _), intervalIntegral.integral_const_mul, integral_E,
        ← hcoeffE, claim1]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · have : (i.val:ℤ) - (j.val:ℤ) ≠ 0 := by
          intro h0; apply hij; apply Fin.ext; omega
        rw [if_neg this, if_neg hij, mul_zero]
    let U : ℝ → ℂ := fun x => ∑ i, (starRingEnd ℂ) (u i) * E (i.val : ℤ) x
    let V : ℝ → ℂ := fun x => ∑ j, v j * E (-(j.val : ℤ)) x
    have hUc : Continuous U := continuous_finsetSum _ (fun i _ => continuous_const.mul (E_cont _))
    have hVc : Continuous V := continuous_finsetSum _ (fun i _ => continuous_const.mul (E_cont _))
    have hrep : compressed f r u v = ∫ x in (0:ℝ)..1, h x * U x * V x := by
      have e : ∀ x, h x * U x * V x = ∑ i, ∑ j,
          ((starRingEnd ℂ) (u i) * v j) * (h x * E ((i.val:ℤ) - (j.val:ℤ)) x) := by
        intro x
        simp only [U, V, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [sub_eq_add_neg, E_add]; ring
      rw [intervalIntegral.integral_congr (fun x _ => e x)]
      have hint1 : ∀ i : Fin n, IntervalIntegrable (fun x => ∑ j, ((starRingEnd ℂ) (u i) * v j) *
          (h x * E ((i.val:ℤ) - (j.val:ℤ)) x)) volume 0 1 := by
        intro i
        have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin n))
          (fun j _ => ((hhi.mul_continuousOn (E_cont ((i.val:ℤ) - (j.val:ℤ))).continuousOn).const_mul
            ((starRingEnd ℂ) (u i) * v j)))
        rw [Finset.sum_fn] at hs
        exact hs
      rw [intervalIntegral.integral_finsetSum (f := fun i x => ∑ j, ((starRingEnd ℂ) (u i) * v j) *
          (h x * E ((i.val:ℤ) - (j.val:ℤ)) x)) (fun i _ => hint1 i)]
      unfold OMA.S_mo_110994.compressed
      apply Finset.sum_congr rfl; intro i _
      rw [intervalIntegral.integral_finsetSum (f := fun j x => ((starRingEnd ℂ) (u i) * v j) *
          (h x * E ((i.val:ℤ) - (j.val:ℤ)) x)) (fun j _ =>
          (hhi.mul_continuousOn (E_cont _).continuousOn).const_mul _)]
      apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_const_mul, hentry, Complex.star_def]; ring
    set SA := ∑ i, ‖u i‖ ^ 2 with hSA
    set SB := ∑ i, ‖v i‖ ^ 2 with hSB
    have hSA0 : 0 ≤ SA := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hSB0 : 0 ≤ SB := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hrhs0 : 0 ≤ gap f r * Real.sqrt SA * Real.sqrt SB := by positivity
    by_cases hA : SA = 0
    · have hu : ∀ i, u i = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖)).mp hA i
          (Finset.mem_univ i)
        simpa using this
      have : compressed f r u v = 0 := by
        unfold OMA.S_mo_110994.compressed; simp [hu]
      rw [this, norm_zero]; exact hrhs0
    by_cases hB' : SB = 0
    · have hv : ∀ i, v i = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp hB' i
          (Finset.mem_univ i)
        simpa using this
      have : compressed f r u v = 0 := by
        unfold OMA.S_mo_110994.compressed; simp [hv]
      rw [this, norm_zero]; exact hrhs0
    have hApos : 0 < SA := lt_of_le_of_ne hSA0 (Ne.symm hA)
    have hBpos : 0 < SB := lt_of_le_of_ne hSB0 (Ne.symm hB')
    set lam := Real.sqrt SB / Real.sqrt SA with hlam
    have hlam0 : 0 < lam := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
    have hPU : ∫ x in (0:ℝ)..1, ‖U x‖ ^ 2 = SA := by
      have := parseval (fun i => (starRingEnd ℂ) (u i)) (fun i : Fin n => (i.val : ℤ))
        (fun a b hab => Fin.ext (by simp only [Nat.cast_inj] at hab; exact hab))
      simp only [Complex.norm_conj] at this
      exact this
    have hPV : ∫ x in (0:ℝ)..1, ‖V x‖ ^ 2 = SB := by
      have := parseval v (fun i : Fin n => -(i.val : ℤ))
        (fun a b hab => Fin.ext (by simp only [neg_inj, Nat.cast_inj] at hab; exact hab))
      exact this
    rw [hrep]
    calc ‖∫ x in (0:ℝ)..1, h x * U x * V x‖
        ≤ ∫ x in (0:ℝ)..1, ‖h x * U x * V x‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ x in (0:ℝ)..1, ((gap f r * lam / 2) * ‖U x‖ ^ 2 + (gap f r / (2 * lam)) * ‖V x‖ ^ 2) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact ((hhi.mul_continuousOn hUc.continuousOn).mul_continuousOn hVc.continuousOn).norm
          · exact (((hUc.norm.pow 2).const_smul (gap f r * lam / 2)).add
              ((hVc.norm.pow 2).const_smul (gap f r / (2 * lam)))).intervalIntegrable 0 1
          · intro x hx
            rw [norm_mul, norm_mul]
            have hh := claim2 x hx
            have hamgm : ‖U x‖ * ‖V x‖ ≤ lam / 2 * ‖U x‖ ^ 2 + 1 / (2 * lam) * ‖V x‖ ^ 2 := by
              have : 0 ≤ (lam * ‖U x‖ - ‖V x‖) ^ 2 / (2 * lam) := by positivity
              have e : (lam * ‖U x‖ - ‖V x‖) ^ 2 / (2 * lam) =
                  lam / 2 * ‖U x‖ ^ 2 + 1 / (2 * lam) * ‖V x‖ ^ 2 - ‖U x‖ * ‖V x‖ := by
                field_simp; ring
              linarith
            calc ‖h x‖ * ‖U x‖ * ‖V x‖ = ‖h x‖ * (‖U x‖ * ‖V x‖) := by ring
              _ ≤ gap f r * (‖U x‖ * ‖V x‖) :=
                  mul_le_mul_of_nonneg_right hh (by positivity)
              _ ≤ gap f r * (lam / 2 * ‖U x‖ ^ 2 + 1 / (2 * lam) * ‖V x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hamgm hgap0
              _ = (gap f r * lam / 2) * ‖U x‖ ^ 2 + (gap f r / (2 * lam)) * ‖V x‖ ^ 2 := by
                  field_simp
      _ = (gap f r * lam / 2) * SA + (gap f r / (2 * lam)) * SB := by
          rw [intervalIntegral.integral_add (f := fun x => (gap f r * lam / 2) * ‖U x‖ ^ 2)
            (g := fun x => (gap f r / (2 * lam)) * ‖V x‖ ^ 2)
            ((continuous_const.mul (hUc.norm.pow 2)).intervalIntegrable 0 1)
            ((continuous_const.mul (hVc.norm.pow 2)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPU, hPV]
      _ = gap f r * Real.sqrt SA * Real.sqrt SB := by
          have hsA := Real.sq_sqrt hSA0
          have hsB := Real.sq_sqrt hSB0
          have hpA := Real.sqrt_pos.mpr hApos
          have hpB := Real.sqrt_pos.mpr hBpos
          rw [hlam]
          set a := Real.sqrt SA
          set b := Real.sqrt SB
          rw [← hsA, ← hsB]
          field_simp
          ring
  refine ⟨claim1, claim2, claim3, claim4⟩
