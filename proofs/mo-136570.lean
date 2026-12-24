import OMAStatements.S_mo_136570
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

namespace OMA_mo_136570_Helpers

open OMA.S_mo_136570

lemma minTubeCosSq_pos (p q : ℕ) : 0 < minTubeCosSq p q := by
  unfold minTubeCosSq
  positivity

lemma minTubeCosSq_lt_one (p q : ℕ) : minTubeCosSq p q < 1 := by
  unfold minTubeCosSq
  rw [div_lt_one (by positivity)]
  push_cast
  linarith

lemma tubeMeanCurvNum_eq_zero_iff (p q : ℕ) (c : ℚ) :
    tubeMeanCurvNum p q c = 0 ↔ c = minTubeCosSq p q := by
  unfold tubeMeanCurvNum minTubeCosSq
  have hden : (2 * ((p + q : ℕ) : ℚ) + 2) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp
    push_cast at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    push_cast
    ring

lemma geodesic_tanSq (q : ℕ) :
    (1 - minTubeCosSq 0 q) / minTubeCosSq 0 q = 2 * (q : ℚ) + 1 := by
  unfold minTubeCosSq
  have hden : (2 * ((0 + q : ℕ) : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

lemma tubeAreaSqFactor_strict_max (p q : ℕ) (c : ℚ) (hc0 : 0 < c) (hc1 : c < 1)
    (hne : c ≠ minTubeCosSq p q) :
    tubeAreaSqFactor p q c < tubeAreaSqFactor p q (minTubeCosSq p q) := by
  unfold tubeAreaSqFactor
  set c0 : ℚ := minTubeCosSq p q
  have hc0_pos : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast minTubeCosSq_pos p q
  have hc0_lt : (c0 : ℝ) < 1 := by exact_mod_cast minTubeCosSq_lt_one p q
  have hcr0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  have hcr1 : (c : ℝ) < 1 := by exact_mod_cast hc1
  have hne_r : (c : ℝ) ≠ (c0 : ℝ) := by exact_mod_cast hne
  let f : ℝ → ℝ := fun x => x ^ (2 * p + 1) * (1 - x) ^ (2 * q + 1)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f
      (x ^ (2 * p) * (1 - x) ^ (2 * q) *
        ((2 * (p : ℝ) + 1) - (2 * ((p + q : ℕ) : ℝ) + 2) * x)) x := by
    intro x
    have h1 := hasDerivAt_pow (2 * p + 1) x
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (2 * q + 1))
        (((2 * q + 1 : ℕ) : ℝ) * (1 - x) ^ (2 * q + 1 - 1) * (-1)) x :=
      (hasDerivAt_pow (2 * q + 1) (1 - x)).comp x hsub
    refine (h1.mul h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hf_cont : Continuous f := by fun_prop
  have hmono : StrictMonoOn f (Set.Icc 0 (c0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (c0 : ℝ)) hf_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hxc0⟩
    have hx1 : x < 1 := lt_trans hxc0 hc0_lt
    rw [(hf_deriv x).deriv]
    have hfac1 : 0 < x ^ (2 * p) * (1 - x) ^ (2 * q) := by
      have : 0 < 1 - x := by linarith
      positivity
    have hc0_eq : (c0 : ℝ) = (2 * (p : ℝ) + 1) / (2 * ((p + q : ℕ) : ℝ) + 2) := by
      simp [c0, minTubeCosSq]
    have hden_pos : (0 : ℝ) < 2 * ((p + q : ℕ) : ℝ) + 2 := by positivity
    have hlin : 0 < (2 * (p : ℝ) + 1) - (2 * ((p + q : ℕ) : ℝ) + 2) * x := by
      rw [hc0_eq, lt_div_iff₀ hden_pos] at hxc0
      linarith
    exact mul_pos hfac1 hlin
  have hanti : StrictAntiOn f (Set.Icc (c0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (c0 : ℝ) 1) hf_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hc0x, hx1⟩
    have hx0 : 0 < x := lt_trans hc0_pos hc0x
    rw [(hf_deriv x).deriv]
    have hfac1 : 0 < x ^ (2 * p) * (1 - x) ^ (2 * q) := by
      have : 0 < 1 - x := by linarith
      positivity
    have hc0_eq : (c0 : ℝ) = (2 * (p : ℝ) + 1) / (2 * ((p + q : ℕ) : ℝ) + 2) := by
      simp [c0, minTubeCosSq]
    have hden_pos : (0 : ℝ) < 2 * ((p + q : ℕ) : ℝ) + 2 := by positivity
    have hlin : (2 * (p : ℝ) + 1) - (2 * ((p + q : ℕ) : ℝ) + 2) * x < 0 := by
      rw [hc0_eq, div_lt_iff₀ hden_pos] at hc0x
      linarith
    exact mul_neg_of_pos_of_neg hfac1 hlin
  have hlt : f (c : ℝ) < f (c0 : ℝ) := by
    rcases lt_or_gt_of_ne hne_r with h | h
    · exact hmono ⟨le_of_lt hcr0, le_of_lt h⟩ ⟨le_of_lt hc0_pos, le_refl _⟩ h
    · exact hanti ⟨le_refl _, le_of_lt hc0_lt⟩ ⟨le_of_lt h, le_of_lt hcr1⟩ h
  have hcast : ((c ^ (2 * p + 1) * (1 - c) ^ (2 * q + 1) : ℚ) : ℝ) <
      ((c0 ^ (2 * p + 1) * (1 - c0) ^ (2 * q + 1) : ℚ) : ℝ) := by
    push_cast
    exact hlt
  exact_mod_cast hcast

lemma tubeShapeNormSq_min (p q : ℕ) :
    tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) := by
  unfold tubeShapeNormSq minTubeCosSq
  have h1 : (2 * (p : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (2 * ((p + q : ℕ) : ℚ) + 2) ≠ 0 := by positivity
  have h3 : (2 * (q : ℚ) + 1) ≠ 0 := by positivity
  have h4 : (1 : ℚ) - (2 * (p : ℚ) + 1) / (2 * ((p + q : ℕ) : ℚ) + 2) =
      (2 * (q : ℚ) + 1) / (2 * ((p + q : ℕ) : ℚ) + 2) := by
    field_simp
    push_cast
    ring
  rw [h4]
  field_simp
  push_cast
  ring

lemma log_ratio_gt (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log (1 + t) - Real.log (1 - t) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hh_cont : ContinuousOn h (Set.Ico 0 1) := by
    refine (ContinuousOn.sub ?_ ?_).sub (by fun_prop)
    · exact ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.1])
    · exact ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.2])
  have hh_mono : StrictMonoOn h (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hh_cont ?_
    intro x hx
    rw [interior_Ico] at hx
    rcases hx with ⟨hx0, hx1⟩
    have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x :=
      ha.log (by linarith)
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x :=
      hb.log (by linarith)
    have hd3 : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hd : HasDerivAt h (1 / (1 + x) - (-1 / (1 - x)) - 2) x := (hd1.sub hd2).sub hd3
    rw [hd.deriv]
    have hpos : 0 < 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      have : 0 < (1 + x) * (1 - x) := by nlinarith
      positivity
    have heq : 1 / (1 + x) - (-1 / (1 - x)) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp [show 1 + x ≠ 0 by linarith, show 1 - x ≠ 0 by linarith]
      ring
    linarith
  have h0lt : h 0 < h t := hh_mono ⟨le_refl 0, zero_lt_one⟩ ⟨le_of_lt ht0, ht1⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0lt
  dsimp [h] at h0lt
  linarith

lemma fact_pos (p : ℕ) : 0 < fact p := by
  induction p with
  | zero => decide
  | succ n ih => unfold fact; positivity

lemma fact_succ (k : ℕ) : fact (k + 1) = (k + 1) * fact k := rfl

lemma tubeSingleFactor_pos (p : ℕ) : 0 < tubeSingleFactor p := by
  unfold tubeSingleFactor
  have hf : 0 < fact p := fact_pos p
  positivity

lemma tubeSingleFactor_ratio_strictMono (p : ℕ) :
    tubeSingleFactor (p + 1) / tubeSingleFactor p <
      tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1) := by
  let g : ℝ → ℝ := fun x =>
    (2 * x + 1) * Real.log (2 * x + 1) - (2 * x - 1) * Real.log (2 * x - 1) - 2 * Real.log x
  have hg_cont : ContinuousOn g (Set.Ici 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.log (by fun_prop) (fun x hx => by linarith [Set.mem_Ici.mp hx]))
    · exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.log (by fun_prop) (fun x hx => by linarith [Set.mem_Ici.mp hx]))
    · exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.log (by fun_prop) (fun x hx => by linarith [Set.mem_Ici.mp hx]))
  have hg_mono : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hg_cont ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hx
    have h2xp : 2 * x + 1 ≠ 0 := by linarith
    have h2xm : 2 * x - 1 ≠ 0 := by linarith
    have hx0 : x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => (2 * u + 1) * Real.log (2 * u + 1))
        (2 * Real.log (2 * x + 1) + 2) x := by
      have ha : HasDerivAt (fun u : ℝ => 2 * u + 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
      have hb : HasDerivAt (fun u : ℝ => Real.log (2 * u + 1)) (2 / (2 * x + 1)) x :=
        ha.log h2xp
      refine (ha.mul hb).congr_deriv ?_
      field_simp
    have hd2 : HasDerivAt (fun u : ℝ => (2 * u - 1) * Real.log (2 * u - 1))
        (2 * Real.log (2 * x - 1) + 2) x := by
      have ha : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
      have hb : HasDerivAt (fun u : ℝ => Real.log (2 * u - 1)) (2 / (2 * x - 1)) x :=
        ha.log h2xm
      refine (ha.mul hb).congr_deriv ?_
      field_simp
    have hd3 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 / x) x := by
      rw [div_eq_mul_inv]
      exact (Real.hasDerivAt_log hx0).const_mul 2
    have hd : HasDerivAt g
        ((2 * Real.log (2 * x + 1) + 2) - (2 * Real.log (2 * x - 1) + 2) - 2 / x) x :=
      (hd1.sub hd2).sub hd3
    rw [hd.deriv]
    have ht0 : 0 < 1 / (2 * x) := by positivity
    have ht1 : 1 / (2 * x) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlog := log_ratio_gt (1 / (2 * x)) ht0 ht1
    have h1p : 1 + 1 / (2 * x) = (2 * x + 1) / (2 * x) := by field_simp [hx0]
    have h1m : 1 - 1 / (2 * x) = (2 * x - 1) / (2 * x) := by field_simp [hx0]
    rw [h1p, h1m, Real.log_div h2xp (by positivity), Real.log_div h2xm (by positivity)] at hlog
    have h2x : 2 / x = 4 * (1 / (2 * x)) := by field_simp; ring
    rw [h2x]
    linarith
  have hlt_g : g ((p + 1 : ℕ) : ℝ) < g ((p + 2 : ℕ) : ℝ) := by
    apply hg_mono
    · simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one]; linarith [(p.cast_nonneg : (0:ℝ) ≤ p)]
    · simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_ofNat]; linarith [(p.cast_nonneg : (0:ℝ) ≤ p)]
    · exact_mod_cast Nat.lt_succ_self (p + 1)
  have hlog_eq : ∀ k : ℕ,
      Real.log ((tubeSingleFactor (k + 1) / tubeSingleFactor k : ℚ) : ℝ) =
        g ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hfk : (fact k : ℝ) ≠ 0 := by exact_mod_cast (fact_pos k).ne'
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have h2k3 : (2 * k + 3 : ℝ) ≠ 0 := by positivity
    have hratio : ((tubeSingleFactor (k + 1) / tubeSingleFactor k : ℚ) : ℝ) =
        (2 * (k : ℝ) + 3) ^ (2 * k + 3) /
          ((2 * (k : ℝ) + 1) ^ (2 * k + 1) * ((k : ℝ) + 1) ^ 2) := by
      simp only [tubeSingleFactor, fact_succ]
      push_cast
      field_simp
      ring
    rw [hratio]
    have ha_pos : (0 : ℝ) < (2 * (k : ℝ) + 3) ^ (2 * k + 3) := by positivity
    have hb_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ (2 * k + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
    rw [Real.log_div ha_pos.ne' hb_pos.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    dsimp [g]
    push_cast
    ring_nf
  have hlog_lt : Real.log ((tubeSingleFactor (p + 1) / tubeSingleFactor p : ℚ) : ℝ) <
      Real.log ((tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1) : ℚ) : ℝ) := by
    rw [hlog_eq p, hlog_eq (p + 1)]
    exact hlt_g
  have hp1_pos : (0 : ℝ) < ((tubeSingleFactor (p + 1) / tubeSingleFactor p : ℚ) : ℝ) := by
    exact_mod_cast div_pos (tubeSingleFactor_pos (p + 1)) (tubeSingleFactor_pos p)
  have hp2_pos : (0 : ℝ) < ((tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1) : ℚ) : ℝ) := by
    exact_mod_cast div_pos (tubeSingleFactor_pos (p + 2)) (tubeSingleFactor_pos (p + 1))
  exact_mod_cast (Real.log_lt_log_iff hp1_pos hp2_pos).mp hlog_lt

lemma tubeMinAreaSqNorm_comm (p q : ℕ) :
    tubeMinAreaSqNorm p q = tubeMinAreaSqNorm q p := by
  unfold tubeMinAreaSqNorm
  ring

lemma tubeMinAreaSqNorm_step_lt (p q : ℕ) (hpq : p + 1 < q) :
    tubeMinAreaSqNorm (p + 1) (q - 1) < tubeMinAreaSqNorm p q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hpk : p < k := by omega
  have hratio_mono : StrictMono (fun i : ℕ => tubeSingleFactor (i + 1) / tubeSingleFactor i) :=
    strictMono_nat_of_lt_succ tubeSingleFactor_ratio_strictMono
  have hlt := hratio_mono hpk
  have hp_pos : 0 < tubeSingleFactor p := tubeSingleFactor_pos p
  have hk_pos : 0 < tubeSingleFactor k := tubeSingleFactor_pos k
  simp only at hlt
  rw [div_lt_div_iff₀ hp_pos hk_pos] at hlt
  simp only [tubeMinAreaSqNorm, Nat.add_sub_cancel]
  linarith

lemma tubeMinAreaSqNorm_le_of_le_half (n p : ℕ) (hpn : p ≤ n / 2) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) ≤ tubeMinAreaSqNorm p (n - p) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpn
  induction d generalizing p with
  | zero =>
    have : p = n / 2 := by omega
    subst this
    exact le_rfl
  | succ d ih =>
    have hp1 : p + 1 ≤ n / 2 := by omega
    have hstep : tubeMinAreaSqNorm (p + 1) (n - (p + 1)) < tubeMinAreaSqNorm p (n - p) := by
      have hlt := tubeMinAreaSqNorm_step_lt p (n - p) (by omega)
      rwa [show n - p - 1 = n - (p + 1) by omega] at hlt
    exact le_trans (ih (p + 1) hp1 (by omega)) (le_of_lt hstep)

lemma tubeMinAreaSqNorm_lt_of_lt_half (n p : ℕ) (hpn : p < n / 2) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p) := by
  have hle := tubeMinAreaSqNorm_le_of_le_half n (p + 1) hpn
  have hstep : tubeMinAreaSqNorm (p + 1) (n - (p + 1)) < tubeMinAreaSqNorm p (n - p) := by
    have hlt := tubeMinAreaSqNorm_step_lt p (n - p) (by omega)
    rwa [show n - p - 1 = n - (p + 1) by omega] at hlt
  exact lt_of_le_of_lt hle hstep

lemma tubeMinAreaSqNorm_min_le (n p : ℕ) (hpn : p ≤ n) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) ≤ tubeMinAreaSqNorm p (n - p) := by
  by_cases h : p ≤ n / 2
  · exact tubeMinAreaSqNorm_le_of_le_half n p h
  · have hnp : n - p ≤ n / 2 := by omega
    rw [tubeMinAreaSqNorm_comm p (n - p)]
    have := tubeMinAreaSqNorm_le_of_le_half n (n - p) hnp
    rwa [Nat.sub_sub_self hpn] at this

lemma tubeMinAreaSqNorm_min_lt (n p : ℕ) (hpn : p ≤ n) (hne1 : p ≠ n / 2)
    (hne2 : p ≠ n - n / 2) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p) := by
  by_cases h : p < n / 2
  · exact tubeMinAreaSqNorm_lt_of_lt_half n p h
  · have hnp : n - p < n / 2 := by omega
    rw [tubeMinAreaSqNorm_comm p (n - p)]
    have := tubeMinAreaSqNorm_lt_of_lt_half n (n - p) hnp
    rwa [Nat.sub_sub_self hpn] at this

lemma tubeMinAreaSqNorm_interior_lt_sphere (n p : ℕ) (hn : 2 ≤ n) (hp1 : 1 ≤ p)
    (hpn : p < n) :
    tubeMinAreaSqNorm p (n - p) < tubeMinAreaSqNorm 0 n := by
  have h1_lt_0 : tubeMinAreaSqNorm 1 (n - 1) < tubeMinAreaSqNorm 0 n :=
    tubeMinAreaSqNorm_step_lt 0 n (by omega)
  have hle_1 : ∀ k : ℕ, 1 ≤ k → k ≤ n / 2 →
      tubeMinAreaSqNorm k (n - k) ≤ tubeMinAreaSqNorm 1 (n - 1) := by
    intro k hk1 hkn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk1
    induction d generalizing k with
    | zero =>
      have : k = 1 := by omega
      subst this
      exact le_rfl
    | succ d ih =>
      have hk_gt : 1 ≤ k - 1 := by omega
      have hstep : tubeMinAreaSqNorm k (n - k) < tubeMinAreaSqNorm (k - 1) (n - (k - 1)) := by
        have hlt := tubeMinAreaSqNorm_step_lt (k - 1) (n - (k - 1)) (by omega)
        rwa [show k - 1 + 1 = k by omega, show n - (k - 1) - 1 = n - k by omega] at hlt
      exact le_trans (le_of_lt hstep) (ih (k - 1) hk_gt (by omega) (by omega))
  by_cases h : p ≤ n / 2
  · exact lt_of_le_of_lt (hle_1 p hp1 h) h1_lt_0
  · have hnp1 : 1 ≤ n - p := by omega
    have hnp2 : n - p ≤ n / 2 := by omega
    rw [tubeMinAreaSqNorm_comm p (n - p)]
    have heq : n - (n - p) = p := by omega
    have := hle_1 (n - p) hnp1 hnp2
    rw [heq] at this
    exact lt_of_le_of_lt this h1_lt_0

end OMA_mo_136570_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_136570.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    exact ⟨OMA_mo_136570_Helpers.minTubeCosSq_pos p q,
      OMA_mo_136570_Helpers.minTubeCosSq_lt_one p q,
      OMA_mo_136570_Helpers.tubeMeanCurvNum_eq_zero_iff p q,
      OMA_mo_136570_Helpers.geodesic_tanSq q,
      OMA_mo_136570_Helpers.tubeAreaSqFactor_strict_max p q⟩
  · intro p q
    have hA := OMA_mo_136570_Helpers.tubeShapeNormSq_min p q
    refine ⟨hA, ?_, ?_⟩
    · rw [hA]
      unfold OMA.S_mo_136570.cpRicciNormal
      push_cast
      ring
    · rw [hA]
      unfold OMA.S_mo_136570.cpRicciNormal OMA.S_mo_136570.minSphereLambda1
      push_cast
      ring
  · intro p
    exact ⟨OMA_mo_136570_Helpers.tubeSingleFactor_pos p,
      OMA_mo_136570_Helpers.tubeSingleFactor_ratio_strictMono p⟩
  · refine ⟨OMA_mo_136570_Helpers.tubeMinAreaSqNorm_comm,
      OMA_mo_136570_Helpers.tubeMinAreaSqNorm_step_lt,
      OMA_mo_136570_Helpers.tubeMinAreaSqNorm_min_le,
      OMA_mo_136570_Helpers.tubeMinAreaSqNorm_min_lt,
      OMA_mo_136570_Helpers.tubeMinAreaSqNorm_interior_lt_sphere,
      ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [OMA.S_mo_136570.tubeMinAreaSqNorm, OMA.S_mo_136570.tubeSingleFactor,
        OMA.S_mo_136570.fact]
