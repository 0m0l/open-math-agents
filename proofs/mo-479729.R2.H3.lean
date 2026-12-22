import OMAReductions.R_mo_479729_R2

/- The restricted partition product and Fourier coefficient extraction. -/

namespace ElasticPartitionMass

open OMA.S_mo_479729

abbrev mass (k m : ℕ) : ℕ := p (m + k) k

theorem mass_zero_cap (m : ℕ) : mass 0 m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [mass, p]
  | succ m =>
    simp only [mass, Nat.add_zero, Nat.succ_ne_zero, if_false, p]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have h := Multiset.card_eq_zero.mp (Finset.mem_filter.mp hq).2
    have hs := q.parts_sum
    rw [h, Multiset.sum_zero] at hs
    omega

theorem mass_le_pow (k m : ℕ) : mass k m ≤ (m + 1) ^ k := by
  induction k generalizing m with
  | zero => simp [mass_zero_cap]; split_ifs <;> decide
  | succ k outer =>
    induction m using Nat.strong_induction_on with
    | h m inner =>
      have step := PartitionMassTransfer.recurrence k m
      change mass (k + 1) m = mass k m +
        (if k + 1 ≤ m then mass (k + 1) (m - (k + 1)) else 0) at step
      rw [step, pow_succ']
      apply le_trans (Nat.add_le_add_right (outer m) _)
      rw [Nat.succ_mul, add_comm]
      apply Nat.add_le_add_right
      split_ifs with h
      · exact (inner _ (by omega)).trans (by
          rw [pow_succ']
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
      · exact Nat.zero_le _

noncomputable def massProduct (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - z ^ (j + 1))⁻¹

theorem summable_mass_norm (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => (mass k n : ℝ) * r ^ n) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n)
    (fun n => by positivity) ?_ ?_
  · intro n
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₀ _)
    exact_mod_cast mass_le_pow k n
  · have hbase := summable_pow_mul_geometric_of_norm_lt_one k
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀] using hr₁)
    have h : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) :=
      hbase.comp_injective (show Function.Injective (fun n : ℕ => n + 1) by
        intro a b hab
        exact Nat.add_right_cancel hab)
    by_cases hz : r = 0
    · subst r
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp [zero_pow (show n ≠ 0 by simpa using hn)]
    · apply (h.mul_right r⁻¹).congr
      intro n
      push_cast
      rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hz, mul_one]

theorem summable_mass (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (mass k n : ℂ) * z ^ n) := by
  apply Summable.of_norm
  simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
    summable_mass_norm k (norm_nonneg z) hz

theorem tsum_mass (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (mass k n : ℂ) * z ^ n = massProduct k z := by
  induction k with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [mass_zero_cap, massProduct]
    · intro n hn
      simp [mass_zero_cap, hn]
  | succ k ih =>
    let a := fun n : ℕ => (mass k n : ℂ) * z ^ n
    let b := fun n : ℕ => (mass (k + 1) n : ℂ) * z ^ n
    let tail := fun n : ℕ => if k + 1 ≤ n then b (n - (k + 1)) * z ^ (k + 1) else 0
    have h (n : ℕ) : b n = a n + tail n := by
      have step := PartitionMassTransfer.recurrence k n
      change mass (k + 1) n = mass k n +
        (if k + 1 ≤ n then mass (k + 1) (n - (k + 1)) else 0) at step
      dsimp [a, b, tail]
      rw [step]
      by_cases hkn : k + 1 ≤ n
      · rw [if_pos hkn, if_pos hkn, Nat.cast_add, add_mul, mul_assoc, ← pow_add,
          Nat.sub_add_cancel hkn]
      · simp [hkn]
    have ha : Summable a := summable_mass _ hz
    have hb : Summable b := summable_mass _ hz
    have ht : Summable tail := (hb.sub ha).congr fun n => by
      change b n - a n = tail n
      rw [h]
      abel
    have split : (∑' n, b n) = (∑' n, a n) + ∑' n, tail n := by
      simp only [h, ha.tsum_add ht]
    have shift : (∑' n, tail n) = (∑' n, b n) * z ^ (k + 1) := by
      rw [← ht.sum_add_tsum_nat_add (k + 1), Finset.sum_eq_zero, zero_add]
      · have htail (n : ℕ) : tail (n + (k + 1)) = b n * z ^ (k + 1) := by
          dsimp only [tail]
          rw [if_pos (by omega), Nat.add_sub_cancel]
        simp only [htail, hb.tsum_mul_right]
      · intro n hn
        dsimp only [tail]
        rw [if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hn))]
    rw [shift, ih] at split
    have hne : 1 - z ^ (k + 1) ≠ 0 := by
      intro he
      have hp : ‖z‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
      have h' : z ^ (k + 1) = 1 := (sub_eq_zero.mp he).symm
      rw [← norm_pow, h', norm_one] at hp
      exact (lt_irrefl (1 : ℝ)) hp
    unfold massProduct
    rw [Finset.prod_range_succ]
    change (∑' n, b n) = massProduct k z / (1 - z ^ (k + 1))
    apply (eq_div_iff hne).2
    rw [mul_sub, mul_one]
    exact sub_eq_of_eq_add split

theorem strict_of_tilted_midpoint (k m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (h : (mass k (m - 1) : ℝ) * r ^ (m - 1) + (mass k (m + 1) : ℝ) * r ^ (m + 1)
          < 2 * ((mass k m : ℝ) * r ^ m)) :
    mass k (m - 1) * mass k (m + 1) < mass k m ^ 2 := by
  let a := (mass k (m - 1) : ℝ) * r ^ (m - 1)
  let b := (mass k m : ℝ) * r ^ m
  let c := (mass k (m + 1) : ℝ) * r ^ (m + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h₁ : a + c < 2 * b := h
  have hs := mul_pos (sub_pos.mpr h₁) (show 0 < (2 * b) + (a + c) by linarith)
  have h₂ : a * c < b ^ 2 := by nlinarith only [hs, sq_nonneg (a - c)]
  dsimp [a, b, c] at h₂
  have hp : 0 < r ^ (m + m) := pow_pos hr _
  have hm' : m - 1 + (m + 1) = m + m := by omega
  have h₃ : (mass k (m - 1) : ℝ) * (mass k (m + 1) : ℝ) < (mass k m : ℝ) ^ 2 := by
    apply lt_of_mul_lt_mul_right (a := r ^ (m + m)) _ hp.le
    rw [mul_mul_mul_comm, ← pow_add, hm', mul_pow, pow_two (r ^ m), ← pow_add] at h₂
    exact h₂
  exact_mod_cast h₃

noncomputable def wave (r x : ℝ) : ℂ := (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)

noncomputable def tilted (k : ℕ) (r : ℝ) (m : ℤ) (x : ℝ) : ℝ :=
  (Complex.exp (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I) * massProduct k (wave r x)).re

theorem norm_wave {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖wave r x‖ = r := by
  simp [wave, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem tilted_eq_tsum (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (m : ℤ) (x : ℝ) :
    tilted k r m x = ∑' n : ℕ, (mass k n : ℝ) * r ^ n * Real.cos (((n : ℝ) - m) * x) := by
  let u := Complex.exp (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I)
  have hz : ‖wave r x‖ < 1 := (norm_wave hr₀ x).trans_lt hr₁
  let a := fun n : ℕ => (mass k n : ℂ) * wave r x ^ n
  have ha : Summable a := summable_mass k hz
  have htsum : ∑' n, a n = massProduct k (wave r x) := tsum_mass k hz
  change Complex.reCLM (u * massProduct k (wave r x)) = _
  rw [← htsum, ← ha.tsum_mul_left u, (ha.mul_left u).map_tsum _ Complex.reCLM.continuous]
  apply tsum_congr
  intro n
  have harg : ((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I +
      (n : ℂ) * ((x : ℂ) * Complex.I) =
        (((((n : ℝ) - m) * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hterm : u * a n = ((mass k n : ℝ) * r ^ n : ℝ) *
      Complex.exp (((((n : ℝ) - m) * x : ℝ) : ℂ) * Complex.I) := by
    dsimp [u, a, wave]
    push_cast
    push_cast at harg
    rw [mul_pow, ← Complex.exp_nat_mul, ← harg, Complex.exp_add]
    ring
  rw [hterm, Complex.reCLM_apply]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
  simp

open MeasureTheory

theorem integral_cos_int (d : ℤ) :
    (∫ x in -Real.pi..Real.pi, Real.cos ((d : ℝ) * x)) = if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · simp [hd, intervalIntegral.integral_const, two_mul, sub_eq_add_neg]
  · rw [if_neg hd, intervalIntegral.integral_comp_mul_left _ (by exact_mod_cast hd),
      integral_cos, mul_neg, Real.sin_int_mul_pi, Real.sin_neg, Real.sin_int_mul_pi]
    simp

theorem integral_tilted (k m : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫ x in -Real.pi..Real.pi, tilted k r m x) = 2 * Real.pi * ((mass k m : ℝ) * r ^ m) := by
  let a := fun n : ℕ => (mass k n : ℝ) * r ^ n
  let f := fun n : ℕ => fun x : ℝ => a n * Real.cos (((n : ℝ) - (m : ℝ)) * x)
  let s := Set.Ioc (-Real.pi) Real.pi
  have hs : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have hsum : Summable (fun n : ℕ => ∫ x in s, ‖f n x‖) := by
    refine Summable.of_nonneg_of_le (f := fun n => a n * (Real.pi - (-Real.pi)))
      (fun n => integral_nonneg fun x => norm_nonneg _) ?_ ((summable_mass_norm k hr₀ hr₁).mul_right _)
    intro n
    have hb : (∫ x in s, ‖f n x‖) ≤ ∫ _ in s, a n := by
      apply setIntegral_mono_on (hcont n).norm.integrableOn_Ioc
        continuous_const.integrableOn_Ioc measurableSet_Ioc
      intro x _
      have ha : 0 ≤ a n := by dsimp [a]; positivity
      rw [show f n x = a n * Real.cos (((n : ℝ) - (m : ℝ)) * x) from rfl,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)
    simpa [s, ← intervalIntegral.integral_of_le hs, smul_eq_mul, mul_comm] using hb
  have hcoeff (n : ℕ) : (∫ x in s, f n x) = if n = m then a n * (2 * Real.pi) else 0 := by
    rw [show s = Set.Ioc (-Real.pi) Real.pi from rfl, ← intervalIntegral.integral_of_le hs]
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul]
    have hcast : ((n : ℝ) - (m : ℝ)) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, integral_cos_int]
    by_cases h : n = m
    · simp [h]
    · have h' : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp only [if_neg h, if_neg h', mul_zero]
  rw [intervalIntegral.integral_of_le hs]
  simp_rw [tilted_eq_tsum k hr₀ hr₁ m, Int.cast_natCast]
  change (∫ x in s, ∑' n, f n x) = _
  rw [← integral_tsum_of_summable_integral_norm (fun n => (hcont n).integrableOn_Ioc) hsum]
  rw [tsum_congr hcoeff]
  rw [tsum_eq_single m]
  · rw [if_pos (Eq.refl m), mul_comm]
  · intro n hn
    simp [hn]

theorem wave_pow_ne_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : ℝ) {j : ℕ} (hj : j ≠ 0) :
    wave r x ^ j ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [norm_pow, norm_wave hr₀, norm_one] at hn
  exact (pow_lt_one₀ hr₀ hr₁ hj).ne hn

theorem continuous_tilted (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (m : ℤ) :
    Continuous (tilted k r m) := by
  have hw : Continuous (wave r) := by unfold wave; fun_prop
  have hG : Continuous (fun x => massProduct k (wave r x)) := by
    unfold massProduct
    apply continuous_finsetProd _
    intro j _
    apply (continuous_const.sub (hw.pow _)).inv₀
    intro x
    exact sub_ne_zero.mpr (wave_pow_ne_one hr₀ hr₁ x (Nat.succ_ne_zero _)).symm
  exact Complex.continuous_re.comp ((by fun_prop : Continuous fun x : ℝ =>
    Complex.exp (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I)).mul hG)

theorem tilted_neighbors (k : ℕ) (r x : ℝ) (m : ℤ) :
    tilted k r (m - 1) x + tilted k r (m + 1) x = 2 * Real.cos x * tilted k r m x := by
  let v := Complex.exp (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I)
  let g := massProduct k (wave r x)
  have hm : (((-((m - 1 : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) =
      (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I) + (x : ℂ) * Complex.I := by push_cast; ring
  have hp : (((-((m + 1 : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) =
      (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold tilted
  rw [hm, hp, Complex.exp_add, Complex.exp_add]
  change (v * Complex.exp ((x : ℂ) * Complex.I) * g).re +
    (v * Complex.exp (((-x : ℝ) : ℂ) * Complex.I) * g).re = 2 * Real.cos x * (v * g).re
  rw [mul_right_comm v _ g, mul_right_comm v _ g]
  simp [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im]
  ring

theorem strict_of_fourier (k m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (h : 0 < ∫ x in -Real.pi..Real.pi, (1 - Real.cos x) * tilted k r m x) :
    mass k (m - 1) * mass k (m + 1) < mass k m ^ 2 := by
  let a := tilted k r (m - 1 : ℕ)
  let b := tilted k r m
  let c := tilted k r (m + 1 : ℕ)
  have ha : Continuous a := continuous_tilted k hr₀.le hr₁ _
  have hb : Continuous b := continuous_tilted k hr₀.le hr₁ _
  have hc : Continuous c := continuous_tilted k hr₀.le hr₁ _
  have heq (x : ℝ) : (1 - Real.cos x) * b x = b x - (1 / 2 : ℝ) * (a x + c x) := by
    have hx := tilted_neighbors k r x (m : ℤ)
    have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by exact_mod_cast Int.natCast_sub hm
    have hadd : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by norm_cast
    rw [← hsub, ← hadd] at hx
    change a x + c x = 2 * Real.cos x * b x at hx
    rw [hx]
    ring
  change 0 < ∫ x in -Real.pi..Real.pi, (1 - Real.cos x) * b x at h
  simp_rw [heq] at h
  have hd : Continuous (fun x => (1 / 2 : ℝ) * (a x + c x)) :=
    continuous_const.mul (ha.add hc)
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  dsimp [a, b, c] at h
  rw [← show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by norm_cast] at h
  rw [integral_tilted k m hr₀.le hr₁, integral_tilted k (m - 1) hr₀.le hr₁,
    integral_tilted k (m + 1) hr₀.le hr₁] at h
  apply strict_of_tilted_midpoint k m hm hr₀
  by_contra! hn
  have hn' := mul_le_mul_of_nonneg_left hn (show 0 ≤ Real.pi from Real.pi_pos.le)
  nlinarith only [hn', h]

end ElasticPartitionMass

namespace ElasticPartitionMass

open Finset Real
open scoped ComplexConjugate

theorem six_pow_le_odd_factorial (n : ℕ) : 6 ^ n ≤ (2 * n + 1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ', show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3 ≤ _) (by omega : 2 ≤ _)) ih

theorem sinh_le_fraction {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    sinh x ≤ x / (1 - x ^ 2 / 6) := by
  have hq₀ : 0 ≤ x ^ 2 / 6 := by positivity
  have hq₁ : x ^ 2 / 6 < 1 := by nlinarith [sq_nonneg x]
  have hg := (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left x
  have hsum := hasSum_sinh x
  rw [div_eq_mul_inv]
  refine hasSum_le (fun n => ?_) hsum hg
  calc
    x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤ x ^ (2 * n + 1) / (6 : ℝ) ^ n :=
      div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) (by
        exact_mod_cast six_pow_le_odd_factorial n)
    _ = x * (x ^ 2 / 6) ^ n := by rw [div_pow, ← pow_mul, pow_succ]; ring

theorem sinh_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) : sinh x ≤ (21 / 20) * x := by
  refine (sinh_le_fraction hx (by linarith)).trans ?_
  have hp : 0 < 1 - x ^ 2 / 6 := by nlinarith
  apply (div_le_iff₀ hp).mpr
  have h' : x ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h')]

theorem sinh_medium {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : sinh x ≤ (6 / 5) * x := by
  refine (sinh_le_fraction hx h).trans ?_
  have hp : 0 < 1 - x ^ 2 / 6 := by nlinarith
  apply (div_le_iff₀ hp).mpr
  have h' : x ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h')]

theorem cos_le_quartic (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog h : 0 ≤ x
  · have hh := this (-x) (by linarith)
    convert hh using 1 <;> simp
    ring
  let f (y : ℝ) := 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y
  have hder (y : ℝ) : deriv f y = sin y - y + y ^ 3 / 6 := by
    have hd := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)
    exact hd.deriv.trans (by simp; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f]; fun_prop) (by dsimp [f]; fun_prop)
    intro y hy
    have hy' : 0 ≤ y := (interior_subset hy : y ∈ Set.Ici (0 : ℝ))
    rw [hder]
    linarith [Real.sin_ge_sub_cube hy']
  have hx := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) h h
  simpa [f, sub_nonneg] using hx

noncomputable def decay (t x : ℝ) (j : ℕ) : ℝ :=
  1 + (sin (j * x / 2) / sinh (j * t / 2)) ^ 2

theorem one_le_decay (t x : ℝ) (j : ℕ) : 1 ≤ decay t x j := by
  unfold decay
  linarith [sq_nonneg (sin (j * x / 2) / sinh (j * t / 2))]

theorem exp_neg_nat_mul (t : ℝ) (j : ℕ) : exp (-t) ^ j = exp (-(j : ℝ) * t) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem square_sub_exp (x : ℝ) : (1 - exp (-(2 * x))) ^ 2 = 4 * exp (-(2 * x)) * sinh x ^ 2 := by
  have h := Real.exp_ne_zero x
  rw [Real.sinh_eq, show -(2 * x) = -x + -x by ring, Real.exp_add, Real.exp_neg]
  field_simp
  ring

theorem wave_power_eq (r x : ℝ) (j : ℕ) :
    wave r x ^ j = ((r ^ j : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [wave, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem norm_one_sub_wave_sq (r x : ℝ) (j : ℕ) :
    ‖1 - wave r x ^ j‖ ^ 2 = (1 - r ^ j) ^ 2 + 4 * r ^ j * sin (j * x / 2) ^ 2 := by
  rw [wave_power_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  have hc : (Complex.exp ((((j : ℝ) * x : ℝ) : ℂ) * Complex.I)).re = cos (j * x) := by
    simp [Complex.exp_re]
  have hm : (conj (((r ^ j : ℝ) : ℂ) *
        Complex.exp ((((j : ℝ) * x : ℝ) : ℂ) * Complex.I))).re = r ^ j * cos (j * x) := by
    simp only [Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc]
  have hd : cos (j * x) = 1 - 2 * sin (j * x / 2) ^ 2 := by
    calc
      cos (j * x) = cos (2 * (j * x / 2)) := by congr 1; ring
      _ = _ := by rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (j * x / 2)]
  rw [one_mul, hm, Complex.normSq_one, hd]
  ring

noncomputable def normalized (k : ℕ) (t : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I) *
    ∏ i ∈ range k, (((1 - exp (-t) ^ (i + 1) : ℝ) : ℂ) / (1 - wave (exp (-t)) x ^ (i + 1)))

theorem norm_normalized_sq (k : ℕ) {t : ℝ} (ht : 0 < t) (m : ℤ) (x : ℝ) :
    ‖normalized k t m x‖ ^ 2 = (∏ i ∈ range k, decay t x (i + 1))⁻¹ := by
  rw [normalized, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  generalize hj : i + 1 = j
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hq₀ : 0 < exp (-t) := Real.exp_pos _
  have hq₁ : exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hnum : 0 < 1 - exp (-t) ^ j := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))
  have hsh : 0 < sinh (j * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have he : (1 - exp (-t) ^ j) ^ 2 = 4 * exp (-t) ^ j * sinh (j * t / 2) ^ 2 := by
    rw [exp_neg_nat_mul, show -(j : ℝ) * t = -(2 * (j * t / 2)) by ring, square_sub_exp]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnum, div_pow, norm_one_sub_wave_sq,
    he, decay]
  have hsum : 0 < sinh (j * t / 2) ^ 2 + sin (j * x / 2) ^ 2 := by positivity
  field_simp

end ElasticPartitionMass

/- Moments of the logarithmic geometric series. -/

namespace ElasticPartitionMoments

open Real MeasureTheory Finset
open scoped ENNReal

noncomputable def term (r n : ℕ) (y : ℝ) := (n + 1 : ℝ) ^ (r - 1) * (y ^ r * exp (-(n + 1 : ℝ) * y))
noncomputable def moment (r : ℕ) (y : ℝ) := ∑' n, term r n y

theorem summable_term (r : ℕ) {y : ℝ} (hy : 0 < y) : Summable fun n => term r n y := by
  let q := exp (-y)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  have h := (summable_pow_mul_geometric_of_norm_lt_one (r - 1) hq).comp_injective
    (show Function.Injective (fun n : ℕ => n + 1) by intro a b e; exact Nat.add_right_cancel e)
  apply (h.mul_left (y ^ r)).congr
  intro n
  dsimp only [Function.comp_apply]
  unfold term q
  push_cast
  rw [ElasticPartitionMass.exp_neg_nat_mul]
  push_cast
  ring

theorem moment_eq_geom (r : ℕ) {y : ℝ} (hy : 0 < y) :
    moment r y = y ^ r * exp (-y) * ∑' n : ℕ, (n + 1 : ℝ) ^ (r - 1) * (exp (-y)) ^ n := by
  let q := exp (-y)
  have hq : ‖q‖ < 1 := by simp [q, abs_of_pos (Real.exp_pos _), hy]
  have h₀ := (summable_pow_mul_geometric_of_norm_lt_one (r - 1) hq).comp_injective
    (show Function.Injective (fun n : ℕ => n + 1) by intro a b e; exact Nat.add_right_cancel e)
  have h : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (r - 1) * q ^ n) := by
    apply (h₀.mul_right q⁻¹).congr
    intro n
    dsimp only [Function.comp_apply]
    push_cast
    rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
  unfold moment
  rw [← h.tsum_mul_left (y ^ r * q)]
  apply tsum_congr
  intro n
  unfold term
  have he := ElasticPartitionMass.exp_neg_nat_mul y (n + 1)
  push_cast at he
  rw [← he, pow_succ]
  ring

theorem geom_one {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℝ) * q ^ n) = 1 / (1 - q) ^ 2 := by
  simpa using tsum_choose_mul_geometric_of_norm_lt_one 1 hq

theorem geom_three {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℝ) ^ 3 * q ^ n) = (1 + 4 * q + q ^ 2) / (1 - q) ^ 4 := by
  let c (k n : ℕ) := ((n + k).choose k : ℝ) * q ^ n
  have hs (k : ℕ) : Summable (c k) := summable_choose_mul_geometric_of_norm_lt_one k hq
  have hf (n : ℕ) : (n + 1 : ℝ) ^ 3 * q ^ n = 6 * c 3 n - 6 * c 2 n + c 1 n := by
    have h₂ := congrArg (fun z : ℕ => (z : ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose n 2)
    have h₃ := congrArg (fun z : ℕ => (z : ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose n 3)
    have h₂' : ((n : ℝ) + 1) * (n + 2) = 2 * ((n + 2).choose 2 : ℝ) := by
      norm_num [Nat.ascFactorial] at h₂
      linear_combination h₂
    have h₃' : ((n : ℝ) + 1) * (n + 2) * (n + 3) = 6 * ((n + 3).choose 3 : ℝ) := by
      norm_num [Nat.ascFactorial, Nat.factorial] at h₃
      linear_combination h₃
    unfold c
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    linear_combination q ^ n * (h₃' - 3 * h₂')
  simp_rw [hf]
  rw [((hs 3).mul_left (6 : ℝ) |>.sub ((hs 2).mul_left (6 : ℝ))).tsum_add (hs 1),
    ((hs 3).mul_left (6 : ℝ)).tsum_sub ((hs 2).mul_left (6 : ℝ)), (hs 3).tsum_mul_left,
    (hs 2).tsum_mul_left]
  unfold c
  rw [tsum_choose_mul_geometric_of_norm_lt_one 3 hq, tsum_choose_mul_geometric_of_norm_lt_one 2 hq,
    tsum_choose_mul_geometric_of_norm_lt_one 1 hq]
  have hne : 1 - q ≠ 0 := by
    intro e
    have eq : q = 1 := (sub_eq_zero.mp e).symm
    simp [eq] at hq
  field_simp
  <;> ring

noncomputable def meanTerm (y : ℝ) := if y = 0 then 1 else y / (exp y - 1)
noncomputable def varTerm (y : ℝ) := if y = 0 then 1 else (y / (2 * sinh (y / 2))) ^ 2
noncomputable def fourthTerm (y : ℝ) := varTerm y * (y ^ 2 + 6 * varTerm y)

theorem moment_one {y : ℝ} (hy : 0 < y) : moment 1 y = meanTerm y := by
  have hq : ‖exp (-y)‖ < 1 := by simp [abs_of_pos (Real.exp_pos _), hy]
  rw [moment_eq_geom _ hy]
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul, (hasSum_geometric_of_norm_lt_one hq).tsum_eq,
    meanTerm, if_neg hy.ne']
  rw [Real.exp_neg]
  have hC : 1 < exp y := Real.one_lt_exp_iff.mpr hy
  field_simp [show exp y - 1 ≠ 0 by linarith]

theorem var_eq_exp {y : ℝ} (hy : 0 < y) :
    varTerm y = y ^ 2 * exp (-y) / (1 - exp (-y)) ^ 2 := by
  have he := ElasticPartitionMass.square_sub_exp (y / 2)
  rw [show 2 * (y / 2) = y by ring] at he
  have he₀ := Real.exp_pos (-y)
  have hs := Real.sinh_pos_iff.mpr (show 0 < y / 2 by linarith)
  rw [varTerm, if_neg hy.ne', div_pow, he]
  field_simp [hs.ne']
  ring

theorem moment_two {y : ℝ} (hy : 0 < y) : moment 2 y = varTerm y := by
  have hq : ‖exp (-y)‖ < 1 := by simp [abs_of_pos (Real.exp_pos _), hy]
  rw [moment_eq_geom _ hy, var_eq_exp hy]
  simp only [show 2 - 1 = 1 by decide, pow_one, geom_one hq, mul_one_div]

theorem moment_four {y : ℝ} (hy : 0 < y) : moment 4 y = fourthTerm y := by
  have hq : ‖exp (-y)‖ < 1 := by simp [abs_of_pos (Real.exp_pos _), hy]
  rw [moment_eq_geom _ hy, fourthTerm, var_eq_exp hy]
  simp only [show 4 - 1 = 3 by decide, geom_three hq]
  have he : 1 - exp (-y) ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)).ne'
  field_simp
  ring

noncomputable def zetaTwo : ℝ := ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2

theorem summable_inv_sq : Summable fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2 := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
  simpa [Function.comp_def] using hs.comp_injective
    (show Function.Injective (fun n : ℕ => n + 1) by intro a b h; exact Nat.add_right_cancel h)

theorem one_le_zetaTwo : 1 ≤ zetaTwo := by
  unfold zetaTwo
  simpa using (summable_inv_sq.le_tsum 0 (fun _ _ => by positivity))

theorem zetaTwo_le_two : zetaTwo ≤ 2 := by
  unfold zetaTwo
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  have hb (n : ℕ) : (∑ i ∈ range (n + 1), 1 / (i + 1 : ℝ) ^ 2) ≤ 2 - 1 / (n + 1 : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hs : 0 < (n : ℝ) + 1 + 1 := by positivity
      have hf : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / (n + 1) - 1 / (n + 1 + 1) := by
        field_simp [hn.ne', hs.ne']
        nlinarith
      push_cast
      linarith
  intro n
  cases n with
  | zero => simp
  | succ n => exact (hb n).trans (by linarith [show 0 ≤ 1 / (n + 1 : ℝ) by positivity])

theorem term_integrable (r n : ℕ) : IntegrableOn (term r n) (Set.Ioi 0) := by
  let a := (n + 1 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbase : IntegrableOn (fun y : ℝ => exp (-y) * y ^ r) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show 0 < (r : ℝ) + 1 by positivity)
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => exp (-y) * y ^ r) 0 ha).mpr
    (by simpa only [mul_zero] using hbase)
  have he : term r n = fun y => (a ^ (r - 1) / a ^ r) * (exp (-(a*y)) * (a*y) ^ r) := by
    funext y
    dsimp [term, a]
    rw [neg_mul, mul_pow]
    field_simp
  rw [he]
  exact h.const_mul _

theorem integral_term (r n : ℕ) (hr : 1 ≤ r) :
    (∫ y in Set.Ioi 0, term r n y) = (r.factorial : ℝ) * (1 / (n + 1 : ℝ) ^ 2) := by
  let a := (n + 1 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  unfold term
  rw [MeasureTheory.integral_const_mul]
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (r : ℝ) + 1) (r := a) (by positivity) ha
  have hpow : (1 / a) ^ ((r : ℝ) + 1) = (1 / a) ^ (r + 1 : ℕ) := by
    exact_mod_cast (Real.rpow_natCast (1 / a) (r + 1))
  rw [add_sub_cancel_right, hpow, Real.Gamma_nat_eq_factorial] at hi
  simp only [Real.rpow_natCast] at hi
  simp_rw [← neg_mul] at hi
  change a ^ (r - 1) * (∫ y in Set.Ioi 0, y ^ r * exp (-a * y)) = _
  rw [hi, one_div, inv_pow, ← (show r - 1 + 2 = r + 1 by omega), pow_add]
  field_simp [ha.ne']
  rfl

theorem moment_integral (r : ℕ) (hr : 1 ≤ r) :
    IntegrableOn (moment r) (Set.Ioi 0) ∧ (∫ y in Set.Ioi 0, moment r y) = r.factorial * zetaTwo := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hterm (n : ℕ) : Measurable (term r n) := by unfold term; fun_prop
  have hnn (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) : 0 ≤ term r n y := by
    unfold term
    positivity [hy.out]
  have hμ : ∀ᵐ y ∂μ, y ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hnn' (n : ℕ) : 0 ≤ᵐ[μ] term r n := by
    filter_upwards [hμ] with y hy using hnn n hy
  have hint (n : ℕ) : Integrable (term r n) μ := term_integrable r n
  let v (n : ℕ) := (r.factorial : ℝ) * (1 / (n + 1 : ℝ) ^ 2)
  have hv : Summable v := summable_inv_sq.mul_left _
  have hv₀ (n) : 0 ≤ v n := by unfold v; positivity
  have hv' (n) : (∫ y, term r n y ∂μ) = v n := integral_term _ _ hr
  have hsum : Summable fun n => ∫ y, ‖term r n y‖ ∂μ := by
    apply hv.congr
    intro n
    rw [← hv' n]
    apply integral_congr_ae
    filter_upwards [hnn' n] with y hy
    rw [Real.norm_of_nonneg hy]
  have hval : (∫ y in Set.Ioi 0, moment r y) = r.factorial * zetaTwo := by
    unfold moment zetaTwo
    rw [← integral_tsum_of_summable_integral_norm hint hsum, tsum_congr hv']
    exact summable_inv_sq.tsum_mul_left _
  refine ⟨⟨(Measurable.tsum hterm).aestronglyMeasurable, ?_⟩, hval⟩
  have hM : 0 ≤ᵐ[μ] moment r := by
    filter_upwards [hμ] with y hy
    exact tsum_nonneg (fun n => hnn n hy)
  rw [hasFiniteIntegral_iff_ofReal hM]
  calc
    (∫⁻ y, ENNReal.ofReal (moment r y) ∂μ) = ∫⁻ y, ∑' n, ENNReal.ofReal (term r n y) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ] with y hy
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n hy) (summable_term r hy)
    _ = ∑' n, ∫⁻ y, ENNReal.ofReal (term r n y) ∂μ := lintegral_tsum (fun n => (hterm n).ennreal_ofReal.aemeasurable)
    _ = ∑' n, ENNReal.ofReal (v n) := by
      apply tsum_congr
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (hnn' n), hv']
    _ = ENNReal.ofReal (∑' n, v n) := (ENNReal.ofReal_tsum_of_nonneg hv₀ hv).symm
    _ < ∞ := ENNReal.ofReal_lt_top

noncomputable def variance (k : ℕ) (t : ℝ) := ∑ i ∈ range k, varTerm ((i + 1 : ℝ) * t)
noncomputable def fourth (k : ℕ) (t : ℝ) := ∑ i ∈ range k, fourthTerm ((i + 1 : ℝ) * t)
noncomputable def mean (k : ℕ) (t : ℝ) := ∑ i ∈ range k, meanTerm ((i + 1 : ℝ) * t)

end ElasticPartitionMoments

/- Real and imaginary parts of the logarithm of the normalized product. -/

namespace ElasticPartitionPhase
open Real Finset ElasticPartitionMass ElasticPartitionMoments

noncomputable def point (y u : ℝ) : ℂ := (exp (-y) : ℂ) * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I)

noncomputable def logFactor (y u : ℝ) : ℂ :=
  Complex.log (1 - (exp (-y) : ℂ)) - Complex.log (1 - point y u)

theorem norm_point (y u : ℝ) : ‖point y u‖ = exp (-y) := by
  rw [point, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), mul_one]

theorem logFactor_series {y : ℝ} (hy : 0 < y) (u : ℝ) :
    HasSum (fun n : ℕ => ((exp (-(n + 1 : ℝ) * y) / (n + 1) : ℝ) : ℂ) *
      (Complex.exp (((((n + 1 : ℝ) * y) * u : ℝ) : ℂ) * Complex.I) - 1)) (logFactor y u) := by
  obtain hq : exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h₁ := Complex.hasSum_taylorSeries_neg_log' (z := point y u) (by simpa only [norm_point] using hq)
  have h₂ := Complex.hasSum_taylorSeries_neg_log' (z := (exp (-y) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hq)
  rw [logFactor, show Complex.log (1 - (exp (-y) : ℂ)) - Complex.log (1 - point y u) =
    -Complex.log (1 - point y u) - -Complex.log (1 - (exp (-y) : ℂ)) by ring]
  apply (h₁.sub h₂).congr_fun
  intro n
  have hpow : (exp (-y) : ℂ) ^ (n + 1) = (exp (-(n + 1 : ℝ) * y) : ℂ) := by
    rw [← Complex.ofReal_pow, exp_neg_nat_mul]
    simp only [Nat.cast_add, Nat.cast_one]
  have hexp : Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) ^ (n + 1) =
      Complex.exp (((((n + 1 : ℝ) * y) * u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  change _ = _ ^ (n + 1) / _ - _ ^ (n + 1) / _
  rw [point, mul_pow, hpow, hexp]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

theorem logFactor_re_im {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u) :
    -(u ^ 2 * varTerm y / 2) ≤ (logFactor y u).re ∧
    (logFactor y u).re ≤ -(u ^ 2 * varTerm y / 2) + u ^ 4 * fourthTerm y / 24 ∧
    u * meanTerm y - u ^ 3 / 6 * (2 * varTerm y + fourthTerm y / 8) ≤ (logFactor y u).im ∧
    (logFactor y u).im ≤ u * meanTerm y := by
  let w (n : ℕ) := exp (-(n + 1 : ℝ) * y) / (n + 1)
  let a (n : ℕ) := (n + 1 : ℝ) * y
  have hw (n) : 0 ≤ w n := by dsimp [w]; positivity
  have ha (n) : 0 ≤ a n := by dsimp [a]; positivity
  have hsp := logFactor_series hy u
  have hR : HasSum (fun n => w n * (cos (a n * u) - 1)) (logFactor y u).re := by
    apply (Complex.reCLM.hasSum hsp).congr_fun
    intro n
    simp only [w, a, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, exp_zero, one_mul]
  have hI : HasSum (fun n => w n * sin (a n * u)) (logFactor y u).im := by
    apply (Complex.imCLM.hasSum hsp).congr_fun
    intro n
    simp only [w, a, Complex.imCLM_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.exp_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, exp_zero, one_mul]
  have hm₁ := ((summable_term 1 hy).hasSum.mul_left u)
  have hm₂ := ((summable_term 2 hy).hasSum.mul_left (-(u^2 / 2)))
  have hm₄ := ((summable_term 4 hy).hasSum.mul_left (u^4 / 24))
  have hm₃ := (((summable_term 2 hy).hasSum.mul_left 2).add
    ((summable_term 4 hy).hasSum.mul_left (1 / 8))).mul_left (u^3 / 6)
  rw [show (∑' n : ℕ, term 1 n y) = meanTerm y from moment_one hy] at hm₁
  rw [show (∑' n : ℕ, term 2 n y) = varTerm y from moment_two hy] at hm₂ hm₃
  rw [show (∑' n : ℕ, term 4 n y) = fourthTerm y from moment_four hy] at hm₄ hm₃
  have hrepr (n : ℕ) :
      term 1 n y = w n * a n ∧ term 2 n y = w n * a n ^ 2 ∧ term 4 n y = w n * a n ^ 4 := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [w, a, term]
    norm_num
    constructor
    · field_simp
      <;> ring
    constructor <;> field_simp <;> ring
  have hR₁ := hasSum_le (fun n => show -(u^2 / 2) * term 2 n y ≤ _ by
    rw [(hrepr n).2.1]
    calc
      _ = w n * (-(a n * u) ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_sq_div_two_le_cos (x := a n * u)]) (hw n))
    hm₂ hR
  have hR₂ := hasSum_le (fun n => show w n * (cos (a n * u) - 1) ≤ _ by
    change _ ≤ -(u^2 / 2) * term 2 n y + u^4 / 24 * term 4 n y
    rw [(hrepr n).2.1, (hrepr n).2.2]
    calc
      _ ≤ w n * (-(a n * u) ^ 2 / 2 + (a n * u)^4 / 24) :=
        mul_le_mul_of_nonneg_left (by linarith [cos_le_quartic (a n * u)]) (hw n)
      _ = _ := by ring) hR (hm₂.add hm₄)
  have hI₁ := hasSum_le (fun n => show _ ≤ w n * sin (a n * u) by
    change u * term 1 n y - (u ^ 3 / 6) * (2 * term 2 n y + (1 / 8) * term 4 n y) ≤ _
    obtain ⟨h₁,h₂,h₄⟩ := hrepr n
    rw [h₁,h₂,h₄]
    have hc : (a n)^3 ≤ 2 * (a n)^2 + (a n)^4 / 8 := by
      nlinarith only [mul_nonneg (sq_nonneg (a n)) (sq_nonneg (a n - 4))]
    calc
      _ = w n * (a n * u - u^3 / 6 * (2 * (a n)^2 + (a n)^4/8)) := by ring
      _ ≤ w n * (a n * u - (a n * u)^3 / 6) := by
        apply mul_le_mul_of_nonneg_left _ (hw n)
        nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ u^3 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (mul_nonneg (ha n) hu)) (hw n))
    (hm₁.sub hm₃) hI
  have hI₂ := hasSum_le (fun n => show w n * sin (a n * u) ≤ u * term 1 n y by
    rw [(hrepr n).1]
    calc
      _ ≤ w n * (a n * u) := mul_le_mul_of_nonneg_left (Real.sin_le (mul_nonneg (ha n) hu)) (hw n)
      _ = _ := by ring) hI hm₁
  exact ⟨by linarith only [hR₁], by linarith only [hR₂], by linarith only [hI₁], hI₂⟩

noncomputable def logWave (k : ℕ) (t : ℝ) (m : ℤ) (u : ℝ) : ℂ :=
  (((-(m : ℝ) * (t * u) : ℝ) : ℂ) * Complex.I) +
    ∑ i ∈ range k, logFactor ((i + 1 : ℝ) * t) u

theorem exp_logWave (k : ℕ) {t : ℝ} (ht : 0 < t) (m : ℤ) (u : ℝ) :
    Complex.exp (logWave k t m u) = normalized k t m (t * u) := by
  rw [logWave, normalized, Complex.exp_add, Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hy : 0 < (i + 1 : ℝ) * t := by positivity
  have hn : exp (-((i + 1 : ℝ) * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - point ((i + 1 : ℝ) * t) u ≠ 0 := by
    intro h
    have h' := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_point] at h'
    linarith
  have hn' : 1 - (exp (-((i + 1 : ℝ) * t)) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hn.ne' : (1 : ℝ) - exp (-((i + 1 : ℝ) * t)) ≠ 0)
  rw [logFactor, Complex.exp_sub, Complex.exp_log hn', Complex.exp_log hne, wave_power_eq, exp_neg_nat_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, ← neg_mul, point, mul_assoc]

theorem logWave_bounds (k : ℕ) {t : ℝ} (ht : 0 < t) (m : ℤ) {u : ℝ} (hu : 0 ≤ u)
    (hm : mean k t - (m : ℝ) * t = 3) :
    -(variance k t * u^2 / 2) ≤ (logWave k t m u).re ∧
    (logWave k t m u).re ≤ -(variance k t * u^2 / 2) + fourth k t * u^4 / 24 ∧
    3*u - u^3 / 6 * (2 * variance k t + fourth k t / 8) ≤ (logWave k t m u).im ∧
    (logWave k t m u).im ≤ 3*u := by
  have hb (i : ℕ) := logFactor_re_im (show 0 < ((i : ℝ) + 1) * t by positivity) hu
  have hR₁ := Finset.sum_le_sum (s := range k) (fun i _ => (hb i).1)
  have hR₂ := Finset.sum_le_sum (s := range k) (fun i _ => (hb i).2.1)
  have hI₁ := Finset.sum_le_sum (s := range k) (fun i _ => (hb i).2.2.1)
  have hI₂ := Finset.sum_le_sum (s := range k) (fun i _ => (hb i).2.2.2)
  have hsq (x : ℝ) : -(u^2 * x / 2) = -(u^2 / 2) * x := by ring
  have hpow (x : ℝ) : u^4 * x / 24 = (u^4 / 24) * x := by ring
  have hdiv (y : ℝ) : fourthTerm y / 8 = (1/8) * fourthTerm y := by ring
  simp only [hsq, hpow, hdiv, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    at hR₁ hR₂ hI₁ hI₂
  unfold logWave
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add,
    Complex.re_sum, Complex.im_sum]
  unfold mean at hm
  unfold variance fourth
  have hM := congrArg (u * ·) hm
  simp only [mul_sub] at hM
  exact ⟨by nlinarith only [hR₁], by nlinarith only [hR₂],
    by nlinarith only [hI₁,hM], by nlinarith only [hI₂,hM]⟩

end ElasticPartitionPhase

/- Choice of tilt and pointwise moment bounds. -/

namespace ElasticPartitionShape
open Real Finset Set Filter MeasureTheory ElasticPartitionMass ElasticPartitionMoments
open scoped Topology

theorem mean_continuous : Continuous meanTerm := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst y
    rw [continuousAt_iff_punctured_nhds, show meanTerm 0 = 1 by simp [meanTerm]]
    have h : HasDerivAt exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hd : Tendsto (fun y => (exp y - 1) / y) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Real.exp_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using h.tendsto_slope_zero
    have hi := hd.inv₀ one_ne_zero
    rw [inv_one] at hi
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := fun h => hy (by simp [h])
    simp [meanTerm, hn, inv_div]
  · have hd : exp y - 1 ≠ 0 := sub_ne_zero.mpr (by simpa only [exp_zero] using (Real.exp_injective.ne hy))
    have h : ContinuousAt (fun y => y / (exp y - 1)) y := by fun_prop
    apply h.congr
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show y ∈ ({0} : Set ℝ)ᶜ from hy)] with x hx
    simp [meanTerm, show x ≠ 0 from hx]

theorem mean_le_exp {y : ℝ} (hy : 0 < y) : meanTerm y ≤ exp (-(y/2)) := by
  let x := y/2
  have hx : 0 < x := by dsimp [x]; positivity
  have h := Real.self_le_sinh_iff.mpr hx.le
  have he : exp y - 1 = 2 * exp x * sinh x := by
    rw [Real.sinh_eq, Real.exp_neg, show y = x + x by dsimp [x]; ring, Real.exp_add]
    field_simp
  rw [meanTerm, if_neg hy.ne', he, Real.exp_neg]
  apply (div_le_iff₀ (by positivity [lt_of_lt_of_le hx h] : 0 < 2 * exp x * sinh x)).mpr
  have hh : (exp x)⁻¹ * (2 * exp x * sinh x) = 2 * sinh x := by field_simp
  rw [hh]
  dsimp [x] at h
  linarith

theorem mean_le_cap (k : ℕ) {t : ℝ} (ht : 0 < t) : mean k t ≤ k := by
  unfold mean
  calc
    _ ≤ ∑ _i ∈ range k, (1 : ℝ) := by
      exact sum_le_sum fun i _ => (mean_le_exp (by positivity : 0 < (i + 1 : ℝ) * t)).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    _ = _ := by simp

theorem mean_le_inv (k : ℕ) {t : ℝ} (ht : 0 < t) : mean k t ≤ 2 / t := by
  let q := exp (- (t/2))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one hq₀.le hq₁).mul_right q
  have hgeom : HasSum (fun n : ℕ => exp (-((n + 1 : ℝ) * t / 2))) (q / (1 - q)) := by
    rw [div_eq_mul_inv, mul_comm]
    apply hsum.congr_fun
    intro i
    rw [← pow_succ, exp_neg_nat_mul]
    push_cast
    congr 1
    ring
  unfold mean
  calc
    _ ≤ ∑ i ∈ range k, exp (-((i + 1 : ℝ) * t / 2)) :=
      sum_le_sum fun i _ => mean_le_exp (by positivity)
    _ ≤ _ := hgeom.summable.sum_le_tsum _ (fun _ _ => (exp_pos _).le) |>.trans_eq hgeom.tsum_eq
    _ = 1 / (exp (t/2) - 1) := by
      have he := (Real.one_lt_exp_iff.mpr (show 0 < t/2 by positivity)).ne'
      unfold q
      rw [Real.exp_neg]
      field_simp [sub_ne_zero.mpr he]
    _ ≤ _ := by
      have he := Real.add_one_le_exp (t/2)
      have h : t/2 ≤ exp (t/2) - 1 := by linarith
      calc
        _ ≤ 1 / (t/2) := one_div_le_one_div_of_le (by positivity) h
        _ = _ := by ring

theorem choose_tilt {k m : ℕ} (hk : 40 ≤ k) (hm : 3200 ≤ m) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 40 ∧ mean k t - (m : ℝ) * t = 3 ∧ (m : ℝ) * t ≤ k := by
  let F := fun t : ℝ => mean k t - (m : ℝ) * t
  have hc : Continuous F := by
    apply Continuous.sub _ (continuous_const.mul continuous_id)
    exact continuous_finsetSum _ (fun i _ => mean_continuous.comp (continuous_const.mul continuous_id))
  have h0 : F 0 = k := by simp [F, mean, meanTerm]
  have h1 : F (1/40) ≤ 0 := by
    have hp : (3200 : ℝ) ≤ m := by exact_mod_cast hm
    have hh := mean_le_inv k (t := 1/40) (by norm_num)
    change mean k (1/40) - (m : ℝ) * (1/40) ≤ 0
    linarith
  have hin : (3 : ℝ) ∈ Icc (F (1/40)) (F 0) :=
    ⟨by linarith, by rw [h0]; exact_mod_cast (show 3 ≤ k by omega)⟩
  obtain ⟨t, ⟨ht₀,ht₁⟩, hF⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/40) hc.continuousOn hin
  have hp : 0 < t := by
    refine lt_of_le_of_ne ht₀ fun h => ?_
    have hK : (40 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← h, h0] at hF
    linarith
  refine ⟨t, hp, ht₁, hF, ?_⟩
  change mean k t - (m : ℝ) * t = 3 at hF
  linarith only [hF, mean_le_cap k hp]

theorem var_pos (y : ℝ) (hy : 0 ≤ y) : 0 < varTerm y := by
  by_cases h : y = 0
  · simp [h, varTerm]
  · simp only [varTerm, if_neg h]
    have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h)
    positivity [Real.sinh_pos_iff.mpr (show 0 < y/2 by positivity)]

theorem var_le_one {y : ℝ} (hy : 0 ≤ y) : varTerm y ≤ 1 := by
  by_cases h : y = 0
  · simp [h, varTerm]
  · have hp : 0 < y/2 := by have : 0 < y := lt_of_le_of_ne hy (Ne.symm h); positivity
    have hs : y/2 ≤ sinh (y/2) := Real.self_le_sinh_iff.mpr hp.le
    have hb : y / (2 * sinh (y/2)) ≤ 1 := (div_le_one (by positivity [lt_of_lt_of_le hp hs])).mpr (by linarith)
    have hq : 0 ≤ y / (2 * sinh (y/2)) := by positivity [lt_of_lt_of_le hp hs]
    rw [varTerm, if_neg h]
    nlinarith

theorem var_lower {y : ℝ} (hy : 0 ≤ y) (h' : y ≤ 2) :
    (1 - (y/2)^2/6)^2 ≤ varTerm y := by
  by_cases h : y = 0
  · norm_num [h, varTerm]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h)
    have hp : 0 < 1 - (y/2)^2/6 := by nlinarith
    have hs : 0 < sinh (y/2) := Real.sinh_pos_iff.mpr (by positivity)
    have hf := sinh_le_fraction (show 0 ≤ y/2 by positivity) (by linarith : y/2 ≤ 1)
    have hg := (le_div_iff₀ hp).mp hf
    have hb : 1 - (y/2)^2/6 ≤ y / (2 * sinh (y/2)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hg]
    rw [varTerm, if_neg h]
    exact pow_le_pow_left₀ hp.le hb _

theorem variance_le_cap (k : ℕ) {t : ℝ} (ht : 0 < t) : variance k t ≤ k := by
  unfold variance
  calc
    _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun i _ => var_le_one (by positivity)
    _ = _ := by simp

theorem variance_mono {k l : ℕ} (hkl : k ≤ l) {t : ℝ} (ht : 0 < t) : variance k t ≤ variance l t :=
  sum_le_sum_of_subset_of_nonneg (range_mono hkl) (fun i _ _ => (var_pos _ (by positivity)).le)

theorem variance_ge_36 (k : ℕ) (hk : 40 ≤ k) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) :
    36 ≤ variance k t := by
  refine le_trans ?_ (variance_mono hk ht)
  change 36 ≤ ∑ i ∈ range 40, varTerm ((i + 1 : ℝ) * t)
  have h := sum_le_sum (s := range 40) (f := fun _ => (9/10 : ℝ))
    (g := fun i : ℕ => varTerm ((i + 1 : ℝ) * t)) (fun i hi => by
      have hi' : (i + 1 : ℝ) ≤ 40 := by exact_mod_cast (show i + 1 ≤ 40 by simpa using hi)
      let y := (i + 1 : ℝ) * t
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hy' : y ≤ 1 := by
        dsimp [y]; nlinarith only [mul_le_mul hi' ht' ht.le (by norm_num : (0 : ℝ) ≤ 40)]
      have hq : (23/24 : ℝ) ≤ 1 - (y/2)^2/6 := by nlinarith
      exact (by norm_num : (9/10 : ℝ) ≤ (23/24)^2).trans
        ((pow_le_pow_left₀ (by norm_num) hq 2).trans (var_lower hy (by linarith))))
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, show (40 : ℝ) * (9/10) = 36 by norm_num] using h

theorem variance_ge_52 (k : ℕ) (hk : 60 ≤ k) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) :
    52 ≤ variance k t := by
  refine le_trans ?_ (variance_mono hk ht)
  have h₄₀ := variance_ge_36 40 le_rfl ht ht'
  have h₂₀ := sum_le_sum (s := range 20) (f := fun _ => (4/5 : ℝ))
    (g := fun i : ℕ => varTerm ((40 + i + 1 : ℝ) * t)) (fun i hi => by
      have hi' : (i + 1 : ℝ) ≤ 20 := by exact_mod_cast (show i + 1 ≤ 20 by simpa using hi)
      let y := (40 + i + 1 : ℝ) * t
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hy' : y ≤ 3/2 := by
        dsimp [y]
        nlinarith only [mul_le_mul (show (40 + i + 1 : ℝ) ≤ 60 by linarith) ht' ht.le (by norm_num : (0 : ℝ) ≤ 60)]
      have hq : (29/32 : ℝ) ≤ 1 - (y/2)^2/6 := by nlinarith
      exact (by norm_num : (4/5 : ℝ) ≤ (29/32)^2).trans
        ((pow_le_pow_left₀ (by norm_num) hq 2).trans (var_lower hy (by linarith))))
  norm_num only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at h₂₀
  rw [show 60 = 40 + 20 by decide, variance, sum_range_add]
  push_cast
  change 36 ≤ ∑ i ∈ range 40, varTerm ((i + 1 : ℝ) * t) at h₄₀
  linarith

private theorem sinh_aux {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * cosh x - sinh x ∧ x * cosh x - sinh x ≤ x^2/3 * sinh x := by
  let A (x : ℝ) := x * cosh x - sinh x
  have hd (z : ℝ) : HasDerivAt A (z * sinh z) z := by
    refine (((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)).congr_deriv ?_
    simp
  have hm : MonotoneOn A (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact mul_nonneg hz' (Real.sinh_nonneg_iff.mpr hz')
  have hA (z : ℝ) (hz : 0 ≤ z) : 0 ≤ A z := by
    have h := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) hz hz
    simpa [A] using h
  let G (z : ℝ) := z^2/3 * sinh z - A z
  have hg (z : ℝ) : HasDerivAt G (z/3 * A z) z := by
    refine (((((hasDerivAt_id z).pow 2).div_const 3).mul (Real.hasDerivAt_sinh z)).sub (hd z)).congr_deriv ?_
    simp [A]; ring
  have hm' : MonotoneOn G (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (hg z).continuousAt.continuousWithinAt)
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hg z).deriv]
    exact mul_nonneg (by positivity) (hA z hz')
  have hx' := hm' (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  refine ⟨hA x hx, ?_⟩
  simpa [G, A, sub_nonneg] using hx'

private theorem var_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt varTerm
      (-(y/2) * ((y/2) * cosh (y/2) - sinh (y/2)) / sinh (y/2)^3) y := by
  have hp : 0 < sinh (y/2) := Real.sinh_pos_iff.mpr (by positivity)
  have h₀ := (hasDerivAt_id y).div_const 2
  have h₁ := (Real.hasDerivAt_sinh (y/2)).comp y h₀
  have hd := (h₀.div h₁ hp.ne').pow 2
  have heq : (fun z : ℝ => (z/2 / sinh (z/2))^2) =ᶠ[𝓝 y] varTerm := by
    filter_upwards [lt_mem_nhds hy] with x hx
    rw [varTerm, if_neg hx.ne']
    congr 1
    ring
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [id_eq, Pi.div_apply, Function.comp_apply]
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  <;> ring

theorem var_deriv_bounds {y : ℝ} (hy : 0 < y) :
    deriv varTerm y ≤ 0 ∧ -y/6 ≤ deriv varTerm y ∧ -varTerm y ≤ deriv varTerm y := by
  let x := y/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : 0 < sinh x := Real.sinh_pos_iff.mpr hx
  have hxs : x ≤ sinh x := Real.self_le_sinh_iff.mpr hx.le
  have hA := sinh_aux hx.le
  rw [(var_deriv hy).deriv]
  change -x * (x * cosh x - sinh x) / sinh x^3 ≤ 0 ∧
    -y/6 ≤ -x * (x * cosh x - sinh x) / sinh x^3 ∧
    -varTerm y ≤ -x * (x * cosh x - sinh x) / sinh x^3
  refine ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hA.1) (by positivity), ?_, ?_⟩
  · apply (le_div_iff₀ (pow_pos hs _)).mpr
    have hmul := mul_le_mul_of_nonneg_left hA.2 hx.le
    have hsq := pow_le_pow_left₀ hx.le hxs 2
    have hsq' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ x * sinh x / 3 by positivity)
    have he : y = 2 * x := by dsimp [x]; ring
    rw [he]
    nlinarith only [hmul, hsq']
  · rw [varTerm, if_neg hy.ne', show y / (2 * sinh (y/2)) = x / sinh x by dsimp [x]; ring]
    apply (le_div_iff₀ (pow_pos hs _)).mpr
    have he : cosh x - sinh x = exp (-x) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    have he' : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hh : x * cosh x - sinh x ≤ x * sinh x := by
      have hm := mul_le_of_le_one_right hx.le he'
      nlinarith only [hm, hxs, congrArg (x * ·) he]
    have hmul := mul_le_mul_of_nonneg_left hh hx.le
    have hv : -(x / sinh x)^2 * sinh x^3 = -(x^2 * sinh x) := by field_simp
    rw [hv]
    linarith

theorem var_antitone : AntitoneOn varTerm (Ici 0) := by
  have h : AntitoneOn varTerm (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun y hy => (var_deriv hy).continuousAt.continuousWithinAt)
      (fun y hy => (var_deriv (interior_subset hy : 0 < y)).differentiableAt.differentiableWithinAt)
    exact fun y hy => (var_deriv_bounds (interior_subset hy : 0 < y)).1
  intro x hx y hy hxy
  by_cases hx' : x = 0
  · simpa [hx', varTerm] using var_le_one hy
  · exact h (lt_of_le_of_ne hx (Ne.symm hx')) (lt_of_lt_of_le (lt_of_le_of_ne hx (Ne.symm hx')) hxy) hxy

theorem ratio_mono : MonotoneOn (fun y : ℝ => y^2 + 6*varTerm y) (Ioi 0) := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y : ℝ => y^2 + 6*varTerm y)
      (2*y + 6*deriv varTerm y) y := by
    refine (((hasDerivAt_id y).pow 2).add ((var_deriv hy).const_mul 6)).congr_deriv ?_
    rw [(var_deriv hy).deriv]
    simp only [id_eq]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy : 0 < y)).differentiableAt.differentiableWithinAt)
  intro y hy
  have hy' : 0 < y := interior_subset hy
  rw [(hd y hy').deriv]
  linarith only [hy', (var_deriv_bounds hy').2.1]

theorem exp_fourth_mono : MonotoneOn (fun y : ℝ => exp y * fourthTerm y) (Ioi 0) := by
  have h : MonotoneOn (fun y : ℝ => exp y * varTerm y) (Ioi 0) := by
    have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun z : ℝ => exp z * varTerm z)
        (exp y * (varTerm y + deriv varTerm y)) y := by
      refine ((Real.hasDerivAt_exp y).mul (var_deriv hy)).congr_deriv ?_
      rw [(var_deriv hy).deriv]
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy : 0 < y)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : 0 < y := interior_subset hy
    rw [(hd y hy').deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [(var_deriv_bounds hy').2.2])
  intro x hx y hy hxy
  simp only [fourthTerm, ← mul_assoc]
  exact mul_le_mul (h hx hy hxy) (ratio_mono hx hy hxy)
    (by positivity [(var_pos x hx.out.le).le]) (by positivity [(var_pos y hy.out.le).le])

end ElasticPartitionShape

/- Uniform bounds for the discrete sums of moments. -/

namespace ElasticPartitionShape
open Real Finset Set Filter MeasureTheory ElasticPartitionMass ElasticPartitionMoments
open scoped Topology

theorem var_integral :
    IntegrableOn varTerm (Ioi 0) ∧ (∫ y in Ioi 0, varTerm y) = 2 * zetaTwo := by
  have h := moment_integral 2 (by decide)
  refine ⟨h.1.congr_fun (fun y hy => moment_two hy) measurableSet_Ioi, ?_⟩
  have e := setIntegral_congr_fun (f := moment 2) (g := varTerm) (s := Ioi 0) (μ := volume)
    measurableSet_Ioi (fun _ hy => moment_two hy)
  rw [← e]
  simpa [Nat.factorial] using h.2

theorem fourth_integral :
    IntegrableOn fourthTerm (Ioi 0) ∧ (∫ y in Ioi 0, fourthTerm y) = 24 * zetaTwo := by
  have h := moment_integral 4 (by decide)
  refine ⟨h.1.congr_fun (fun y hy => moment_four hy) measurableSet_Ioi, ?_⟩
  have e := setIntegral_congr_fun (f := moment 4) (g := fourthTerm) (s := Ioi 0) (μ := volume)
    measurableSet_Ioi (fun _ hy => moment_four hy)
  rw [← e]
  simpa [Nat.factorial] using h.2

theorem variance_series {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => varTerm ((n + 1 : ℝ) * t)) ∧
    (2 * zetaTwo / t - 1 ≤ ∑' n : ℕ, varTerm ((n + 1 : ℝ) * t)) ∧
    (∑' n : ℕ, varTerm ((n + 1 : ℝ) * t)) ≤ 2 * zetaTwo / t := by
  let f (x : ℝ) := varTerm (x * t)
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    apply var_antitone (mul_nonneg hx ht.le) (mul_nonneg hy ht.le)
    exact mul_le_mul_of_nonneg_right hxy ht.le
  have hi : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_right_iff varTerm 0 ht).mpr
    simpa only [zero_mul] using var_integral.1
  have hn (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 ≤ f x := (var_pos _ (mul_nonneg hx.out.le ht.le)).le
  have hF : (∫ x in Ioi 0, f x) = 2 * zetaTwo / t := by
    unfold f
    rw [integral_comp_mul_right_Ioi _ _ ht, zero_mul, var_integral.2, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hs := hanti.summable_of_integrableOn_Ioi_zero hi hn
  have hss := (summable_nat_add_iff 1).mpr hs
  have hu := hanti.tsum_add_one_le_integral hi hn
  have hl := hanti.integral_le_tsum hs hn
  rw [hF, hs.tsum_eq_zero_add] at hl
  rw [hF] at hu
  have hz : f 0 = 1 := by simp [f, varTerm]
  rw [Nat.cast_zero, hz] at hl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [f, Nat.cast_add, Nat.cast_one] using hss
  · simpa only [f, Nat.cast_add, Nat.cast_one] using sub_le_iff_le_add'.mpr hl
  · simpa only [f, Nat.cast_add, Nat.cast_one] using hu

theorem variance_le_inv (k : ℕ) {t : ℝ} (ht : 0 < t) : variance k t ≤ 4 / t := by
  obtain ⟨hs, _, h⟩ := variance_series ht
  apply (hs.sum_le_tsum (range k) (fun i _ => (var_pos _ (by positivity)).le)).trans
  apply h.trans
  exact div_le_div_of_nonneg_right (by linarith only [zetaTwo_le_two]) ht.le

theorem fourth_series {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => fourthTerm ((n + 1 : ℝ) * t)) ∧
    (∑' n : ℕ, fourthTerm ((n + 1 : ℝ) * t)) ≤ exp t * (24 * zetaTwo / t) := by
  let f (x : ℝ) := fourthTerm (x * t)
  let g (x : ℝ) := exp t * f x
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
    unfold f fourthTerm
    have h := var_pos (x*t) (mul_nonneg hx ht.le)
    positivity
  have hn' (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 ≤ g x := mul_nonneg (exp_pos t).le (hn x hx.out.le)
  have hf : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_right_iff fourthTerm 0 ht).mpr
    simpa only [zero_mul] using fourth_integral.1
  have hg : IntegrableOn g (Ioi 0) := hf.const_mul _
  have hG : (∫ x in Ioi 0, g x) = exp t * (24 * zetaTwo / t) := by
    unfold g f
    rw [integral_const_mul, integral_comp_mul_right_Ioi _ _ ht, zero_mul, fourth_integral.2, smul_eq_mul]
    ring
  have hb (k : ℕ) : (∑ i ∈ range k, fourthTerm ((i + 1 : ℝ) * t)) ≤ exp t * (24 * zetaTwo / t) := by
    have hs : (∑ i ∈ Finset.Ico 1 (k + 1), f i) ≤ ∫ x in ((1 : ℕ) : ℝ)..(k+1 : ℕ), g x := by
      apply sum_Ico_le_integral_of_le (a := 1) (b := k+1) (by omega)
      · intro i hi x hx
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
        have hx' : (i : ℝ) ≤ x := hx.1
        have hupper : x ≤ (i : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hx.2.le
        have hp : 0 < (i : ℝ) * t := mul_pos (by linarith) ht
        have hxt : (i : ℝ) * t ≤ x*t := mul_le_mul_of_nonneg_right hx' ht.le
        have hxt' : x*t - i*t ≤ t := by
          nlinarith only [mul_le_mul_of_nonneg_right hupper ht.le]
        have h := exp_fourth_mono hp (hp.trans_le hxt) hxt
        have he : exp (x*t - i*t) * f x ≤ g x :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxt') (hn x (by linarith))
        refine le_trans ?_ he
        rw [Real.exp_sub, div_mul_eq_mul_div]
        apply (le_div_iff₀ (Real.exp_pos ((i : ℝ)*t))).2
        dsimp [f] at *
        convert h using 1 <;> ring
      · apply hg.mono_set
        intro x hx
        have : (1 : ℝ) ≤ x := by simpa only [Nat.cast_one] using hx.1
        exact lt_of_lt_of_le zero_lt_one this
    rw [Finset.sum_Ico_eq_sum_range, show k+1-1=k by omega] at hs
    simp only [f, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] at hs
    rw [← hG]
    apply hs.trans
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1:ℝ) ≤ (k : ℝ) + 1)]
    apply setIntegral_mono_set hg (ae_restrict_of_forall_mem measurableSet_Ioi hn')
      (Filter.Eventually.of_forall (fun x hx => show x ∈ Ioi (0 : ℝ) from zero_lt_one.trans hx.1))
  have hs := summable_of_sum_range_le (fun i : ℕ => hn (i + 1) (by positivity)) hb
  exact ⟨hs, hs.tsum_le_of_sum_range_le hb⟩

theorem fourth_le_variance (k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) :
    fourth k t ≤ 13 * variance k t := by
  let y (i : ℕ) := (i + 1 : ℝ) * t
  let a (i : ℕ) := fourthTerm (y i) - 13 * varTerm (y i)
  have hY (i : ℕ) : 0 < y i := by dsimp [y]; positivity
  have hnonneg (i j : ℕ) (hij : i ≤ j) (hi : 0 < a i) : 0 ≤ a j := by
    have hY' : y i ≤ y j := by
      have h : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right (add_le_add_left h 1) ht.le
    have hi' : 13 ≤ (y i)^2 + 6 * varTerm (y i) := by
      unfold a fourthTerm at hi
      by_contra! hn
      have hb := mul_pos (var_pos (y i) (hY i).le) (sub_pos.mpr hn)
      linarith only [hb, hi]
    have hj := hi'.trans (ratio_mono (hY i) (hY j) hY')
    have hv := mul_nonneg (var_pos (y j) (hY j).le).le (sub_nonneg.mpr hj)
    unfold a fourthTerm
    linarith only [hv]
  obtain ⟨hb, hbl, _⟩ := variance_series ht
  obtain ⟨hd, hdu⟩ := fourth_series ht
  have ha : Summable a := hd.sub (hb.mul_left 13)
  have hall : ∑' i, a i ≤ 0 := by
    unfold a y
    rw [hd.tsum_sub (hb.mul_left 13), hb.tsum_mul_left]
    have hEt : exp t ≤ 40/39 := by
      have h := Real.add_one_le_exp (-t)
      rw [Real.exp_neg, ← one_div] at h
      have h' : (39/40 : ℝ) ≤ 1 / exp t := by linarith
      have h'' := (le_div_iff₀ (exp_pos t)).mp h'
      linarith
    have hZ := one_le_zetaTwo
    have hh : exp t * (24 * zetaTwo / t) ≤ 13 * (2 * zetaTwo / t - 1) := by
      have H := mul_le_mul_of_nonneg_right hEt (show 0 ≤ 24 * zetaTwo by linarith)
      have h' := mul_le_mul_of_nonneg_right ht' (show (0 : ℝ) ≤ 13 by norm_num)
      apply (le_of_mul_le_mul_right ?_ ht)
      field_simp
      nlinarith only [H, h', hZ]
    linarith only [hdu, hbl, hh]
  by_contra! h
  have hpos : 0 < ∑ i ∈ range k, a i := by
    unfold a y
    rw [sum_sub_distrib, ← mul_sum]
    exact sub_pos.mpr h
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ range k, 0 < a i := by
    by_contra! hn
    exact hpos.not_ge (Finset.sum_nonpos hn)
  have hpost : 0 ≤ ∑' n : ℕ, a (n+k) :=
    tsum_nonneg (fun n => hnonneg i (n+k) (by have := mem_range.mp hi; omega) hi')
  have hsum := ha.sum_add_tsum_nat_add k
  linarith only [hpos, hpost, hsum, hall]

theorem fourth_le_square (k : ℕ) (hk : 40 ≤ k) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) :
    fourth k t ≤ (variance k t)^2/4 := by
  by_cases h : 60 ≤ k
  · have hB := variance_ge_52 k h ht ht'
    have hD := fourth_le_variance k ht ht'
    nlinarith only [mul_nonneg (show 0 ≤ variance k t by linarith) (show 0 ≤ variance k t-52 by linarith), hD]
  · have hD : fourth k t ≤ (33/4) * variance k t := by
      unfold fourth variance
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      let y := (i + 1 : ℝ) * t
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hy' : y ≤ 3/2 := by
        have h' : (i+1 : ℝ) ≤ 60 := by exact_mod_cast (show i+1 ≤ 60 by have := mem_range.mp hi; omega)
        nlinarith only [mul_le_mul h' ht' ht.le (by norm_num : (0:ℝ) ≤ 60)]
      have hq := var_le_one hy
      have hsq := pow_le_pow_left₀ hy hy' 2
      change fourthTerm y ≤ _
      unfold fourthTerm
      rw [mul_comm (33/4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hq, hsq]) (var_pos y hy).le
    have hB := variance_ge_36 k hk ht ht'
    nlinarith only [mul_nonneg (show 0 ≤ variance k t by linarith) (show 0 ≤ variance k t-33 by linarith), hD]

end ElasticPartitionShape

/- A rational certificate for angles at least 2/25. -/

namespace ElasticPartitionMassGrid

open Finset Real ElasticPartitionMass

def gap (a j : ℕ) : ℕ :=
  let b := (a * j) % 500
  min b (500 - b) - j

def numer (a j : ℕ) : ℕ := (3200 * gap a j) ^ 2
def denom (j : ℕ) : ℕ := (21 * 500 * j) ^ 2
def factor (a j : ℕ) : ℕ := 4 + (4 * numer a j) / denom j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ a : Fin 245,
    (10 ^ 20 * 4 ^ 40 ≤ ∏ i ∈ range 40, factor (a.val + 6) (i + 1)) ∧
    (10 ≤ ((range 40).filter fun i => denom (i + 1) ≤ numer (a.val + 6) (i + 1)).card) := by
  decide +kernel

theorem sin_of_scaled_cell {a j : ℕ} {w : ℝ} (ha : (a : ℝ) ≤ w) (hb : w ≤ a + 1) :
    2 * (gap a j : ℝ) / 500 ≤ |sin (π * (j * w / 500))| := by
  by_cases hgap : gap a j = 0
  · simp [hgap]
  let v := (a * j) % 500
  let q := (a * j) / 500
  let s := (v : ℝ) + j * (w - a)
  have hg : gap a j = min v (500 - v) - j := rfl
  have hv : v < 500 := Nat.mod_lt _ (by decide)
  have hlow : (gap a j : ℝ) ≤ s := by
    have h : gap a j ≤ v := by omega
    have h' : (gap a j : ℝ) ≤ v := by exact_mod_cast h
    dsimp [s]
    linarith [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) (sub_nonneg.mpr ha)]
  have hhigh : s ≤ 500 - (gap a j : ℝ) := by
    have h : v + j + gap a j ≤ 500 := by omega
    have h' : (v : ℝ) + j + gap a j ≤ 500 := by exact_mod_cast h
    dsimp [s]
    linarith [mul_le_mul_of_nonneg_left (show w - a ≤ 1 by linarith) (show 0 ≤ (j : ℝ) by positivity)]
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ (gap a j : ℝ)).trans hlow
  have hs₁ : s ≤ 500 := by
    linarith only [hhigh, Nat.cast_nonneg (α := ℝ) (gap a j)]
  have hw : (v : ℝ) + 500 * q = a * j := by exact_mod_cast Nat.mod_add_div (a * j) 500
  have harg : π * (j * w / 500) = π * s / 500 + q * π := by
    dsimp only [s]
    linear_combination π / 500 * (-hw)
  have hx₀ : 0 ≤ π * s / 500 := by positivity [Real.pi_pos]
  have hx₁ : π * s / 500 ≤ π := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs₁)]
  rw [harg, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx₀ hx₁)]
  by_cases hhalf : s ≤ 250
  · have hx : π * s / 500 ≤ π / 2 := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)]
    have hsin := Real.mul_le_sin hx₀ hx
    have he : 2 / π * (π * s / 500) = 2 * s / 500 := by field_simp
    rw [he] at hsin
    linarith
  · rw [← Real.sin_pi_sub]
    have hx : π - π * s / 500 ≤ π / 2 := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (le_of_not_ge hhalf))]
    have hsin := Real.mul_le_sin (sub_nonneg.mpr hx₁) hx
    have he : 2 / π * (π - π * s / 500) = 2 * (500 - s) / 500 := by field_simp
    rw [he] at hsin
    linarith

noncomputable def level (a j : ℕ) : ℝ := (numer a j : ℝ) / denom j

theorem factor_le_level (a j : ℕ) (hj : 0 < j) : (factor a j : ℝ) / 4 ≤ 1 + level a j := by
  have hd : 0 < (denom j : ℝ) := by unfold denom; positivity
  have hb := Nat.div_mul_le_self (4 * numer a j) (denom j)
  have hb' : (((4 * numer a j) / denom j : ℕ) : ℝ) * denom j ≤ 4 * numer a j := by exact_mod_cast hb
  have he : (((4 * numer a j) / denom j : ℕ) : ℝ) ≤ 4 * level a j := by
    simpa only [level, mul_div_assoc] using (le_div_iff₀ hd).mpr hb'
  unfold factor
  push_cast
  linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prod_levels (a : Fin 245) : (10 : ℝ) ^ 20 ≤ ∏ i ∈ range 40, (1 + level (a.val + 6) (i + 1)) := by
  have h := (certificate a).1
  have h' : (10 : ℝ) ^ 20 * 4 ^ 40 ≤ ∏ i ∈ range 40, (factor (a.val + 6) (i + 1) : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hc
  have h4 : 0 < (4 : ℝ) ^ 40 := pow_pos (by norm_num) _
  calc
    _ ≤ (∏ i ∈ range 40, (factor (a.val + 6) (i + 1) : ℝ)) / 4 ^ 40 := (le_div_iff₀ h4).mpr h'
    _ = ∏ i ∈ range 40, ((factor (a.val + 6) (i + 1) : ℝ) / 4) := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ _ := by
      exact Finset.prod_le_prod (s := range 40)
        (f := fun i => (factor (a.val + 6) (i + 1) : ℝ) / 4)
        (g := fun i => 1 + level (a.val + 6) (i + 1))
        (fun i _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
        (fun i _ => factor_le_level (a.val + 6) (i + 1) (Nat.succ_pos i))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prod_scaled (a : Fin 245) {q : ℝ} (hq : 1 ≤ q) :
    (10 : ℝ) ^ 20 * q ^ 10 ≤ ∏ i ∈ range 40, (1 + level (a.val + 6) (i + 1) * q ^ 2) := by
  let good := fun i => denom (i + 1) ≤ numer (a.val + 6) (i + 1)
  have hgood : 10 ≤ ((range 40).filter good).card := (certificate a).2
  have hbase : q ^ 10 ≤ ∏ i ∈ range 40, (if good i then q else 1) := by
    rw [← Finset.prod_filter good (fun _ => q), Finset.prod_const]
    exact pow_le_pow_right₀ hq hgood
  calc
    _ ≤ (∏ i ∈ range 40, (1 + level (a.val + 6) (i + 1))) *
        ∏ i ∈ range 40, (if good i then q else 1) :=
      mul_le_mul (prod_levels a) hbase (by positivity) ((by positivity : 0 ≤ (10 : ℝ) ^ 20).trans (prod_levels a))
    _ ≤ _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro i _
        have hn : 0 ≤ level (a.val + 6) (i + 1) := by unfold level; positivity
        exact mul_nonneg (by linarith) (by split_ifs <;> linarith)
      · intro i _
        let A := level (a.val + 6) (i + 1)
        have ha : 0 ≤ A := by unfold A level; positivity
        change (1 + A) * (if good i then q else 1) ≤ 1 + A * q ^ 2
        split_ifs with hi
        · have ha' : 1 ≤ A := by
            have h : (denom (i + 1) : ℝ) ≤ numer (a.val + 6) (i + 1) := by exact_mod_cast hi
            unfold A level
            apply (le_div_iff₀ (by unfold denom; positivity)).mpr
            simpa using h
          have haq : 1 ≤ A * q := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hq)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr haq)]
        · have hsq : 1 ≤ q ^ 2 := by nlinarith
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hsq)]

theorem decay_lower (a j : ℕ) {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 40)
    (hj : 0 < j) (hj' : j ≤ 40) (ha : (a : ℝ) ≤ 500 * x / (2 * π))
    (hb : 500 * x / (2 * π) ≤ a + 1) :
    1 + level a j * (1 / (40 * t)) ^ 2 ≤ decay t x j := by
  have harg : π * (j * (500 * x / (2 * π)) / 500) = j * x / 2 := by field_simp [Real.pi_ne_zero]
  have hs := sin_of_scaled_cell (j := j) ha hb
  rw [harg] at hs
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj₁ : (j : ℝ) ≤ 40 := by exact_mod_cast hj'
  have hz : 0 < j * t / 2 := by positivity
  have hsinh := sinh_small hz.le (by nlinarith [mul_le_mul hj₁ ht' ht.le (by positivity : (0 : ℝ) ≤ 40)])
  have hsinh₀ : 0 < sinh (j * t / 2) := Real.sinh_pos_iff.mpr hz
  let s := 2 * (gap a j : ℝ) / 500
  let d := (21 / 20 : ℝ) * (j * t / 2)
  have hratio : s / d ≤ |sin (j * x / 2)| / sinh (j * t / 2) := by
    refine (div_le_div_of_nonneg_left (by unfold s; positivity) hsinh₀ hsinh).trans ?_
    exact div_le_div_of_nonneg_right hs hsinh₀.le
  have hsq := (sq_le_sq₀ (by unfold s d; positivity) (by positivity)).mpr hratio
  have hsquare : (s / d) ^ 2 ≤ (sin (j * x / 2) / sinh (j * t / 2)) ^ 2 := by
    simpa only [div_pow, sq_abs] using hsq
  have he : (s / d) ^ 2 = level a j * (1 / (40 * t)) ^ 2 := by
    unfold s d level numer denom
    push_cast
    field_simp [ht.ne', hj₀.ne']
    ring
  rw [he] at hsquare
  exact add_le_add_right hsquare 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem normalized_far (k : ℕ) (hk : 40 ≤ k) {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 40)
    (hx : 2 / 25 ≤ x) (hx' : x ≤ π) (m : ℤ) :
    ‖normalized k t m x‖ ≤ (40 * t) ^ 5 / 10 ^ 10 := by
  let w := 500 * x / (2 * π)
  let a := ⌊w⌋₊
  have hw : 0 ≤ w := by unfold w; positivity [Real.pi_pos, show 0 ≤ x by linarith]
  have ha : (a : ℝ) ≤ w := Nat.floor_le hw
  have hb : w ≤ a + 1 := (Nat.lt_floor_add_one w).le
  have h₆ : 6 ≤ a := by
    apply Nat.le_floor
    unfold w
    apply (le_div_iff₀ (by positivity [Real.pi_pos])).mpr
    push_cast
    linarith [Real.pi_lt_d2]
  have h₂₅₀ : a ≤ 250 := by
    have hw' : w ≤ 250 := by
      unfold w
      apply (div_le_iff₀ (by positivity [Real.pi_pos])).mpr
      linarith
    exact_mod_cast ha.trans hw'
  let ai : Fin 245 := ⟨a - 6, by omega⟩
  have hei : ai.val + 6 = a := by dsimp [ai]; omega
  let q := 1 / (40 * t)
  have hq : 1 ≤ q := (le_div_iff₀ (by positivity : 0 < 40 * t)).mpr (by linarith)
  have lower : (10 : ℝ) ^ 20 * q ^ 10 ≤ ∏ i ∈ range k, decay t x (i + 1) := calc
    _ ≤ ∏ i ∈ range 40, (1 + level a (i + 1) * q ^ 2) := by simpa only [hei] using prod_scaled ai hq
    _ ≤ ∏ i ∈ range 40, decay t x (i + 1) := by
      apply Finset.prod_le_prod (fun _ _ => by unfold level; positivity)
      intro i hi
      exact decay_lower _ _ ht ht' (by omega) (by have := Finset.mem_range.mp hi; omega) ha hb
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hk)
      (fun _ _ => (zero_le_one.trans (one_le_decay _ _ _))) (fun _ _ _ => one_le_decay _ _ _)
  have hp : 0 < (10 : ℝ) ^ 20 * q ^ 10 := by positivity [lt_of_lt_of_le zero_lt_one hq]
  have he : ((40 * t) ^ 5 / 10 ^ 10) ^ 2 = ((10 : ℝ) ^ 20 * q ^ 10)⁻¹ := by
    dsimp [q]
    field_simp [ht.ne']
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_normalized_sq k ht, he]
  exact (inv_le_inv₀ (hp.trans_le lower) hp).mpr lower

end ElasticPartitionMassGrid

/- Product bounds from a prefix of the allowed part sizes. -/

namespace ElasticPartitionEnvelope
open Real Finset ElasticPartitionMass

private theorem sin_ray {x r : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) :
    (1 - r^2/6) * x ≤ sin x := by
  have hsq := pow_le_pow_left₀ hx hr 2
  nlinarith only [Real.sin_ge_sub_cube hx, mul_le_mul_of_nonneg_right hsq hx]

private theorem decay_from_ray (j : ℕ) {t u α β : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hj : 0 < j) (hα : 0 ≤ α) (hβ : 0 < β)
    (hS : α * ((j : ℝ) * (t*u) / 2) ≤ sin ((j : ℝ) * (t*u) / 2))
    (hH : sinh ((j : ℝ)*t/2) ≤ β * ((j : ℝ)*t/2)) :
    1 + (α/β)^2*u^2 ≤ decay t (t*u) j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hy : 0 < (j : ℝ)*t/2 := by positivity
  have hH₀ := Real.sinh_pos_iff.mpr hy
  have hn : 0 ≤ α * ((j : ℝ)*(t*u)/2) := by positivity
  have hQ : α/β*u ≤ sin ((j : ℝ)*(t*u)/2) / sinh ((j : ℝ)*t/2) := calc
    _ = (α * ((j : ℝ)*(t*u)/2)) / (β * ((j : ℝ)*t/2)) := by
      field_simp [hj'.ne', ht.ne', hβ.ne']
    _ ≤ (α * ((j : ℝ)*(t*u)/2)) / sinh ((j : ℝ)*t/2) :=
      div_le_div_of_nonneg_left hn hH₀ hH
    _ ≤ _ := div_le_div_of_nonneg_right hS hH₀.le
  have h := pow_le_pow_left₀ (show 0 ≤ α/β*u by positivity) hQ 2
  rw [mul_pow] at h
  exact add_le_add_right h 1

theorem decay_sharp (j : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hj : 0 < j)
    (hy : (j : ℝ)*t ≤ 1) (hx : (j : ℝ)*(t*u) ≤ 1) :
    1 + (83/100)*u^2 ≤ decay t (t*u) j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hS := sin_ray (show 0 ≤ (j : ℝ)*(t*u)/2 by positivity) (show (j : ℝ)*(t*u)/2 ≤ 1/2 by linarith)
  have hH := sinh_small (show 0 ≤ (j : ℝ)*t/2 by positivity) (show (j : ℝ)*t/2 ≤ 1/2 by linarith)
  have h := decay_from_ray j ht hu hj (by norm_num : 0 ≤ 1-(1/2 : ℝ)^2/6) (by norm_num) hS hH
  refine le_trans ?_ h
  have he : (83/100 : ℝ) ≤ ((1-(1/2)^2/6)/(21/20))^2 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg u)]

theorem decay_medium (j : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hj : 0 < j)
    (hy : (j : ℝ)*t ≤ 1) (hx : (j : ℝ)*(t*u) ≤ 2) :
    1 + (31/50)*u^2 ≤ decay t (t*u) j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hS := sin_ray (show 0 ≤ (j : ℝ)*(t*u)/2 by positivity) (show (j : ℝ)*(t*u)/2 ≤ 1 by linarith)
  have hH := sinh_small (show 0 ≤ (j : ℝ)*t/2 by positivity) (show (j : ℝ)*t/2 ≤ 1/2 by linarith)
  have h := decay_from_ray j ht hu hj (by norm_num : 0 ≤ 1-(1 : ℝ)^2/6) (by norm_num) hS hH
  refine le_trans ?_ h
  have he : (31/50 : ℝ) ≤ ((1-1^2/6)/(21/20))^2 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg u)]

theorem decay_wide (j : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hj : 0 < j)
    (hy : (j : ℝ)*t ≤ 2) (hx : (j : ℝ)*(t*u) ≤ 2) :
    1 + (12/25)*u^2 ≤ decay t (t*u) j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hS := sin_ray (show 0 ≤ (j : ℝ)*(t*u)/2 by positivity) (show (j : ℝ)*(t*u)/2 ≤ 1 by linarith)
  have hH := sinh_medium (show 0 ≤ (j : ℝ)*t/2 by positivity) (show (j : ℝ)*t/2 ≤ 1 by linarith)
  have h := decay_from_ray j ht hu hj (by norm_num : 0 ≤ 1-(1 : ℝ)^2/6) (by norm_num) hS hH
  refine le_trans ?_ h
  have he : (12/25 : ℝ) ≤ ((1-1^2/6)/(6/5))^2 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg u)]

private theorem cubic_monotone {N L : ℕ} (hN : 24 ≤ N) (hNL : N ≤ L) {b : ℝ} (hb : 6/5 ≤ b) :
    (L : ℝ)^3 * b^N ≤ (N : ℝ)^3 * b^L := by
  induction L, hNL using Nat.le_induction with
  | base => exact le_rfl
  | succ L hL ih =>
    have h24 : (24 : ℝ) ≤ L := by exact_mod_cast (hN.trans hL)
    have hb₀ : 0 ≤ b := by linarith
    have hstep : ((L : ℝ)+1)^3 ≤ b * (L : ℝ)^3 := calc
      _ ≤ ((25/24 : ℝ) * L)^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = (25/24 : ℝ)^3 * (L : ℝ)^3 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (25/24 : ℝ)^3 ≤ 6/5).trans hb) (by positivity)
    push_cast
    rw [pow_succ]
    calc
      _ ≤ (b * (L : ℝ)^3) * b^N := mul_le_mul_of_nonneg_right hstep (pow_nonneg hb₀ _)
      _ = ((L : ℝ)^3 * b^N) * b := by ring
      _ ≤ ((N : ℝ)^3 * b^L) * b := mul_le_mul_of_nonneg_right ih hb₀
      _ = _ := by ring

private theorem bernoulli_block {c v u : ℝ} (hc : 0 ≤ c) (hv : 0 < v) (hu : v ≤ u)
    (g : ℕ) (hg : 1+c*v^2 ≤ (g : ℝ)*c*v^2) :
    (1+c*v^2)^g * (u/v)^2 ≤ (1+c*u^2)^g := by
  let b := 1+c*u^2
  let b₀ := 1+c*v^2
  let q := u/v
  have h₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : 1 ≤ q := (le_div_iff₀ hv).mpr (by simpa)
  have hq' : 1 ≤ q^2 := by nlinarith
  have he : b/b₀ = 1 + (c*v^2/b₀)*(q^2-1) := by
    dsimp [b, b₀, q] at *
    field_simp [hv.ne', h₀.ne']
    ring
  have h₁ : 1 ≤ (g : ℝ)*(c*v^2/b₀) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ h₀).mpr (by dsimp [b₀]; simpa only [one_mul, mul_assoc] using hg)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hq')
  have he' : b/b₀ - 1 = (c*v^2/b₀)*(q^2-1) := by linarith only [he]
  rw [one_mul, mul_assoc, ← he'] at h₂
  have hqB : 1 ≤ b/b₀ := (le_div_iff₀ h₀).mpr (by
    dsimp [b,b₀]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hu 2) hc])
  have h₃ := one_add_mul_sub_le_pow (a := b/b₀) (by linarith) g
  have H : q^2 ≤ (b/b₀)^g := (by linarith only [h₂] : q^2 ≤ 1+g*(b/b₀-1)).trans h₃
  rw [show (b/b₀)^g = b^g/b₀^g from div_pow _ _ _] at H
  simpa only [mul_comm (q^2) (b₀^g)] using (le_div_iff₀ (pow_pos h₀ _)).mp H

private theorem bernoulli_repeat {c v u : ℝ} (hc : 0 ≤ c) (hv : 0 < v) (hu : v ≤ u)
    (N g p : ℕ) (hN : g*(2*p) ≤ N) (hg : 1+c*v^2 ≤ (g : ℝ)*c*v^2) :
    (1+c*v^2)^N * (u/v)^(4*p) ≤ (1+c*u^2)^N := by
  let b := 1+c*u^2
  let b₀ := 1+c*v^2
  let q := u/v
  have h₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hqb : b₀ ≤ b := by
    dsimp [b₀,b]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hu 2) hc]
  have h₁ : b₀^g*q^2 ≤ b^g := bernoulli_block hc hv hu g hg
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ b₀^g*q^2) h₁ (2*p)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2*(2*p)=4*p by omega] at h₂
  have h₃ := pow_le_pow_left₀ h₀ hqb (N-g*(2*p))
  have h₄ := mul_le_mul h₂ h₃ (pow_nonneg h₀ _) (pow_nonneg hb _)
  rw [mul_right_comm (b₀^(g*(2*p))), ← pow_add, ← pow_add, Nat.add_sub_of_le hN] at h₄
  exact h₄

theorem amplitude {k L N g p : ℕ} (hNL : N ≤ L) (hLk : L ≤ k) (hN : 24 ≤ N) (hNg : g*(2*p) ≤ N)
    {B c d v u A s a t : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 < v) (hu : v ≤ u)
    (hA : 0 ≤ A) (_hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 < t) (m : ℤ)
    (hbase : 6/5 ≤ 1+c*v^2) (hg : 1+c*v^2 ≤ (g : ℝ)*c*v^2)
    (hvar : B ≤ d*L*s) (hscale : s^3 ≤ a^2)
    (hnum : (d*N)^3 ≤ A^2*(1+c*v^2)^N)
    (hdecay : ∀ i < L, 1+c*u^2 ≤ decay t (t*u) (i+1)) :
    B * sqrt B * ‖normalized k t m (t*u)‖ ≤ A*a / (u/v)^(2*p) := by
  let b := 1+c*u^2
  let b₀ := 1+c*v^2
  let q := u/v
  let D := ∏ i ∈ range k, decay t (t*u) (i+1)
  have hq : 0 < q := div_pos (hv.trans_le hu) hv
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb : 6/5 ≤ b := hbase.trans (by
    dsimp [b₀,b]; linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hu 2) hc])
  have hb' : 0 ≤ b := by linarith
  have hD : 0 < D := Finset.prod_pos (fun _ _ => zero_lt_one.trans_le (one_le_decay _ _ _))
  have hprod : b^L ≤ D := calc
    _ = ∏ _i ∈ range L, b := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ range L, decay t (t*u) (i+1) :=
      Finset.prod_le_prod (fun _ _ => hb') (fun i hi => hdecay i (mem_range.mp hi))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (range_mono hLk)
      (fun _ _ => zero_le_one.trans (one_le_decay _ _ _)) (fun _ _ _ => one_le_decay _ _ _)
  have hkey : (L:ℝ)^3 * (b₀^N*q^(4*p)) ≤ (N:ℝ)^3 * D := calc
    _ ≤ (L:ℝ)^3*b^N := mul_le_mul_of_nonneg_left (bernoulli_repeat hc hv hu N g p hNg hg) (by positivity)
    _ ≤ (N:ℝ)^3*b^L := cubic_monotone hN hNL hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hmain : B^3*q^(4*p) ≤ (A*a)^2 * D := by
    apply le_of_mul_le_mul_right _ (pow_pos hb₀ N)
    have hV := pow_le_pow_left₀ hB hvar 3
    rw [mul_pow, mul_pow] at hV
    calc
      _ = B^3 * (b₀^N*q^(4*p)) := by ring
      _ ≤ (d^3 * (L:ℝ)^3 * s^3) * (b₀^N*q^(4*p)) := mul_le_mul_of_nonneg_right hV (by positivity)
      _ = (d^3*s^3) * ((L:ℝ)^3 * (b₀^N*q^(4*p))) := by ring
      _ ≤ (d^3*a^2) * ((N:ℝ)^3*D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hscale (by positivity)) hkey (by positivity) (by positivity)
      _ = (d*N)^3 * (a^2*D) := by ring
      _ ≤ (A^2*b₀^N) * (a^2*D) := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  refine (le_div_iff₀ (pow_pos hq _)).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hB, norm_normalized_sq k ht]
  change ((B^2*B)*D⁻¹) * (q^(2*p))^2 ≤ _
  rw [← pow_mul, show (2*p)*2=4*p by omega, ← pow_succ, mul_right_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hD).mpr hmain

end ElasticPartitionEnvelope

/- Application of the product bounds to three intervals. -/

namespace ElasticPartitionBands
open Real Finset ElasticPartitionMass ElasticPartitionMoments ElasticPartitionShape ElasticPartitionEnvelope

private theorem cast_next {i L : ℕ} (hi : i < L) : (↑(i+1 : ℕ) : ℝ) ≤ L :=
  by exact_mod_cast Nat.succ_le_of_lt hi

private theorem x_end {j : ℕ} {t u H W : ℝ} (hjt : (j : ℝ)*t ≤ H) (hu : 0 ≤ u)
    (hu' : u ≤ W) (hH : 0 ≤ H) : (j : ℝ)*(t*u) ≤ H*W := by
  rw [← mul_assoc]
  exact mul_le_mul hjt hu' hu hH

set_option maxHeartbeats 800000 in
theorem first_band {k m : ℕ} (hk : 40 ≤ k) (hm : 3200 ≤ m) {t u : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/40) (hmt : (m : ℝ)*t ≤ k) (hu : 13/20 ≤ u) (hu' : u ≤ 1) :
    variance k t * sqrt (variance k t) * ‖normalized k t m (t*u)‖ ≤
      (12/5) / (u/(13/20))^8 := by
  have hB : 0 ≤ variance k t := (by norm_num : (0:ℝ) ≤ 36).trans (variance_ge_36 k hk ht ht')
  have hU : 0 ≤ u := by linarith
  have hVk := variance_le_cap k ht
  by_cases hkt : (k : ℝ)*t ≤ 1
  · have hdec (i : ℕ) (hi : i < k) : 1+(83/100)*u^2 ≤ decay t (t*u) (i+1) := by
      have hy := (mul_le_mul_of_nonneg_right (cast_next hi) ht.le).trans hkt
      exact decay_sharp _ ht hU (Nat.succ_pos _) hy (by
        simpa only [mul_one] using x_end hy hU hu' (show (0:ℝ) ≤ 1 by norm_num))
    have e := amplitude (N := 40) (g := 4) (p := 4) (c := 83/100) (d := 1) (v := 13/20)
      (A := 12/5) (s := 1) (a := 1) hk le_rfl (by decide) (by decide) hB
      (by norm_num) (by norm_num) (by norm_num) hu (by norm_num) (by norm_num) (by norm_num) ht (m : ℤ)
      (by norm_num) (by norm_num) (by simpa using hVk) (by norm_num) (by norm_num) hdec
    simpa only [mul_one] using e
  by_cases hkt' : (k : ℝ)*t ≤ 2
  · have hm' : (3200 : ℝ) ≤ m := by exact_mod_cast hm
    have hkk : (3200 : ℝ) < (k : ℝ)^2 := by
      have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hkt) (show (0:ℝ) < m by linarith)
      have h₂ := mul_le_mul_of_nonneg_right hmt (show 0 ≤ (k : ℝ) by positivity)
      nlinarith only [h₁,h₂,hm']
    have h56 : 56 ≤ k := by
      by_contra! h56
      have h55 : (k : ℝ) ≤ 55 := by exact_mod_cast (show k ≤ 55 by omega)
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) h55 2
      norm_num at hs
      linarith
    have hdec (i : ℕ) (hi : i < k) : 1+(12/25)*u^2 ≤ decay t (t*u) (i+1) := by
      have hy := (mul_le_mul_of_nonneg_right (cast_next hi) ht.le).trans hkt'
      exact decay_wide _ ht hU (Nat.succ_pos _) hy (by
        simpa only [mul_one] using x_end hy hU hu' (show (0:ℝ) ≤ 2 by norm_num))
    have e := amplitude (N := 56) (g := 6) (p := 4) (c := 12/25) (d := 1) (v := 13/20)
      (A := 12/5) (s := 1) (a := 1) h56 le_rfl (by decide) (by decide) hB
      (by norm_num) (by norm_num) (by norm_num) hu (by norm_num) (by norm_num) (by norm_num) ht (m : ℤ)
      (by norm_num) (by norm_num) (by simpa using hVk) (by norm_num) (by norm_num) hdec
    simpa only [mul_one] using e
  · let L := ⌊2/t⌋₊
    have hlo : (L : ℝ) ≤ 2/t := Nat.floor_le (by positivity)
    have hhi : 2/t ≤ (L : ℝ)+1 := (Nat.lt_floor_add_one _).le
    have h80 : 80 ≤ L := Nat.le_floor ((le_div_iff₀ ht).mpr (by push_cast; linarith))
    have h80' : (80 : ℝ) ≤ L := by exact_mod_cast h80
    have hLk : L ≤ k := by
      exact_mod_cast hlo.trans ((div_le_iff₀ ht).mpr (le_of_lt (lt_of_not_ge hkt')))
    have hV : variance k t ≤ (21/10)*L := by
      apply (variance_le_inv k ht).trans
      linarith only [hhi,h80',show 4/t = 2*(2/t) by ring]
    have hdec (i : ℕ) (hi : i < L) : 1+(12/25)*u^2 ≤ decay t (t*u) (i+1) := by
      have hy := (le_div_iff₀ ht).mp ((cast_next hi).trans hlo)
      exact decay_wide _ ht hU (Nat.succ_pos _) hy (by
        simpa only [mul_one] using x_end hy hU hu' (show (0:ℝ) ≤ 2 by norm_num))
    have e := amplitude (N := 80) (g := 6) (p := 4) (c := 12/25) (d := 21/10) (v := 13/20)
      (A := 12/5) (s := 1) (a := 1) h80 hLk (by decide) (by decide) hB
      (by norm_num) (by norm_num) (by norm_num) hu (by norm_num) (by norm_num) (by norm_num) ht (m : ℤ)
      (by norm_num) (by norm_num) (by simpa using hV) (by norm_num) (by norm_num) hdec
    simpa only [mul_one] using e

set_option maxHeartbeats 800000 in
theorem second_band {k : ℕ} (hk : 40 ≤ k) {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40)
    (hu : 1 ≤ u) (hu' : u ≤ 2) (m : ℤ) :
    variance k t * sqrt (variance k t) * ‖normalized k t m (t*u)‖ ≤ (3/20) / u^12 := by
  let L := min k ⌊1/t⌋₊
  have hLk : L ≤ k := min_le_left _ _
  have h40 : 40 ≤ L := le_min hk (Nat.le_floor ((le_div_iff₀ ht).mpr (by push_cast; linarith)))
  have h40' : (40 : ℝ) ≤ L := by exact_mod_cast h40
  have hL₀ : (L : ℝ) ≤ 1/t := by
    have h := (Nat.cast_le (α := ℝ)).mpr (min_le_right k ⌊1/t⌋₊)
    exact h.trans (Nat.floor_le (by positivity))
  have hV : variance k t ≤ (21/5)*L := by
    by_cases h : k ≤ ⌊1/t⌋₊
    · change variance k t ≤ (21/5) * (min k ⌊1/t⌋₊ : ℕ)
      rw [min_eq_left h]
      linarith only [variance_le_cap k ht, Nat.cast_nonneg (α := ℝ) k]
    · have h : L = ⌊1/t⌋₊ := min_eq_right (by omega)
      have hh : 1/t ≤ (L : ℝ)+1 := by rw [h]; exact (Nat.lt_floor_add_one _).le
      linarith only [variance_le_inv k ht,h40',hh,show 4/t=4*(1/t) by ring]
  have hB : 0 ≤ variance k t := (by norm_num : (0:ℝ) ≤ 36).trans (variance_ge_36 k hk ht ht')
  have hdec (i : ℕ) (hi : i < L) : 1+(31/50)*u^2 ≤ decay t (t*u) (i+1) := by
    have hy := (le_div_iff₀ ht).mp ((cast_next hi).trans hL₀)
    have hU : 0 ≤ u := by linarith
    exact decay_medium _ ht hU (Nat.succ_pos _) hy (by
      simpa only [one_mul] using x_end hy hU hu' (show (0:ℝ) ≤ 1 by norm_num))
  have e := amplitude (N := 40) (g := 3) (p := 6) (c := 31/50) (d := 21/5) (v := 1)
    (A := 3/20) (s := 1) (a := 1) h40 hLk (by decide) (by decide) hB
    (by norm_num) (by norm_num) (by norm_num) hu (by norm_num) (by norm_num) (by norm_num) ht m
    (by norm_num) (by norm_num) (by simpa using hV) (by norm_num) (by norm_num) hdec
  simpa only [mul_one, div_one] using e

set_option maxHeartbeats 800000 in
theorem third_band {k : ℕ} (hk : 40 ≤ k) {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40)
    (hu : 2 ≤ u) (hX : t*u ≤ 2/25) (m : ℤ) :
    variance k t * sqrt (variance k t) * ‖normalized k t m (t*u)‖ ≤
      (1/2500) / (u/2)^10 := by
  have hu₀ : 0 < u := by linarith
  have hx : 0 < t*u := by positivity
  let L := min k ⌊2/(t*u)⌋₊
  have hLk : L ≤ k := min_le_left _ _
  have h25 : 25 ≤ L := le_min (by omega) (Nat.le_floor ((le_div_iff₀ hx).mpr (by push_cast; linarith)))
  have h25' : (25 : ℝ) ≤ L := by exact_mod_cast h25
  have hLo : (L : ℝ) ≤ 2/(t*u) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (min_le_right k ⌊2/(t*u)⌋₊)
    exact h.trans (Nat.floor_le (by positivity))
  have hV : variance k t ≤ (21/5)*L*(u/2) := by
    have hUL : (L : ℝ) * 2 ≤ L * u := mul_le_mul_of_nonneg_left hu (by positivity)
    by_cases h : k ≤ ⌊2/(t*u)⌋₊
    · have eq : L = k := min_eq_left h
      have hV' : variance k t ≤ (L : ℝ) := by rw [eq]; exact variance_le_cap k ht
      nlinarith only [hV', hUL, Nat.cast_nonneg (α := ℝ) L]
    · have h : L = ⌊2/(t*u)⌋₊ := min_eq_right (by omega)
      have hh : 2/(t*u) ≤ (L : ℝ)+1 := by rw [h]; exact (Nat.lt_floor_add_one _).le
      have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*u by positivity)
      have heq : 2*u*(2/(t*u)) = 4/t := by field_simp; norm_num
      rw [heq] at hh'
      have hh'' := mul_le_mul_of_nonneg_right (show (L : ℝ)+1 ≤ (21/20)*L by linarith only [h25']) hu₀.le
      nlinarith only [variance_le_inv k ht, hh', hh'']
  have hB : 0 ≤ variance k t := (by norm_num : (0:ℝ) ≤ 36).trans (variance_ge_36 k hk ht ht')
  have hdec (i : ℕ) (hi : i < L) : 1+(31/50)*u^2 ≤ decay t (t*u) (i+1) := by
    have hx' := (le_div_iff₀ hx).mp ((cast_next hi).trans hLo)
    have hy : (↑(i+1 : ℕ) : ℝ)*t ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ (↑(i+1 : ℕ) : ℝ)*t by positivity)
      nlinarith only [h,hx']
    exact decay_medium _ ht hu₀.le (Nat.succ_pos _) hy hx'
  have hs : (u/2)^3 ≤ ((u/2)^2)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ u/2) (by decide)
  have e := amplitude (N := 24) (g := 2) (p := 6) (c := 31/50) (d := 21/5) (v := 2)
    (A := 1/2500) (s := u/2) (a := (u/2)^2) (by omega : 24 ≤ L) hLk (by decide) (by decide) hB
    (by norm_num) (by norm_num) (by norm_num) hu (by norm_num) (by positivity) (by positivity) ht m
    (by norm_num) (by norm_num) hV hs (by norm_num) hdec
  refine e.trans_eq ?_
  have hn : u/2 ≠ 0 := by positivity
  change (1/2500)*(u/2)^2/(u/2)^12 = (1/2500)/(u/2)^10
  rw [show (12 : ℕ) = 2 + 10 by decide, pow_add]
  field_simp [hn]

end ElasticPartitionBands

/- Integral identities and comparisons for Gaussian functions. -/

namespace ElasticPartitionIntegrals
open Real Finset MeasureTheory Set ElasticPartitionMass

noncomputable def weight (k : ℕ) (t : ℝ) (m : ℤ) (x : ℝ) : ℝ :=
  (1 - cos x) * (normalized k t m x).re

noncomputable def normalizer (k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ range k, (1 - exp (-t) ^ (i+1))

theorem normalizer_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < normalizer k t := by
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (Nat.succ_ne_zero _))

theorem weight_eq (k : ℕ) (t : ℝ) (m : ℤ) (x : ℝ) :
    weight k t m x = normalizer k t * ((1 - cos x) * tilted k (exp (-t)) m x) := by
  have hprod : (normalizer k t : ℂ) = ∏ i ∈ range k, ((1 - exp (-t) ^ (i+1) : ℝ) : ℂ) := by
    unfold normalizer
    exact map_prod Complex.ofRealHom _ _
  rw [weight, normalized, tilted, massProduct]
  simp_rw [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, ← hprod, mul_left_comm _ (normalizer k t : ℂ),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem weight_cont (k : ℕ) {t : ℝ} (ht : 0 < t) (m : ℤ) : Continuous (weight k t m) := by
  have h := continuous_tilted k (exp_pos (-t)).le (exp_lt_one_iff.mpr (by linarith)) m
  simp_rw [show weight k t m = fun x => normalizer k t * ((1-cos x) * tilted k (exp (-t)) m x) from
    funext (weight_eq k t m)]
  exact continuous_const.mul ((continuous_const.sub continuous_cos).mul h)

theorem of_half_circle (k m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : 0 < ∫ x in 0..π, weight k t m x) :
    mass k (m-1) * mass k (m+1) < mass k m ^ 2 := by
  let r := exp (-t)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith)
  let f (x : ℝ) := (1-cos x) * tilted k r m x
  have he : ∀ x, f (-x) = f x := by
    intro x
    unfold f
    simp only [cos_neg, tilted_eq_tsum k hr.le hr', mul_neg]
  have hc : Continuous f := (continuous_const.sub continuous_cos).mul (continuous_tilted k hr.le hr' _)
  have h₁ : (∫ x in -π..0, f x) = ∫ x in 0..π, f x := by
    simpa only [he, neg_zero, neg_neg] using (intervalIntegral.integral_comp_neg f (a := -π) (b := 0))
  have h₂ : 0 < ∫ x in 0..π, f x := by
    simp_rw [weight_eq, ← show r = exp (-t) from rfl] at h
    rw [intervalIntegral.integral_const_mul] at h
    exact pos_of_mul_pos_right h (normalizer_pos k ht).le
  apply strict_of_fourier k m hm hr hr'
  change 0 < ∫ x in -π..π, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), h₁]
  linarith

theorem weight_ge_cos (k : ℕ) (t : ℝ) (m : ℤ) {x C : ℝ} (h : ‖normalized k t m x‖ ≤ C) :
    (1 - cos x) * (-C) ≤ weight k t m x := by
  have hA := (Complex.abs_re_le_norm (normalized k t m x)).trans h
  exact mul_le_mul_of_nonneg_left (abs_le.mp hA).1 (sub_nonneg.mpr (Real.cos_le_one _))

theorem weight_ge (k : ℕ) (t : ℝ) (m : ℤ) {x C : ℝ} (h : ‖normalized k t m x‖ ≤ C) :
    -(x^2/2) * C ≤ weight k t m x := by
  have hn := (norm_nonneg _).trans h
  have hc : 1-cos x ≤ x^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  calc
    _ = x^2/2 * (-C) := by ring
    _ ≤ (1-cos x) * (-C) := mul_le_mul_of_nonpos_right hc (neg_nonpos.mpr hn)
    _ ≤ _ := weight_ge_cos k t m h

theorem integral_scale (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    (∫ x in T*a..T*b, f x) = T * ∫ z in a..b, f (T*z) := by
  rw [intervalIntegral.integral_comp_mul_left f hT.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

noncomputable def gaussian (n : ℕ) (x : ℝ) : ℝ := x^n * exp (-(1/2) * x^2)

theorem gaussian_int (n : ℕ) : IntegrableOn (gaussian n) (Ioi 0) := by
  unfold gaussian
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 2) (b := 1/2)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num) (by norm_num)

theorem gaussian_moment (n : ℕ) :
    (∫ x in Ioi 0, gaussian n x) = (1/2 : ℝ)^(-(((n:ℝ)+1)/2)) * (1/2) * Gamma (((n:ℝ)+1)/2) := by
  simpa only [gaussian, Real.rpow_natCast, Real.rpow_two, neg_div] using
    integral_rpow_mul_exp_neg_mul_rpow (q := (n : ℝ)) (p := 2) (b := 1/2)
      (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num)

theorem gaussian_recurrence (n : ℕ) :
    (∫ x in Ioi 0, gaussian (n+2) x) = ((n:ℝ)+1) * ∫ x in Ioi 0, gaussian n x := by
  rw [gaussian_moment, gaussian_moment]
  push_cast
  have h : ((n:ℝ)+2+1)/2 = ((n:ℝ)+1)/2+1 := by ring
  rw [h, neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one, Gamma_add_one (by positivity)]
  ring

noncomputable def gaussianLower (z : ℝ) : ℝ := gaussian 2 z * (1-z^2/8)

theorem gaussianLower_integral :
    3/4 ≤ ∫ z in (0 : ℝ)..3, gaussianLower z := by
  have heq : gaussianLower = fun z => gaussian 2 z - (1/8)*gaussian 4 z := by
    funext z
    unfold gaussianLower gaussian
    ring
  have hf₂ := gaussian_int 2
  have hf₄ := (gaussian_int 4).const_mul (1/8)
  have hf : IntegrableOn gaussianLower (Ioi 0) := heq ▸ hf₂.sub hf₄
  have hfull : 3/4 ≤ ∫ z in Ioi 0, gaussianLower z := by
    rw [heq, MeasureTheory.integral_sub hf₂ hf₄, integral_const_mul]
    have h₂ := gaussian_recurrence 0
    have h₄ := gaussian_recurrence 2
    norm_num only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_mul] at h₂ h₄
    rw [h₄, h₂]
    have hbase : (6/5 : ℝ) ≤ ∫ z in Ioi 0, gaussian 0 z := by
      simp_rw [gaussian, pow_zero, one_mul]
      rw [integral_gaussian_Ioi]
      have h : (12/5 : ℝ) ≤ sqrt (π / (1/2)) := by
        apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity)]
        linarith [pi_gt_three]
      linarith
    linarith
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hf (by norm_num)]
  have hz : (∫ z in Ioi (3 : ℝ), gaussianLower z) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioi
    intro z hz
    have hz' : 3 ≤ z := hz.out.le
    unfold gaussianLower gaussian
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  linarith

theorem gauss_tail {a s b : ℝ} (ha : 0 < a) (hs : 0 < s) (hsb : s ≤ b) :
    (∫ z in s..b, z^2 * exp (-a*z^2)) ≤ exp (-a*s^2) * (s/(2*a)+1/(2*a^2*s)) := by
  let F (z : ℝ) := -(z^2/(2*a)+1/(2*a^2)) * exp (-a*z^2)
  have hF (z : ℝ) : HasDerivAt F (z^3 * exp (-a*z^2)) z := by
    have hz : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by
      have h := (hasDerivAt_id z).pow 2
      change HasDerivAt (fun x : ℝ => x^2) _ z at h
      simpa using h
    have hp : HasDerivAt (fun x : ℝ => -(x^2/(2*a)+1/(2*a^2))) (-(2*z/(2*a))) z :=
      ((hz.div_const (2*a)).add_const (1/(2*a^2))).neg
    have he : HasDerivAt (fun x : ℝ => exp (-a*x^2)) (exp (-a*z^2) * (-a*(2*z))) z :=
      (hz.const_mul (-a)).exp
    refine (hp.mul he).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hF₀ (z : ℝ) : F z ≤ 0 := by
    dsimp [F]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  have hcont : Continuous (fun z : ℝ => z^3 * exp (-a*z^2)) := by fun_prop
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hF z) (hcont.intervalIntegrable s b)
  have h₂ : (∫ z in s..b, z^2 * exp (-a*z^2)) ≤ (1/s) * ∫ z in s..b, z^3 * exp (-a*z^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hsb ((by fun_prop : Continuous (fun z : ℝ => z^2*exp (-a*z^2))).intervalIntegrable _ _)
      ((continuous_const.mul hcont).intervalIntegrable _ _)
    intro z hz
    have hz' : s ≤ z := hz.1
    have hpow : z^2 ≤ (1/s)*z^3 := by
      apply le_of_mul_le_mul_right _ hs
      field_simp [hs.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hz' (sq_nonneg z)]
    change _ ≤ (1/s) * (z^3 * exp (-a*z^2))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (exp_pos _).le
  rw [h₁] at h₂
  refine h₂.trans ?_
  calc
    _ ≤ (1/s) * (-F s) := mul_le_mul_of_nonneg_left (by linarith only [hF₀ b]) (by positivity)
    _ = _ := by dsimp [F]; field_simp [ha.ne', hs.ne']

theorem exp_neg_three_le : exp (-3 : ℝ) ≤ 1/20 := by
  have hh : (2718/1000 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000) hh 3
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  rw [Real.exp_neg, ← one_div]
  have hh' : (20:ℝ) ≤ exp 3 := by linarith only [h]
  exact one_div_le_one_div_of_le (by norm_num) hh'

theorem exp_neg_second_le : exp (-(27/100)*(39/10)^2 : ℝ) ≤ 17/1000 := by
  have hh : (2718/1000 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000) hh 4
  rw [← Real.exp_nat_mul] at h
  rw [show ((4:ℕ):ℝ)*1 = 4 by norm_num] at h
  have ha := Real.add_one_le_exp (1/10 : ℝ)
  have he : exp (41/10 : ℝ) = exp 4 * exp (1/10) := by rw [show (41/10:ℝ)=4+1/10 by norm_num, Real.exp_add]
  have hb : (1000/17 : ℝ) ≤ exp (41/10) := by
    rw [he]
    exact (by norm_num : (1000/17:ℝ) ≤ (2718/1000)^4*(1/10+1)).trans
      (mul_le_mul (by exact h) ha (by norm_num) (exp_pos _).le)
  have hc : exp (41/10 : ℝ) ≤ exp ((27/100)*(39/10)^2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  rw [show -(27/100 : ℝ) * (39/10)^2 = -((27/100)*(39/10)^2 : ℝ) by ring, Real.exp_neg, ← one_div]
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1000/17) (hb.trans hc)
  simpa only [show (1:ℝ)/(1000/17)=17/1000 by norm_num] using hd

end ElasticPartitionIntegrals

/- The central arc and the two neighboring Gaussian bounds. -/

namespace ElasticPartitionCore
open Real Set MeasureTheory ElasticPartitionMass ElasticPartitionMoments ElasticPartitionPhase ElasticPartitionIntegrals

private theorem grid_square {B S z : ℝ} (hS : 0 < S) (hB : B = S^2) :
    B*(z/S)^2 = z^2 := by rw [hB, div_pow]; field_simp

theorem core_point (k : ℕ) {t S : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) (hS : 6 ≤ S)
    (hB : variance k t = S^2) (hD : fourth k t ≤ 13 * variance k t)
    (m : ℤ) (hm : mean k t - (m : ℝ)*t = 3) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) :
    (99/100) * ((t/S)^2/2) * gaussianLower z ≤ weight k t m ((t/S)*z) := by
  let B := variance k t
  let u := z/S
  let T := t/S
  let P := 1-z^2/8
  let E := exp (-(1/2)*z^2)
  have hS₀ : 0 < S := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hZ : S*u = z := by dsimp [u]; field_simp
  have hX : T*z = t*u := by dsimp [T,u]; ring
  have hsq : B*u^2 = z^2 := grid_square hS₀ hB
  let φ := logWave k t m u
  have h := logWave_bounds k ht m hu hm
  change -(B*u^2/2) ≤ φ.re ∧ _ ∧ _ ∧ φ.im ≤ 3*u at h
  have hR₀ : E ≤ exp φ.re := by
    apply Real.exp_le_exp.mpr
    have hr := h.1
    rw [hsq] at hr
    change -(1/2)*z^2 ≤ φ.re
    linarith only [hr]
  have hs : 3*u ≤ z/2 := by
    linarith only [mul_le_mul_of_nonneg_right hS hu, hZ]
  have hcoef : 2 * B + fourth k t / 8 ≤ 4 * B := by
    change fourth k t ≤ 13 * B at hD
    have hb : 0 ≤ B := by change 0 ≤ variance k t; rw [hB]; positivity
    linarith only [hD,hb]
  have hErr : u^3/6 * (2*B + fourth k t/8) ≤ 6*u := by
    calc
      _ ≤ u^3/6 * (4*B) := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (2/3)*u*z^2 := by rw [← hsq]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hz' 2) hu]
  have hI₀ : -(z/2) ≤ φ.im := by
    have h' := h.2.2.1
    change 3*u - u^3/6 * (2*B + fourth k t/8) ≤ φ.im at h'
    linarith only [h', hErr, hs]
  have hI₁ : φ.im ≤ z/2 := h.2.2.2.trans hs
  have hcos : 0 ≤ cos φ.im := cos_nonneg_of_mem_Icc
    ⟨by linarith only [hI₀,hz',Real.pi_gt_three], by linarith only [hI₁,hz',Real.pi_gt_three]⟩
  have hcos' : P ≤ cos φ.im := by
    have hAbs : |φ.im| ≤ z/2 := abs_le.mpr ⟨hI₀,hI₁⟩
    have hsqφ := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs] at hsqφ
    dsimp [P]
    nlinarith only [hsqφ, Real.one_sub_sq_div_two_le_cos (x := φ.im)]
  have hRe : (normalized k t m (T*z)).re = exp φ.re * cos φ.im := by
    rw [hX, ← exp_logWave k ht m u, Complex.exp_re]
  have hθ : T*z ≤ 1/10 := by
    have hT' : T ≤ 1/240 := by
      apply (div_le_iff₀ hS₀).mpr
      linarith only [hS,ht']
    nlinarith only [mul_le_mul hT' hz' hz (show (0:ℝ) ≤ 1/240 by norm_num)]
  have hW : (99/100) * ((T*z)^2/2) ≤ 1-cos (T*z) := by
    have hsquare := pow_le_pow_left₀ (show 0 ≤ T*z by positivity) hθ 2
    have hh := mul_le_mul_of_nonneg_right hsquare (sq_nonneg (T*z))
    nlinarith only [hh, sq_nonneg (T*z), ElasticPartitionMass.cos_le_quartic (T*z)]
  change _ ≤ (1-cos (T*z)) * (normalized k t m (T*z)).re
  rw [hRe]
  by_cases hP : 0 ≤ P
  · calc
      _ = ((99/100) * ((T*z)^2/2)) * (E*P) := by
        change _ = _
        unfold gaussianLower gaussian
        dsimp [E,P,T]
        ring
      _ ≤ _ := mul_le_mul hW (mul_le_mul hR₀ hcos' hP (exp_pos _).le)
        (mul_nonneg (exp_pos _).le hP) (sub_nonneg.mpr (cos_le_one _))
  · have hp := le_of_not_ge hP
    have hp' : gaussianLower z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by unfold gaussian; positivity) hp
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp').trans
      (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (mul_nonneg (exp_pos _).le hcos))

theorem core_integral (k : ℕ) {t S : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40) (hS : 6 ≤ S)
    (hB : variance k t = S^2) (hD : fourth k t ≤ 13 * variance k t)
    (m : ℤ) (hm : mean k t - (m : ℝ)*t = 3) :
    (74/100) * ((t/S)^3/2) ≤ ∫ x in (0:ℝ)..(t/S)*3, weight k t m x := by
  let T := t/S
  have hT : 0 < T := div_pos ht (by linarith)
  have hcont : Continuous (fun z : ℝ => weight k t m (T*z)) :=
    (weight_cont k ht m).comp (continuous_const.mul continuous_id)
  have hg : Continuous gaussianLower := by unfold gaussianLower gaussian; fun_prop
  have hcoef : 0 ≤ (99/100:ℝ)*(T^2/2) := by positivity
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 3)
    ((continuous_const.mul hg).intervalIntegrable 0 3) (hcont.intervalIntegrable 0 3)
    (fun z hz => core_point k ht ht' hS hB hD m hm hz.1 hz.2)
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at h
  have hs := integral_scale (weight k t m) hT 0 3
  rw [mul_zero] at hs
  rw [hs]
  calc
    _ ≤ T * ((99/100) * (T^2/2) * (3/4)) := by nlinarith only [pow_nonneg hT.le 3]
    _ ≤ T * ((99/100) * (T^2/2) * ∫ z in (0:ℝ)..3, gaussianLower z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gaussianLower_integral hcoef) hT.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h hT.le

private theorem norm_saddle (k : ℕ) {t S z : ℝ} (ht : 0 < t) (hS : 0 < S) (hz : 0 ≤ z)
    (m : ℤ) (hm : mean k t - (m : ℝ)*t = 3) (hB : variance k t = S^2) :
    ‖normalized k t m ((t/S)*z)‖ ≤ exp (-(z^2/2) + fourth k t*(z/S)^4/24) := by
  have hX : (t/S)*z = t*(z/S) := by ring
  rw [hX, ← exp_logWave k ht m, Complex.norm_exp]
  apply exp_le_exp.mpr
  have h := (logWave_bounds k ht m (div_nonneg hz hS.le) hm).2.1
  rwa [grid_square hS hB] at h

theorem first_tail (k : ℕ) {t S z : ℝ} (ht : 0 < t) (hS : 0 < S) (hz : 0 ≤ z) (hz' : z ≤ 4)
    (m : ℤ) (hm : mean k t - (m : ℝ)*t = 3) (hB : variance k t = S^2)
    (hD : fourth k t ≤ (variance k t)^2/4) :
    ‖normalized k t m ((t/S)*z)‖ ≤ exp (-(1/3)*z^2) := by
  apply (norm_saddle k ht hS hz m hm hB).trans
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hD (pow_nonneg (div_nonneg hz hS.le) 4)
  have he : (variance k t)^2/4*(z/S)^4 = z^4/4 := by
    have h' := congrArg (fun x : ℝ => x^2) (grid_square (z := z) hS hB)
    nlinarith only [h']
  rw [he] at h
  have hsq := pow_le_pow_left₀ hz hz' 2
  have hpow := mul_le_mul_of_nonneg_right hsq (sq_nonneg z)
  nlinarith only [h,hpow]

theorem second_tail (k : ℕ) {t S z : ℝ} (ht : 0 < t) (hS : 0 < S) (hz : 0 ≤ z) (hz' : z/S ≤ 13/20)
    (m : ℤ) (hm : mean k t - (m : ℝ)*t = 3) (hB : variance k t = S^2)
    (hD : fourth k t ≤ 13*variance k t) :
    ‖normalized k t m ((t/S)*z)‖ ≤ exp (-(27/100)*z^2) := by
  apply (norm_saddle k ht hS hz m hm hB).trans
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hD (pow_nonneg (div_nonneg hz hS.le) 4)
  have he : 13*variance k t*(z/S)^4 = 13*z^2*(z/S)^2 := by
    rw [← grid_square hS hB (z := z)]
    ring
  rw [he] at h
  have hsq := pow_le_pow_left₀ (div_nonneg hz hS.le) hz' 2
  have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 13*z^2 by positivity)
  nlinarith only [h,hp]

end ElasticPartitionCore

/- Bounds on the integrals outside the central arc. -/

namespace ElasticPartitionLosses
open Real Set MeasureTheory ElasticPartitionMass ElasticPartitionIntegrals ElasticPartitionMassGrid

private theorem scaled_loss {f g : ℝ → ℝ} {s b T C D : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hsb : s ≤ b)
    (hF : IntervalIntegrable (fun z => f (T*z)) volume s b) (hG : IntervalIntegrable g volume s b)
    (hmod : ∀ z ∈ Icc s b, (-C)*g z ≤ f (T*z)) (hI : (∫ z in s..b, g z) ≤ D) :
    -(T*C)*D ≤ ∫ x in T*s..T*b, f x := by
  have h := intervalIntegral.integral_mono_on hsb (hG.const_mul (-C)) hF hmod
  rw [intervalIntegral.integral_const_mul] at h
  rw [integral_scale f hT s b]
  calc
    _ = T*((-C)*D) := by ring
    _ ≤ T*((-C)*∫ z in s..b, g z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hI (neg_nonpos.mpr hC)) hT.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h hT.le

theorem tail_loss (k : ℕ) {t T a s b : ℝ} (ht : 0 < t) (hT : 0 < T) (ha : 0 < a)
    (hs : 0 < s) (hsb : s ≤ b) (m : ℤ)
    (hmod : ∀ z ∈ Icc s b, ‖normalized k t m (T*z)‖ ≤ exp (-a*z^2)) :
    -(T^3/2) * (exp (-a*s^2) * (s/(2*a)+1/(2*a^2*s))) ≤
      ∫ x in T*s..T*b, weight k t m x := by
  have hcont : Continuous (fun z : ℝ => weight k t m (T*z)) :=
    (weight_cont k ht m).comp (continuous_const.mul continuous_id)
  have hg : Continuous (fun z : ℝ => z^2 * exp (-a*z^2)) := by fun_prop
  have h := scaled_loss hT (show 0 ≤ T^2/2 by positivity) hsb
    (hcont.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun z hz => by
      have h := weight_ge k t m (hmod z hz)
      convert h using 1 <;> ring)
    (gauss_tail ha hs hsb)
  convert h using 1 <;> ring

private noncomputable def powerEnvelope (v : ℝ) (n : ℕ) (x : ℝ) :=
  v^(n+3) * x ^ (-((n:ℝ)+1))

private theorem power_eq (n : ℕ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    powerEnvelope v n x = x^2/(x/v)^(n+3) := by
  unfold powerEnvelope
  have hc : (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) := by push_cast; rfl
  rw [Real.rpow_neg hx.le, hc, Real.rpow_natCast, div_pow,
    show n+3=(n+1)+2 by omega, pow_add x]
  field_simp [hv.ne', hx.ne']
  rw [show n+1+2=n+3 by omega, pow_add]

private theorem power_integrable {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (powerEnvelope v n) (Ioi v) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ((integrableOn_Ioi_rpow_iff hv).mpr (show -((n:ℝ)+1) < -1 by linarith)).const_mul _

private theorem power_integral {v b : ℝ} (hv : 0 < v) (hb : v ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in v..b, powerEnvelope v n x) ≤ v^3/n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hI := power_integrable hv hn
  rw [intervalIntegral.integral_of_le hb]
  calc
    _ ≤ ∫ x in Ioi v, powerEnvelope v n x := by
      apply setIntegral_mono_set hI _ Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hv.trans hx.out
      unfold powerEnvelope
      positivity
    _ = _ := by
      have h := integral_Ioi_rpow_of_lt (a := -((n:ℝ)+1)) (by linarith) hv
      rw [show -((n:ℝ)+1)+1=-(n:ℝ) by ring, Real.rpow_neg hv.le, Real.rpow_natCast] at h
      unfold powerEnvelope
      rw [integral_const_mul, h, pow_add]
      field_simp [hv.ne', show (n:ℝ) ≠ 0 by linarith]

theorem band_loss (k : ℕ) {t S A v b : ℝ} (ht : 0 < t) (hS : 0 < S) (hA : 0 ≤ A)
    (hv : 0 < v) (hb : v ≤ b) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hmod : ∀ u ∈ Icc v b, S^3 * ‖normalized k t m (t*u)‖ ≤ A/(u/v)^(n+3)) :
    -((t/S)^3/2) * (A*v^3/n) ≤ ∫ x in t*v..t*b, weight k t m x := by
  have hcont : Continuous (fun z : ℝ => weight k t m (t*z)) :=
    (weight_cont k ht m).comp (continuous_const.mul continuous_id)
  have hG : IntervalIntegrable (powerEnvelope v n) volume v b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact (power_integrable hv hn).mono_set Ioc_subset_Ioi_self
  have hpoint (z : ℝ) (hz : z ∈ Icc v b) :
      -(t^2*A/(2*S^3))*powerEnvelope v n z ≤ weight k t m (t*z) := by
    have hz₀ : 0 < z := hv.trans_le hz.1
    have hc : ‖normalized k t m (t*z)‖ ≤ (A/(z/v)^(n+3))/S^3 :=
      (le_div_iff₀ (pow_pos hS _)).mpr (by simpa only [mul_comm] using hmod z hz)
    calc
      _ = -((t*z)^2/2)*((A/(z/v)^(n+3))/S^3) := by rw [power_eq n hv hz₀]; ring
      _ ≤ _ := weight_ge k t m hc
  have h := scaled_loss ht (show 0 ≤ t^2*A/(2*S^3) by positivity) hb
    (hcont.intervalIntegrable _ _) hG hpoint (power_integral hv hb hn)
  convert h using 1 <;> ring

private theorem cosine_integral_le :
    (∫ x in (2/25 : ℝ)..π, 1-cos x) ≤ π := by
  let f := fun x : ℝ => 1-cos x
  have hc : Continuous f := by unfold f; fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 (2/25))
    (hc.intervalIntegrable (2/25) π)
  have hpos : 0 ≤ ∫ x in 0..(2/25 : ℝ), f x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    exact fun x _ => sub_nonneg.mpr (cos_le_one x)
  have heq : (∫ x in 0..π, f x) = π := by
    unfold f
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_cos.intervalIntegrable _ _), integral_cos]
    simp
  change _ ≤ _
  linarith only [h, hpos, heq]

theorem far_loss (k : ℕ) (hk : 40 ≤ k) {t S : ℝ} (ht : 0 < t) (ht' : t ≤ 1/40)
    (hS : 0 < S) (hB : S^2 ≤ 4/t) (m : ℤ) :
    -((t/S)^3/2)*(11/100) ≤ ∫ x in (2/25 : ℝ)..π, weight k t m x := by
  let C := (40*t)^5 / 10^10
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : Continuous (fun x : ℝ => (1 - cos x)*(-C)) := by fun_prop
  have hle : (2/25 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hlocal := intervalIntegral.integral_mono_on (μ := volume) hle (hcont.intervalIntegrable _ _)
    ((weight_cont k ht m).intervalIntegrable _ _)
    (fun x (hx : x ∈ Icc (2/25) π) => weight_ge_cos k t m (normalized_far k hk ht ht' hx.1 hx.2 m))
  rw [intervalIntegral.integral_mul_const] at hlocal
  have htail : -(C*π) ≤ ∫ x in (2/25 : ℝ)..π, weight k t m x := by
    have h := mul_le_mul_of_nonpos_right cosine_integral_le (neg_nonpos.mpr hC)
    linarith only [h,hlocal]
  have hT : S^2*t ≤ 4 := (le_div_iff₀ ht).mp hB
  have hscaled : S^3*t^2 ≤ 127/100 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ S^2*t) hT 3
    have h₂ := mul_le_mul h₁ ht' ht.le (by norm_num)
    nlinarith only [h₂]
  have hbound : C*π ≤ (11/100) * ((t/S)^3/2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*S^3/t^3 by positivity)
    have hπ : (2*π*40^5/10^10) ≤ (2*4*40^5/10^10 : ℝ) := by linarith only [Real.pi_lt_four]
    have hnum : (2*π*40^5/10^10)*(S^3*t^2) ≤ (11/100 : ℝ) := calc
      _ ≤ (2*4*40^5/10^10 : ℝ)*(127/100) := mul_le_mul hπ hscaled (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
    have e₁ : (C*π)*(2*S^3/t^3) = (2*π*40^5/10^10)*(S^3*t^2) := by dsimp [C]; field_simp
    have e₂ : (11/100*((t/S)^3/2))*(2*S^3/t^3) = (11/100 : ℝ) := by field_simp
    rwa [e₁,e₂]
  linarith only [hbound,htail]

end ElasticPartitionLosses

open Real Set MeasureTheory ElasticPartitionMass ElasticPartitionMoments ElasticPartitionShape
  ElasticPartitionBands ElasticPartitionCore ElasticPartitionIntegrals ElasticPartitionLosses

private theorem enlarge_loss {R C D I : ℝ} (hR : 0 ≤ R) (hC : C ≤ D) (hI : -R*C ≤ I) :
    -R*D ≤ I :=
  (mul_le_mul_of_nonpos_left hC (neg_nonpos.mpr hR)).trans hI

-- Step mo-479729.R2.H3: hypothesis H3 of reduction mo-479729.R2
-- Credit: @apullin
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_479729_R2.H3 := by
  intro k m hk hm
  obtain ⟨t, ht, ht', htmean, htm⟩ := choose_tilt hk hm
  let S := sqrt (variance k t)
  let T := t/S
  let R := T^3/2
  let w := weight k t m
  have hV := variance_ge_36 k hk ht ht'
  have hB : variance k t = S^2 := (Real.sq_sqrt (by linarith : 0 ≤ variance k t)).symm
  have hS : 6 ≤ S := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [← hB]
    norm_num only [show (6 : ℝ)^2 = 36 by norm_num]
    exact hV
  have hS₀ : 0 < S := by linarith
  have hT : 0 < T := div_pos ht hS₀
  have hR : 0 < R := by dsimp [R]; positivity
  have mt : mean k t - ((m : ℤ) : ℝ)*t = 3 := by simpa only [Int.cast_natCast] using htmean
  have hD := fourth_le_variance k ht ht'
  have hD' := fourth_le_square k hk ht ht'
  have hScube : S^3 = variance k t * S := by rw [hB, pow_succ]
  let x₁ := T*3
  let x₂ := T*(39/10)
  let x₃ := t*(13/20)
  let x₄ := t*1
  let x₅ := t*2
  let x₆ : ℝ := 2/25
  have h0 : (74/100)*R ≤ ∫ x in (0:ℝ)..x₁, w x := core_integral k ht ht' hS hB hD m mt
  have h1 : -R*(30/100) ≤ ∫ x in x₁..x₂, w x := by
    have h := tail_loss k (T := T) (a := 1/3) (s := 3) (b := 39/10) ht hT
      (by norm_num) (by norm_num) (by norm_num) m (fun z hz =>
        first_tail k ht hS₀ (by linarith [hz.1]) (by linarith [hz.2]) m mt hB hD')
    apply enlarge_loss hR.le _ h
    have hE : exp (-(1/3 : ℝ)*3^2) ≤ 1/20 := by
      convert exp_neg_three_le using 2 <;> norm_num
    calc
      _ ≤ (1/20) * (3/(2*(1/3))+1/(2*(1/3)^2*3)) := mul_le_mul_of_nonneg_right hE (by norm_num)
      _ ≤ _ := by norm_num
  have h2 : -R*(16/100) ≤ ∫ x in x₂..x₃, w x := by
    have hle : (39/10 : ℝ) ≤ (13/20)*S := by linarith only [hS]
    have h := tail_loss k (T := T) (a := 27/100) (s := 39/10) (b := (13/20)*S) ht hT
      (by norm_num) (by norm_num) hle m (fun z hz =>
        second_tail k ht hS₀ (by linarith [hz.1]) ((div_le_iff₀ hS₀).mpr hz.2) m mt hB hD)
    have he : T*((13/20)*S) = x₃ := by dsimp [T,x₃]; field_simp
    rw [he] at h
    apply enlarge_loss hR.le _ h
    calc
      _ ≤ (17/1000) * ((39/10)/(2*(27/100))+1/(2*(27/100)^2*(39/10))) :=
        mul_le_mul_of_nonneg_right exp_neg_second_le (by norm_num)
      _ ≤ _ := by norm_num
  have h3 : -R*(14/100) ≤ ∫ x in x₃..x₄, w x := by
    have h := band_loss k (S := S) (A := 12/5) (v := 13/20) (b := 1) (n := 5) ht hS₀
      (by norm_num) (by norm_num) (by norm_num) m (by decide) (fun u hu => by
        rw [hScube]
        exact first_band hk hm ht ht' htm hu.1 hu.2)
    exact enlarge_loss hR.le (by norm_num) h
  have h4 : -R*(2/100) ≤ ∫ x in x₄..x₅, w x := by
    have h := band_loss k (S := S) (A := 3/20) (v := 1) (b := 2) (n := 9) ht hS₀
      (by norm_num) (by norm_num) (by norm_num) m (by decide) (fun u hu => by
        rw [hScube, div_one]
        exact second_band hk ht ht' hu.1 hu.2 m)
    exact enlarge_loss hR.le (by norm_num) h
  have h5 : -R*(1/1000) ≤ ∫ x in x₅..x₆, w x := by
    have hV : (2:ℝ) ≤ x₆/t := (le_div_iff₀ ht).mpr (by dsimp [x₆]; linarith)
    have he : t*(x₆/t) = x₆ := by field_simp
    have h := band_loss k (S := S) (A := 1/2500) (v := 2) (b := x₆/t) (n := 7) ht hS₀
      (by norm_num) (by norm_num) hV m (by decide) (fun u hu => by
        rw [hScube]
        have h := mul_le_mul_of_nonneg_left hu.2 ht.le
        rw [he] at h
        exact third_band hk ht ht' hu.1 h m)
    rw [he] at h
    exact enlarge_loss hR.le (by norm_num) h
  have h6 : -R*(11/100) ≤ ∫ x in x₆..π, w x :=
    far_loss k hk ht ht' hS₀ (hB ▸ variance_le_inv k ht) m
  have wc := weight_cont k ht (m : ℤ)
  have wi (a b : ℝ) : IntervalIntegrable w volume a b := wc.intervalIntegrable a b
  have hsum : (∫ x in (0:ℝ)..x₁, w x) + (∫ x in x₁..x₂, w x) +
      (∫ x in x₂..x₃, w x) + (∫ x in x₃..x₄, w x) + (∫ x in x₄..x₅, w x) +
      (∫ x in x₅..x₆, w x) + (∫ x in x₆..π, w x) = ∫ x in (0:ℝ)..π, w x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (wi 0 x₁) (wi x₁ x₂),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 x₂) (wi x₂ x₃),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 x₃) (wi x₃ x₄),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 x₄) (wi x₄ x₅),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 x₅) (wi x₅ x₆),
      intervalIntegral.integral_add_adjacent_intervals (wi 0 x₆) (wi x₆ π)]
  apply of_half_circle k m (by omega) ht
  change 0 < ∫ x in (0:ℝ)..π, w x
  linarith only [h0,h1,h2,h3,h4,h5,h6,hsum,hR]
