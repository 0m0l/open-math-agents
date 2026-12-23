import OMAStatements.S_mo_154739

namespace Proof_S_mo_154739

open Complex Filter Set Finset
open scoped Topology

private def charValue (a : ZMod 3) : ℂ :=
  if a = 0 then 0 else if a = 1 then 1 else -1

private def chi : DirichletCharacter ℂ 3 where
  toFun := charValue
  map_one' := by norm_num [charValue]
  map_mul' a b := by
    have hc : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hc a with rfl | rfl | rfl <;> rcases hc b with rfl | rfl | rfl <;>
      simp only [zero_mul, mul_zero, one_mul, mul_one, show (2 : ZMod 3) * 2 = 1 by decide] <;>
      norm_num [charValue, show (2 : ZMod 3) ≠ 0 by decide,
        show (2 : ZMod 3) ≠ 1 by decide]
  map_nonunit' a ha := by
    have : a = 0 := by
      by_contra hz
      exact ha (isUnit_iff_ne_zero.mpr hz)
    simp [this, charValue]

private lemma chi_apply (a : ZMod 3) : chi a = charValue a := rfl

private lemma chi_ne_one : chi ≠ 1 := by
  intro h
  have hh := congrArg (fun c : DirichletCharacter ℂ 3 => c (2 : ZMod 3)) h
  rw [chi_apply, show charValue (2 : ZMod 3) = -1 from rfl,
    MulChar.one_apply (show IsUnit (2 : ZMod 3) from (by decide : (2 : ZMod 3) ≠ 0).isUnit)] at hh
  norm_num at hh

private noncomputable def primeEnumeration : ℕ ≃ Nat.Primes :=
  (@Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime) Nat.infinite_setOfPred_prime.to_subtype).toEquiv

private noncomputable abbrev primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private lemma primeEnumeration_val (n : ℕ) : (primeEnumeration n : ℕ) = primeAt n :=
  (Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime n).symm

private lemma primeAt_mono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma primeAt_ge_two (n : ℕ) : 2 ≤ primeAt n :=
  (Nat.prime_nth_prime n).two_le

private lemma chi_nat_cases (n : ℕ) :
    (n % 3 = 0 ∧ chi n = 0 ∧ (1 : DirichletCharacter ℂ 3) n = 0) ∨
    (n % 3 = 1 ∧ chi n = 1 ∧ (1 : DirichletCharacter ℂ 3) n = 1) ∨
    (n % 3 = 2 ∧ chi n = -1 ∧ (1 : DirichletCharacter ℂ 3) n = 1) := by
  have hmod : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcast := ZMod.natCast_mod n 3
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · left
    refine ⟨h, ?_, ?_⟩
    · rw [← hcast, h]
      rfl
    · rw [← hcast, h, Nat.cast_zero, MulChar.map_zero]
  · right
    left
    refine ⟨h, ?_, ?_⟩
    · rw [← hcast, h]
      rfl
    · rw [← hcast, h, Nat.cast_one, map_one]
  · right
    right
    refine ⟨h, ?_, ?_⟩
    · rw [← hcast, h]
      rfl
    · rw [← hcast, h]
      exact MulChar.one_apply ((by decide : ((2 : ℕ) : ZMod 3) ≠ 0).isUnit)

private lemma primeAt_mod_three_ne_zero {n : ℕ} (hn : 2 ≤ n) : primeAt n % 3 ≠ 0 := by
  intro hz
  have heq : Nat.nth Nat.Prime n = 3 :=
    ((Nat.prime_nth_prime n).dvd_iff_eq (by decide : 3 ≠ 1)).mp
      (Nat.dvd_of_mod_eq_zero hz)
  have hle := Nat.add_two_le_nth_prime n
  omega

private lemma chi_pair {n : ℕ} (hn : 2 ≤ n)
    (h : primeAt (n + 1) % 3 ≠ primeAt n % 3) :
    chi (primeAt (n + 1)) = -chi (primeAt n) ∧ ‖chi (primeAt n)‖ = 1 := by
  have ha := primeAt_mod_three_ne_zero hn
  have hb := primeAt_mod_three_ne_zero (n := n + 1) (by omega)
  rcases chi_nat_cases (primeAt n) with ⟨h₀, _, _⟩ | ⟨h₁, e₁, _⟩ | ⟨h₂, e₂, _⟩
  · exact (ha h₀).elim
  · rcases chi_nat_cases (primeAt (n + 1)) with ⟨h₀, _, _⟩ | ⟨h₁', _, _⟩ | ⟨_, e₂', _⟩
    · exact (hb h₀).elim
    · exact (h (h₁'.trans h₁.symm)).elim
    · simp [e₁, e₂']
  · rcases chi_nat_cases (primeAt (n + 1)) with ⟨h₀, _, _⟩ | ⟨_, e₁', _⟩ | ⟨h₂', _, _⟩
    · exact (hb h₀).elim
    · simp [e₂, e₁']
    · exact (h (h₂'.trans h₂.symm)).elim

private noncomputable def logRatio (z : ℂ) : ℂ :=
  log (1 + z) - log (1 - z)

private lemma ratio_arguments {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (1 + z).re ∧ 0 < (1 - z).re := by
  have ha := Complex.abs_re_le_norm z
  rw [abs_le] at ha
  simp only [add_re, sub_re, one_re]
  constructor <;> linarith [ha.1, ha.2]

private lemma logRatio_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt logRatio ((1 + z)⁻¹ + (1 - z)⁻¹) z := by
  obtain ⟨hp, hm⟩ := ratio_arguments hz
  have ha := ((hasDerivAt_id z).const_add (1 : ℂ)).clog (Or.inl hp)
  have hb := ((hasDerivAt_id z).const_sub (1 : ℂ)).clog (Or.inl hm)
  convert ha.sub hb using 1 <;> first | rfl | simp [div_eq_mul_inv]

private lemma norm_one_add_lower (z : ℂ) : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  have hh := norm_add_le (1 + z) (-z)
  simp only [add_neg_cancel_right, norm_one, norm_neg] at hh
  linarith

private lemma norm_one_sub_lower (z : ℂ) : 1 - ‖z‖ ≤ ‖1 - z‖ := by
  simpa [sub_eq_add_neg] using norm_one_add_lower (-z)

private lemma logRatio_lipschitz {r : ℝ} (hr : r < 1) {z w : ℂ}
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖logRatio w - logRatio z‖ ≤ (2 / (1 - r)) * ‖w - z‖ := by
  have hbound (x : ℂ) (hx : x ∈ Metric.closedBall (0 : ℂ) r) :
      ‖(1 + x)⁻¹ + (1 - x)⁻¹‖ ≤ 2 / (1 - r) := by
    have hx' : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have ha := norm_one_add_lower x
    have hb := norm_one_sub_lower x
    have hpos : 0 < 1 - r := by linarith
    have hplus : ‖(1 + x)⁻¹‖ ≤ (1 - r)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hpos (by linarith)
    have hminus : ‖(1 - x)⁻¹‖ ≤ (1 - r)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hpos (by linarith)
    calc
      _ ≤ ‖(1 + x)⁻¹‖ + ‖(1 - x)⁻¹‖ := norm_add_le _ _
      _ ≤ (1 - r)⁻¹ + (1 - r)⁻¹ := add_le_add hplus hminus
      _ = _ := by ring
  refine (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (logRatio_hasDerivAt ((show ‖x‖ ≤ r by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx).trans_lt hr)).hasDerivWithinAt)
    hbound ?_ ?_
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hw

-- In this variable the derivative of the prime power is bounded when s.re > 1/4.
private noncomputable def primeScale (n : ℕ) : ℝ :=
  (primeAt n : ℝ) ^ (-(1 / 4) : ℝ)

private noncomputable def scaleBound : ℝ := (2 : ℝ) ^ (-(1 / 4) : ℝ)

private lemma primeScale_pos (n : ℕ) : 0 < primeScale n := by
  have h : (2 : ℝ) ≤ (primeAt n : ℝ) := by exact_mod_cast primeAt_ge_two n
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma primeScale_antitone : Antitone primeScale := by
  intro m n h
  have hm : (2 : ℝ) ≤ (primeAt m : ℝ) := by exact_mod_cast primeAt_ge_two m
  have hmn : (primeAt m : ℝ) ≤ (primeAt n : ℝ) := by
    exact_mod_cast primeAt_mono.monotone h
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hmn (by norm_num)

private lemma scaleBound_lt_one : scaleBound < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private lemma primePower_bound (n : ℕ) {s : ℂ} (hs : 1 / 4 < s.re) :
    ‖(primeAt n : ℂ) ^ (-s)‖ ≤ scaleBound := by
  have hn := primeAt_ge_two n
  have hn' : (2 : ℝ) ≤ (primeAt n : ℝ) := by exact_mod_cast hn
  rw [norm_natCast_cpow_of_pos (by omega), neg_re, scaleBound]
  calc
    _ ≤ (primeAt n : ℝ) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) hn' (by norm_num)

private lemma primeScale_le_one (n : ℕ) : primeScale n ≤ 1 := by
  have hn : (2 : ℝ) ≤ (primeAt n : ℝ) := by exact_mod_cast primeAt_ge_two n
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)).le

private lemma primePower_rescale (n : ℕ) (s : ℂ) :
    (primeAt n : ℂ) ^ (-s) = (primeScale n : ℂ) ^ (4 * s) := by
  have h := Complex.cpow_mul_ofReal_nonneg (x := (primeAt n : ℝ)) (by positivity)
    (-(1 / 4)) (4 * s)
  rw [show ((-(1 / 4) : ℝ) : ℂ) * (4 * s) = -s by push_cast; ring] at h
  simpa only [ofReal_natCast, primeScale] using h

private lemma cpow_rescaled_lipschitz {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ≤ 1) {s : ℂ} (hs : 1 / 4 < s.re) :
    ‖(x : ℂ) ^ (4 * s) - (y : ℂ) ^ (4 * s)‖ ≤ 4 * ‖s‖ * (x - y) := by
  have hre : (4 * s).re = 4 * s.re := by simp [Complex.mul_re]
  have hs0 : 4 * s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hre, zero_re] at hh
    linarith
  have hnn : 0 ≤ (4 * s).re - 1 := by rw [hre]; linarith
  have h := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => (u : ℂ) ^ (4 * s))
    (f' := fun u : ℝ => (4 * s) * (u : ℂ) ^ (4 * s - 1))
    (C := 4 * ‖s‖)
    (fun u hu => (hasDerivAt_ofReal_cpow_const (hy.trans_le hu.1).ne' hs0).hasDerivWithinAt)
    (fun u hu => by
      rw [norm_mul, norm_mul, norm_ofNat, norm_cpow_eq_rpow_re_of_pos (hy.trans_le hu.1),
        sub_re, one_re]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (hy.trans_le hu.1).le (hu.2.trans hx) hnn))
    (left_mem_Icc.mpr hyx) (right_mem_Icc.mpr hyx)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)] using h

private lemma prime_logRatio_difference (a b : ℕ) (hab : a ≤ b) {s : ℂ}
    (hs : 1 / 4 < s.re) :
    ‖logRatio ((primeAt a : ℂ) ^ (-s)) - logRatio ((primeAt b : ℂ) ^ (-s))‖ ≤
      (2 / (1 - scaleBound)) * (4 * ‖s‖) * (primeScale a - primeScale b) := by
  apply (logRatio_lipschitz scaleBound_lt_one (primePower_bound b hs)
    (primePower_bound a hs)).trans
  rw [primePower_rescale, primePower_rescale, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (cpow_rescaled_lipschitz (primeScale_pos b) (primeScale_antitone hab)
      (primeScale_le_one a) hs) (by positivity [scaleBound_lt_one])

private noncomputable def logTerm (p : ℕ) (s : ℂ) : ℂ :=
  chi p * logRatio ((p : ℂ) ^ (-s))

-- Alternation makes each pair a difference of log ratios, with a summable bound.
private noncomputable def pairedTerm (M k : ℕ) (s : ℂ) : ℂ :=
  logTerm (primeAt (2 * k + M)) s + logTerm (primeAt (2 * k + 1 + M)) s

private noncomputable def pairedLogSum (M : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ range M, logTerm (primeAt n) s) + ∑' k, pairedTerm M k s

private noncomputable def scaleDifference (M k : ℕ) : ℝ :=
  primeScale (2 * k + M) - primeScale (2 * k + 1 + M)

private lemma scaleDifference_nonneg (M k : ℕ) : 0 ≤ scaleDifference M k :=
  sub_nonneg.mpr (primeScale_antitone (by omega))

private lemma scaleDifference_summable (M : ℕ) : Summable (scaleDifference M) := by
  refine summable_of_sum_range_le (c := primeScale M) (scaleDifference_nonneg M) fun n => ?_
  have ht (k : ℕ) : (∑ i ∈ range k, scaleDifference M i) ≤
      primeScale M - primeScale (2 * k + M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, scaleDifference]
      have h := primeScale_antitone (show 2 * k + 1 + M ≤ 2 * (k + 1) + M by omega)
      linarith
  exact (ht n).trans (sub_le_self _ (primeScale_pos _).le)

private lemma pairedTerm_bound {M : ℕ} (hM : 2 ≤ M)
    (halt : ∀ n, M ≤ n → primeAt (n + 1) % 3 ≠ primeAt n % 3) (k : ℕ)
    {s : ℂ} (hs : 1 / 4 < s.re) :
    ‖pairedTerm M k s‖ ≤
      (2 / (1 - scaleBound)) * (4 * ‖s‖) * scaleDifference M k := by
  obtain ⟨h, hn⟩ := chi_pair (n := 2 * k + M) (by omega) (halt _ (by omega))
  rw [pairedTerm, scaleDifference, show 2 * k + 1 + M = (2 * k + M) + 1 by omega]
  simp only [logTerm, h, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, hn, one_mul]
  exact prime_logRatio_difference (2 * k + M) ((2 * k + M) + 1) (by omega) hs

private def halfPlane : Set ℂ := {s | 1 / 4 < s.re}

private lemma halfPlane_open : IsOpen halfPlane := isOpen_lt continuous_const continuous_re

private lemma logTerm_differentiable (n : ℕ) : DifferentiableOn ℂ (logTerm (primeAt n)) halfPlane := by
  intro s hs
  have hpow : DifferentiableAt ℂ (fun t => (primeAt n : ℂ) ^ (-t)) s :=
    (differentiableAt_id.neg).const_cpow (.inl (by
      exact_mod_cast (ne_of_gt (Nat.prime_nth_prime n).pos)))
  have hlog := logRatio_hasDerivAt ((primePower_bound n hs).trans_lt scaleBound_lt_one)
  exact ((hlog.differentiableAt.comp s hpow).const_mul (chi (primeAt n))).differentiableWithinAt

private lemma pairedLogSum_differentiable {M : ℕ} (hM : 2 ≤ M)
    (halt : ∀ n, M ≤ n → primeAt (n + 1) % 3 ≠ primeAt n % 3) :
    DifferentiableOn ℂ (pairedLogSum M) halfPlane := by
  refine (DifferentiableOn.fun_sum fun n _ => logTerm_differentiable n).add ?_
  intro z hz
  let V : Set ℂ := halfPlane ∩ {s | ‖s‖ < ‖z‖ + 1}
  have hV : IsOpen V := halfPlane_open.inter (isOpen_lt continuous_norm continuous_const)
  have hzV : z ∈ V := ⟨hz, by dsimp; linarith⟩
  let C : ℝ := (2 / (1 - scaleBound)) * (4 * (‖z‖ + 1))
  have hdiff : DifferentiableOn ℂ (fun s => ∑' k, pairedTerm M k s) V := by
    apply differentiableOn_tsum_of_summable_norm ((scaleDifference_summable M).mul_left C)
    · intro k
      exact ((logTerm_differentiable (2 * k + M)).add
        (logTerm_differentiable (2 * k + 1 + M))).mono inter_subset_left
    · exact hV
    · intro k s hs
      refine (pairedTerm_bound hM halt k hs.1).trans ?_
      have hnorm : ‖s‖ ≤ ‖z‖ + 1 := hs.2.le
      have hC : 0 ≤ 2 / (1 - scaleBound) := div_nonneg (by norm_num)
        (sub_nonneg.mpr scaleBound_lt_one.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC) (scaleDifference_nonneg M k)
  exact (hdiff.differentiableAt (hV.mem_nhds hzV)).differentiableWithinAt

private lemma pairedLogSum_eq_prime_tsum (M : ℕ) (s : ℂ)
    (h : Summable fun p : Nat.Primes => logTerm (p : ℕ) s) :
    pairedLogSum M s = ∑' p : Nat.Primes, logTerm (p : ℕ) s := by
  have hall : Summable fun n => logTerm (primeAt n) s := by
    simpa only [Function.comp_def, primeEnumeration_val] using primeEnumeration.summable_iff.mpr h
  have he : Summable fun k => logTerm (primeAt (2 * k + M)) s :=
    hall.comp_injective (i := fun k => 2 * k + M) (by intro a b hab; dsimp at hab; omega)
  have ho : Summable fun k => logTerm (primeAt (2 * k + 1 + M)) s :=
    hall.comp_injective (i := fun k => 2 * k + 1 + M) (by intro a b hab; dsimp at hab; omega)
  have hp : (∑' k, pairedTerm M k s) = ∑' k, logTerm (primeAt (k + M)) s :=
    (he.tsum_add ho).trans (tsum_even_add_odd (f := fun k => logTerm (primeAt (k + M)) s) he ho)
  rw [pairedLogSum, hp, hall.sum_add_tsum_nat_add M]
  simpa only [primeEnumeration_val] using
    primeEnumeration.tsum_eq (fun p : Nat.Primes => logTerm (p : ℕ) s)

private lemma log_mul_one_sub_add {x : ℂ} (hx : ‖x‖ < 1) :
    log (1 - x ^ 2) = log (1 - x) + log (1 + x) := by
  obtain ⟨hp, hm⟩ := ratio_arguments hx
  have hp' : 1 + x ≠ 0 := by
    intro h
    rw [h, zero_re] at hp
    exact (lt_irrefl _) hp
  have hm' : 1 - x ≠ 0 := by
    intro h
    rw [h, zero_re] at hm
    exact (lt_irrefl _) hm
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  apply Complex.log_mul hm' hp'
  have hap := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have ham := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hm))
  exact ⟨by linarith [hap.1, ham.1], by linarith [hap.2, ham.2]⟩

private noncomputable def eulerLog (c : DirichletCharacter ℂ 3) (p : Nat.Primes) (s : ℂ) : ℂ :=
  -log (1 - c (p : ℕ) * (p : ℂ) ^ (-s))

private lemma double_re (s : ℂ) : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]

-- The log ratio is the difference between the squared and principal Euler logs.
private lemma eulerLog_identity {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    logTerm (p : ℕ) s = (eulerLog chi p s + eulerLog chi p s) - eulerLog 1 p (2 * s) := by
  let x : ℂ := (p : ℂ) ^ (-s)
  have hx : ‖x‖ < 1 := by
    change ‖(p : ℂ) ^ (-s)‖ < 1
    rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hsq : (p : ℂ) ^ (-(2 * s)) = x ^ 2 := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    rw [show -(2 * s) = -s + -s by ring, cpow_add _ _ hp, pow_two]
  have hlog := log_mul_one_sub_add hx
  change chi (p : ℕ) * logRatio x =
    (-log (1 - chi (p : ℕ) * x) + -log (1 - chi (p : ℕ) * x)) -
      -log (1 - (1 : DirichletCharacter ℂ 3) (p : ℕ) * (p : ℂ) ^ (-(2 * s)))
  rw [hsq]
  rcases chi_nat_cases (p : ℕ) with ⟨_, hc, ht⟩ | ⟨_, hc, ht⟩ | ⟨_, hc, ht⟩
  · simp [hc, ht]
  · simp only [hc, ht, one_mul, logRatio, hlog]
    ring
  · simp only [hc, ht, one_mul, neg_one_mul, sub_neg_eq_add, logRatio, hlog]
    ring

private lemma euler_identity (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi s ^ 2 =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3) (2 * s) *
        exp (pairedLogSum M s) := by
  have htwo : 1 < (2 * s).re := by rw [double_re]; linarith
  have hc : Summable fun p => eulerLog chi p s :=
    DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow chi hs
  have ht : Summable fun p => eulerLog 1 p (2 * s) :=
    DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow 1 htwo
  have hh : Summable (fun p : Nat.Primes => logTerm (p : ℕ) s) :=
    ((hc.add hc).sub ht).congr (fun p => (eulerLog_identity hs p).symm)
  have hlogs :
      pairedLogSum M s =
        ((∑' p, eulerLog chi p s) + (∑' p, eulerLog chi p s)) - ∑' p, eulerLog 1 p (2 * s) := by
    rw [pairedLogSum_eq_prime_tsum M s hh, tsum_congr (eulerLog_identity hs),
      (hc.add hc).tsum_sub ht, hc.tsum_add hc]
  have hcExp : exp (∑' p, eulerLog chi p s) = DirichletCharacter.LFunction chi s := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi hs]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log chi hs
  have htExp : exp (∑' p, eulerLog 1 p (2 * s)) =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3) (2 * s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ htwo]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log 1 htwo
  rw [hlogs, ← hcExp, ← htExp, pow_two, ← exp_add, ← exp_add]
  congr 1
  ring

-- Multiplication by 2 * s - 1 extends the identity through the pole at s = 1/2.
private noncomputable def regularizedLeft (s : ℂ) : ℂ :=
  (2 * s - 1) * DirichletCharacter.LFunction chi s ^ 2

private noncomputable def regularizedRight (M : ℕ) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 3 (2 * s) * exp (pairedLogSum M s)

private lemma regularized_identity (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    regularizedLeft s = regularizedRight M s := by
  have hne : 2 * s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [double_re, one_re] at hre
    linarith
  rw [regularizedLeft, regularizedRight, DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hne, euler_identity M hs, mul_assoc]

private lemma no_alternation {M : ℕ} (hM : 2 ≤ M)
    (halt : ∀ n, M ≤ n → primeAt (n + 1) % 3 ≠ primeAt n % 3) : False := by
  have hleft : Differentiable ℂ regularizedLeft := by
    unfold regularizedLeft
    exact (by fun_prop : Differentiable ℂ (fun s : ℂ => 2 * s - 1)).mul
      ((DirichletCharacter.differentiable_LFunction chi_ne_one).pow 2)
  have hright : DifferentiableOn ℂ (regularizedRight M) halfPlane := by
    unfold regularizedRight
    have h := (DirichletCharacter.differentiable_LFunctionTrivChar₁ 3).comp
      (by fun_prop : Differentiable ℂ (fun s : ℂ => 2 * s))
    exact h.differentiableOn.mul (pairedLogSum_differentiable hM halt).cexp
  have hnear : regularizedLeft =ᶠ[𝓝 (2 : ℂ)] regularizedRight M := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    exact regularized_identity M hs
  have heq : EqOn regularizedLeft (regularizedRight M) halfPlane :=
    (hleft.differentiableOn.analyticOnNhd halfPlane_open).eqOn_of_preconnected_of_eventuallyEq
      (hright.analyticOnNhd halfPlane_open) (convex_halfSpace_re_gt (1 / 4)).isPreconnected
      (show (2 : ℂ) ∈ halfPlane by norm_num [halfPlane]) hnear
  have hhalf : (1 / 2 : ℂ) ∈ halfPlane := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    norm_num [halfPlane]
  have hdouble : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  have hzero : regularizedLeft (1 / 2) = 0 := by
    rw [regularizedLeft, hdouble, sub_self, zero_mul]
  have hnonzero : regularizedRight M (1 / 2) ≠ 0 := by
    rw [regularizedRight, hdouble]
    exact mul_ne_zero (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 3) (exp_ne_zero _)
  exact hnonzero ((heq hhalf).symm.trans hzero)

end Proof_S_mo_154739

theorem OMA.solution : type_of% @OMA.S_mo_154739.main := by
  rintro ⟨N, hN⟩
  exact Proof_S_mo_154739.no_alternation (le_max_right N 2)
    (fun n hn => hN n ((le_max_left N 2).trans hn))
