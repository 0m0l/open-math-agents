import OMAStatements.S_mo_258097

-- Reduction mo-258097.R1 of OMA.S_mo_258097.main
-- Credit: @UlteriorAI

/-!
The integer-crossing approach appears in the desk note by @goncalomsdias
and in robjohn's answer to https://math.stackexchange.com/questions/2062960.
The centering at n(n+1) comes from the Cesàro–Lodge–Ramanujan expansion
(M. B. Villarino, https://emis.de/ft/14179). Here a direct comparison
of consecutive terms gives an explicit bound after exponentiation.

The limiting offsets from n(n+1) are -5/3 and 1/3. Since n(n+1) is
even, the corresponding two endpoints both lie in 2ℤ + 1/3.
Away from that translate, a rounded exponential detects exactly the
triangular numbers corresponding to witnesses of the original inequality.
-/

namespace OMA.R_mo_258097_R1

open Filter Set Real
open scoped Topology

/-- At t = 1/(n+1), the differentiated expression is the difference of two
consecutive terms of Hₙ − log(n(n+1) + c)/2. -/
private lemma logStep_deriv {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (fun z : ℝ =>
      (log (1 + z + c * z ^ 2) - log (1 - z + c * z ^ 2)) / 2 - z)
      (t ^ 2 * (1 - 3 * c - c ^ 2 * t ^ 2) /
        ((1 + t + c * t ^ 2) * (1 - t + c * t ^ 2))) t := by
  have hp : 0 < 1 + t + c * t ^ 2 := by positivity
  have hm : 0 < 1 - t + c * t ^ 2 := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht') (by positivity)
  have hq := ((hasDerivAt_id t).pow 2).const_mul c
  have ha := (((hasDerivAt_id t).const_add 1).add hq).log hp.ne'
  have hb := (((hasDerivAt_id t).const_sub 1).add hq).log hm.ne'
  apply (((ha.sub hb).div_const 2).sub (hasDerivAt_id t)).congr_deriv
  simp
  field_simp [hp.ne', hm.ne']
  ring

private lemma logStep_bounds {t c : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hc : 0 ≤ c) (hc' : c ^ 2 * t ^ 2 ≤ 1 - 3 * c) :
    0 ≤ (log (1 + t + c * t ^ 2) - log (1 - t + c * t ^ 2)) / 2 - t ∧
    (log (1 + t + (1 / 3) * t ^ 2) - log (1 - t + (1 / 3) * t ^ 2)) / 2 - t ≤ 0 := by
  let logStep (a z : ℝ) := (log (1 + z + a * z ^ 2) - log (1 - z + a * z ^ 2)) / 2 - z
  change 0 ≤ logStep c t ∧ logStep (1 / 3) t ≤ 0
  have derivOn {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt (logStep a)
        (x ^ 2 * (1 - 3 * a - a ^ 2 * x ^ 2) / ((1 + x + a * x ^ 2) * (1 - x + a * x ^ 2))) x :=
    logStep_deriv ha hx.1 (hx.2.trans_lt ht')
  have factors {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc 0 t) :
      0 < (1 + x + a * x ^ 2) * (1 - x + a * x ^ 2) := by
    obtain ⟨hx0, hxt⟩ := hx
    apply mul_pos (by positivity)
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (hxt.trans_lt ht')) (by positivity)
  have lo : MonotoneOn (logStep c) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (derivOn hc x hx).continuousAt.continuousWithinAt)
      (fun x hx => (derivOn hc x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hxt := pow_le_pow_left₀ hx'.1 hx'.2 2
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_left hxt (sq_nonneg c)]))
      (factors hc hx').le
  have hi : AntitoneOn (logStep (1 / 3)) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (derivOn (by norm_num : 0 ≤ (1 / 3 : ℝ)) x hx).continuousAt.continuousWithinAt)
      (fun x hx => (derivOn (by norm_num : 0 ≤ (1 / 3 : ℝ)) x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Icc 0 t := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith [sq_nonneg x]))
      (factors (by norm_num : 0 ≤ (1 / 3 : ℝ)) hx').le
  have z (a : ℝ) : logStep a 0 = 0 := by simp [logStep]
  exact ⟨z c ▸ lo (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht,
    z _ ▸ hi (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht⟩

private lemma residual_limit {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) - log ((n : ℝ) * (n + 1) + c) / 2) atTop (𝓝 eulerMascheroniConstant) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_harmonic_sub_log_add_one
    tendsto_harmonic_sub_log
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) * (n + 1) + c := by nlinarith [hc.1]
    have hlog := Real.log_le_log hpos (show (n : ℝ) * (n + 1) + c ≤ (n + 1) ^ 2 by nlinarith [hc.2])
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog := Real.log_le_log (show 0 < (n : ℝ) ^ 2 by positivity)
      (show (n : ℝ) ^ 2 ≤ n * (n + 1) + c by nlinarith [hc.1])
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    linarith

private lemma residual_step {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    ((harmonic n : ℝ) - log ((n : ℝ) * (n + 1) + c) / 2) -
      ((harmonic (n + 1) : ℝ) - log ((n + 1 : ℝ) * (n + 1 + 1) + c) / 2) =
    (let t := 1 / ((n : ℝ) + 1)
     (log (1 + t + c * t ^ 2) - log (1 - t + c * t ^ 2)) / 2 - t) := by
  set k : ℝ := n + 1 with hk
  have hk1 : 1 < k := by dsimp [k]; exact_mod_cast (show 1 < n + 1 by omega)
  have hk0 : 0 < k := by linarith
  have hp : 0 < k * (k + 1) + c := add_pos_of_pos_of_nonneg (by positivity) hc
  have hm : 0 < (k - 1) * k + c := add_pos_of_pos_of_nonneg (mul_pos (by linarith) hk0) hc
  have he₁ : 1 + 1 / k + c * (1 / k) ^ 2 = (k * (k + 1) + c) / k ^ 2 := by
    field_simp
  have he₂ : 1 - 1 / k + c * (1 / k) ^ 2 = ((k - 1) * k + c) / k ^ 2 := by
    field_simp
  dsimp only
  push_cast [harmonic_succ]
  change (harmonic n : ℝ) - log ((n : ℝ) * k + c) / 2 -
    ((harmonic n : ℝ) + k⁻¹ - log (k * (k + 1) + c) / 2) = _
  rw [he₁, he₂, Real.log_div hp.ne' (pow_ne_zero _ hk0.ne'),
    Real.log_div hm.ne' (pow_ne_zero _ hk0.ne'), show (n : ℝ) = k - 1 by linarith]
  simp only [one_div]
  ring

private lemma residual_bounds {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 3) (hs : c ^ 2 * (1 / (n : ℝ)) ^ 2 ≤ 1 - 3 * c) :
    eulerMascheroniConstant ≤ (harmonic n : ℝ) - log ((n : ℝ) * (n + 1) + c) / 2 ∧
    (harmonic n : ℝ) - log ((n : ℝ) * (n + 1) + 1 / 3) / 2 ≤ eulerMascheroniConstant := by
  let residual (a : ℝ) (j : ℕ) := (harmonic j : ℝ) - log ((j : ℝ) * (j + 1) + a) / 2
  change eulerMascheroniConstant ≤ residual c n ∧ residual (1 / 3) n ≤ eulerMascheroniConstant
  have steps (m : ℕ) (hm : n ≤ m) :
      residual c (m + 1) ≤ residual c m ∧ residual (1 / 3) m ≤ residual (1 / 3) (m + 1) := by
    have hm1 : 1 ≤ m := hn.trans hm
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmn : (n : ℝ) ≤ m := by exact_mod_cast hm
    have ht : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    have ht' : 1 / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hsmall : 1 / ((m : ℝ) + 1) ≤ 1 / n := by gcongr; linarith
    have hsq := pow_le_pow_left₀ ht hsmall 2
    obtain ⟨hlo, hhi⟩ := logStep_bounds ht ht' hc ((mul_le_mul_of_nonneg_left hsq (sq_nonneg c)).trans hs)
    rw [← residual_step hm1 hc] at hlo
    rw [← residual_step hm1 (by norm_num : 0 ≤ (1 / 3 : ℝ))] at hhi
    simpa only [residual, Nat.cast_add, Nat.cast_one] using
      And.intro (sub_nonneg.mp hlo) (sub_nonpos.mp hhi)
  have bounds (m : ℕ) (hm : n ≤ m) :
      residual c m ≤ residual c n ∧ residual (1 / 3) n ≤ residual (1 / 3) m := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m hm ih => exact ⟨(steps m hm).1.trans ih.1, ih.2.trans (steps m hm).2⟩
  exact ⟨le_of_tendsto (residual_limit ⟨hc, by linarith⟩)
      ((eventually_ge_atTop n).mono fun m hm => (bounds m hm).1),
    ge_of_tendsto (residual_limit (c := 1 / 3) (by constructor <;> norm_num))
      ((eventually_ge_atTop n).mono fun m hm => (bounds m hm).2)⟩

/-- The upper and lower bounds for exp(2(Hₙ − γ)) differ by at most 1/(27n²). -/
theorem harmonic_exp_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (n + 1) + 1 / 3 - 1 / (27 * (n : ℝ) ^ 2) ≤
      exp (2 * ((harmonic n : ℝ) - eulerMascheroniConstant)) ∧
    exp (2 * ((harmonic n : ℝ) - eulerMascheroniConstant)) ≤
      (n : ℝ) * (n + 1) + 1 / 3 := by
  set x := (n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  let c : ℝ := 1 / 3 - 1 / (27 * x ^ 2)
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (x - 1)]
  have hc' : c ≤ 1 / 3 := by dsimp [c]; exact sub_le_self _ (by positivity)
  have hs : c ^ 2 * (1 / x) ^ 2 ≤ 1 - 3 * c := by
    calc
      _ ≤ (1 / 3 : ℝ) ^ 2 * (1 / x) ^ 2 := by gcongr
      _ = _ := by dsimp [c]; field_simp; ring
  obtain ⟨hlo, hhi⟩ := residual_bounds hn hc hc' hs
  change eulerMascheroniConstant ≤ (harmonic n : ℝ) - log (x * (x + 1) + c) / 2 at hlo
  change (harmonic n : ℝ) - log (x * (x + 1) + 1 / 3) / 2 ≤ eulerMascheroniConstant at hhi
  have hp : 0 < x * (x + 1) + c := add_pos_of_pos_of_nonneg (by positivity) hc
  constructor
  · have h := Real.exp_le_exp.mpr (show log (x * (x + 1) + c) ≤ 2 * ((harmonic n : ℝ) - eulerMascheroniConstant) by linarith)
    rw [Real.exp_log hp] at h
    simpa only [c, ← add_sub_assoc] using h
  · have h := Real.exp_le_exp.mpr (show 2 * ((harmonic n : ℝ) - eulerMascheroniConstant) ≤ log (x * (x + 1) + 1 / 3) by linarith)
    rwa [Real.exp_log (by positivity)] at h

/-- An exponential in the interval of width 2 − 1/(27n²) gives a witness. -/
theorem sufficient_window {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hl : (n : ℝ) * (n + 1) + 1 / 3 - 2 ≤ exp (2 * ((m : ℝ) - eulerMascheroniConstant)))
    (hu : exp (2 * ((m : ℝ) - eulerMascheroniConstant)) ≤ (n : ℝ) * (n + 1) + 1 / 3 - 1 / (27 * (n : ℝ) ^ 2)) :
    Int.fract (harmonic n) < 1 / (n : ℚ) ^ 2 := by
  set x := (n : ℝ)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  obtain ⟨elo, ehi⟩ := harmonic_exp_bounds (show 1 ≤ n by omega)
  have hmh : (m : ℝ) ≤ (harmonic n : ℝ) := by
    have h := Real.exp_le_exp.mp (hu.trans elo)
    linarith
  have hprod : x * (x + 1) + 1 / 3 < (x * (x + 1) + 1 / 3 - 2) * (2 / x ^ 2 + 1) := by
    field_simp
    nlinarith
  have hlt := ehi.trans_lt (hprod.trans_le (mul_le_mul hl (Real.add_one_le_exp (2 / x ^ 2))
    (by positivity) (Real.exp_pos _).le))
  change exp _ < exp _ * exp _ at hlt
  rw [← Real.exp_add, Real.exp_lt_exp] at hlt
  have hdiff : (harmonic n : ℝ) - (m : ℝ) < 1 / x ^ 2 := by
    simp only [div_eq_mul_inv, one_mul] at hlt ⊢
    linarith
  have hmQ : (m : ℚ) ≤ harmonic n := by exact_mod_cast hmh
  have hdiffQ : harmonic n - (m : ℚ) < 1 / (n : ℚ) ^ 2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_sub, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_natCast] using hdiff
  change harmonic n - (⌊harmonic n⌋ : ℚ) < _
  exact (sub_le_sub_left (Int.cast_le.mpr (Int.le_floor.mpr hmQ)) _).trans_lt hdiffQ

/-- A witness at the integer m = floor(Hₙ) puts exp(2(m − γ)) between
n(n+1) − 5/3 − 3/n and n(n+1) + 1/3. -/
theorem necessary_window {n : ℕ} (hn : 2 ≤ n)
    (hw : Int.fract (harmonic n) < 1 / (n : ℚ) ^ 2) :
    (n : ℝ) * (n + 1) + 1 / 3 - 2 - 3 / n < exp (2 * ((⌊harmonic n⌋ : ℝ) - eulerMascheroniConstant)) ∧
    exp (2 * ((⌊harmonic n⌋ : ℝ) - eulerMascheroniConstant)) ≤ (n : ℝ) * (n + 1) + 1 / 3 := by
  set x := (n : ℝ)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  obtain ⟨elo, ehi⟩ := harmonic_exp_bounds (show 1 ≤ n by omega)
  have hm : (⌊harmonic n⌋ : ℝ) ≤ (harmonic n : ℝ) := by
    exact_mod_cast Int.floor_le (harmonic n)
  change harmonic n - (⌊harmonic n⌋ : ℚ) < _ at hw
  have hdiff : (harmonic n : ℝ) - (⌊harmonic n⌋ : ℝ) < 1 / x ^ 2 := by
    simpa only [Rat.cast_sub, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr hw
  constructor
  · have ht : 0 ≤ -(2 / x ^ 2) + 1 := by
      field_simp
      nlinarith [sq_nonneg (x - 1)]
    have halg : x * (x + 1) + 1 / 3 - 2 - 3 / x <
        (x * (x + 1) + 1 / 3 - 1 / (27 * x ^ 2)) * (-(2 / x ^ 2) + 1) := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 27 * x - 19 by linarith)]
    have h := halg.trans_le (mul_le_mul elo (Real.add_one_le_exp (-(2 / x ^ 2))) ht
      (Real.exp_pos _).le)
    refine h.trans ?_
    rw [← Real.exp_add, Real.exp_lt_exp]
    simp only [div_eq_mul_inv, one_mul] at hdiff ⊢
    linarith
  · exact (Real.exp_le_exp.mpr (show 2 * ((⌊harmonic n⌋ : ℝ) - eulerMascheroniConstant) ≤
        2 * ((harmonic n : ℝ) - eulerMascheroniConstant) by linarith)).trans ehi

/-- Infinitely many distinct triangular numbers occur among the rounded exponentials. -/
def H1 : Prop :=
  {n : ℕ | ∃ m : ℤ,
    ⌊exp (2 * ((m : ℝ) - eulerMascheroniConstant)) / 2 + 5 / 6⌋ =
      ((n * (n + 1) / 2 : ℕ) : ℤ)}.Infinite

/-- Beyond a cutoff, each grid point b = 2j + 1/3 is separated from every
squared exponential y below it by more than 4 / sqrt(b). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ j : ℕ, K ≤ j → ∀ m : ℤ,
    let b := 2 * (j : ℝ) + 1 / 3
    let y := exp (2 * ((m : ℝ) - eulerMascheroniConstant))
    y ≤ b → 16 < b * (b - y) ^ 2

/-- The direct and reverse tests agree pointwise beyond the cutoff. -/
lemma eventually_triangular_iff (hs : H2) : ∃ N : ℕ, ∀ n ≥ N,
    (Int.fract (harmonic n) < 1 / (n : ℚ) ^ 2 ↔
     ∃ m : ℤ, ⌊exp (2 * ((m : ℝ) - eulerMascheroniConstant)) / 2 + 5 / 6⌋ =
       ((n * (n + 1) / 2 : ℕ) : ℤ)) := by
  obtain ⟨K, hK⟩ := hs
  refine ⟨K + 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  let x := (n : ℝ)
  let b := x * (x + 1) + 1 / 3
  let y (m : ℤ) := exp (2 * ((m : ℝ) - eulerMascheroniConstant))
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn2
  have hx0 : 0 < x := by linarith
  obtain ⟨j, hj⟩ := Nat.two_dvd_mul_add_one n
  have hnj : n ≤ j := by
    have := Nat.mul_le_mul_left n (show 2 ≤ n + 1 by omega)
    omega
  have ht : n * (n + 1) / 2 = j := by rw [hj]; omega
  have hj' : x * (x + 1) = 2 * (j : ℝ) := by dsimp [x]; exact_mod_cast hj
  have edge : 2 * (j : ℝ) + 1 / 3 = b := by dsimp [b]; linarith
  have prev : 2 * ((j - 1 : ℕ) : ℝ) + 1 / 3 = b - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    linarith
  have away (i : ℕ) (hi : K ≤ i) (hb : 2 * (i : ℝ) + 1 / 3 ≤ b) (m : ℤ)
      (hm : y m ≤ 2 * (i : ℝ) + 1 / 3) : y m < 2 * (i : ℝ) + 1 / 3 - 3 / x := by
    let a := 2 * (i : ℝ) + 1 / 3
    have hsep : 16 < a * (a - y m) ^ 2 := hK i hi m hm
    change y m < a - 3 / x
    by_contra! hclose
    have hsq : (a - y m) ^ 2 ≤ (3 / x) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith) 2
    have hbound : b * (3 / x) ^ 2 ≤ 16 := by
      dsimp [b]
      field_simp
      nlinarith [sq_nonneg (x - 2)]
    have ha : 0 ≤ a := by dsimp [a]; positivity
    exact hsep.not_ge ((mul_le_mul_of_nonneg_left hsq ha).trans
      ((mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans hbound))
  have upper (m : ℤ) (hm : y m ≤ b) : y m < b - 3 / x := by
    simpa only [edge] using away j (by omega) edge.le m (edge.symm ▸ hm)
  have lower (m : ℤ) (hm : b - 2 - 3 / x < y m) : b - 2 < y m := by
    by_contra! h
    have := away (j - 1) (by omega) (by rw [prev]; linarith) m (prev.symm ▸ h)
    rw [prev] at this
    linarith
  rw [ht]
  constructor
  · intro hw
    let m := ⌊harmonic n⌋
    obtain ⟨hlo, hhi⟩ := necessary_window hn2 hw
    have hl : b - 2 < y m := lower m hlo
    have hu : y m < b - 3 / x := upper m hhi
    refine ⟨m, Int.floor_eq_iff.mpr ?_⟩
    change (j : ℝ) ≤ y m / 2 + 5 / 6 ∧ y m / 2 + 5 / 6 < (j : ℝ) + 1
    have : 0 < 3 / x := by positivity
    constructor <;> linarith
  · rintro ⟨m, hm⟩
    obtain ⟨hl, hu⟩ := Int.floor_eq_iff.mp hm
    change (j : ℝ) ≤ y m / 2 + 5 / 6 at hl
    change y m / 2 + 5 / 6 < (j : ℝ) + 1 at hu
    have hl' : b - 2 ≤ y m := by linarith
    have hu' : y m < b - 3 / x := upper m (by linarith)
    have hmargin : 1 / (27 * x ^ 2) ≤ 3 / x := by
      field_simp
      nlinarith [sq_nonneg (x - 1)]
    exact sufficient_window hn2 hl' (show y m ≤ b - 1 / (27 * x ^ 2) by linarith)

/-- Separation makes the triangular occurrence condition equivalent to the root,
including in the direction needed for a disproof. -/
theorem root_iff_triangular (hs : H2) : (type_of% @OMA.S_mo_258097.main) ↔ H1 := by
  obtain ⟨N, hN⟩ := eventually_triangular_iff hs
  have harmonics (n : ℕ) :
      (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i) = harmonic n := by
    simpa only [one_div] using (harmonic_eq_sum_Icc (n := n)).symm
  change {n : ℕ | 0 < n ∧ Int.fract (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i) < 1 / (n : ℚ) ^ 2}.Infinite ↔ _
  simp only [harmonics, H1, Set.infinite_iff_exists_gt, Set.mem_ofPred_eq]
  constructor
  · intro h t
    obtain ⟨n, ⟨_, hw⟩, hn⟩ := h (max t N)
    exact ⟨n, (hN n (by omega)).mp hw, by omega⟩
  · intro h t
    obtain ⟨n, hm, hn⟩ := h (max t N)
    exact ⟨n, ⟨by omega, (hN n (by omega)).mpr hm⟩, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_258097.main := by
  intro htri hsep
  exact (root_iff_triangular hsep).mpr htri

end OMA.R_mo_258097_R1
