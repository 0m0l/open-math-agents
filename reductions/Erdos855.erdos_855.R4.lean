import FormalConjectures.ErdosProblems.«855»

/-!
# Erdős 855: R4 reduction with exponential PNT error and `L^5` short window

This file gives a standalone reduction `H1 → H2 → Erdos855.erdos_855`.

The long-window bridge uses the exponential-error prime number theorem to
absorb the discrete logarithmic-integral defect on windows
`y ≥ x * exp(-(c/2) log(x+2)^(1/10)) / log(x+2)^3`, and the short-window
hypothesis covers the complementary `y * log(x+2)^5 < x` region directly.
All elementary estimates are proved in this file.

The long-window threshold is consistent with the stronger unconditional window
of Chahal et al., Acta Arith. 223 (2026), Theorem 1.1; this file isolates the
Lean reduction and weakens H2 to the `log^5` short-window condition.
-/

-- Credit: @MBimrose

namespace OMA.R_Erdos855_erdos_855_R4

open Filter Finset
open scoped Topology Nat.Prime BigOperators

/-- Exponential-error prime number theorem against the discrete logarithmic
integral. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |(π n : ℝ) - ∑ k ∈ range n, (Real.log ((k : ℝ)+2))⁻¹| ≤
      C * (n : ℝ) * Real.exp (-c * (Real.log ((n : ℝ)+2)) ^ (1/10 : ℝ))

/-- Remaining short prime-counting windows with the `L^5` threshold. -/
def H2 : Prop := ∃ N : ℕ, ∀ x y : ℕ, N ≤ y → y ≤ x →
  (y : ℝ) * (Real.log ((x : ℝ)+2))^5 < x →
    π (x+y) ≤ π x + π y

/- ### Elementary defect estimate -/

lemma log_three_halves_ge_tenth : (1 / 10 : ℝ) ≤ Real.log (3 / 2) := by
  have hle : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hinv : Real.log (2 / 3 : ℝ) = - Real.log (3 / 2) := by
    have h : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  rw [hinv] at hle
  norm_num at hle ⊢
  linarith

private lemma inv_log_gap_lower {p q L : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hqL : q ≤ L) (hgap : (1 / 10 : ℝ) ≤ q - p) :
    (1 / 10 : ℝ) / L ^ 2 ≤ p⁻¹ - q⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hL : 0 < L := lt_of_lt_of_le hq hqL
  have hpqL : p * q ≤ L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hpq.trans hqL) hqL hq.le hL.le
  have hid : p⁻¹ - q⁻¹ = (q - p) / (p * q) := by
    field_simp [hp.ne', hq.ne']
  rw [hid, div_le_div_iff₀ (pow_pos hL 2) (mul_pos hp hq)]
  calc
    (1 / 10 : ℝ) * (p * q) ≤ (1 / 10 : ℝ) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hpqL (by norm_num)
    _ ≤ (q - p) * L ^ 2 := mul_le_mul_of_nonneg_right hgap (sq_nonneg L)

private lemma discrete_log_defect {x y : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    let F : ℕ → ℝ := fun n => ∑ k ∈ range n, (Real.log ((k : ℝ) + 2))⁻¹
    (1 / 10 : ℝ) * (y : ℝ) / (Real.log ((↑(x+y) : ℝ) + 2)) ^ 2 ≤
      F x + F y - F (x+y) := by
  intro F
  set L : ℝ := Real.log ((↑(x+y) : ℝ) + 2) with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    have : (0 : ℝ) ≤ (x + y : ℕ) := Nat.cast_nonneg _
    linarith
  have hxge2 : 2 ≤ x := le_trans hy hyx
  have hterm (k : ℕ) (hk : k ∈ range y) :
      (1 / 10 : ℝ) / L ^ 2 ≤
        (Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((↑(x+k) : ℝ) + 2))⁻¹ := by
    have hky : k < y := mem_range.mp hk
    set p : ℝ := Real.log ((k : ℝ) + 2) with hpdef
    set q : ℝ := Real.log ((↑(x+k) : ℝ) + 2) with hqdef
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hp : 0 < p := by
      rw [hpdef]
      apply Real.log_pos
      linarith
    have hpq : p ≤ q := by
      rw [hpdef, hqdef]
      apply Real.log_le_log
      · linarith
      · have : (k : ℝ) ≤ (x + k : ℕ) := by
          exact_mod_cast (show k ≤ x + k by omega)
        push_cast at this ⊢
        linarith
    have hqL : q ≤ L := by
      rw [hqdef, hLdef]
      apply Real.log_le_log
      · linarith
      · have : ((x + k : ℕ) : ℝ) ≤ ((x + y : ℕ) : ℝ) := by
          exact_mod_cast (show x + k ≤ x + y by omega)
        push_cast at this ⊢
        linarith
    have hratio : (3 / 2 : ℝ) ≤
        ((↑(x+k) : ℝ) + 2) / ((k : ℝ) + 2) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
      have hk_le : (k : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (le_trans (le_of_lt hky) hyx)
      have hx2r : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxge2
      push_cast
      nlinarith
    have hlograt : Real.log (3 / 2 : ℝ) ≤ q - p := by
      have hb0 : (0 : ℝ) < (↑(x+k) : ℝ) + 2 := by positivity
      have ha0 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) hratio
      rw [Real.log_div hb0.ne' ha0.ne'] at h
      rw [hqdef, hpdef]
      linarith
    have hgap : (1 / 10 : ℝ) ≤ q - p :=
      log_three_halves_ge_tenth.trans hlograt
    exact inv_log_gap_lower hp hpq hqL hgap
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  have hsplit : F (x+y) = F x + ∑ k ∈ range y, (Real.log ((↑(x+k) : ℝ) + 2))⁻¹ := by
    dsimp [F]
    rw [Finset.sum_range_add]
  rw [hsplit]
  have hEq : (y : ℝ) * ((1 / 10 : ℝ) / L ^ 2) = (1 / 10 : ℝ) * (y : ℝ) / L ^ 2 := by
    ring
  linarith

/- ### Auxiliary eventual inequalities -/

lemma eventually_log_add_two_pow_eight_le_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop,
      (Real.log ((x : ℝ) + 2)) ^ 8 ≤
        Real.exp (a * (Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ)) := by
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  have hu : Tendsto (fun x : ℕ => (Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hlog
  have hbound :=
    (isLittleO_rpow_exp_pos_mul_atTop (80 : ℝ) ha).bound (c := 1) (by norm_num)
  filter_upwards [hu.eventually hbound] with x hx
  change ‖((Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ)) ^ (80 : ℝ)‖ ≤
    1 * ‖Real.exp (a * (Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ))‖ at hx
  have hL : 0 ≤ Real.log ((x : ℝ) + 2) := by
    apply Real.log_nonneg
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    linarith
  have hpow : ((Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ)) ^ (80 : ℝ) =
      (Real.log ((x : ℝ) + 2)) ^ (8 : ℕ) := by
    rw [← Real.rpow_mul hL]
    norm_num
  rw [hpow, Real.norm_of_nonneg (pow_nonneg hL 8),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hx
  linarith

lemma eventually_mul_rpow_ten_le_div_four {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, a * t ^ (1 / 10 : ℝ) ≤ t / 4 := by
  have hlim : Tendsto (fun t : ℝ => t ^ (-(9 / 10 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hsmall : ∀ᶠ t : ℝ in atTop, a * t ^ (-(9 / 10 : ℝ)) ≤ 1 / 4 := by
    have hpos : (0 : ℝ) < 1 / 4 / a := by positivity
    have hlt := hlim.eventually (Iio_mem_nhds hpos)
    filter_upwards [hlt] with t ht
    have hmul := mul_lt_mul_of_pos_left ht ha
    have hsimp : a * (1 / 4 / a) = 1 / 4 := by field_simp [ha.ne']
    linarith
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with t ht htpos
  have hdiv : t ^ (1 / 10 : ℝ) / t = t ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_sub_one htpos.ne' (1 / 10 : ℝ)]
    norm_num
  have hkey : t ^ (1 / 10 : ℝ) = t * t ^ (-(9 / 10 : ℝ)) := by
    rw [← hdiv]
    field_simp [htpos.ne']
  calc a * t ^ (1 / 10 : ℝ) = t * (a * t ^ (-(9 / 10 : ℝ))) := by
        rw [hkey]; ring
    _ ≤ t * (1 / 4) := mul_le_mul_of_nonneg_left ht htpos.le
    _ = t / 4 := by ring

lemma eventually_add_two_log_le_two_log {x : ℕ} (hx : 2 ≤ x) :
    Real.log ((x : ℝ) + 2) ≤ 2 * Real.log (x : ℝ) := by
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hle : (x : ℝ) + 2 ≤ (x : ℝ) ^ 2 := by nlinarith
  calc Real.log ((x : ℝ) + 2) ≤ Real.log ((x : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (x : ℝ) := by
        rw [Real.log_pow]
        norm_num

lemma eventually_exp_rpow_div_pow_three_le_sqrt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop,
      Real.exp (a * (Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ)) /
          (Real.log ((x : ℝ) + 2)) ^ 3 ≤ Real.sqrt (x : ℝ) := by
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  have h3 : ∀ᶠ x : ℕ in atTop,
      a * (Real.log ((x : ℝ) + 2)) ^ (1 / 10 : ℝ) ≤
        Real.log ((x : ℝ) + 2) / 4 :=
    hlog.eventually (eventually_mul_rpow_ten_le_div_four ha)
  have hL1 : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ Real.log ((x : ℝ) + 2) :=
    hlog.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [h3, hL1, eventually_ge_atTop 2] with x h3x hL1x hx2
  set L : ℝ := Real.log ((x : ℝ) + 2) with hLdef
  have hxpos : (0 : ℝ) < x := by
    have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hlogx : L ≤ 2 * Real.log (x : ℝ) :=
    eventually_add_two_log_le_two_log hx2
  have hLpos : 0 < L := by linarith
  have hstep1 : Real.exp (a * L ^ (1 / 10 : ℝ)) ≤ Real.exp (L / 4) :=
    Real.exp_le_exp.mpr h3x
  have hstep2 : Real.exp (L / 4) ≤ Real.exp ((1 / 2 : ℝ) * Real.log (x : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (x : ℝ)) = Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  have hL3 : (1 : ℝ) ≤ L ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ zero_le_one hL1x 3
  have hnum_nonneg : 0 ≤ Real.exp (a * L ^ (1 / 10 : ℝ)) := (Real.exp_pos _).le
  have hdiv : Real.exp (a * L ^ (1 / 10 : ℝ)) / L ^ 3 ≤
      Real.exp (a * L ^ (1 / 10 : ℝ)) := by
    rw [div_le_iff₀ (by linarith : 0 < L ^ 3)]
    nlinarith
  calc Real.exp (a * L ^ (1 / 10 : ℝ)) / L ^ 3
      ≤ Real.exp (a * L ^ (1 / 10 : ℝ)) := hdiv
    _ ≤ Real.exp (L / 4) := hstep1
    _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (x : ℝ)) := hstep2
    _ = Real.sqrt (x : ℝ) := hsqrt

/- ### Long-window bridge -/

private lemma rpow_tenth_pow_ten {L : ℝ} (hL : 0 ≤ L) :
    (L ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = L := by
  rw [← Real.rpow_natCast (L ^ (1 / 10 : ℝ)) 10]
  rw [← Real.rpow_mul hL]
  norm_num

private lemma le_rpow_tenth_of_pow_ten_le {a b : ℝ} (ha : 0 ≤ a)
    (h : a ^ (10 : ℕ) ≤ b) : a ≤ b ^ (1 / 10 : ℝ) := by
  have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h3 : (a ^ (10 : ℕ) : ℝ) ^ (1 / 10 : ℝ) = a := by
    conv_lhs => rw [← Real.rpow_natCast a 10]
    rw [← Real.rpow_mul ha]
    norm_num
  rwa [h3] at h2

theorem bounded_window_exp {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {F : ℕ → ℝ} {x y : ℕ} (hx2 : 2 ≤ x) (hyx : y ≤ x)
    (hwindow : (x : ℝ) ≤ (y : ℝ) * (Real.exp ((c/2) * (Real.log ((x : ℝ)+2))^(1/10:ℝ)) / (Real.log ((x : ℝ)+2))^3))
    (hT : Real.exp ((c/2) * (Real.log ((x:ℝ)+2))^(1/10:ℝ)) / (Real.log ((x:ℝ)+2))^3 ≤ Real.sqrt (x:ℝ))
    (hlarge : max 1 (240 * C) ≤ Real.log ((x:ℝ)+2))
    (hgap : (1 / 10 : ℝ) * (y : ℝ) / (Real.log ((↑(x+y) : ℝ)+2))^2 ≤ F x + F y - F (x+y))
    (happrox : ∀ n : ℕ, y ≤ n → |(π n : ℝ) - F n| ≤ C * (n:ℝ) * Real.exp (-c * (Real.log ((n:ℝ)+2))^(1/10:ℝ)))
    : π (x+y) ≤ π x + π y := by
  let L (n : ℕ) := Real.log ((n : ℝ)+2)
  let c0 : ℝ := (1 / 10 : ℝ)
  have hc0 : 0 < c0 := by norm_num
  have hLpos (n : ℕ) : 0 < L n :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLmono : Monotone L := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Real.log_le_log (by positivity) (by linarith)
  change (x : ℝ) ≤ (y : ℝ) * (Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) at hwindow
  change Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3 ≤ Real.sqrt (x:ℝ) at hT
  change max 1 (240 * C) ≤ L x at hlarge
  change c0 * (y : ℝ) / (L (x+y))^2 ≤ F x + F y - F (x+y) at hgap
  have hLxpos : 0 < L x := hLpos x
  have hLx1 : 1 ≤ L x := (le_max_left _ _).trans hlarge
  have hTpos : 0 < Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3 :=
    div_pos (Real.exp_pos _) (pow_pos hLxpos 3)
  have hy0 : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have hx_nonneg : 0 ≤ (x : ℝ) := by
    have hprod : 0 ≤ (y : ℝ) * (Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) :=
      mul_nonneg hy0 hTpos.le
    linarith [hwindow]
  have hmul_sqrt : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) ≤
      (y : ℝ) * Real.sqrt (x : ℝ) := by
    rw [Real.mul_self_sqrt hx_nonneg]
    exact hwindow.trans (mul_le_mul_of_nonneg_left hT hy0)
  have hsqrt_le_y : Real.sqrt (x : ℝ) ≤ (y : ℝ) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (x : ℝ)) with hzero | hpos
    · rw [← hzero]
      exact hy0
    · exact (mul_le_mul_iff_left₀ hpos).mp hmul_sqrt
  have hxy2 : (x : ℝ) ≤ (y : ℝ)^2 := by
    calc
      (x : ℝ) = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
        (Real.mul_self_sqrt hx_nonneg).symm
      _ ≤ (y : ℝ) * (y : ℝ) :=
        mul_le_mul hsqrt_le_y hsqrt_le_y (Real.sqrt_nonneg _) hy0
      _ = (y : ℝ)^2 := by ring
  have hLx_le_2Ly : L x ≤ 2 * L y := by
    have hbase : (x : ℝ) + 2 ≤ ((y : ℝ) + 2)^2 := by nlinarith [hy0, hxy2]
    have h := Real.log_le_log (by positivity) hbase
    rw [Real.log_pow] at h
    simpa [L] using h
  have hLz_le : L (x+y) ≤ 2 * L x := by
    have hyxr : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
    have hbase : ((x+y : ℕ) : ℝ) + 2 ≤ ((x : ℝ) + 2)^2 := by
      push_cast
      nlinarith [hx_nonneg, hyxr, sq_nonneg (x : ℝ)]
    have h := Real.log_le_log (by positivity) hbase
    rw [Real.log_pow] at h
    simpa [L] using h
  have hden (n : ℕ) (hn : y ≤ n) : L x / 2 ≤ L n := by
    have hyn := hLmono hn
    linarith
  have hrpow_lower (n : ℕ) (hn : y ≤ n) :
      (L x)^(1/10:ℝ) / 2 ≤ (L n)^(1/10:ℝ) := by
    let a := (L x)^(1/10:ℝ) / 2
    have ha0 : 0 ≤ a := by
      dsimp [a]
      exact div_nonneg (Real.rpow_nonneg hLxpos.le _) (by norm_num)
    apply le_rpow_tenth_of_pow_ten_le ha0
    have ha10 : a ^ (10:ℕ) = L x / 1024 := by
      dsimp [a]
      rw [div_pow, rpow_tenth_pow_ten hLxpos.le]
      norm_num
    rw [ha10]
    have hdiv : L x / 1024 ≤ L x / 2 := by nlinarith [hLxpos]
    linarith [hdiv, hden n hn]
  let A : ℝ := (c/2) * (L x)^(1/10:ℝ)
  let E : ℝ := Real.exp A
  let E1 : ℝ := Real.exp (-A)
  have hEpos : 0 < E := Real.exp_pos _
  have hE1pos : 0 < E1 := Real.exp_pos _
  have hE_mul : E * E1 = 1 := by
    dsimp [E, E1]
    rw [← Real.exp_add]
    have hzero : A + -A = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hexp_le (n : ℕ) (hn : y ≤ n) :
      Real.exp (-c * (L n)^(1/10:ℝ)) ≤ E1 := by
    apply Real.exp_le_exp.mpr
    have hr := hrpow_lower n hn
    have hc_mul : c * ((L x)^(1/10:ℝ) / 2) ≤ c * (L n)^(1/10:ℝ) :=
      mul_le_mul_of_nonneg_left hr hc.le
    have hEq : c * ((L x)^(1/10:ℝ) / 2) = A := by
      dsimp [A]; ring
    rw [hEq] at hc_mul
    linarith
  have herr (n : ℕ) (hn : y ≤ n) (hnx : (n : ℝ) ≤ 2 * (x : ℝ)) :
      |(π n : ℝ) - F n| ≤ 2 * C * (x : ℝ) * E1 := by
    calc
      |(π n : ℝ) - F n| ≤ C * (n : ℝ) * Real.exp (-c * (L n)^(1/10:ℝ)) := by
        have h := happrox n hn
        simpa [L] using h
      _ ≤ C * (n : ℝ) * E1 := by
        have hCnonneg : 0 ≤ C * (n : ℝ) :=
          mul_nonneg hC.le (Nat.cast_nonneg n)
        exact mul_le_mul_of_nonneg_left (hexp_le n hn) hCnonneg
      _ ≤ C * (2 * (x : ℝ)) * E1 := by
        have hCn : C * (n : ℝ) ≤ C * (2 * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hnx hC.le
        exact mul_le_mul_of_nonneg_right hCn hE1pos.le
      _ = 2 * C * (x : ℝ) * E1 := by ring
  have hwindowE : (x : ℝ) ≤ (y : ℝ) * (E / (L x)^3) := by
    simpa [E, A] using hwindow
  have hwindow_mul : (x : ℝ) * (L x)^3 * E1 ≤ (y : ℝ) := by
    have hL3pos : 0 < (L x)^3 := pow_pos hLxpos 3
    have hmul := mul_le_mul_of_nonneg_right hwindowE (mul_pos hL3pos hE1pos).le
    have hrhs : (y : ℝ) * (E / (L x)^3) * ((L x)^3 * E1) = (y : ℝ) := by
      have hL3ne : ((L x)^3) ≠ 0 := ne_of_gt hL3pos
      calc
        (y : ℝ) * (E / (L x)^3) * ((L x)^3 * E1)
            = (y : ℝ) * ((E / (L x)^3) * (L x)^3) * E1 := by ring
        _ = (y : ℝ) * E * E1 := by rw [div_mul_cancel₀ E hL3ne]
        _ = (y : ℝ) * (E * E1) := by ring
        _ = (y : ℝ) := by rw [hE_mul, mul_one]
    rw [hrhs] at hmul
    calc
      (x : ℝ) * (L x)^3 * E1 = (x : ℝ) * ((L x)^3 * E1) := by ring
      _ ≤ (y : ℝ) := hmul
  have hgapLower : c0 * (y : ℝ) / (4 * (L x)^2) ≤ F x + F y - F (x+y) := by
    refine le_trans ?_ hgap
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos (hLpos (x+y)) 2)
    calc
      (L (x+y))^2 ≤ (2 * L x)^2 := pow_le_pow_left₀ (hLpos (x+y)).le hLz_le 2
      _ = 4 * (L x)^2 := by ring
  have hgapExp : c0 / 4 * (x : ℝ) * (L x) * E1 ≤ F x + F y - F (x+y) := by
    have hquot : (x : ℝ) * (L x) * E1 ≤ (y : ℝ) / (L x)^2 := by
      have hdiv := div_le_div_of_nonneg_right hwindow_mul (pow_pos hLxpos 2).le
      have hleft : (x : ℝ) * (L x)^3 * E1 / (L x)^2 = (x : ℝ) * (L x) * E1 := by
        field_simp [hLxpos.ne']
      rwa [hleft] at hdiv
    calc
      c0 / 4 * (x : ℝ) * (L x) * E1 = (c0 / 4) * ((x : ℝ) * (L x) * E1) := by ring
      _ ≤ (c0 / 4) * ((y : ℝ) / (L x)^2) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = c0 * (y : ℝ) / (4 * (L x)^2) := by
        field_simp [hLxpos.ne']
      _ ≤ F x + F y - F (x+y) := hgapLower
  have hxle2 : (x : ℝ) ≤ 2 * (x : ℝ) := by linarith [hx_nonneg]
  have hyxr : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hyle2 : (y : ℝ) ≤ 2 * (x : ℝ) := by linarith [hx_nonneg, hyxr]
  have hzle2 : ((x+y : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    push_cast
    linarith [hyxr]
  have hxerr := herr x hyx hxle2
  have hyerr := herr y le_rfl hyle2
  have hzerr := herr (x+y) (by omega) hzle2
  have hconst : 6 * C ≤ (c0 / 4) * L x := by
    have h240 : 240 * C ≤ L x := (le_max_right _ _).trans hlarge
    have hc04 : (c0 / 4 : ℝ) = 1 / 40 := by norm_num [c0]
    rw [hc04]
    nlinarith
  have herr_bound : 6 * C * (x : ℝ) * E1 ≤ F x + F y - F (x+y) := by
    calc
      6 * C * (x : ℝ) * E1 = 6 * C * ((x : ℝ) * E1) := by ring
      _ ≤ (c0 / 4 * L x) * ((x : ℝ) * E1) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg hx_nonneg hE1pos.le)
      _ = c0 / 4 * (x : ℝ) * L x * E1 := by ring
      _ ≤ F x + F y - F (x+y) := hgapExp
  have hreal : (π (x+y) : ℝ) ≤ (π x : ℝ) + (π y : ℝ) := by
    have hz := (abs_le.mp hzerr).2
    have hx := (abs_le.mp hxerr).1
    have hy := (abs_le.mp hyerr).1
    linarith [hz, hx, hy, herr_bound]
  exact_mod_cast hreal

/- ### Main reduction -/

theorem main : H1 → H2 → type_of% @Erdos855.erdos_855 := by
  intro approximation short
  obtain ⟨c, C, hc, hC, happrox_all⟩ := approximation
  obtain ⟨N, hN⟩ := short
  let c0 : ℝ := (1 / 10 : ℝ)
  have hc0 : 0 < c0 := by norm_num
  let F : ℕ → ℝ := fun n => ∑ k ∈ range n, (Real.log ((k : ℝ) + 2))⁻¹
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ x : ℕ in atTop,
      max 1 (240 * C) ≤ Real.log ((x : ℝ) + 2) := by
    have hlog : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp hshift
    exact hlog.eventually (eventually_ge_atTop _)
  have hT := eventually_exp_rpow_div_pow_three_le_sqrt (show 0 < c / 2 by positivity)
  have hL8 := eventually_log_add_two_pow_eight_le_exp (show 0 < c / 2 by positivity)
  have hall : ∀ᶠ x : ℕ in atTop,
      |(π x : ℝ) - F x| ≤
        C * (x : ℝ) * Real.exp (-c * (Real.log ((x : ℝ)+2))^(1/10:ℝ)) ∧
      (Real.log ((x : ℝ)+2))^8 ≤
        Real.exp ((c/2) * (Real.log ((x : ℝ)+2))^(1/10:ℝ)) ∧
      Real.exp ((c/2) * (Real.log ((x : ℝ)+2))^(1/10:ℝ)) /
          (Real.log ((x : ℝ)+2))^3 ≤ Real.sqrt (x : ℝ) ∧
      max 1 (240 * C) ≤ Real.log ((x : ℝ)+2) := by
    filter_upwards [happrox_all, hL8, hT, hlarge] with x hx1 hx2 hx3 hx4
    refine ⟨?_, hx2, hx3, hx4⟩
    simpa [F] using hx1
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  let B := max 2 (max M N)
  have hordered (x y : ℕ) (hy : B ≤ y) (hyx : y ≤ x) : π (x+y) ≤ π x + π y := by
    have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
    have hMy : M ≤ y :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hy)
    have hNy : N ≤ y :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hy)
    have hMx : M ≤ x := hMy.trans hyx
    have hxprops := hM x hMx
    let L (n : ℕ) := Real.log ((n : ℝ)+2)
    have hLx1 : 1 ≤ L x :=
      (le_max_left _ _).trans (by simpa [L] using hxprops.2.2.2)
    by_cases hw : (x : ℝ) ≤ (y : ℝ) *
        (Real.exp ((c/2) * (Real.log ((x : ℝ)+2))^(1/10:ℝ)) /
          (Real.log ((x : ℝ)+2))^3)
    · have h2x : 2 ≤ x := le_trans hy2 hyx
      refine bounded_window_exp (F := F) hc hC h2x hyx ?_ ?_ ?_ ?_ ?_
      · simpa [L] using hw
      · simpa [L] using hxprops.2.2.1
      · simpa [L] using hxprops.2.2.2
      · simpa [F, L] using discrete_log_defect (x := x) (y := y) hy2 hyx
      · intro n hn
        have hMn : M ≤ n := hMy.trans hn
        have h := (hM n hMn).1
        simpa [F] using h
    · have hless : (y : ℝ) *
          (Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) < (x : ℝ) := by
        apply lt_of_not_ge
        simpa [L] using hw
      have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hLx1
      have hEpos : 0 < Real.exp ((c/2) * (L x)^(1/10:ℝ)) := Real.exp_pos _
      have hL8x : (L x)^8 ≤ Real.exp ((c/2) * (L x)^(1/10:ℝ)) := by
        simpa [L] using hxprops.2.1
      have hmul1 : (y : ℝ) * Real.exp ((c/2) * (L x)^(1/10:ℝ)) <
          (x : ℝ) * (L x)^3 := by
        have h := mul_lt_mul_of_pos_right hless (pow_pos hLpos 3)
        have hEq : (y : ℝ) *
            (Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) * (L x)^3 =
            (y : ℝ) * Real.exp ((c/2) * (L x)^(1/10:ℝ)) := by
          have hL3ne : ((L x)^3) ≠ 0 := ne_of_gt (pow_pos hLpos 3)
          calc
            (y : ℝ) * (Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) * (L x)^3
                = (y : ℝ) * ((Real.exp ((c/2) * (L x)^(1/10:ℝ)) / (L x)^3) * (L x)^3) := by ring
            _ = (y : ℝ) * Real.exp ((c/2) * (L x)^(1/10:ℝ)) := by
              rw [div_mul_cancel₀ _ hL3ne]
        rwa [hEq] at h
      have hmul2 : (y : ℝ) * (L x)^5 <
          (x : ℝ) * ((L x)^8 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) := by
        have hpos2 : 0 < (L x)^5 / Real.exp ((c/2) * (L x)^(1/10:ℝ)) :=
          div_pos (pow_pos hLpos 5) hEpos
        have h := mul_lt_mul_of_pos_right hmul1 hpos2
        have hleft : (y : ℝ) * Real.exp ((c/2) * (L x)^(1/10:ℝ)) *
            ((L x)^5 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) =
            (y : ℝ) * (L x)^5 := by
          field_simp [hEpos.ne']
        have hright : (x : ℝ) * (L x)^3 *
            ((L x)^5 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) =
            (x : ℝ) * ((L x)^8 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) := by
          field_simp [hEpos.ne']
        rwa [hleft, hright] at h
      have hLE : ((L x)^8 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) ≤ 1 := by
        rw [div_le_one hEpos]
        exact hL8x
      have hxnonneg : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
      have hfinal : (y : ℝ) * (L x)^5 < (x : ℝ) := by
        calc
          (y : ℝ) * (L x)^5 <
              (x : ℝ) * ((L x)^8 / Real.exp ((c/2) * (L x)^(1/10:ℝ))) := hmul2
          _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left hLE hxnonneg
          _ = (x : ℝ) := mul_one _
      have hshort := hN x y hNy hyx (by simpa [L] using hfinal)
      exact hshort
  rw [prod_atTop_atTop_eq]
  refine eventually_atTop_prod_self.mpr ⟨B, fun x y hx hy => ?_⟩
  rcases le_total y x with hyx | hxy
  · exact hordered x y hy hyx
  · simpa [Nat.add_comm] using hordered y x hx hxy

end OMA.R_Erdos855_erdos_855_R4
