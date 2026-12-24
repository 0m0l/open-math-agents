import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the explicit-formula step (zero-free region of width c gives a
von Mangoldt sum bound) into the two truncated explicit formulas:
- H1: real primitive characters. With no zero in the box 1 - η < Re s, |Im s| ≤ T
  (2 ≤ T ≤ y), the twisted von Mangoldt sum up to y is at most
  A (y^(1-η) (log dy)^3 / η + y (log dy)^2 / T).
  Word for word the explicit-formula leaf of the real Siegel-Walfisz branch.
- H2: the same statement for non-real primitive characters (word for word the
  explicit-formula leaf of the non-real Siegel-Walfisz branch).
Conductor 2 has no primitive character. The proof takes u = sqrt (log X),
T = exp u, η = min (1/2) (c / log (Q (T + 2))) ≥ κ / u with κ = min (1/2) (c/3),
c₁ = κ / 160 and c₂ = κ / 80. Then log y ≥ u^2 / 40 and both error terms are at most
y u^7 exp (-κ u / 40) times a constant, which is below y / 2 · exp (-c₂ u).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Truncated explicit formula with a zero-free box, real primitive characters.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        (∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) →
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤
            A * (y ^ (1 - η) * (log ((d : ℝ) * y)) ^ 3 / η +
              y * (log ((d : ℝ) * y)) ^ 2 / T)

-- Truncated explicit formula with a zero-free box, non-real primitive characters.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        (∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) →
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤
            A * (y ^ (1 - η) * (log ((d : ℝ) * y)) ^ 3 / η +
              y * (log ((d : ℝ) * y)) ^ 2 / T)

lemma no_primitive_two (χ : DirichletCharacter ℂ 2) (h : χ.IsPrimitive) : False := by
  have h1 : χ = 1 := by
    ext a
    have : a = 1 := by
      rcases a with ⟨v, w, h1, h2⟩
      ext
      revert v w
      decide
    simp [this]
  subst h1
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
  omega

lemma sum_range_floor (f : ℕ → ℂ) (hf : f 0 = 0) (n : ℕ) :
    ∑ k ∈ range (⌊(n : ℝ)⌋₊ + 1), f k = ∑ k ∈ Icc 1 n, f k := by
  rw [Nat.floor_natCast, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hf,
    zero_add]
  rfl

lemma poly_exp_small7 (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ U : ℝ, ∀ u ≥ U, u ^ 7 * exp (-(κ * u)) ≤ ε := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
  have h2 : Tendsto (fun u : ℝ => (κ * u) ^ 7 * exp (-(κ * u))) atTop (𝓝 0) :=
    h.comp (tendsto_id.const_mul_atTop hκ)
  have hk : 0 < κ ^ 7 := by positivity
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε * κ ^ 7 by positivity))
  obtain ⟨U, hU⟩ := eventually_atTop.mp h3
  refine ⟨U, fun u hu => ?_⟩
  have h4 : (κ * u) ^ 7 * exp (-(κ * u)) < ε * κ ^ 7 := hU u hu
  have h5 : κ ^ 7 * (u ^ 7 * exp (-(κ * u))) < κ ^ 7 * ε := by
    rw [mul_pow] at h4
    linarith
  exact le_of_lt (lt_of_mul_lt_mul_left h5 hk.le)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A₁, hA₁0, hA₁⟩ ⟨A₂, hA₂0, hA₂⟩
  intro c hc
  set κ : ℝ := min (1 / 2) (c / 3) with hκdef
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ c / 3 := min_le_right _ _
  refine ⟨κ / 160, κ / 80, by positivity, by linarith, ?_⟩
  set A : ℝ := max A₁ A₂ with hAdef
  have hA0 : 0 < A := lt_of_lt_of_le hA₁0 (le_max_left _ _)
  set K : ℝ := A * (27 / κ + 9) with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨U, hU⟩ := poly_exp_small7 (κ / 80) (1 / (2 * K)) (by positivity) (by positivity)
  set M : ℝ := max U 100 with hMdef
  have hM : 100 ≤ M := le_max_right _ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (exp (M ^ 2))] with X hX
  intro d hNZ hd1 hdQ χ hprim hzf n hnlo hnhi
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (exp_pos _) hX
  have hlogX : M ^ 2 ≤ log X := by
    rw [← Real.log_exp (M ^ 2)]
    exact Real.log_le_log (exp_pos _) hX
  have hlog0 : 0 ≤ log (X : ℝ) := le_trans (sq_nonneg _) hlogX
  set u : ℝ := Real.sqrt (log (X : ℝ)) with hudef
  have hu2 : u ^ 2 = log X := Real.sq_sqrt hlog0
  have huM : M ≤ u := (Real.le_sqrt (by linarith) hlog0).mpr hlogX
  have hu100 : 100 ≤ u := le_trans hM huM
  have huU : U ≤ u := le_trans (le_max_left _ _) huM
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog2 : log (2 : ℝ) < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hlog3 : log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  -- bounds on y = n
  set y : ℝ := (n : ℝ) with hydef
  have hXr0 : 0 < (X : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hnlo
  have hlogy_lo : u ^ 2 / 40 ≤ log y := by
    have h1 : log ((X : ℝ) ^ (1 / 20 : ℝ) / 2) ≤ log y := Real.log_le_log (by positivity) hnlo
    rw [Real.log_div hXr0.ne' (by norm_num), Real.log_rpow hX0, ← hu2] at h1
    have h2 : 40 ≤ u ^ 2 := by nlinarith
    linarith
  have hlogy_hi : log y ≤ 2 * u ^ 2 := by
    have hy3 : y ≤ 3 * (X : ℝ) := by
      rw [hydef]; exact_mod_cast hnhi
    have h1 : log y ≤ log (3 * (X : ℝ)) := Real.log_le_log hy0 hy3
    rw [Real.log_mul (by norm_num) hX0.ne', ← hu2] at h1
    have h2 : 2 ≤ u ^ 2 := by nlinarith
    linarith
  have hu40 : 40 * u ≤ u ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
  set T : ℝ := exp u with hTdef
  have hT0 : 0 < T := exp_pos _
  have hTu : u + 1 ≤ T := Real.add_one_le_exp u
  have hT2 : 2 ≤ T := by linarith
  have hTy : T ≤ y := by
    have h1 : u ≤ log y := by linarith
    calc T = exp u := rfl
      _ ≤ exp (log y) := exp_le_exp.mpr h1
      _ = y := Real.exp_log hy0
  have hy2 : 2 ≤ y := le_trans hT2 hTy
  -- the conductor bound
  set Q : ℝ := exp (κ / 160 * u) with hQdef
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  have hc1u : κ / 160 * u ≤ u := by
    have : κ / 160 ≤ 1 := by linarith
    nlinarith
  have hlogd : log (d : ℝ) ≤ u := by
    have h1 : log (d : ℝ) ≤ log Q := Real.log_le_log hd0 hdQ
    rw [hQdef, Real.log_exp] at h1
    linarith
  have hlogT2 : log (T + 2) ≤ 1 + u := by
    have h1 : log (T + 2) ≤ log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne', hTdef, Real.log_exp] at h1
    linarith
  have hlogQT : log (Q * (T + 2)) ≤ 3 * u := by
    rw [Real.log_mul (by positivity) (by linarith), hQdef, Real.log_exp]
    linarith
  have hlogQT0 : 0 < log (Q * (T + 2)) := by
    apply Real.log_pos
    have := mul_le_mul hQ1 (show (4 : ℝ) ≤ T + 2 by linarith) (by norm_num) (by linarith)
    linarith
  -- the width η
  set η : ℝ := min (1 / 2) (c / log (Q * (T + 2))) with hηdef
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : η ≤ c / log (Q * (T + 2)) := min_le_right _ _
  have hκη : κ / u ≤ η := by
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hu0]; nlinarith
    · rw [div_le_div_iff₀ hu0 hlogQT0]
      nlinarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hκ hu0) hκη
  have hbox : ∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0 := by
    intro s hs hsT
    apply hzf s
    have hpos : 0 < log (Q * (|s.im| + 2)) := by
      apply Real.log_pos
      have := mul_le_mul hQ1 (show (2 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
        (by norm_num) (by linarith)
      linarith
    have hle : log (Q * (|s.im| + 2)) ≤ log (Q * (T + 2)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h1 : c / log (Q * (T + 2)) ≤ c / log (Q * (|s.im| + 2)) :=
      div_le_div_of_nonneg_left hc.le hpos hle
    linarith
  -- the explicit formula
  have hd2 : 2 < d := by
    rcases Nat.lt_or_ge 2 d with h | h
    · exact h
    · exfalso
      have hd : d = 2 := by omega
      subst hd
      exact no_primitive_two χ hprim
  set L : ℝ := log ((d : ℝ) * y) with hLdef
  set B : ℝ := y ^ (1 - η) * L ^ 3 / η + y * L ^ 2 / T with hBdef
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    have := mul_le_mul hd2r hy2 (by norm_num) hd0.le
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hmain : ‖∑ k ∈ range (⌊y⌋₊ + 1), χ (k : ZMod d) * (Λ k : ℂ)‖ ≤ A * B := by
    by_cases hreal : χ ^ 2 = 1
    · exact (hA₁ d hd2 χ hprim hreal y hy2 η hη0 hη1 T hT2 hTy hbox).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)
    · exact (hA₂ d hd2 χ hprim hreal y hy2 η hη0 hη1 T hT2 hTy hbox).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)
  rw [hydef, sum_range_floor _ (by simp) n] at hmain
  -- estimate the error terms
  have hL : L ≤ 3 * u ^ 2 := by
    rw [hLdef, Real.log_mul hd0.ne' hy0.ne']
    nlinarith
  set E : ℝ := exp (-(κ / 80 * u)) with hEdef
  have hE0 : 0 < E := exp_pos _
  have hEE : exp (-(κ * u / 40)) = E * E := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have hrp : y ^ (1 - η) ≤ y * (E * E) := by
    rw [Real.rpow_sub hy0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hy0.le,
      Real.rpow_def_of_pos hy0, ← hEE]
    apply mul_le_mul_of_nonneg_left _ hy0.le
    apply exp_le_exp.mpr
    have h1 : κ / u * (u ^ 2 / 40) ≤ η * log y :=
      mul_le_mul hκη hlogy_lo (by positivity) hη0.le
    have h2 : κ / u * (u ^ 2 / 40) = κ * u / 40 := by field_simp
    nlinarith
  have hL3 : L ^ 3 / η ≤ 27 * u ^ 7 / κ := by
    rw [div_le_div_iff₀ hη0 hκ]
    have h1 : L ^ 3 ≤ (3 * u ^ 2) ^ 3 := pow_le_pow_left₀ hL0 hL 3
    have h2 : κ ≤ η * u := by rw [div_le_iff₀ hu0] at hκη; linarith
    calc L ^ 3 * κ ≤ (3 * u ^ 2) ^ 3 * (η * u) :=
          mul_le_mul h1 h2 hκ.le (by positivity)
      _ = 27 * u ^ 7 * η := by ring
  have hTinv : 1 / T ≤ E * E := by
    rw [div_le_iff₀ hT0, ← hEE, hTdef, ← Real.exp_add]
    apply Real.one_le_exp
    have : κ / 40 ≤ 1 := by linarith
    nlinarith
  have hu47 : u ^ 4 ≤ u ^ 7 := pow_le_pow_right₀ hu1 (by norm_num)
  have hL2 : L ^ 2 ≤ 9 * u ^ 7 := by
    have h1 : L ^ 2 ≤ (3 * u ^ 2) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    nlinarith
  have hBb : B ≤ y * (E * E) * u ^ 7 * (27 / κ + 9) := by
    have t1 : y ^ (1 - η) * L ^ 3 / η ≤ y * (E * E) * (27 * u ^ 7 / κ) := by
      rw [mul_div_assoc]
      exact mul_le_mul hrp hL3 (by positivity) (by positivity)
    have t2 : y * L ^ 2 / T ≤ y * (E * E) * (9 * u ^ 7) := by
      have : y * L ^ 2 / T = y * L ^ 2 * (1 / T) := by ring
      rw [this]
      calc y * L ^ 2 * (1 / T) ≤ y * (9 * u ^ 7) * (E * E) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 hy0.le) hTinv (by positivity)
              (by positivity)
        _ = y * (E * E) * (9 * u ^ 7) := by ring
    have : y * (E * E) * u ^ 7 * (27 / κ + 9) =
        y * (E * E) * (27 * u ^ 7 / κ) + y * (E * E) * (9 * u ^ 7) := by ring
    rw [this]
    exact add_le_add t1 t2
  have hsmall : u ^ 7 * E ≤ 1 / (2 * K) := by
    have := hU u huU
    rw [hEdef]; exact this
  have hfin : A * B ≤ y / 2 * E := by
    calc A * B ≤ A * (y * (E * E) * u ^ 7 * (27 / κ + 9)) :=
          mul_le_mul_of_nonneg_left hBb hA0.le
      _ = y * E * K * (u ^ 7 * E) := by rw [hKdef]; ring
      _ ≤ y * E * K * (1 / (2 * K)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = y / 2 * E := by field_simp
  have hEc : exp (-(κ / 80) * Real.sqrt (log (X : ℝ))) = E := by
    rw [hEdef, ← hudef]; congr 1; ring
  rw [hEc]
  exact hmain.trans hfin

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
