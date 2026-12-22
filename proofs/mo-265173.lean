import OMAStatements.S_mo_265173
import Mathlib

namespace OMA.P_mo_265173

open Filter Topology OMA.S_mo_265173

/-- the base (1/e)^e -/
noncomputable abbrev A : ℝ := (1 / Real.exp 1) ^ Real.exp 1

lemma A_eq : A = Real.exp (-Real.exp 1) := by
  unfold A
  rw [one_div, ← Real.exp_neg, ← Real.exp_mul]
  congr 1
  ring

lemma f_eq (y : ℝ) : A ^ y = Real.exp (-Real.exp 1 * y) := by
  rw [A_eq, ← Real.exp_mul]

/-- the orbit 1, a, a^a, ... (shifted), W k = ultra a (k+1) -/
noncomputable def W (k : ℕ) : ℝ := (fun y : ℝ => A ^ y)^[k + 2] 0

/-- e (W k - 1/e) -/
noncomputable def T (k : ℕ) : ℝ := Real.exp 1 * W k - 1

lemma W_succ (k : ℕ) : W (k + 1) = A ^ (W k) := by
  show (fun y : ℝ => A ^ y)^[(k + 2) + 1] 0 = _
  rw [Function.iterate_succ_apply']
  rfl

lemma T_succ (k : ℕ) : T (k + 1) = Real.exp (-T k) - 1 := by
  unfold T
  rw [W_succ, f_eq]
  have : Real.exp 1 * Real.exp (-Real.exp 1 * W k) = Real.exp (-(Real.exp 1 * W k - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [this]

lemma one_lt_e : (1 : ℝ) < Real.exp 1 := by
  have h3 : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  rwa [Real.exp_zero] at h3

lemma W_zero : W 0 = A := by
  show A ^ (A ^ (0 : ℝ)) = A
  rw [Real.rpow_zero, Real.rpow_one]

lemma T_zero_neg : T 0 < 0 := by
  unfold T
  rw [W_zero, A_eq, ← Real.exp_add]
  have h1 : (1 : ℝ) < Real.exp 1 := one_lt_e
  have h2 : Real.exp (1 + -Real.exp 1) < 1 := by
    have h3 : Real.exp (1 + -Real.exp 1) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at h3
  linarith

lemma inv_e_pos : (0 : ℝ) < 1 / Real.exp 1 := by positivity

lemma inv_e_lt_one : (1 : ℝ) / Real.exp 1 < 1 := by
  have h1 : (1 : ℝ) < Real.exp 1 := one_lt_e
  rw [div_lt_one (by positivity)]
  exact h1

lemma fix : (fun y : ℝ => A ^ y) (1 / Real.exp 1) = 1 / Real.exp 1 := by
  show A ^ (1 / Real.exp 1) = 1 / Real.exp 1
  rw [f_eq]
  have : -Real.exp 1 * (1 / Real.exp 1) = -1 := by
    field_simp
  rw [this, Real.exp_neg, one_div]

lemma ultra_int (k : ℕ) : ultra A ((k : ℝ) + 1) = W k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold ultra
  rw [if_neg (by linarith), if_neg (by linarith)]
  have e : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Nat.floor_natCast, sub_self]
  rfl

lemma ultra_shift (k : ℕ) : ultra A ((k : ℝ) + 1 + (1 / Real.exp 1 - 1)) = 1 / Real.exp 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp := inv_e_pos
  have hl := inv_e_lt_one
  unfold ultra
  rw [if_neg (by linarith), if_neg (by linarith)]
  have hfl : ⌊(k : ℝ) + 1 + (1 / Real.exp 1 - 1)⌋₊ = k := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith
  rw [hfl]
  have e : (k : ℝ) + 1 + (1 / Real.exp 1 - 1) - (k : ℝ) = 1 / Real.exp 1 := by ring
  rw [e]
  exact Function.iterate_fixed fix (k + 1)

lemma term_eq (k : ℕ) :
    ultra A ((k : ℝ) + 1) - ultra A ((k : ℝ) + 1 + (1 / Real.exp 1 - 1)) = T k / Real.exp 1 := by
  rw [ultra_int, ultra_shift]
  unfold T
  have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  field_simp

lemma key (t : ℝ) : Real.exp (-t / 2) * |t| ≤ |Real.exp (-t) - 1| := by
  have hs : |t / 2| ≤ |Real.sinh (t / 2)| := by
    rcases le_or_gt 0 t with ht | ht
    · have h1 : t / 2 ≤ Real.sinh (t / 2) := Real.self_le_sinh_iff.mpr (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact h1
    · have h1 : -(t / 2) ≤ Real.sinh (-(t / 2)) := Real.self_le_sinh_iff.mpr (by linarith)
      rw [Real.sinh_neg] at h1
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
      exact h1
  have hid : Real.exp (-t) - 1 = Real.exp (-t / 2) * (-(2 * Real.sinh (t / 2))) := by
    rw [Real.sinh_eq]
    have e1 : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : (1 : ℝ) = Real.exp (-t / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]
      have : -t / 2 + t / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    have e3 : -(t / 2) = -t / 2 := by ring
    rw [e3]
    linear_combination e1 - e2
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_mul, abs_two]
  have ht : |t| = 2 * |t / 2| := by
    rw [abs_div, abs_two]
    ring
  rw [ht]
  have := Real.exp_pos (-t / 2)
  nlinarith

lemma main_ineq (N : ℕ) :
    |T 0| * Real.exp (-(∑ k ∈ Finset.range N, T k) / 2) ≤ |T N| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, T_succ]
    have e : -(∑ k ∈ Finset.range N, T k + T N) / 2
        = -(∑ k ∈ Finset.range N, T k) / 2 + -T N / 2 := by ring
    rw [e, Real.exp_add]
    have h1 := key (T N)
    have h2 : 0 < Real.exp (-T N / 2) := Real.exp_pos _
    calc |T 0| * (Real.exp (-(∑ k ∈ Finset.range N, T k) / 2) * Real.exp (-T N / 2))
        = Real.exp (-T N / 2) * (|T 0| * Real.exp (-(∑ k ∈ Finset.range N, T k) / 2)) := by ring
      _ ≤ Real.exp (-T N / 2) * |T N| := mul_le_mul_of_nonneg_left ih h2.le
      _ ≤ _ := h1

end OMA.P_mo_265173

open Filter Topology OMA.S_mo_265173 OMA.P_mo_265173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265173.main) := by
  intro h
  have hx : (-2 : ℝ) < 1 / Real.exp 1 - 1 := by
    have := inv_e_pos
    linarith
  obtain ⟨L, hL⟩ := h (1 / Real.exp 1 - 1) hx
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hP : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, T k / Real.exp 1) atTop (𝓝 L) := by
    refine hL.congr (fun N => Finset.sum_congr rfl (fun k _ => ?_))
    exact term_eq k
  have hS : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, T k) atTop (𝓝 (Real.exp 1 * L)) := by
    have h1 := hP.const_mul (Real.exp 1)
    refine h1.congr (fun N => ?_)
    rw [← Finset.sum_div]
    field_simp
  have hS1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), T k) atTop
      (𝓝 (Real.exp 1 * L)) := (tendsto_add_atTop_iff_nat 1).mpr hS
  have hT : Tendsto (fun N : ℕ => |T N|) atTop (𝓝 |Real.exp 1 * L - Real.exp 1 * L|) := by
    have h1 := (hS1.sub hS).abs
    refine h1.congr (fun N => ?_)
    rw [Finset.sum_range_succ]
    congr 1
    ring
  have hE : Tendsto (fun N : ℕ => |T 0| * Real.exp (-(∑ k ∈ Finset.range N, T k) / 2)) atTop
      (𝓝 (|T 0| * Real.exp (-(Real.exp 1 * L) / 2))) := by
    have hc : Continuous (fun s : ℝ => |T 0| * Real.exp (-s / 2)) := by fun_prop
    exact (hc.tendsto _).comp hS
  have hle := le_of_tendsto_of_tendsto' hE hT main_ineq
  rw [sub_self, abs_zero] at hle
  have hpos : 0 < |T 0| * Real.exp (-(Real.exp 1 * L) / 2) :=
    mul_pos (abs_pos.mpr T_zero_neg.ne) (Real.exp_pos _)
  linarith
