import OMAStatements.S_mo_235667
import Mathlib

namespace OMA.W262e
open OMA.S_mo_235667

lemma int6 (a0 a1 a2 a3 a4 a5 : ℝ) (k : ℕ) :
    ∫ x in (0:ℝ)..1, (a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ k + a4 * x ^ (k + 1)
      + a5 * x ^ (2 * k)) =
      a0 + a1 / 2 + a2 / 3 + a3 / (k + 1) + a4 / (k + 2) + a5 / (2 * k + 1) := by
  have hc : ∀ (c : ℝ) (m : ℕ),
      IntervalIntegrable (fun x : ℝ => c * x ^ m) MeasureTheory.volume 0 1 := fun c m =>
    (by fun_prop : Continuous fun x : ℝ => c * x ^ m).intervalIntegrable _ _
  have hp : ∀ (c : ℝ) (m : ℕ), ∫ x in (0:ℝ)..1, c * x ^ m = c / (m + 1) := by
    intro c m
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  have h1 := hc a1 1
  simp only [pow_one] at h1
  have e1 := hp a1 1
  simp only [pow_one] at e1
  rw [intervalIntegral.integral_add
      ((((intervalIntegrable_const.add h1).add (hc a2 2)).add (hc a3 k)).add (hc a4 (k + 1)))
      (hc a5 (2 * k)),
    intervalIntegral.integral_add
      (((intervalIntegrable_const.add h1).add (hc a2 2)).add (hc a3 k)) (hc a4 (k + 1)),
    intervalIntegral.integral_add
      ((intervalIntegrable_const.add h1).add (hc a2 2)) (hc a3 k),
    intervalIntegral.integral_add (intervalIntegrable_const.add h1) (hc a2 2),
    intervalIntegral.integral_add intervalIntegrable_const h1,
    hp, hp, hp, hp, e1, intervalIntegral.integral_const]
  push_cast
  simp only [smul_eq_mul]
  ring

noncomputable def E (μ s : ℝ) : ℝ := Real.exp (μ * s ^ 2)
noncomputable def uu (μ : ℝ) (K : ℕ) (t x : ℝ) : ℝ := E μ t * ((x - 1 / 2) + t * x ^ (K + 1))
noncomputable def vv (μ : ℝ) (t x : ℝ) : ℝ := E μ t * (2 * x - 1)
noncomputable def Bc (K : ℕ) : ℝ := 2 / ((K:ℝ) + 3) - 1 / ((K:ℝ) + 2)
noncomputable def Cc (K : ℕ) : ℝ := 1 / (2 * (K:ℝ) + 3)
noncomputable def Cp (K : ℕ) : ℝ := ((K:ℝ) + 1) ^ 2 / (2 * (K:ℝ) + 1)

lemma L_u2 (μ : ℝ) (K : ℕ) (s : ℝ) : ∫ x in (0:ℝ)..1, (uu μ K s x) ^ 2 =
    E μ s ^ 2 * (1 / 12 + Bc K * s + Cc K * s ^ 2) := by
  have h : ∀ x : ℝ, (uu μ K s x) ^ 2 = E μ s ^ 2 / 4 + (-(E μ s ^ 2)) * x + E μ s ^ 2 * x ^ 2
      + (-(E μ s ^ 2 * s)) * x ^ (K + 1) + (2 * E μ s ^ 2 * s) * x ^ (K + 1 + 1)
      + (E μ s ^ 2 * s ^ 2) * x ^ (2 * (K + 1)) := by
    intro x; unfold uu; ring
  simp only [h]
  rw [int6]
  unfold Bc Cc
  have h2 : (K:ℝ) + 2 ≠ 0 := by positivity
  have h3 : (K:ℝ) + 3 ≠ 0 := by positivity
  have h4 : 2 * (K:ℝ) + 3 ≠ 0 := by positivity
  have h5 : (K:ℝ) + 1 + 1 ≠ 0 := by positivity
  have h6 : (K:ℝ) + 1 + 2 ≠ 0 := by positivity
  have h7 : 2 * ((K:ℝ) + 1) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma d_u (μ : ℝ) (K : ℕ) (s x : ℝ) :
    deriv (uu μ K s) x = E μ s * (1 + s * (((K:ℝ) + 1) * x ^ K)) := by
  have h : HasDerivAt (fun x : ℝ => E μ s * ((x - 1 / 2) + s * x ^ (K + 1)))
      (E μ s * (1 + s * (((K + 1 : ℕ) : ℝ) * x ^ (K + 1 - 1)))) x :=
    (((hasDerivAt_id' x).sub_const (1 / 2)).add ((hasDerivAt_pow (K + 1) x).const_mul s)).const_mul
      (E μ s)
  have h' : deriv (uu μ K s) x = _ := h.deriv
  rw [h']; push_cast; simp

lemma L_ux2 (μ : ℝ) (K : ℕ) (s : ℝ) : ∫ x in (0:ℝ)..1, (deriv (uu μ K s) x) ^ 2 =
    E μ s ^ 2 * (1 + 2 * s + Cp K * s ^ 2) := by
  have h : ∀ x : ℝ, (deriv (uu μ K s) x) ^ 2 = E μ s ^ 2 + 0 * x + 0 * x ^ 2
      + (2 * E μ s ^ 2 * s * ((K:ℝ) + 1)) * x ^ K + 0 * x ^ (K + 1)
      + (E μ s ^ 2 * s ^ 2 * ((K:ℝ) + 1) ^ 2) * x ^ (2 * K) := by
    intro x; rw [d_u]; ring
  simp only [h]
  rw [int6]
  unfold Cp
  have h1 : (K:ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (K:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma L_uv (μ : ℝ) (K : ℕ) (s : ℝ) : ∫ x in (0:ℝ)..1, uu μ K s x * vv μ s x =
    E μ s ^ 2 * (1 / 6 + Bc K * s) := by
  have h : ∀ x : ℝ, uu μ K s x * vv μ s x = E μ s ^ 2 / 2 + (-(2 * E μ s ^ 2)) * x
      + (2 * E μ s ^ 2) * x ^ 2
      + (-(E μ s ^ 2 * s)) * x ^ (K + 1) + (2 * E μ s ^ 2 * s) * x ^ (K + 1 + 1)
      + 0 * x ^ (2 * (K + 1)) := by
    intro x; unfold uu vv; ring
  simp only [h]
  rw [int6]
  unfold Bc
  have h2 : (K:ℝ) + 2 ≠ 0 := by positivity
  have h3 : (K:ℝ) + 3 ≠ 0 := by positivity
  have h5 : (K:ℝ) + 1 + 1 ≠ 0 := by positivity
  have h6 : (K:ℝ) + 1 + 2 ≠ 0 := by positivity
  have h7 : 2 * ((K:ℝ) + 1) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma L_v2 (μ : ℝ) (s : ℝ) : ∫ x in (0:ℝ)..1, (vv μ s x) ^ 2 =
    E μ s ^ 2 * (1 / 3 + 0 * s + 0 * s ^ 2) := by
  have h : ∀ x : ℝ, (vv μ s x) ^ 2 = E μ s ^ 2 + (-(4 * E μ s ^ 2)) * x
      + (4 * E μ s ^ 2) * x ^ 2 + 0 * x ^ 0 + 0 * x ^ (0 + 1) + 0 * x ^ (2 * 0) := by
    intro x; unfold vv; ring
  simp only [h]
  rw [int6]
  push_cast
  ring

lemma L_v (μ : ℝ) (s : ℝ) : ∫ x in (0:ℝ)..1, vv μ s x = 0 := by
  have h : ∀ x : ℝ, vv μ s x = (-(E μ s)) + (2 * E μ s) * x
      + 0 * x ^ 2 + 0 * x ^ 0 + 0 * x ^ (0 + 1) + 0 * x ^ (2 * 0) := by
    intro x; unfold vv; ring
  simp only [h]
  rw [int6]
  push_cast
  ring

lemma d_v (μ : ℝ) (s x : ℝ) : deriv (vv μ s) x = E μ s * 2 := by
  have h : HasDerivAt (fun x : ℝ => E μ s * (2 * x - 1)) (E μ s * (2 * 1)) x :=
    (((hasDerivAt_id' x).const_mul 2).sub_const 1).const_mul (E μ s)
  have h' : deriv (vv μ s) x = _ := h.deriv
  rw [h']; ring

lemma L_vx2 (μ : ℝ) (s : ℝ) : ∫ x in (0:ℝ)..1, (deriv (vv μ s) x) ^ 2 = E μ s ^ 2 * 4 := by
  simp only [d_v]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma hdE (μ t : ℝ) : HasDerivAt (E μ) (E μ t * (μ * (2 * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => μ * s ^ 2) (μ * (2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_mul μ
    simpa using this
  exact h1.exp

lemma hdW (μ c0 c1 c2 t : ℝ) :
    HasDerivAt (fun s : ℝ => E μ s ^ 2 * (c0 + c1 * s + c2 * s ^ 2))
      (E μ t ^ 2 * (4 * μ * t * (c0 + c1 * t + c2 * t ^ 2) + c1 + 2 * c2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => E μ s ^ 2) (2 * E μ t * (E μ t * (μ * (2 * t)))) t := by
    have := (hdE μ t).pow 2
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => E μ s ^ 2) this ?_
    norm_num
  have h2 : HasDerivAt (fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) (c1 + c2 * (2 * t)) t := by
    have := (((hasDerivAt_id' t).const_mul c1).const_add c0).add
      ((hasDerivAt_pow 2 t).const_mul c2)
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => c0 + c1 * s + c2 * s ^ 2) this ?_
    norm_num
  refine (h1.mul h2).congr_deriv ?_
  ring

lemma Bc_bd (K : ℕ) : 0 ≤ Bc K ∧ Bc K ≤ 1 := by
  unfold Bc
  have h2 : (0:ℝ) < (K:ℝ) + 2 := by positivity
  have h3 : (0:ℝ) < (K:ℝ) + 3 := by positivity
  have e : 2 / ((K:ℝ) + 3) - 1 / ((K:ℝ) + 2) = ((K:ℝ) + 1) / (((K:ℝ) + 3) * ((K:ℝ) + 2)) := by
    field_simp; ring
  rw [e]
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]

lemma Cc_bd (K : ℕ) (hK : 11 ≤ K) : 0 ≤ Cc K ∧ Cc K ≤ 1 / 24 := by
  unfold Cc
  have hK' : (11:ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma Cp_bd (μ : ℝ) (K : ℕ) (hK2 : 2 * μ ^ 2 ≤ (K:ℝ) + 1) : μ ^ 2 ≤ Cp K := by
  unfold Cp
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg μ]

lemma E_pos (μ t : ℝ) : 0 < E μ t := Real.exp_pos _

lemma E_sq_ge (μ t : ℝ) (hμ : 0 ≤ μ) : 1 + 2 * μ * t ^ 2 ≤ E μ t ^ 2 := by
  have h1 : μ * t ^ 2 + 1 ≤ E μ t := Real.add_one_le_exp _
  have h0 : 0 ≤ μ * t ^ 2 := by positivity
  nlinarith

lemma sat (μ : ℝ) (hμ : 0 ≤ μ) (K n : ℕ) (hK : 11 ≤ K) (hK2 : 2 * μ ^ 2 ≤ (K:ℝ) + 1)
    (hn : 120 * μ + 1200 + 384 * Cp K ≤ (n:ℝ)) :
    SatisfiesEnergySystem 1 16 1 n (fun x => x - 1 / 2) (fun x => 2 * x - 1) (uu μ K) (vv μ) := by
  obtain ⟨hB0, hB1⟩ := Bc_bd K
  obtain ⟨hC0, hC1⟩ := Cc_bd K hK
  have hCp := Cp_bd μ K hK2
  have hCp0 : 0 ≤ Cp K := le_trans (sq_nonneg μ) hCp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => Real.exp (μ * p.1 ^ 2) *
      ((p.2 - 1 / 2) + p.1 * p.2 ^ (K + 1)))
    fun_prop
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => Real.exp (μ * p.1 ^ 2) * (2 * p.2 - 1))
    fun_prop
  · intro x _
    simp [uu, vv, E]
  · intro t _
    rw [L_v, L_v]
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    simp only [L_u2, L_ux2, L_uv]
    rw [(hdW μ (1 / 12) (Bc K) (Cc K) t).deriv]
    have he : 0 ≤ E μ t ^ 2 := sq_nonneg _
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
    have hBt : Bc K * t ≤ 1 := by nlinarith
    have hBt0 : 0 ≤ Bc K * t := mul_nonneg hB0 ht0
    have hCt2 : Cc K * t ^ 2 ≤ 1 / 24 := by nlinarith
    have hCt20 : 0 ≤ Cc K * t ^ 2 := mul_nonneg hC0 ht20
    have hCt : Cc K * t ≤ 1 / 24 := by nlinarith
    have hP0 : 0 ≤ 1 / 12 + Bc K * t + Cc K * t ^ 2 := by linarith
    have hP1 : 1 / 12 + Bc K * t + Cc K * t ^ 2 ≤ 9 / 8 := by linarith
    have htP : t * (1 / 12 + Bc K * t + Cc K * t ^ 2) ≤ 9 / 8 := by nlinarith
    have htP0 : 0 ≤ t * (1 / 12 + Bc K * t + Cc K * t ^ 2) := mul_nonneg ht0 hP0
    have h4 : 4 * μ * t * (1 / 12 + Bc K * t + Cc K * t ^ 2) ≤ 4 * μ * (9 / 8) := by
      have := mul_le_mul_of_nonneg_left htP (by positivity : (0:ℝ) ≤ 4 * μ)
      linarith
    have hCpt : Cp K * t ^ 2 ≤ Cp K := by nlinarith
    have hnC : (n:ℝ) * (Cc K * t ^ 2) ≤ (n:ℝ) * (1 / 24) :=
      mul_le_mul_of_nonneg_left hCt2 hn0
    have key : 4 * μ * t * (1 / 12 + Bc K * t + Cc K * t ^ 2) + Bc K + 2 * Cc K * t
        + 16 * (1 + 2 * t + Cp K * t ^ 2) + (n:ℝ) * (1 / 12 + Bc K * t + Cc K * t ^ 2)
        ≤ (n:ℝ) * (1 / 6 + Bc K * t) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left key he
    nlinarith
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    simp only [L_v2, L_vx2, L_ux2]
    rw [(hdW μ (1 / 3) 0 0 t).deriv]
    have he : 0 ≤ E μ t ^ 2 := sq_nonneg _
    have hCpt : μ ^ 2 * t ^ 2 ≤ Cp K * t ^ 2 := mul_le_mul_of_nonneg_right hCp (sq_nonneg t)
    have key : 4 * μ * t * (1 / 3 + 0 * t + 0 * t ^ 2) + 0 + 2 * 0 * t + 1 * 4
        ≤ 16 / 2 * (1 + 2 * t + Cp K * t ^ 2) := by
      nlinarith [sq_nonneg (μ * t - 1 / 12)]
    have := mul_le_mul_of_nonneg_left key he
    nlinarith

lemma E_cont (μ : ℝ) : Continuous (E μ) := by
  unfold E; fun_prop

lemma low_int (μ : ℝ) : ∫ t in (0:ℝ)..1, (1 / 12 + 0 * t + (μ / 6) * t ^ 2 + 0 * t ^ 0
    + 0 * t ^ (0 + 1) + 0 * t ^ (2 * 0)) = 1 / 12 + μ / 18 := by
  rw [int6]; push_cast; ring

lemma big_u (μ : ℝ) (hμ : 0 ≤ μ) (K : ℕ) :
    1 / 12 + μ / 18 ≤ ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (uu μ K t x) ^ 2 := by
  obtain ⟨hB0, hB1⟩ := Bc_bd K
  have hC0 : 0 ≤ Cc K := by unfold Cc; positivity
  simp only [L_u2]
  rw [← low_int μ]
  have hE := E_cont μ
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun t : ℝ => 1 / 12 + 0 * t + (μ / 6) * t ^ 2 + 0 * t ^ 0
      + 0 * t ^ (0 + 1) + 0 * t ^ (2 * 0)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ =>
      E μ t ^ 2 * (1 / 12 + Bc K * t + Cc K * t ^ 2)).intervalIntegrable _ _)
  intro t ht
  have h1 := E_sq_ge μ t hμ
  have h2 : (1:ℝ) / 12 ≤ 1 / 12 + Bc K * t + Cc K * t ^ 2 := by
    have := mul_nonneg hB0 ht.1
    have := mul_nonneg hC0 (sq_nonneg t)
    linarith
  have h3 : 0 ≤ 1 + 2 * μ * t ^ 2 := by positivity
  have := mul_le_mul h1 h2 (by norm_num) (sq_nonneg (E μ t))
  nlinarith

lemma big_v (μ : ℝ) (hμ : 0 ≤ μ) :
    1 / 12 + μ / 18 ≤ ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..1, (vv μ t x) ^ 2 := by
  simp only [L_v2]
  rw [← low_int μ]
  have hE := E_cont μ
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun t : ℝ => 1 / 12 + 0 * t + (μ / 6) * t ^ 2 + 0 * t ^ 0
      + 0 * t ^ (0 + 1) + 0 * t ^ (2 * 0)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ =>
      E μ t ^ 2 * (1 / 3 + 0 * t + 0 * t ^ 2)).intervalIntegrable _ _)
  intro t ht
  have h1 := E_sq_ge μ t hμ
  have h3 : 0 ≤ μ * t ^ 2 := by positivity
  nlinarith

end OMA.W262e

open OMA.W262e in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235667.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 1 16 1 one_pos (by norm_num) one_pos (fun x => x - 1 / 2)
    (fun x => 2 * x - 1) (by fun_prop) (by fun_prop)
  have hμ : (0:ℝ) ≤ 18 * |M| + 18 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (18 * |M| + 18) ^ 2 + 11)
  obtain ⟨n, hn⟩ := exists_nat_ge (120 * (18 * |M| + 18) + 1200 + 384 * Cp K)
  have hK11 : 11 ≤ K := by
    have : (11:ℝ) ≤ K := by nlinarith [sq_nonneg (18 * |M| + 18)]
    exact_mod_cast this
  have hs := hM n (uu (18 * |M| + 18) K) (vv (18 * |M| + 18))
    (sat _ hμ K n hK11 (by linarith) hn)
  have hu := big_u (18 * |M| + 18) hμ K
  have hv := big_v (18 * |M| + 18) hμ
  have hM' := le_abs_self M
  rcases hs with h1 | h1 <;> linarith
