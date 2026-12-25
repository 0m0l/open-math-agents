import OMAStatements.S_mo_201815
import Mathlib

section
open Finset Real Function

theorem L_pos {N : ℕ} {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 :=
  let ⟨j, hj⟩ := ne_iff.1 hx
  sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩

theorem L_scale {N : ℕ} (u : (Fin N → ℝ) → ℝ) (c r : ℝ) (x₀ y : Fin N → ℝ) :
    ∑ i, deriv (deriv fun s => c * u (x₀ + r • update y i s)) (y i)
      = c * r ^ 2 * ∑ i, deriv (deriv fun s => u (update (x₀ + r • y) i s)) ((x₀ + r • y) i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  set g : ℝ → ℝ := fun t => u (update (x₀ + r • y) i t)
  have h1 : (fun s => c * u (x₀ + r • update y i s)) = fun s => c * g (x₀ i + r * s) :=
    funext fun s => by
      simp only [g]; congr 2; ext j; by_cases h : j = i <;> simp [h]
  have key : ∀ (h : ℝ → ℝ) (d : ℝ), deriv (fun s => d * h (x₀ i + r * s)) = fun s => d * r * deriv h (x₀ i + r * s) :=
    fun h d => funext fun s => by
      rw [deriv_const_mul_field, deriv_comp_mul_left r (fun z => h (x₀ i + z)), deriv_comp_const_add, smul_eq_mul,
        mul_assoc]
  rw [h1, key g c, key (deriv g) (c * r), show (x₀ + r • y) i = x₀ i + r * y i by simp]
  ring

theorem L_d2 {α K a Q : ℝ} (hK : 0 ≤ K) (h : a ^ 2 + K = Q) (hQ : 0 < Q) :
    deriv (deriv fun s => √(s ^ 2 + K) ^ (-α)) a
      = -α * (√Q ^ (-α) / Q) + a ^ 2 / Q * (α * (α + 2) * (√Q ^ (-α) / Q)) := by
  have hin : ∀ s : ℝ, HasDerivAt (fun s => s ^ 2 + K) (2 * s) s := fun s => by
    simpa using (hasDerivAt_pow 2 s).add_const K
  have e : (fun s => √(s ^ 2 + K) ^ (-α)) = fun s => (s ^ 2 + K) ^ (1 / 2 * -α) :=
    funext fun s => by rw [sqrt_eq_rpow, ← rpow_mul (by positivity)]
  subst h
  have hd : deriv (fun s => (s ^ 2 + K) ^ (1 / 2 * -α)) =ᶠ[nhds a]
      (fun s => 2 * s * (1 / 2 * -α)) * fun s => (s ^ 2 + K) ^ (1 / 2 * -α - 1) := by
    filter_upwards [(hin a).continuousAt.eventually (lt_mem_nhds hQ)] with s h
    exact ((hin s).rpow_const (Or.inl h.ne')).deriv
  rw [e, hd.deriv_eq,
    ((((hasDerivAt_id' a).const_mul 2).mul_const _).mul ((hin a).rpow_const (Or.inl hQ.ne'))).deriv]
  simp only [rpow_sub_one hQ.ne', sqrt_eq_rpow, ← rpow_mul hQ.le]
  ring

theorem L_radial {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (hx : x ≠ 0) :
    -∑ i, deriv (deriv fun s => √(∑ j, update x i s j ^ 2) ^ (-α)) (x i)
      = α * (N - 2 - α) * √(∑ j, x j ^ 2) ^ (-α) / ∑ j, x j ^ 2 := by
  have hQ := L_pos hx
  simp only [apply_update (fun _ (t : ℝ) => t ^ 2) x,
    fun i => sum_update_of_mem (mem_univ i) fun k => x k ^ 2,
    fun i => L_d2 (α := α) (by positivity)
      (sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) fun j => x j ^ 2).symm hQ,
    sum_add_distrib, ← sum_mul, ← sum_div, div_self hQ.ne', sum_const,
    card_fin, nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_201815.main := by
  intro N normSq lap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u x₀ y _ _ r v h
    rw [show lap v y = r ^ 2 * lap u (x₀ + r • y) by simpa only [one_mul] using L_scale u 1 r x₀ y,
      show v y = u (x₀ + r • y) from rfl, ← mul_neg, h]
    ring
  · intro x₀ y hx hy r
    have hX := L_pos hx
    have h4 : ∑ i, x₀ i ^ 2 = 4 * r ^ 2 := by simp only [r, normSq, div_pow, sq_sqrt hX.le]; ring
    simp only [normSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
    have l := sum_le_sum (s := .univ) fun i _ =>
      (by nlinarith [sq_nonneg (x₀ i + 2 * r * y i)] : x₀ i ^ 2 / 2 - r ^ 2 * y i ^ 2 ≤ (x₀ i + r * y i) ^ 2)
    have u := sum_le_sum (s := .univ) fun i _ =>
      (by nlinarith [sq_nonneg (x₀ i - 2 * r * y i)] : (x₀ i + r * y i) ^ 2 ≤ 3 / 2 * x₀ i ^ 2 + 3 * r ^ 2 * y i ^ 2)
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, h4] at l
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h4] at u
    have := mul_pos (by linarith : (0:ℝ) < r ^ 2) (sub_pos.2 hy)
    exact ⟨(lt_div_iff₀ (by linarith)).2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · intro p r u y hr _ w h
    rw [show lap w y = r ^ 2 * lap u (r • y) by simpa only [one_mul, zero_add] using L_scale u 1 r 0 y,
      show w y = u (r • y) from rfl, ← mul_neg, h,
      show normSq (r • y) = r ^ 2 * normSq y by simp only [normSq, mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow],
      ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  · intro p r u y hp hr hu _ w h
    rw [show lap w y = r ^ (2 / (p - 1)) * r ^ 2 * lap u (r • y) by
        simpa only [zero_add] using L_scale u (r ^ (2 / (p - 1))) r 0 y,
      show w y = r ^ (2 / (p - 1)) * u (r • y) from rfl, ← mul_neg, h,
      mul_rpow (rpow_nonneg hr.le _) hu, ← rpow_mul hr.le, ← rpow_two, ← rpow_add hr]
    have : p - 1 ≠ 0 := by linarith
    congr 2
    field_simp
    ring
  · exact fun α _ => ⟨L_radial α, by nlinarith [sq_nonneg (2 * α - N + 2)], by constructor <;> intro h <;> nlinarith⟩
  · intro p hN hp α C U
    have hN2 : (0:ℝ) < N - 2 := by linarith [show (3:ℝ) ≤ N by exact_mod_cast hN]
    rw [div_lt_iff₀ hN2] at hp
    have hp1 : 0 < p - 1 := by nlinarith
    have e : α * (p - 1) = 2 := div_mul_cancel₀ _ hp1.ne'
    have hk : 0 < α * (N - 2 - α) := mul_pos (div_pos two_pos hp1) (by nlinarith)
    have hC : 0 < C := rpow_pos_of_pos hk _
    refine ⟨hC, fun x hx => ?_⟩
    have hQ := L_pos hx
    have hs := sqrt_pos.2 hQ
    have hA := rpow_pos_of_pos hs (-α)
    refine ⟨mul_pos hC hA, ?_⟩
    have h1 : C ^ (p - 1) = α * (N - 2 - α) := by
      simp only [C]; rw [← rpow_mul hk.le, one_div_mul_cancel hp1.ne', rpow_one]
    simp only [lap, U, normSq, deriv_const_mul_field', ← mul_sum, neg_mul_eq_mul_neg, L_radial α x hx]
    rw [mul_rpow hC.le hA.le, ← rpow_mul hs.le, show -α * p = -α - 2 by linarith, rpow_sub hs,
      rpow_two, sq_sqrt hQ.le, show p = p - 1 + 1 by ring, rpow_add_one hC.ne', h1]
    ring
  · intro p hN hp α
    have hN2 : (0:ℝ) < N - 2 := by linarith [show (3:ℝ) ≤ N by exact_mod_cast hN]
    have : α * (p - 1) = 2 := div_mul_cancel₀ _ (sub_pos.2 hp).ne'
    rw [lt_div_iff₀ hN2, div_lt_iff₀ hN2]
    constructor <;> constructor <;> intro <;> nlinarith

end
