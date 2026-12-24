import OMAStatements.S_mo_337656
import Mathlib

namespace OMA_H_S

noncomputable def F (v : Fin 2 → ℝ) : ℝ := (v 0 ^ 4 + v 1 ^ 4) ^ (1 / 4 : ℝ)

lemma s0 (v : Fin 2 → ℝ) : 0 ≤ v 0 ^ 4 + v 1 ^ 4 := by positivity

lemma F_nn (v : Fin 2 → ℝ) : 0 ≤ F v := Real.rpow_nonneg (s0 v) _

lemma F4 (v : Fin 2 → ℝ) : F v ^ 4 = v 0 ^ 4 + v 1 ^ 4 := by
  unfold F
  rw [← Real.rpow_natCast, ← Real.rpow_mul (s0 v)]
  norm_num

lemma le4 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b :=
  le_of_pow_le_pow_left₀ (by norm_num) hb h

lemma eq4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 = b ^ 4) : a = b :=
  (pow_left_inj₀ ha hb (by norm_num)).1 h

lemma F_smul (t : ℝ) (v : Fin 2 → ℝ) : F (t • v) = |t| * F v := by
  apply eq4 (F_nn _) (mul_nonneg (abs_nonneg _) (F_nn _))
  rw [mul_pow, F4, F4, Even.pow_abs (by decide : Even 4)]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma F_pos (v : Fin 2 → ℝ) : 0 < F v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    have := F4 v
    subst hv
    simp at this
    rw [this] at h; exact lt_irrefl _ h
  · intro hv
    refine lt_of_le_of_ne (F_nn v) (fun h => hv ?_)
    have := F4 v
    rw [← h] at this
    have a : 0 ≤ v 0 ^ 4 := by positivity
    have b : 0 ≤ v 1 ^ 4 := by positivity
    have c : v 0 ^ 4 = 0 := by nlinarith
    have d : v 1 ^ 4 = 0 := by nlinarith
    funext i
    fin_cases i
    · exact pow_eq_zero_iff (by norm_num : 4 ≠ 0) |>.1 c
    · exact pow_eq_zero_iff (by norm_num : 4 ≠ 0) |>.1 d

lemma F_tri (u v : Fin 2 → ℝ) : F (u + v) ≤ F u + F v := by
  have h := Real.Lp_add_le (Finset.univ : Finset (Fin 2)) u v (p := 4) (by norm_num)
  have e : ∀ x : ℝ, |x| ^ (4:ℝ) = x ^ 4 := fun x => by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide : Even 4)]
  simp only [Fin.sum_univ_two, e] at h
  simpa [F] using h

lemma F_strict (u v : Fin 2 → ℝ) (hu : F u = 1) (hv : F v = 1) (ne : u ≠ v) :
    F ((1 / 2 : ℝ) • (u + v)) < 1 := by
  have a := F4 u
  have b := F4 v
  rw [hu] at a
  rw [hv] at b
  have c := F4 ((1 / 2 : ℝ) • (u + v))
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at c
  have key : ∀ x y : ℝ, ((1/2)*(x+y))^4 = (x^4+y^4)/2 - (x-y)^2*(7*x^2+10*x*y+7*y^2)/16 := by
    intro x y; ring
  have q : ∀ x y : ℝ, x ≠ y → 0 < (x-y)^2*(7*x^2+10*x*y+7*y^2) := by
    intro x y h
    have h1 : 0 < (x-y)^2 := by
      have := sub_ne_zero.2 h
      positivity
    apply mul_pos h1
    nlinarith [sq_nonneg (x+y)]
  have q0 : ∀ x y : ℝ, 0 ≤ (x-y)^2*(7*x^2+10*x*y+7*y^2) := by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · exact (q x y h).le
  have : F ((1 / 2 : ℝ) • (u + v)) ^ 4 < 1 := by
    rw [c, key, key]
    by_cases h0 : u 0 = v 0
    · have h1 : u 1 ≠ v 1 := fun h1 => ne (by funext i; fin_cases i <;> assumption)
      have := q _ _ h1
      have := q0 (u 0) (v 0)
      linarith
    · have := q _ _ h0
      have := q0 (u 1) (v 1)
      linarith
  by_contra hc
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 hc) 4
  linarith

lemma F_bounds (v : Fin 2 → ℝ) :
    (2 : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ≤ F v ∧
        F v ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ∧
        (F v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ↔ v 0 = 0 ∨ v 1 = 0) := by
  have s4 : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 4 = (v 0 ^ 2 + v 1 ^ 2)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have c4 : ((2 : ℝ) ^ (-1 / 4 : ℝ))^4 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_⟩
  · apply le4 (F_nn _)
    rw [mul_pow, c4, s4, F4]
    nlinarith [sq_nonneg (v 0 ^2 - v 1^2)]
  · apply le4 (Real.sqrt_nonneg _)
    rw [s4, F4]
    nlinarith [mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))]
  · constructor
    · intro h
      have := congrArg (· ^ 4) h
      simp only [s4, F4] at this
      have : (v 0 * v 1)^2 = 0 := by nlinarith
      exact mul_eq_zero.1 (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.1 this)
    · intro h
      apply eq4 (F_nn _) (Real.sqrt_nonneg _)
      rw [s4, F4]
      rcases h with h | h <;> rw [h] <;> ring

lemma F_nb : ¬ ∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
        (∀ u v, B u v = B v u) ∧ (∀ v, F v ^ 2 = B v v) := by
  rintro ⟨B, _, h⟩
  have pl : F (![1,0] + ![0,1]) ^ 2 + F (![1,0] - ![0,1]) ^ 2 = 2 * (F ![1,0] ^ 2 + F ![0,1] ^ 2) := by
    simp only [h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; ring
  have a : F ![1,0] = 1 := by simp [F]
  have b : F ![0,1] = 1 := by simp [F]
  have c := F4 (![1,0] + ![0,1])
  have d := F4 (![1,0] - ![0,1])
  simp at c d
  norm_num at c d
  have e : F (![1,0] - ![0,1]) = F (![1,0] + ![0,1]) := by
    apply eq4 (F_nn _) (F_nn _)
    rw [F4, F4]; norm_num
  rw [e, a, b] at pl
  have f : F (![1,0] + ![0,1]) ^ 2 = 2 := by linarith
  have g : F (![1,0] + ![0,1]) ^ 4 = 4 := by
    rw [show 4 = 2*2 from rfl, pow_mul, f]; norm_num
  have i := F4 (![1,0] + ![0,1])
  rw [g] at i
  simp at i
  norm_num at i

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_337656.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F B _ h u v
    simp only [h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; ring
  · exact ⟨OMA_H_S.F_smul, fun v => by
      have := OMA_H_S.F_smul (-1) v
      simpa [OMA_H_S.F] using this, OMA_H_S.F_pos, OMA_H_S.F_tri, OMA_H_S.F_strict, OMA_H_S.F_nb,
      OMA_H_S.F_bounds⟩
  · intro p v hp hv hpv γ
    simp only [Fin.sum_univ_three] at hp hv hpv
    have d1 : ∀ i : Fin 3, deriv (fun s => γ s i) = fun t => -Real.sin t * p i + Real.cos t * v i := by
      intro i; funext t
      exact (((Real.hasDerivAt_cos t).mul_const (p i)).add ((Real.hasDerivAt_sin t).mul_const (v i))).deriv
    have d2 : ∀ (i : Fin 3) t, deriv (deriv (fun s => γ s i)) t = -Real.cos t * p i + -Real.sin t * v i := by
      intro i t; rw [d1]
      exact (((Real.hasDerivAt_sin t).neg.mul_const (p i)).add ((Real.hasDerivAt_cos t).mul_const (v i))).deriv
    have g : ∀ t i, γ t i = Real.cos t * p i + Real.sin t * v i := fun t i => rfl
    have n1 : ∀ t : ℝ, ∑ i : Fin 3, γ t i ^ 2 = 1 := by
      intro t
      simp only [Fin.sum_univ_three, g]
      linear_combination (Real.cos t)^2 * hp + (Real.sin t)^2 * hv + 2*Real.cos t * Real.sin t * hpv + Real.sin_sq_add_cos_sq t
    have n2 : ∀ t : ℝ, ∑ i : Fin 3, (deriv (fun s => γ s i) t) ^ 2 = 1 := by
      intro t
      simp only [Fin.sum_univ_three, d1]
      linear_combination (Real.sin t)^2 * hp + (Real.cos t)^2 * hv - 2*Real.cos t * Real.sin t * hpv + Real.sin_sq_add_cos_sq t
    refine ⟨n1, n2, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i; rw [d2, g]; ring
    · intro t; funext i; simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro t h0 h1 h
      have e : ∀ i, Real.cos t * p i + Real.sin t * v i = p i := by
        intro i
        have := congrFun h i
        rw [g, g] at this
        simpa using this
      have c : Real.cos t = 1 := by
        have e0 := e 0
        have e1 := e 1
        have e2 := e 2
        linear_combination p 0 * e0 + p 1 * e1 + p 2 * e2 - (Real.cos t - 1) * hp - Real.sin t * hpv
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1).1 c
      linarith
    · simp only [n2, Real.sqrt_one]; simp
    · intro t; funext i
      simp only [Pi.neg_apply, g, Real.cos_add_pi, Real.sin_add_pi]; ring
  · intro x y
    refine ⟨by simp, by simp, dist_neg_neg x y⟩
