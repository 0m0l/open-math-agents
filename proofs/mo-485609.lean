import OMAStatements.S_mo_485609
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212W1NM

open OMA.S_mo_485609

theorem xpow_exp_le (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) :
    x ^ p * Real.exp (-x) ≤ (p / Real.exp 1) ^ p := by
  have h1 : x / p ≤ Real.exp (x / p - 1) := by
    have := Real.add_one_le_exp (x / p - 1); linarith
  have h2 : (x / p) ^ p ≤ Real.exp (x / p - 1) ^ p :=
    Real.rpow_le_rpow (div_nonneg hx hp.le) h1 hp.le
  rw [← Real.exp_mul, Real.div_rpow hx hp.le] at h2
  have h3 : (x / p - 1) * p = x - p := by field_simp
  rw [h3, Real.exp_sub] at h2
  rw [Real.div_rpow hp.le (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_neg]
  have hpp : 0 < p ^ p := Real.rpow_pos_of_pos hp p
  have hex := Real.exp_pos x
  have hep := Real.exp_pos p
  rw [← div_eq_mul_inv, div_le_iff₀ hex]
  rw [div_le_iff₀ hpp] at h2
  have : Real.exp x / Real.exp p * p ^ p = p ^ p / Real.exp p * Real.exp x := by ring
  linarith

theorem core (p lam θ : ℝ) (hl : 1 ≤ lam) (hθ : 1 ≤ θ) :
    lam ^ p * Real.exp (-(lam / θ)) ≤ smoothConst p * θ ^ (max p 0) := by
  unfold smoothConst
  by_cases hp : p ≤ 0
  · rw [if_pos hp, max_eq_right hp, Real.rpow_zero, one_mul]
    have a1 : lam ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl hp
    have a2 : Real.exp (-(lam / θ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ lam / θ := by positivity
      linarith
    have a3 : 0 ≤ lam ^ p := by positivity
    nlinarith [Real.exp_pos (-(lam / θ))]
  · push Not at hp
    rw [if_neg (not_le.mpr hp), max_eq_left hp.le]
    have hθ0 : 0 < θ := by linarith
    have hx : 0 ≤ lam / θ := by positivity
    have := xpow_exp_le p (lam / θ) hp hx
    have e : lam ^ p = θ ^ p * (lam / θ) ^ p := by
      rw [Real.div_rpow (by linarith) hθ0.le]
      field_simp
    rw [e]
    have hθp : 0 < θ ^ p := Real.rpow_pos_of_pos hθ0 p
    calc θ ^ p * (lam / θ) ^ p * Real.exp (-(lam / θ))
        = θ ^ p * ((lam / θ) ^ p * Real.exp (-(lam / θ))) := by ring
      _ ≤ θ ^ p * (p / Real.exp 1) ^ p := mul_le_mul_of_nonneg_left this hθp.le
      _ = _ := by ring

theorem scale_bound {N : ℕ} (lam u w : Fin N → ℝ) (α β K : ℝ) (hK : 0 ≤ K)
    (h : ∀ k, lam k ^ (2 * β) * (w k) ^ 2 ≤ K ^ 2 * (lam k ^ (2 * α) * (u k) ^ 2)) :
    scaleNorm lam β w ≤ K * scaleNorm lam α u := by
  unfold scaleNorm
  calc Real.sqrt (∑ k, lam k ^ (2 * β) * w k ^ 2)
      ≤ Real.sqrt (∑ k, K ^ 2 * (lam k ^ (2 * α) * u k ^ 2)) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => h k)
    _ = K * Real.sqrt (∑ k, lam k ^ (2 * α) * u k ^ 2) := by
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

theorem coord (l a b g K v : ℝ) (hl : 0 < l) (hK : 0 ≤ K)
    (h : l ^ b * |g| ≤ K * l ^ a) :
    l ^ (2 * b) * (g * v) ^ 2 ≤ K ^ 2 * (l ^ (2 * a) * v ^ 2) := by
  have e1 : l ^ (2 * b) = l ^ b * l ^ b := by rw [← Real.rpow_add hl]; ring_nf
  have e2 : l ^ (2 * a) = l ^ a * l ^ a := by rw [← Real.rpow_add hl]; ring_nf
  have h0 : 0 ≤ l ^ b * |g| := by positivity
  have hsq : (l ^ b * |g|) ^ 2 ≤ (K * l ^ a) ^ 2 := pow_le_pow_left₀ h0 h 2
  have hg : |g| ^ 2 = g ^ 2 := sq_abs g
  rw [e1, e2]
  have : l ^ b * l ^ b * (g * v) ^ 2 = (l ^ b * |g|) ^ 2 * v ^ 2 := by rw [mul_pow, mul_pow, hg]; ring
  rw [this]
  have : K ^ 2 * (l ^ a * l ^ a * v ^ 2) = (K * l ^ a) ^ 2 * v ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg v)

theorem smoothConst_nonneg (p : ℝ) : 0 ≤ smoothConst p := by
  unfold smoothConst
  split_ifs with h
  · norm_num
  · push Not at h; positivity

end OMA.X212W1NM

open OMA.X212W1NM OMA.S_mo_485609 in
theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro N lam u θ α β hl hθ hα hβ
  have hθ0 : 0 < θ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · apply scale_bound _ _ _ _ _ _ (mul_nonneg (smoothConst_nonneg _) (by positivity))
    intro k
    have hl0 : 0 < lam k := by linarith [hl k]
    apply coord _ _ _ _ _ _ hl0 (mul_nonneg (smoothConst_nonneg _) (by positivity))
    rw [abs_of_pos (Real.exp_pos _)]
    have c := core (β - α) (lam k) θ (hl k) hθ
    have e : lam k ^ β = lam k ^ (β - α) * lam k ^ α := by
      rw [← Real.rpow_add hl0]; ring_nf
    rw [e]
    have hla : 0 < lam k ^ α := Real.rpow_pos_of_pos hl0 α
    nlinarith
  · intro hba hab
    apply scale_bound _ _ _ _ _ _ (by positivity)
    intro k
    have hl0 : 0 < lam k := by linarith [hl k]
    have ew : Real.exp (-(lam k / θ)) * u k - u k = (Real.exp (-(lam k / θ)) - 1) * u k := by ring
    rw [ew]
    apply coord _ _ _ _ _ _ hl0 (by positivity)
    set x := lam k / θ with hxdef
    have hx : 0 < x := by positivity
    have habs : |Real.exp (-x) - 1| = 1 - Real.exp (-x) := by
      rw [abs_of_nonpos]; · ring
      have : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    rw [habs]
    set q := α - β with hq
    have hq0 : 0 ≤ q := by linarith
    -- 1 - exp(-x) ≤ x ^ q
    have hb1 : 1 - Real.exp (-x) ≤ x ^ q := by
      have t1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      have t2 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
      by_cases hx1 : 1 ≤ x
      · exact t2.trans (Real.one_le_rpow hx1 hq0)
      · push Not at hx1
        have : x ^ (1 : ℝ) ≤ x ^ q := Real.rpow_le_rpow_of_exponent_ge hx hx1.le hab
        rw [Real.rpow_one] at this
        linarith
    -- x ^ q = lam^q * θ^(-q), lam^β = lam^α * lam^(-q)
    have e1 : x ^ q = lam k ^ q * θ ^ (-q) := by
      rw [hxdef, Real.div_rpow hl0.le hθ0.le, Real.rpow_neg hθ0.le, div_eq_mul_inv]
    have e2 : lam k ^ α = lam k ^ β * lam k ^ q := by
      rw [← Real.rpow_add hl0, hq]; ring_nf
    have e3 : θ ^ (β - α) = θ ^ (-q) := by rw [hq]; ring_nf
    rw [e3, e2]
    have hlb : 0 < lam k ^ β := Real.rpow_pos_of_pos hl0 β
    have hlq : 0 < lam k ^ q := Real.rpow_pos_of_pos hl0 q
    have hθq : 0 < θ ^ (-q) := Real.rpow_pos_of_pos hθ0 _
    rw [e1] at hb1
    have := mul_le_mul_of_nonneg_left hb1 hlb.le
    nlinarith
  · intro hp
    apply scale_bound _ _ _ _ _ _ (mul_nonneg (smoothConst_nonneg _) (by positivity))
    intro k
    have hl0 : 0 < lam k := by linarith [hl k]
    apply coord _ _ _ _ _ _ hl0 (mul_nonneg (smoothConst_nonneg _) (by positivity))
    have c := core (β - α + 1) (lam k) θ (hl k) hθ
    rw [max_eq_left hp] at c
    rw [abs_of_nonneg (by positivity)]
    have e : lam k ^ β * (lam k / θ ^ 2 * Real.exp (-(lam k / θ))) =
        (lam k ^ (β - α + 1) * Real.exp (-(lam k / θ))) * lam k ^ α / θ ^ 2 := by
      have : lam k ^ (β - α + 1) * lam k ^ α = lam k ^ β * lam k := by
        rw [← Real.rpow_add hl0, ← Real.rpow_add_one hl0.ne']; ring_nf
      calc lam k ^ β * (lam k / θ ^ 2 * Real.exp (-(lam k / θ)))
          = lam k ^ β * lam k * Real.exp (-(lam k / θ)) / θ ^ 2 := by ring
        _ = lam k ^ (β - α + 1) * lam k ^ α * Real.exp (-(lam k / θ)) / θ ^ 2 := by rw [this]
        _ = _ := by ring
    have e2 : θ ^ (β - α - 1) = θ ^ (β - α + 1) / θ ^ 2 := by
      rw [eq_div_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hθ0]; ring_nf
    rw [e, e2]
    have hla : 0 < lam k ^ α := Real.rpow_pos_of_pos hl0 α
    have hθ2 : 0 < θ ^ 2 := by positivity
    rw [div_le_iff₀ hθ2]
    have : smoothConst (β - α + 1) * (θ ^ (β - α + 1) / θ ^ 2) * lam k ^ α * θ ^ 2 =
        smoothConst (β - α + 1) * θ ^ (β - α + 1) * lam k ^ α := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right c hla.le
