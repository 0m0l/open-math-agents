import OMAStatements.S_mo_107947
import Mathlib

-- Problem: mo-107947
-- Upstream: https://mathoverflow.net/questions/107947
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_107947

namespace OMA.Aux_mo_107947

lemma recip {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    1 / (b : ℝ) ≤ 1 / (a : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)

lemma ordered (d e f : ℕ) (hd : 0 < d) (de : d ≤ e) (ef : e ≤ f)
    (h : alpha d e f < 0) : alpha d e f ≤ -1 / 42 := by
  unfold alpha at *
  have he : 0 < e := by omega
  have hf : 0 < f := by omega
  have a := recip hd de
  have b := recip he ef
  have p : 0 < (f : ℝ)⁻¹ := by positivity
  norm_num at a b h ⊢
  have d2 : 2 ≤ d := by
    by_contra! hh
    have : d = 1 := by omega
    rw [this] at h
    norm_num at h
    linarith
  by_cases h4 : 4 ≤ d
  · have := recip (by decide : 0 < 4) h4
    norm_num at this
    linarith
  by_cases h3 : d = 3
  · subst d
    have f4 : 4 ≤ f := by
      by_contra! hh
      have := recip hf (show f ≤ 3 by omega)
      norm_num at this h
      linarith
    have := recip (by decide : 0 < 4) f4
    norm_num at this a ⊢
    linarith
  have : d = 2 := by omega
  subst d
  norm_num at h ⊢
  have e3 : 3 ≤ e := by
    by_contra! hh
    have := recip he (show e ≤ 2 by omega)
    norm_num at this
    linarith
  by_cases e5 : 5 ≤ e
  · have := recip (by decide : 0 < 5) e5
    norm_num at this
    linarith
  rcases (show e = 3 ∨ e = 4 by omega) with rfl | rfl
  · have f7 : 7 ≤ f := by
      by_contra! hh
      have := recip hf (show f ≤ 6 by omega)
      norm_num at this h
      linarith
    have := recip (by decide : 0 < 7) f7
    norm_num at this ⊢
    linarith
  · have f5 : 5 ≤ f := by
      by_contra! hh
      have := recip hf (show f ≤ 4 by omega)
      norm_num at this h
      linarith
    have := recip (by decide : 0 < 5) f5
    norm_num at this ⊢
    linarith

lemma gap (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : alpha d e f < 0) : alpha d e f ≤ -1 / 42 := by
  unfold alpha at *
  have perm (x y z : ℕ) (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
      (eq : alpha d e f = alpha x y z) : alpha d e f ≤ -1 / 42 := by
    rw [eq]
    apply ordered x y z hx xy yz
    rw [← eq]
    exact h
  rcases le_total d e with a | a
  · rcases le_total e f with b | b
    · exact perm d e f hd a b rfl
    rcases le_total d f with c | c
    · exact perm d f e hd c b (by unfold alpha; ring)
    exact perm f d e hf c a (by unfold alpha; ring)
  rcases le_total d f with b | b
  · exact perm e d f he a b (by unfold alpha; ring)
  rcases le_total e f with c | c
  · exact perm e f d he c b (by unfold alpha; ring)
  exact perm f e d hf c a (by unfold alpha; ring)

end OMA.Aux_mo_107947

open OMA.Aux_mo_107947

theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  let r := (10 : ℝ) ^ (-1 / 546 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have bound (d e f k : ℕ) : estimate C d e f k ≤ C * r ^ (d + e + f + k) := by
    unfold estimate
    split
    · rename_i h
      obtain ⟨hd, he, hf, ha, hk⟩ := h
      have hm : max d (max e f) ≤ 4 * k := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_mul]
        exact hk.trans (Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) k)
      have hs : ((d + e + f + k : ℕ) : ℝ) ≤ 13 * (k : ℝ) := by
        exact_mod_cast (show d + e + f + k ≤ 13 * k by omega)
      apply mul_le_mul_of_nonneg_left _ hC.le
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 10)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [mul_le_mul_of_nonneg_left (gap d e f hd he hf ha)
        (Nat.cast_nonneg (α := ℝ) k)]
    · positivity
  refine ⟨?_, ⟨r, hr, hr1, bound⟩, ?_⟩
  · intro hs
    apply (not_le.mpr (show 0 < 10 * C by positivity))
    apply ge_of_tendsto hs.tendsto_atTop_zero
    apply Filter.Eventually.of_forall
    intro n
    have ha : alpha 4 4 (n + 3) < 0 := by
      have := recip (by decide : 0 < 3) (show 3 ≤ n + 3 by omega)
      unfold alpha
      norm_num at this ⊢
      linarith
    have hp := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 10) ha
    apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  · have s := summable_geometric_of_lt_one hr.le hr1
    have pos : 0 ≤ fun n : ℕ => r ^ n := fun n => pow_nonneg hr.le n
    have s2 := s.mul_of_nonneg s pos pos
    have s3 := s.mul_of_nonneg s2 pos (fun _ => mul_nonneg (pos _) (pos _))
    have s4 := s.mul_of_nonneg s3 pos
      (fun _ => mul_nonneg (pos _) (mul_nonneg (pos _) (pos _)))
    apply Summable.of_nonneg_of_le _ _ (s4.mul_left C)
    · intro p
      unfold estimate
      split <;> positivity
    · rintro ⟨d, e, f, k⟩
      simpa only [pow_add, mul_assoc] using bound d e f k
