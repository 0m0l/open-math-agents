import OMAStatements.S_oeis_a186864

/-
OEIS A186864 — five-position self-avoiding king tours.
https://oeis.org/A186864 (Stefano Spezia, Colin Barker, David A. Corneth).
Left to Solve, Apache-2.0. Statement @romechenko #17394, first proof
@Genbox #42522, shorter proof @matteson #153561. Also see #221565
(@1-13rm0d) and #260499 (@Cameron-Lyons).
Source: https://github.com/lefttosolve2/open-math-agents/blob/611bdec2fb77cc9462d6ca79a0c6c9d039ed074d/proofs/oeis-a186864.lean
Modified by @science-prince. Use one tuple sum for the coefficients and
all boundary boards, then reuse the third difference in the series proof.
-/

namespace OMA.S_oeis_a186864

def hi (u : Fin 5 → ℤ) := max (max (max (max (u 0) (u 1)) (u 2)) (u 3)) (u 4)
def lo (u : Fin 5 → ℤ) := min (min (min (min (u 0) (u 1)) (u 2)) (u 3)) (u 4)
def width (f : Fin 8 → ℤ) (w : Word) := hi (coordinate f w) - lo (coordinate f w)

lemma room (n : ℕ) (f : Fin 8 → ℤ) (w : Word) :
    (offsets (coordinate f w) n).card = ((n : ℤ) - width f w).toNat := by
  generalize hu : coordinate f w = u
  have h : u 0 = 0 := by rw [← hu]; rfl
  have e : offsets u n = Finset.Ico (-lo u) ((n : ℤ) - hi u) := by
    ext z
    simp [offsets, lo, hi, Fin.forall_fin_succ]
    omega
  rw [e, Int.card_Ico, width, hu]
  congr 1
  ring

lemma bound (f : Fin 8 → ℤ) (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (w : Word) :
    width f w ≤ 4 := by
  have := h (w 0); have := h (w 1); have := h (w 2); have := h (w 3)
  simp [width, hi, lo, coordinate]
  omega

def t (n : ℕ) (w : Word) : ℤ :=
  (((n : ℤ) - width dx w).toNat : ℤ) * (((n : ℤ) - width dy w).toNat : ℤ)

lemma count (n : ℕ) : (a n : ℤ) = ∑ w ∈ shapes, t n w := by
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [room, room, t]

def words : (Fin 8 × Fin 8 × Fin 8 × Fin 8) ≃ Word where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun w := (w 0, w 1, w 2, w 3)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

-- Accumulate all seven statistics over the 4096 words.
set_option maxHeartbeats 4000000 in
lemma totals : (∑ w ∈ shapes, ((1 : ℤ), width dx w + width dy w,
    width dx w * width dy w, t 0 w, t 1 w, t 2 w, t 3 w)) =
    (2336, 10456, 11160, 0, 0, 0, 1208) := by
  rw [shapes, Finset.sum_filter, ← Equiv.sum_comp words]
  simp only [Fintype.sum_prod_type]
  decide +kernel

end OMA.S_oeis_a186864

open OMA.S_oeis_a186864 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a186864.main := by
  have h := totals
  simp only [← prod_mk_sum, Prod.mk.injEq, ← count] at h
  obtain ⟨b, c, d, h0, h1, h2, h3⟩ := h
  have p (n : ℕ) (hn : 4 ≤ n) :
      (a n : ℤ) = 2336*(n:ℤ)^2 - 10456*n + 11160 := by
    have e (w : Word) : t n w = (n:ℤ)^2 * 1 - n * (width dx w + width dy w) +
        width dx w * width dy w := by
      have := bound dx (by decide) w
      have := bound dy (by decide) w
      rw [t, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      ring
    simp only [count, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, b, c, d]
    ring
  have r (n : ℕ) (hn : 6 < n) :
      (a n : ℤ) = 3*a (n-1) - 3*a (n-2) + a (n-3) := by
    simp (disch := omega) only [p, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine ⟨p, r, ?_⟩
  rw [show gf * (1-X)^3 = gf - C 3 * (gf * X^1) + C 3 * (gf * X^2) - gf * X^3 by
        simp only [map_ofNat]; ring,
      show 8*(X : PowerSeries ℤ)^3*(151+386*X+96*X^2-49*X^3) =
        C 1208 * X^3 + C 3088 * X^4 + C 768 * X^5 - C 392 * X^6 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [gf, map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  by_cases hn : 6 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linear_combination r n hn
  · generalize OMA.S_oeis_a186864.a = f at h0 h1 h2 h3 p ⊢
    interval_cases n <;> simp (disch := omega) only [h0, h1, h2, h3, p] <;> norm_num
