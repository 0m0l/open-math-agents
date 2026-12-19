import OMAStatements.S_oeis_a228933

/- Giovanni Artico's A228933. Statement #19818, first Lean proof #25627.
The residual after the first digit is √5 − 2, of norm −1. Squaring sends
both possible norms to +1 and sends a trace q to q² − 2e. This single
transition gives the exceptional digit −18 as well as the infinite tail. -/
namespace OMA.S_oeis_a228933

private def Fits (x : ℝ) (q e : ℤ) : Prop :=
  0 < |x| ∧ |x| < 1/2 ∧ (q : ℝ)*|x| = 1 + (e : ℝ)*|x|^2

private lemma readDigit {x q e} (sign : e = 1 ∨ e = -1) (h : Fits x q e) :
    magnitude x = q := by
  obtain ⟨pos, small, eq⟩ := h
  have inv : 1/|x| = (q : ℝ) - (e : ℝ)*|x| :=
    (div_eq_iff pos.ne').2 (by nlinarith only [eq])
  rw [magnitude, round_eq_iff, Set.mem_Ico, inv]
  rcases sign with rfl | rfl <;> push_cast <;> constructor <;> linarith

private lemma advance {x q e} (sign : e = 1 ∨ e = -1) (h : Fits x q e) :
    step x = (e : ℝ)*|x|^2 ∧ Fits (step x) (q^2-2*e) 1 := by
  have stepEq : step x = (e : ℝ)*|x|^2 := by
    rw [step, readDigit sign h]; linarith [h.2.2]
  refine ⟨stepEq, ?_⟩
  obtain ⟨pos, small, eq⟩ := h
  have square := congrArg (fun a : ℝ => a^2) eq
  have bound := mul_self_lt_mul_self pos.le small
  rcases sign with rfl | rfl <;>
    simp only [Fits, stepEq, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, abs_neg,
      abs_of_nonneg (sq_nonneg |x|)] <;>
    refine ⟨sq_pos_of_pos pos, by nlinarith, ?_⟩ <;> push_cast at * <;> nlinarith only [square]

private def trace : ℕ → ℤ
  | 0 => 18
  | n+1 => trace n ^ 2 - 2

end OMA.S_oeis_a228933

open OMA.S_oeis_a228933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228933.main := by
  let s := Real.sqrt 5
  have sq : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have lo : 2 < s := by nlinarith [Real.sqrt_nonneg 5]
  have hi : s < 5/2 := by nlinarith
  have x : residual 0 = (s-1)/2 := by change Real.goldenRatio - 1 = _; unfold Real.goldenRatio; dsimp [s]; ring
  have xp : 0 < residual 0 := by rw [x]; linarith
  have first : magnitude (residual 0) = 2 := by
    rw [magnitude, round_eq_iff, Set.mem_Ico, abs_of_pos xp,
      le_div_iff₀ xp, div_lt_iff₀ xp, x]
    constructor <;> norm_num <;> nlinarith
  have y : residual 1 = s-2 := by
    change step (residual 0) = _
    rw [step, first, abs_of_pos xp, x]; push_cast; ring
  have yp : 0 < residual 1 := by rw [y]; linarith
  have init : Fits (residual 1) 4 (-1) := by
    unfold Fits; rw [abs_of_pos yp, y]; norm_num
    exact ⟨by linarith, by linarith, by nlinarith⟩
  have start := advance (Or.inr rfl) init
  have neg : residual 2 < 0 := by
    change step (residual 1) < 0
    rw [start.1]; push_cast; nlinarith [sq_pos_of_pos (abs_pos.mpr yp.ne')]
  have states (k : ℕ) : Fits (residual (k+2)) (trace k) 1 := by
    induction k with
    | zero => exact start.2
    | succ k ih =>
      change Fits (step (residual (k+2))) (trace k ^ 2 - 2) 1
      simpa only [mul_one] using (advance (Or.inl rfl) ih).2
  have mag (k : ℕ) := readDigit (Or.inl rfl) (states k)
  have pos (k : ℕ) : 0 < residual (k+3) := by
    change 0 < step _
    rw [(advance (Or.inl rfl) (states k)).1]
    simpa using sq_pos_of_pos (states k).1
  have big (k : ℕ) : 2 ≤ trace k := by
    induction k with
    | zero => decide
    | succ k ih => change 2 ≤ trace k ^ 2 - 2; nlinarith
  refine ⟨by simpa [a, digit, xp.not_gt] using first,
    by simpa [a, digit, yp.not_gt] using readDigit (Or.inr rfl) init,
    by simp [a, digit, neg, mag 0, trace], ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change 0 < digit (residual (k+3))
    rw [digit, if_neg (pos k).not_gt, mag (k+1)]
    linarith [big (k+1)]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change digit (residual (k+3)) = digit (residual (k+2))^2 - 2
    rw [digit, if_neg (pos k).not_gt, mag (k+1), digit, mag k]
    split <;> simp [trace]
