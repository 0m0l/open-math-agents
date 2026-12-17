import OMAStatements.S_oeis_a303647
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a303647 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/commit/4a751b845aa198728a189696a8acddf82700e074
/- This version shortens the proof on main.
   Use the recurrences themselves for induction. In both places, the generated
   induction hypotheses occur at exactly the indices used in the identities. -/

theorem K : ratio*(ratio^2-3*ratio-3) = 1 ∧ 3.84 < ratio ∧ ratio < 3.85 ∧ 0.2597 < ratio^2-3*ratio-3 ∧ ratio^2-3*ratio-3 < 0.2605 := by
  set t := (2:ℝ)^((1:ℝ)/3)
  have h : t^3 = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul] <;> norm_num
  have h1 : 0 < t-1 := sub_pos.2 (lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [h]; norm_num))
  have r : 0 < ratio := one_div_pos.2 h1
  have e : ratio*(t-1) = 1 := div_mul_cancel₀ (1:ℝ) h1.ne'
  have c : ratio*(ratio^2-3*ratio-3) = 1 := by linear_combination (-ratio^3)*h + ((ratio*t)^2+ratio*t*(ratio+1)+(ratio+1)^2)*e
  have p : 3.84 < ratio := by nlinarith
  have q : ratio < 3.85 := by nlinarith
  exact ⟨c, p, q, by nlinarith, by nlinarith⟩

def M (v w c : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => v
  | 2 => w
  | n+3 => 3*M v w c (n+2) + 3*M v w c (n+1) + M v w c n + c

noncomputable def G (f : ℕ → ℤ) (n : ℕ) : ℝ := f (n+1) - ratio*f n

-- Two consecutive errors control the next one because both coefficients are positive.
theorem B (v w c : ℤ) (l : ℝ) (i : ∀ k < 3, l < G (M v w c) k ∧ G (M v w c) k < l+1)
    (lo : l ≤ 3*(4-ratio)*l + (10+9*ratio-3*ratio^2)*l + (4-ratio)*c)
    (hi : 3*(4-ratio)*(l+1) + (10+9*ratio-3*ratio^2)*(l+1) + (4-ratio)*c ≤ l+1) (n : ℕ) :
    l < G (M v w c) n ∧ G (M v w c) n < l+1 := by
  fun_induction M v w c n with
  | case4 n _ h k =>
    obtain ⟨h₀, h₁⟩ := k
    obtain ⟨h₂, h₃⟩ := h
    have hA : 0 < 3*(4-ratio) := by linarith [K.2.2.1]
    have hB : 0 < 10+9*ratio-3*ratio^2 := by linarith [K.2.2.2.2]
    rw [show G (M v w c) (n+3) = 3*(4-ratio)*G (M v w c) (n+1) + (10+9*ratio-3*ratio^2)*G (M v w c) n
      + (4-ratio)*c by simp only [G, M]; push_cast; linear_combination -3*(M v w c n:ℝ)*K.1]
    constructor
    · refine lt_of_le_of_lt lo ?_
      gcongr
    · refine lt_of_lt_of_le ?_ hi
      gcongr
  | _ => exact i _ (by decide)

theorem U (n : ℕ) : a (n+1) = M 5 21 3 n ∧ a301483 (n+1) = M 3 11 (-1) n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [a, a301483, ih.1, ih.2, Int.ceil_eq_iff, Int.floor_eq_iff]
    obtain ⟨-, _, _, _, _⟩ := K
    have := B 5 21 3 1 (fun i _ => by
      interval_cases i <;> norm_num [G, M] <;> constructor <;> linarith)
      (by norm_num; linarith) (by norm_num; linarith) n
    have := B 3 11 (-1) (-1) (fun i _ => by
      interval_cases i <;> norm_num [G, M] <;> constructor <;> linarith)
      (by norm_num; linarith) (by norm_num; linarith) n
    unfold G at *
    constructor <;> constructor <;> linarith

theorem T (v w c : ℤ) (n : ℕ) : M v w c (n+4) = 4*M v w c (n+3) - 2*M v w c (n+1) - M v w c n := by
  simp only [M]; ring

theorem C (n : ℕ) : M 5 21 3 (n+2) = M 3 11 (-1) (n+4) - a195350 (n+5) + a195339 n := by
  fun_induction a195339 n with
  | case5 m h i j =>
    linarith only [h, i, j, T 5 21 3 (m+2), T 3 11 (-1) (m+4),
      a195350.eq_5 (m+5), a195339.eq_5 m]
  | _ => decide

theorem Z (n : ℕ) : a (n+5) = 4*a (n+4) - 2*a (n+2) - a (n+1) := by
  simpa only [U] using T 5 21 3 n

theorem OMA.solution : type_of% @OMA.S_oeis_a303647.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, (U _).1, (U _).2]; exact C m
  · let f := mk a
    rw [show (1-X)*(1-3*X-3*X^2-X^3)*f = f-(4•f-((2•f+f*X)*X)*X)*X by simp only [nsmul_eq_mul]; ring,
      show (X : ℤ⟦X⟧)*(1+X+X^2) = X+X^2+X^3 by ring]
    ext n
    -- The first five coefficients are explicit. The others follow from Z.
    rcases n with _ | _ | _ | _ | _ | m <;>
      simp only [map_sub, map_add, map_nsmul, coeff_succ_mul_X, coeff_zero_mul_X,
        f, coeff_mk, coeff_X, coeff_X_pow]
    all_goals first | (norm_num [U, M, a.eq_1]; done) | (simp; linarith only [Z m])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Z m
