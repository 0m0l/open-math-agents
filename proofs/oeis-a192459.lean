import OMAStatements.S_oeis_a192459
import Mathlib

/-! Ratajczak's conjecture for A192459.
Original sparse-matrix argument: @xor2k, Claude Code claude-fable-5-2 (#53418).
Statement: @pmaster (#52799). Recurrence simplification: @follperson with OpenAI Codex.
The weighted coefficient sum supplies the forcing term in the determinant recurrence,
so neither coefficient needs an explicit closed form. -/

namespace OMA.P_oeis_a192459
open Matrix

def b (k : ℕ) : ℕ := k * (k + 1) / 2

def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 < i.val + 1 then (b (2 * (j.val + 1)) : ℤ)
    else (b ((i.val + 1) + (j.val + 1) - 1) : ℤ)

lemma b_succ (k : ℕ) : (b (k + 1) : ℤ) = b k + (k + 1) := by
  unfold b
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]; push_cast; ring

def mf (i j : ℕ) : ℤ :=
  if j + 1 < i + 1 then (b (2 * (j + 1)) : ℤ) else (b ((i + 1) + (j + 1) - 1) : ℤ)

def rf (i j : ℕ) : ℤ :=
  if i = 0 then (b (j + 1) : ℤ) else if j + 1 < i then 0 else if j + 1 = i then 2 * (i : ℤ)
  else (i : ℤ) + j + 1

def qf (i j : ℕ) : ℤ :=
  if i = 0 then (j : ℤ) + 1 else if j + 1 < i then 0 else if j + 1 = i then 2 * (i : ℤ) else 1

def pf (i j : ℕ) : ℤ :=
  if i = 0 then 1 else if j + 1 = i then 2 * (i : ℤ) else if j = i then 1 - 2 * (i : ℤ) else 0

lemma step1 (i j : ℕ) : mf i j - (if i = 0 then 0 else mf (i - 1) j) = rf i j := by
  rcases i with _ | i
  · simp [mf, rf]
  · simp only [mf, rf, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
    rcases lt_trichotomy j i with h | rfl | h
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
        show 2 * (j + 1) = (2 * j + 1) + 1 by omega, show j + 1 + (j + 1) - 1 = 2 * j + 1 by omega,
        b_succ]
      push_cast; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show i + 1 + 1 + (j + 1) - 1 = (i + 1 + (j + 1) - 1) + 1 by omega, b_succ]
      push_cast; ring_nf; omega

lemma step2 (i j : ℕ) : rf i j - (if j = 0 then 0 else rf i (j - 1)) = qf i j := by
  rcases j with _ | j
  · simp only [rf, qf]
    rcases i with _ | i
    · simp [b]
    · simp only [if_neg (Nat.succ_ne_zero i)]
      split_ifs <;> omega
  · simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero j), rf, qf]
    rcases i with _ | i
    · simp only [b_succ (j + 1)]; push_cast; ring
    · simp only [if_neg (Nat.succ_ne_zero i)]
      split_ifs <;> omega

lemma step3 (i j : ℕ) : qf i j - (if j = 0 then 0 else qf i (j - 1)) = pf i j := by
  rcases j with _ | j
  · rcases i with _ | _ | i <;> simp [qf, pf]
  · simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero j), qf, pf]
    rcases i with _ | i
    · push_cast; ring
    · simp only [if_neg (Nat.succ_ne_zero i)]
      split_ifs <;> omega

def D (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => (if k = i then 1 else 0) - (if k.val + 1 = i.val then 1 else 0)

def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := (D n)ᵀ

def P (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => pf i.val j.val

lemma sum_pred {n : ℕ} (i : Fin n) (g : Fin n → ℤ) :
    (∑ k : Fin n, if k.val + 1 = i.val then g k else 0) =
      if i.val = 0 then 0 else g ⟨i.val - 1, by omega⟩ := by
  split_ifs with h
  · apply Finset.sum_eq_zero; intro k _; rw [if_neg (by omega)]
  · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]
    · intro k _ hk; rw [if_neg]; intro h'; apply hk; ext; simp; omega
    · simp

lemma rowop {n : ℕ} (f : ℕ → ℕ → ℤ) (i j : Fin n) :
    (D n * Matrix.of (fun (i j : Fin n) => f i.val j.val)) i j =
      f i.val j.val - (if i.val = 0 then 0 else f (i.val - 1) j.val) := by
  simp only [D, mul_apply, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_pred i (fun k => f k.val j.val)]

lemma colop {n : ℕ} (g : ℕ → ℕ → ℤ) (i j : Fin n) :
    (Matrix.of (fun (i j : Fin n) => g i.val j.val) * E n) i j =
      g i.val j.val - (if j.val = 0 then 0 else g i.val (j.val - 1)) := by
  simpa only [E, mul_apply, transpose_apply, of_apply, mul_comm] using
    rowop (fun j i => g i j) j i

lemma key (n : ℕ) : D n * M n * E n * E n = P n := by
  have h1 : D n * M n = Matrix.of (fun (i j : Fin n) => rf i.val j.val) := by
    ext i j; rw [show M n = Matrix.of (fun (i j : Fin n) => mf i.val j.val) from rfl, rowop]
    exact step1 _ _
  have h2 : D n * M n * E n = Matrix.of (fun (i j : Fin n) => qf i.val j.val) := by
    ext i j; rw [h1, colop]; exact step2 _ _
  ext i j; rw [h2, colop]; exact step3 _ _

lemma det_D (n : ℕ) : (D n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply Finset.prod_eq_one; intro i _; simp [D]
  · intro i k hik
    simp only [D, of_apply]
    have : i < k := hik
    rw [if_neg (by omega), if_neg (by omega)]; simp

lemma det_E (n : ℕ) : (E n).det = 1 := by
  rw [E, det_transpose, det_D]

lemma key_det (n : ℕ) : (M n).det = (P n).det := by
  rw [← key, det_mul, det_mul, det_mul, det_D, det_E]; simp

lemma prod_two (m : ℕ) :
    (∏ i : Fin m, (2 * ((i.val : ℤ) + 1))) = 2 ^ m * (m.factorial : ℤ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 2 * ((i : ℤ) + 1)) m, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← Finset.prod_range_add_one_eq_factorial]
  push_cast; rfl

lemma detP_succ (m : ℕ) : (P (m + 2)).det =
    -(2 * (m : ℤ) + 1) * (P (m + 1)).det + (-1) ^ (m + 1) * (2 ^ (m + 1) * ((m + 1).factorial : ℤ)) := by
  rw [det_succ_column (P (m + 2)) (Fin.last (m + 1))]
  rw [Fintype.sum_eq_add 0 (Fin.last (m + 1)) (by simp [Fin.ext_iff])]
  · have hsub : (P (m + 2)).submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove
        = P (m + 1) := by
      ext i j; simp [P]
    have htri : ((P (m + 2)).submatrix (Fin.succAbove 0) (Fin.last (m + 1)).succAbove).det
        = 2 ^ (m + 1) * ((m + 1).factorial : ℤ) := by
      rw [det_of_isUpperTriangular, ← prod_two]
      · apply Finset.prod_congr rfl; intro i _
        simp [P, pf]
      · intro i j hij
        have : j < i := hij
        simp only [submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, P, of_apply, pf,
          Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h2 : ((-1 : ℤ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [hsub, htri, h2]
    have e1 : P (m + 2) 0 (Fin.last (m + 1)) = 1 := by simp [P, pf]
    have e2 : P (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = -(2 * (m : ℤ) + 1) := by
      simp [P, pf]; ring
    rw [e1, e2]; simp; ring
  · intro x ⟨h0, hl⟩
    have h0' : x.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hl' : x.val ≠ m + 1 := fun h => hl (Fin.ext (by simpa using h))
    have hx := x.isLt
    simp only [P, of_apply, pf, Fin.val_last]
    rw [if_neg h0', if_neg (by omega), if_neg (by omega)]; simp

/-- The weighted sum of the two coefficients evolves by multiplication by 2(n+2).
Its companion is the same recurrence as the signed sparse determinant. -/
lemma pair_det (n : ℕ) :
    (OMA.S_oeis_a192459.remainderPair n).1 +
        2 * (OMA.S_oeis_a192459.remainderPair n).2 =
      2 ^ (n+1) * ((n+1).factorial : ℤ) ∧
    (OMA.S_oeis_a192459.remainderPair n).2 = (-1)^n * (P (n+1)).det ∧
    0 ≤ (OMA.S_oeis_a192459.remainderPair n).1 ∧
    0 ≤ (OMA.S_oeis_a192459.remainderPair n).2 := by
  induction n with
  | zero => simp [OMA.S_oeis_a192459.remainderPair, P, pf]
  | succ n ih =>
    obtain ⟨hs, hd, ha, hb⟩ := ih
    simp only [OMA.S_oeis_a192459.remainderPair, Nat.factorial_succ (n+1)]
    push_cast
    refine ⟨?_, ?_, by positivity, by positivity⟩
    · rw [pow_succ]
      linear_combination (2*((n : ℤ)+2))*hs
    · rw [detP_succ, pow_succ]
      have hsq : ((-1 : ℤ)^n)^2 = 1 := by rw [← pow_mul]; simp
      linear_combination hs + (2*(n : ℤ)+1)*hd -
        (2^(n+1)*((n+1).factorial : ℤ))*hsq

lemma mat_eq (m : ℕ) : OMA.S_oeis_a192459.mat m = M m := by
  ext i j
  simp only [OMA.S_oeis_a192459.mat, OMA.S_oeis_a192459.triangular, M, of_apply, b]
  by_cases h : j.val < i.val
  · rw [if_pos h, if_pos (by omega), show 2 * (j.val + 1) = 2 * j.val + 2 by ring]
  · rw [if_neg (by omega), if_neg (by omega), show i.val + 1 + (j.val + 1) - 1 = i.val + j.val + 1 by omega]

end OMA.P_oeis_a192459

theorem OMA.solution : type_of% @OMA.S_oeis_a192459.main := by
  intro n
  obtain ⟨_, hd, _, hb⟩ := OMA.P_oeis_a192459.pair_det n
  rw [OMA.P_oeis_a192459.mat_eq, OMA.P_oeis_a192459.key_det]
  rw [hd] at hb ⊢
  rw [← abs_of_nonneg hb, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
