import OMAStatements.S_oeis_a284484

open OMA.S_oeis_a284484 PowerSeries

namespace OMA.P_a284484

def C0 (i j : ℤ) : Bool := decide (i = 0 ∧ j = 0)
def O0 (i j : ℤ) : Bool := decide ((i = 0 ∧ (j = 1 ∨ j = -1)) ∨ (j = 0 ∧ (i = 1 ∨ i = -1)))
def D0 (i j : ℤ) : Bool := decide ((i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1))

def Q : ℕ → ℤ → ℤ → Bool
  | 0, i, j => C0 i j
  | 1, i, j => !(C0 i j || O0 i j)
  | 2, i, j => !(D0 i j)
  | 3, i, j => !(O0 i j)
  | _, i, j => !(D0 i j || C0 i j)

def phase (t : ℕ) : ℕ := if t < 3 then t else 4 - t % 2

lemma stepQ (p : ℕ) (hp : p < 5) (i j : ℤ) :
    Nat.testBit 961 ((Q p i j).toNat + 2 * ((Q p (i + 1) j).toNat + (Q p (i - 1) j).toNat +
      (Q p i (j + 1)).toNat + (Q p i (j - 1)).toNat)) = Q (if p < 3 then p + 1 else 7 - p) i j := by
  by_cases h : -3 ≤ i ∧ i ≤ 3 ∧ -3 ≤ j ∧ j ≤ 3
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases p <;> interval_cases i <;> interval_cases j <;> decide
  · interval_cases p <;> simp (disch := omega) [Q, C0, O0, D0, decide_eq_false] <;> decide

lemma cell_eq (t : ℕ) (i j : ℤ) : cell 961 t i j = Q (phase t) i j := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    simp only [cell, ih, phase]
    rw [stepQ _ (by split_ifs <;> omega)]
    congr 1
    split_ifs <;> omega

lemma a_split (m : ℕ) (hq : ∀ k : ℤ, 2 ≤ k → Q (phase (m + 2)) k 0 = true) :
    (a (m + 2) : ℚ) = (if Q (phase (m + 2)) 0 0 then (10 : ℚ) ^ (m + 2) else 0) +
      (if Q (phase (m + 2)) 1 0 then (10 : ℚ) ^ (m + 1) else 0) + ((10 : ℚ) ^ (m + 1) - 1) / 9 := by
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : ∀ k ∈ Finset.range (m + 1), (if cell 961 (m + 2) ((k + 1 + 1 : ℕ) : ℤ) 0 then (10 : ℤ) ^ (m + 2 - (k + 1 + 1)) else 0) = 10 ^ (m - k) := by
    intro k hk
    rw [cell_eq, if_pos (hq _ (by omega))]
    congr 1; omega
  rw [Finset.sum_congr rfl hs]
  have hr := Finset.sum_range_reflect (fun k => (10 : ℤ) ^ k) (m + 1)
  simp only [show ∀ j, m + 1 - 1 - j = m - j from fun j => by omega] at hr
  rw [hr]
  push_cast
  rw [geom_sum_eq (by norm_num), cell_eq, cell_eq]
  split_ifs <;> ring

lemma closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (-20 - 81 * (-10 : ℚ) ^ n + 101 * (10 : ℚ) ^ n) / 180 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 1 + 2 ∨ n = 2 * m + 2 + 2 := ⟨(n - 3) / 2, by omega⟩
  · have hp : phase (2 * m + 1 + 2) = 3 := by simp [phase]
    rw [a_split _ (by intro k hk; rw [hp]; simp (disch := omega) [Q, O0, decide_eq_false]), hp,
      Odd.neg_pow ⟨m + 1, by ring⟩]
    simp only [Q, O0]
    norm_num
    ring
  · have hp : phase (2 * m + 2 + 2) = 4 := by simp [phase]
    rw [a_split _ (by intro k hk; rw [hp]; simp (disch := omega) [Q, C0, D0, decide_eq_false]), hp,
      Even.neg_pow ⟨m + 2, by ring⟩]
    simp only [Q, C0, D0]
    norm_num
    ring

lemma a012 : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 111 := by decide +kernel

end OMA.P_a284484

open OMA.P_a284484

theorem OMA.solution : type_of% @OMA.S_oeis_a284484.main := by
  have hrec : ∀ n : ℕ, 6 ≤ n → (a n : ℚ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp (disch := omega) only [closed]
    simp
    ring
  refine ⟨?_, closed, hrec⟩
  obtain ⟨h0, h1, h2⟩ := a012
  ext n
  rw [show ((1 - X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = 1 - X - C 100 * X ^ 2 + C 100 * X ^ 3 by simp only [map_ofNat]; ring,
    show (1 - X + 11 * X ^ 2 + 1000 * X ^ 3 - 11000 * X ^ 4 + 10000 * X ^ 5 : PowerSeries ℚ) = 1 - X + C 11 * X ^ 2 + C 1000 * X ^ 3 - C 11000 * X ^ 4 + C 10000 * X ^ 5 by simp only [map_ofNat]]
  simp [mul_sub, mul_add, ← mul_assoc, mul_comm _ (C _), coeff_mul_X_pow', coeff_one, coeff_X]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [closed, h0, h1, h2] <;> norm_num
  ring
