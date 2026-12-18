-- Credit: @zhibuzhibu
import OMAStatements.S_mo_511838

namespace OMA.Work

def smallSum (c : ℕ → ℕ) : ℕ :=
  180 * c 2 + 120 * c 3 + 90 * c 4 + 72 * c 5 + 60 * c 6 +
    45 * c 8 + 40 * c 9 + 36 * c 10 + 30 * c 12

def total (c : ℕ → ℕ) : ℕ :=
  77 * smallSum c + 3960 * c 7 + 2520 * c 11

lemma interval12 : Finset.Icc 2 12 =
    ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
  decide

lemma scaled_sum (c : ℕ → ℕ) :
    (27720 : ℚ) * OMA.S_mo_511838.sumOf c 12 = (total c : ℚ) := by
  norm_num [OMA.S_mo_511838.sumOf, interval12, total, smallSum,
    Nat.cast_add, Nat.cast_mul]
  <;> ring

lemma smallSum_gap (c : ℕ → ℕ) :
    smallSum c ≠ 14 ∧ smallSum c ≠ 28 ∧ smallSum c ≠ 42 := by
  dsimp [smallSum]
  omega

lemma total_bound (c : ℕ → ℕ) (h : total c < 27720) :
    total c ≤ 27713 := by
  by_contra hn
  have hlo : 27714 ≤ total c := by omega
  have h7 : c 7 ≤ 6 := by
    dsimp [total] at h
    omega
  have h11 : c 11 ≤ 10 := by
    dsimp [total] at h
    omega
  let d := 27720 - total c
  have hd1 : 1 ≤ d := by omega
  have hd6 : d ≤ 6 := by omega
  have heq : 77 * smallSum c + 3960 * c 7 + 2520 * c 11 + d = 27720 := by
    change total c + d = 27720
    omega
  have hr7 : (5 * c 7 + d) % 7 = 0 := by omega
  have hr11 : (c 11 + d) % 11 = 0 := by omega
  have hgap := smallSum_gap c
  interval_cases d <;> omega

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  constructor
  · norm_num [OMA.S_mo_511838.sumOf, OMA.Work.interval12, OMA.S_mo_511838.best]
  · intro c hc
    have hs := OMA.Work.scaled_sum c
    have hn : (OMA.Work.total c : ℚ) < 27720 := by linarith
    have hn' : OMA.Work.total c < 27720 := by exact_mod_cast hn
    have hb := OMA.Work.total_bound c hn'
    have hb' : (OMA.Work.total c : ℚ) ≤ 27713 := by exact_mod_cast hb
    linarith
