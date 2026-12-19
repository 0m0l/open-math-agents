import OMAReductions.R_oeis_a324296_R1

-- Credit: @yxchen-leo
-- A324296.R1.H1. The table starts at m = 2. Positions start at the units digit.
open OMA.S_oeis_a324296

namespace DecimalPairs

lemma sound (i n : ℕ) (big : 10 ≤ n / 10 ^ i)
    (eq : n / 10 ^ i % 10 = n / 10 ^ i / 10 % 10) : HasRepeat n := by
  induction i generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at big eq
    refine ⟨0, ?_, ?_⟩
    · rw [Nat.digits_eq_cons_digits_div (by decide) (show n ≠ 0 by omega),
          Nat.digits_eq_cons_digits_div (by decide) (show n / 10 ≠ 0 by omega)]
      simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) (show n ≠ 0 by omega),
          Nat.digits_eq_cons_digits_div (by decide) (show n / 10 ≠ 0 by omega)]
      simpa only [List.getD_cons_zero, List.getD_cons_succ] using eq
  | succ i ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at big eq
    have hn : n ≠ 0 := by
      intro hn
      simp [hn] at big
    obtain ⟨j, hj, hj'⟩ := ih (n / 10) big eq
    refine ⟨j + 1, ?_, ?_⟩
    · rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.length_cons]
      exact Nat.succ_lt_succ hj
    · rw [Nat.digits_eq_cons_digits_div (by decide) hn]
      simpa only [List.getD_cons_succ] using hj'

-- Each entry is (exponent, position). Correctness does not require minimality.
def table : List (ℕ × ℕ) :=
  [(16,2), (11,3), (8,2), (11,5), (5,1), (6,4), (6,0), (6,1), (2,0), (1,0),
   (2,0), (9,3), (3,0), (2,1), (4,2), (7,4), (5,4), (5,0), (2,0), (2,1),
   (1,0), (6,1), (4,1), (6,6), (5,4), (4,1), (8,1), (5,2), (2,0), (6,7),
   (5,2), (1,0), (2,2), (2,1), (3,2), (7,0), (2,0), (4,1), (2,0), (5,7),
   (3,0), (4,2), (1,0), (3,2), (2,1), (2,2), (3,4), (3,4), (2,0), (7,3),
   (4,3), (3,0), (6,3), (1,0), (4,2), (4,1), (2,2), (4,4), (2,0), (3,4),
   (2,0), (3,2), (3,0), (2,1), (1,0), (2,2), (3,2), (4,4), (2,0), (3,0),
   (7,0), (6,4), (3,1), (6,9), (2,1), (1,0), (3,1), (4,2), (2,0), (3,1),
   (3,4), (2,1), (5,4), (2,1), (4,3), (6,1), (1,0), (4,2), (2,0), (9,0),
   (3,0), (5,4), (2,2), (5,8), (3,4), (4,6), (3,2), (1,0), (1,0), (5,3),
   (5,9), (4,1), (3,5), (2,3), (2,3), (2,1), (2,1), (2,1), (1,1), (1,0),
   (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (2,0), (3,4),
   (1,0), (4,2), (3,2), (4,6), (3,3), (4,3), (6,2), (2,2), (2,0), (3,5),
   (3,2), (1,0), (4,6), (2,1), (6,4), (4,5), (2,0), (4,5), (2,0), (2,1),
   (3,0), (2,1), (1,0), (4,7), (3,4), (4,1), (5,3), (2,2), (2,0), (2,3),
   (3,3), (3,0), (3,2), (1,0), (2,1), (5,1), (3,3), (5,0), (2,0), (8,5),
   (2,0), (3,4), (3,0), (2,1), (1,0), (2,1), (2,1), (6,3), (2,0), (3,0),
   (3,1), (2,2), (4,5), (6,6), (3,1), (1,0), (4,7), (3,1), (2,0), (5,3),
   (2,3), (2,3), (2,3), (2,1), (4,4), (4,6), (1,0), (5,2), (2,0), (4,2),
   (3,0), (4,1), (5,1), (4,3), (6,11), (2,2), (3,5), (1,0), (1,0)]

def valid (a : ℕ) : Bool :=
  let ki := table.getD a (0,0)
  let z := (a + 2) ^ ki.1 / 10 ^ ki.2
  decide (1 ≤ ki.1 ∧ ki.1 ≤ 16 ∧ 10 ≤ z ∧ z % 10 = z / 10 % 10)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma all_valid : (List.range 199).all valid = true := by
  decide +kernel

lemma witness (a : ℕ) (ha : a < 199) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat ((a+2)^k) := by
  have h := List.all_eq_true.mp all_valid a (List.mem_range.mpr ha)
  unfold valid at h
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
  exact ⟨_, h1, h2, sound _ _ h3 h4⟩

end DecimalPairs

theorem OMA.solution : OMA.R_oeis_a324296_R1.H1 := by
  intro m hm hl
  simpa only [Nat.sub_add_cancel hl] using DecimalPairs.witness (m - 2) (by omega)
