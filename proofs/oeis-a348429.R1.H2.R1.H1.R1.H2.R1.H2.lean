import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a348429.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a348429.R1.H2.R1.H1.R1.H2.R1
-- Credit: @minimumnz
-- H2 := ∀ m k : ℕ, 60 < m → m ≤ 100 → 21 ≤ k → k ≤ 40 → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)
namespace PalBand

-- Structural fuel avoids reducing well-founded recursion on very large arguments.
def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, n => if n = 0 then [] else n%10 :: decimal d (n/10)

lemma correct (d n : ℕ) (h : n < 10^d) : decimal d n = Nat.digits 10 n := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero] at h
    rw [show n = 0 by omega, Nat.digits_zero, decimal]
  | succ d ih =>
    by_cases hn : n = 0
    · simp [decimal, hn]
    rw [decimal, if_neg hn, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn),
      ih (n/10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rwa [← pow_succ]))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma test :
    ∀ i : Fin 40, ∀ j : Fin 20,
      let n := (i.val + 61)^(j.val + 21)
      n < 10^81 ∧ (decimal 81 n).reverse ≠ decimal 81 n := by
  decide +kernel
end PalBand
theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro m k hm hM hk hK _
  have h := PalBand.test ⟨m-61,by omega⟩ ⟨k-21,by omega⟩
  dsimp only at h
  simp only [Nat.sub_add_cancel (show 61 ≤ m by omega), Nat.sub_add_cancel hk] at h
  unfold OMA.S_oeis_a348429.IsPalindrome
  rw [← PalBand.correct 81 _ h.1]
  exact h.2
