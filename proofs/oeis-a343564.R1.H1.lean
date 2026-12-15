import OMAReductions.R_oeis_a343564_R1
import Mathlib

/-! Finite half: `a n` is computed for `n ≤ 120` by `decide +kernel` after replacing the primality
tests in its defining filter by a trial-division test proved equal to `Nat.Prime`. -/

namespace A343564R1H1

open OMA.S_oeis_a343564

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def a' (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (2 * n)).filter (fun p => ptest p = true ∧ ptest (2 * n - p) = true),
    (2 * n) % p

theorem a_eq (n : ℕ) : a n = a' n := by
  unfold a a'
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [ptest_iff, ptest_iff]

def ok (n : ℕ) : Bool :=
  decide (n = 0) || (decide (a' n ≤ n) == decide (n ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ)))

set_option maxHeartbeats 0 in
theorem hall : (List.range 121).all ok = true := by decide +kernel

end A343564R1H1

open A343564R1H1 in
theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n h120 h1
  have h := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h
  rcases h with h | h
  · omega
  · rw [a_eq]
    exact h
