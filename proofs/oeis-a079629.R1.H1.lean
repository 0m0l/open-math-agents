import OMAReductions.R_oeis_a079629_R1
import Mathlib

/-! Finite half: for each twin prime pair `(p, p + 2)` with `p ≤ 300` a twin pair `(r, r + 2)` with
`p^2 < r` and `r + 2 < (p+2)^2` is listed; the table is checked by `decide +kernel` with a
trial-division test proved equal to `Nat.Prime`. -/

namespace A079629R1H1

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


def T : List ℕ := [0, 0, 0, 11, 0, 29, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 311, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5099, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10271, 0, 0, 0, 0, 0, 11489, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18911, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32057, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36527, 0, 0, 0, 0, 0, 38921, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51719, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72467, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78977, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def ok (p : ℕ) : Bool :=
  !(ptest p && ptest (p + 2)) ||
    (ptest (T.getD p 0) && ptest (T.getD p 0 + 2) && decide (p ^ 2 < T.getD p 0) &&
      decide (T.getD p 0 + 2 < (p + 2) ^ 2))

set_option maxHeartbeats 0 in
theorem hall : (List.range 301).all ok = true := by decide +kernel

end A079629R1H1

open A079629R1H1 in
theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  intro p hp h1 h2
  have h := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
  · exact absurd ((ptest_iff p).mpr h1) (by simp [h])
  · exact absurd ((ptest_iff (p + 2)).mpr h2) (by simp [h])
  · exact ⟨_, (ptest_iff _).mp h3, (ptest_iff _).mp h4, h5, h6⟩
