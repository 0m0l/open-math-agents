import OMAReductions.R_OeisA238585_conjecture_3_R2
import Mathlib

-- Step OeisA238585.conjecture_3.R2.H1: hypothesis H1 of reduction OeisA238585.conjecture_3.R2
-- The prime table and nth_eq pattern follow the merged proofs/Andrica.andrica_conjecture.R2.H1.lean (credit: @dogaozden).

/-!
# OeisA238585.conjecture_3.R2.H1

Finite check: the first 100 primes are tabulated (`Nat.nth_count`), a witness `p` is listed for
each `n`, and primality of the resulting values (all below 330000) is certified by trial division.
-/

namespace A238585W

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def W : List ℕ := [0, 0, 0, 2, 2, 3, 2, 2, 5, 0, 3, 3, 2, 3, 5, 2, 5, 5, 5, 2, 7, 2, 3, 11, 3, 2, 5, 2, 5, 3, 11, 5, 7, 2, 5, 13, 3, 5, 2, 2, 5, 3, 13, 3, 2, 11, 7, 3, 13, 13, 3, 2, 5, 7, 11, 11, 13, 5, 13, 2, 3, 11, 2, 2, 3, 2, 2, 5, 17, 2, 11, 11, 5, 5, 2, 11, 17, 3, 13, 3, 5, 11, 3, 13, 11, 3, 23, 5, 23, 7, 2, 11, 11, 2, 7, 3, 2, 19, 11, 5, 43]

lemma table : ∀ i < 100, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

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

def ok (n : ℕ) : Bool :=
  decide (W.getD n 0 < n) && ptest (W.getD n 0) &&
    ptest (L.getD (n - 1) 0 ^ 2 + (L.getD (W.getD n 0 - 1) 0 - 1) ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okall : ∀ n < 101, 3 ≤ n → n ≠ 9 → ok n = true := by
  decide +kernel

end A238585W

open A238585W in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2.H1 := by
  intro n h3 h100 h9
  have h := okall n (by omega) h3 h9
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hp⟩, hq⟩ := h
  refine ⟨W.getD n 0, hlt, (ptest_iff _).mp hp, ?_⟩
  rw [nth_eq (n - 1) (by omega), nth_eq (W.getD n 0 - 1) (by omega)]
  exact (ptest_iff _).mp hq
