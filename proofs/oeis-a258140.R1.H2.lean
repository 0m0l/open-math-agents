import OMAReductions.R_oeis_a258140_R1
import Mathlib

-- Step oeis-a258140.R1.H2: hypothesis H2 of reduction oeis-a258140.R1

/-!
The eight exceptional indices. For each `n`, a prime `p` with `p ^ 2 ≤ 6 n + 2` is at most
`6 n + 2 < 24480`, and the kernel checks that `6 n + 2 - p ^ 2` is never prime for any such `p`
(a prime `p` with `p ^ 2 > 6 n + 2` leaves no room for `q`), using a trial-division primality
test proved equal to `Nat.Prime`.
-/

namespace OMAa258140H2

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

def okn (n : ℕ) : Bool :=
  (List.range (6 * n + 3)).all (fun p => !(ptest p && decide (p ^ 2 ≤ 6 * n + 2) &&
    ptest (6 * n + 2 - p ^ 2)))

theorem all_ok : ([0, 1, 12, 28, 102, 117, 168, 4079] : List ℕ).all okn = true := by
  decide +kernel

end OMAa258140H2

open OMAa258140H2 in
theorem OMA.solution : OMA.R_oeis_a258140_R1.H2 := by
  unfold OMA.R_oeis_a258140_R1.H2
  rintro n hn ⟨p, q, hp, hq, he⟩
  have hn' : n ∈ ([0, 1, 12, 28, 102, 117, 168, 4079] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hn
  have h := List.all_eq_true.mp all_ok n hn'
  have hp2 : p ^ 2 ≤ 6 * n + 2 := by omega
  have hpl : p < 6 * n + 3 := by nlinarith [hp.two_le]
  have := List.all_eq_true.mp h p (List.mem_range.mpr hpl)
  have hq' : 6 * n + 2 - p ^ 2 = q := by omega
  simp [(ptest_iff p).mpr hp, hp2, hq', (ptest_iff q).mpr hq] at this
