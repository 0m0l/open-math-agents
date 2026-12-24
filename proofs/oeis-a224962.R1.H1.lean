import OMAReductions.R_oeis_a224962_R1
import Mathlib

-- Step oeis-a224962.R1.H1: hypothesis H1 of reduction oeis-a224962.R1

/-!
Finite range `3 ≤ p ≤ 500`. A Boolean search over `q < p`, with a trial-division primality
test proved equal to `Nat.Prime`, is evaluated by the kernel for every prime `p` in the range.
-/

namespace OMAa224962H1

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

def okp (p : ℕ) : Bool :=
  (List.range p).any (fun q => ptest q && ptest (p * q + (p + q)))

theorem all_ok : (List.range 501).all (fun p => decide (p < 3) || !ptest p || okp p) = true := by
  decide +kernel

end OMAa224962H1

open OMAa224962H1 in
theorem OMA.solution : OMA.R_oeis_a224962_R1.H1 := by
  unfold OMA.R_oeis_a224962_R1.H1
  intro p hp h3 h500
  have h := List.all_eq_true.mp all_ok p (List.mem_range.mpr (by omega))
  have hpt : ptest p = true := (ptest_iff p).mpr hp
  have hn : okp p = true := by simpa [show ¬ p < 3 by omega, hpt] using h
  obtain ⟨q, hq, hqq⟩ := List.any_eq_true.mp hn
  simp only [Bool.and_eq_true, ptest_iff] at hqq
  exact ⟨q, hqq.1, List.mem_range.mp hq, hqq.2⟩
