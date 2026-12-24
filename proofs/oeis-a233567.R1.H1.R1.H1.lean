import OMAReductions.R_oeis_a233567_R1_H1_R1
import Mathlib

/-! For each `2 < n ≤ 43`, `n ≠ 5`, the list `W` gives `(p, r)`: with `q = n - p`,
`p ^ 4 + φ(q) ^ 4` is prime, and `r ^ 2 + φ(n - r) ^ 2` is prime. Primality is certified by trial
division (`pr`, justified via `Nat.minFac`). -/

namespace OMA.P_oeis_a233567_R1_H1_R1_H1

/-- Trial division by the (ascending) list, stopping once `p * p > n`. -/
def noDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p * p then true else (n % p != 0) && noDiv n ps

theorem prime_of_noDiv (n : ℕ) (L : List ℕ) (hn : 2 ≤ n) (hs : L.Pairwise (· ≤ ·))
    (hall : ∀ q, q.Prime → q * q ≤ n → q ∈ L) (h : noDiv n L = true) : n.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have hmem := hall _ hq hsq
  have hdvd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  clear hall hnp
  induction L with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    simp only [noDiv] at h
    split_ifs at h with hlt
    · rcases List.mem_cons.mp hmem with heq | hin
      · rw [heq] at hsq
        exact absurd hlt (not_lt.mpr hsq)
      · have hp := hs.1 _ hin
        have hpp : p * p ≤ n.minFac * n.minFac := Nat.mul_le_mul hp hp
        exact absurd hlt (not_lt.mpr (le_trans hpp hsq))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases List.mem_cons.mp hmem with heq | hin
      · rw [heq] at hdvd
        exact h.1 hdvd
      · exact ih hs.2 h.2 hin

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691,
  701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887]

theorem PL_sorted : PL.Pairwise (· ≤ ·) := by
  decide +kernel

theorem PL_all_b : (List.range 903).all (fun q => PL.contains q || decide (q < 2) ||
    PL.any (fun p => decide (1 < p) && decide (p < q) && q % p == 0)) = true := by
  decide +kernel

theorem PL_all (q : ℕ) (hq : q < 903) (hp : q.Prime) : q ∈ PL := by
  have h := List.all_eq_true.mp PL_all_b q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | ⟨p, -, ⟨h1, h2⟩, h3⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h3) with h4 | h4 <;> omega

/-- `pr m` certifies that `m` is prime (for `m < 903 ^ 2`). -/
def pr (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 815409) && noDiv m PL

theorem prime_of_pr (m : ℕ) (h : pr m = true) : m.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hlt⟩, h⟩ := h
  apply prime_of_noDiv m PL hm PL_sorted _ h
  intro q hq hqq
  apply PL_all q _ hq
  by_contra hge
  push Not at hge
  have : 903 * 903 ≤ q * q := Nat.mul_le_mul hge hge
  omega

/-- Check `good` along a list of witnesses for consecutive values starting at `n0`. -/
def chk (good : ℕ → ℕ × ℕ → Bool) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => good n w && chk good (n + 1) ws

theorem chk_spec (good : ℕ → ℕ × ℕ → Bool) : ∀ (ws : List (ℕ × ℕ)) (n0 : ℕ),
    chk good n0 ws = true → ∀ i < ws.length, good (n0 + i) (ws.getD i (0, 0)) = true := by
  intro ws
  induction ws with
  | nil => intro n0 _ i hi; simp at hi
  | cons w ws ih =>
    intro n0 h i hi
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (n0 + 1) h.2 i (by simpa using hi)
      simpa [show n0 + (i + 1) = n0 + 1 + i by omega] using this

def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (n = 5) ||
    (decide (w.1 < n) && pr w.1 && pr (w.1 ^ 4 + Nat.totient (n - w.1) ^ 4) &&
      decide (w.2 < n) && pr w.2 && pr (w.2 ^ 2 + Nat.totient (n - w.2) ^ 2))

def W : List (ℕ × ℕ) := [(2, 2), (2, 2), (0, 0), (3, 3), (3, 3), (3, 5), (3, 3), (5, 5), (3, 5), (7, 5), (3, 5), (7, 3),
  (3, 5), (7, 11), (5, 5), (3, 3), (3, 3), (3, 5), (5, 5), (5, 5), (3, 3), (5, 5), (5, 3), (7, 7),
  (3, 3), (3, 3), (5, 5), (11, 17), (23, 7), (5, 5), (3, 3), (7, 5), (3, 5), (3, 3), (3, 5), (7, 13),
  (5, 5), (17, 5), (13, 13), (7, 5), (3, 5)]

theorem W_len : W.length = 41 := by
  decide +kernel

theorem W_chk : chk good 3 W = true := by
  decide +kernel

end OMA.P_oeis_a233567_R1_H1_R1_H1

open OMA.P_oeis_a233567_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a233567_R1_H1_R1.H1 := by
  intro n _ h2 h5 h43
  have hg := chk_spec good W 3 W_chk (n - 3) (by rw [W_len]; omega)
  rw [show 3 + (n - 3) = n by omega] at hg
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h5, false_or] at hg
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h6⟩, h7⟩, h8⟩ := hg
  refine ⟨⟨(W.getD (n - 3) (0, 0)).1, n - (W.getD (n - 3) (0, 0)).1, by omega, prime_of_pr _ h3,
    by omega, prime_of_pr _ h4⟩, (W.getD (n - 3) (0, 0)).2, prime_of_pr _ h7, h6,
    prime_of_pr _ h8⟩
