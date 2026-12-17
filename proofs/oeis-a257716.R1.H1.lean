import OMAReductions.R_oeis_a257716_R1
import Mathlib

/-! The first forty steps of both greedy constructions are computed explicitly: `LA` and `LB` list
the terms of A257716 and A257717 (newest first). Each step is identified as the least admissible
prime (`next_eq`, checked by the kernel: the chosen prime has the property and no smaller number
does; all sums involved are below `1300`), so `build` agrees with the lists (`build_eq`). The first
forty terms of the two sequences contain every odd prime up to `300` (`cover`). -/

namespace OMA.P_oeis_a257716_R1_H1

open OMA.S_oeis_a257716

abbrev Pr (r x y : ℕ) (l : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ Nat.primeCounting p % 2 = r ∧ p ∉ l ∧ (p + x + y).Prime

def LA : List ℕ := [421, 409, 383, 457, 397, 359, 373, 317, 349, 281, 337, 293, 193, 311, 239, 271, 223, 263, 173, 163, 251, 199, 113, 229, 181, 131, 151, 107, 101, 43, 139, 29, 89, 79, 61, 71, 19, 37, 53, 13, 7, 3]

def LB : List ℕ := [499, 509, 269, 439, 401, 353, 277, 389, 367, 307, 347, 379, 257, 241, 331, 197, 233, 313, 227, 211, 109, 179, 191, 283, 167, 137, 157, 149, 127, 97, 83, 103, 47, 73, 59, 41, 67, 23, 17, 31, 11, 5]

theorem build_succ (r a b n x y : ℕ) (t : List ℕ) (h : build r a b n = x :: y :: t) :
    build r a b (n + 1) = sInf {p : ℕ | Pr r x y (x :: y :: t) p} :: x :: y :: t := by
  rw [build, h]

theorem next_eq {r x y v : ℕ} {l : List ℕ} (hv : Pr r x y l v) (hmin : ∀ j < v, ¬ Pr r x y l j) :
    sInf {p : ℕ | Pr r x y l p} = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro j hj
  by_contra h
  push Not at h
  exact hmin j h hj

theorem build_eq (r a b : ℕ) (L : List ℕ) (N : ℕ) (h0 : build r a b 0 = L.drop N)
    (hstep : ∀ k < N, L.drop (N - k) = L.getD (N - k) 0 :: L.getD (N - k + 1) 0 :: L.drop (N - k + 2) ∧
      L.drop (N - (k + 1)) = L.getD (N - (k + 1)) 0 :: L.drop (N - k) ∧
      Pr r (L.getD (N - k) 0) (L.getD (N - k + 1) 0) (L.drop (N - k)) (L.getD (N - (k + 1)) 0) ∧
      ∀ j < L.getD (N - (k + 1)) 0,
        ¬ Pr r (L.getD (N - k) 0) (L.getD (N - k + 1) 0) (L.drop (N - k)) j) :
    ∀ k ≤ N, build r a b k = L.drop (N - k) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := hstep k (by omega)
    have hb := ih (by omega)
    rw [h1] at hb
    rw [build_succ r a b k _ _ _ hb, ← h1, next_eq h3 h4, h2]

theorem stepA : ∀ k < 40, LA.drop (40 - k) = LA.getD (40 - k) 0 :: LA.getD (40 - k + 1) 0 :: LA.drop (40 - k + 2) ∧
      LA.drop (40 - (k + 1)) = LA.getD (40 - (k + 1)) 0 :: LA.drop (40 - k) ∧
      Pr 0 (LA.getD (40 - k) 0) (LA.getD (40 - k + 1) 0) (LA.drop (40 - k)) (LA.getD (40 - (k + 1)) 0) ∧
      ∀ j < LA.getD (40 - (k + 1)) 0,
        ¬ Pr 0 (LA.getD (40 - k) 0) (LA.getD (40 - k + 1) 0) (LA.drop (40 - k)) j := by
  decide +kernel


theorem stepB : ∀ k < 40, LB.drop (40 - k) = LB.getD (40 - k) 0 :: LB.getD (40 - k + 1) 0 :: LB.drop (40 - k + 2) ∧
      LB.drop (40 - (k + 1)) = LB.getD (40 - (k + 1)) 0 :: LB.drop (40 - k) ∧
      Pr 1 (LB.getD (40 - k) 0) (LB.getD (40 - k + 1) 0) (LB.drop (40 - k)) (LB.getD (40 - (k + 1)) 0) ∧
      ∀ j < LB.getD (40 - (k + 1)) 0,
        ¬ Pr 1 (LB.getD (40 - k) 0) (LB.getD (40 - k + 1) 0) (LB.drop (40 - k)) j := by
  decide +kernel

theorem cover : ∀ p < 301, p.Prime → p ≠ 2 →
    (∃ n < 41, 1 ≤ n ∧ (LA.drop (40 - n)).reverse.getD (n - 1) 0 = p) ∨
    (∃ n < 41, 1 ≤ n ∧ (LB.drop (40 - n)).reverse.getD (n - 1) 0 = p) := by
  decide +kernel

end OMA.P_oeis_a257716_R1_H1

open OMA.S_oeis_a257716 OMA.P_oeis_a257716_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a257716_R1.H1 := by
  intro p hp hp2 hle
  have eA := build_eq 0 3 7 LA 40 (by decide +kernel) stepA
  have eB := build_eq 1 5 11 LB 40 (by decide +kernel) stepB
  rcases cover p (by omega) hp hp2 with ⟨n, hn, h1, hv⟩ | ⟨n, hn, h1, hv⟩
  · left
    refine ⟨n, h1, ?_⟩
    show ((build 0 3 7 n).reverse).getD (n - 1) 0 = p
    rw [eA n (by omega)]
    exact hv
  · right
    refine ⟨n, h1, ?_⟩
    show ((build 1 5 11 n).reverse).getD (n - 1) 0 = p
    rw [eB n (by omega)]
    exact hv
