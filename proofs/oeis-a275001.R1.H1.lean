import OMAReductions.R_oeis_a275001_R1
import Mathlib

/-!
# oeis-a275001.R1.H1: 24 ≤ n ≤ 300 is a sum of at most 8 squares of primes

A depth-bounded Boolean search over the primes up to 17 is evaluated by the kernel.
-/

namespace A275001H1

def PL : List ℕ := [17, 13, 11, 7, 5, 3, 2]

lemma PL_prime : ∀ p ∈ PL, p.Prime := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def rep : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k + 1, n => n == 0 || PL.any fun p => decide (p ^ 2 ≤ n) && rep k (n - p ^ 2)

lemma rep_sound : ∀ k n, rep k n = true →
    ∃ j : ℕ, j ≤ k ∧ ∃ p : Fin j → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [rep, beq_iff_eq] at h
    exact ⟨0, le_rfl, Fin.elim0, fun i => i.elim0, by simp [h]⟩
  | succ k ih =>
    intro n h
    simp only [rep, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨p, hp, hle, hr⟩
    · exact ⟨0, Nat.zero_le _, Fin.elim0, fun i => i.elim0, by simp [h]⟩
    · obtain ⟨j, hj, q, hq, hs⟩ := ih _ hr
      refine ⟨j + 1, by omega, Fin.cons p q, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using PL_prime p hp
        · simpa using hq i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega

def allok : Bool := (List.range 301).all fun n => decide (n ≤ 23) || rep 8 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A275001H1

theorem OMA.solution : OMA.R_oeis_a275001_R1.H1 := by
  intro n h300 h23
  have h := A275001H1.allok_true
  simp only [A275001H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h n (by omega) with h0 | h0
  · omega
  · exact A275001H1.rep_sound 8 n h0
