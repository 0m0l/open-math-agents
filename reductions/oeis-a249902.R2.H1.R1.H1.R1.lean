import OMAReductions.R_oeis_a249902_R2_H1_R1

/-!
# A249902, the branch with eleven dividing the exponent
Credit: @Deldor14

The five residues imply 30 divides k. Together with 11 dividing k this
leaves k = 330t. On 1752 ≤ k ≤ 200000, the indices run from 6 to 606.
A single divisor column is checked against all four possible obstructions.
Zero entries are justified by the original congruences or the explicit
exception list. The code computing the column is not trusted.
Progression certificate method adapted from the earlier finite table by @bennybuoy:
https://github.com/lefttosolve2/open-math-agents/blob/2bb8ebd06f8e0fb525c9c6481829f5a08854353c/reductions/oeis-a249902.R2.lean
-/

namespace OMA.R_oeis_a249902_R2_H1_R1_H1_R1

private lemma exclude {n q : ℕ} (h : n.Prime) (hq : 1 < q ∧ q < n ∧ n % q = 0) : False :=
  (Nat.prime_def_lt'.mp h).2 q hq.1 hq.2.1 (Nat.dvd_of_mod_eq_zero hq.2.2)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite_sieve (k : ℕ) (lo : 1752 ≤ k) (hi : k ≤ 200000)
    (hr : k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ))
    (h8 : k % 8 ≠ 2) (h11 : k % 11 = 0)
    (p : (k + 1).Prime) (l : (2 * 3^k - 1).Prime) (u : (2 * 3^k + 1).Prime)
    (s : ((3^(k+1) - 1)/2).Prime) : k = 24420 ∨ k = 118800 ∨ k = 142230 ∨ k = 174240 ∨ k = 199320 := by
  have h30 : k % 30 = 0 := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 30 ∣ 210)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h|h|h|h|h <;> rw [h]
  have h330 : 330 ∣ k :=
    (show Nat.Coprime 30 11 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero h30) (Nat.dvd_of_mod_eq_zero h11)
  let qs : List ℕ :=
    [0, 4657, 0, 0, 627119, 43573, 17, 0, 2731, 0, 125201, 0, 13, 64553, 0,
     0, 0, 223, 89, 0, 926657, 0, 27673, 0, 59, 13, 59, 0, 0, 137,
     0, 0, 251, 61, 43, 0, 83, 0, 13, 0, 17, 499, 0, 0, 0,
     809, 131, 0, 71, 0, 431, 0, 113, 59, 223, 0, 0, 17, 0, 0,
     23, 2203, 2411, 0, 13, 0, 257, 0, 0, 53, 0, 0, 0, 29, 17,
     0, 3331, 0, 19, 0, 101, 47, 113, 0, 0, 59, 0, 0, 67, 107,
     13, 0, 908081, 0, 61, 0, 41, 19, 0, 0, 0, 6833, 29, 0, 31,
     0, 23, 0, 17, 167, 55677497, 0, 0, 173, 0, 0, 13, 283, 151, 0,
     43, 0, 53, 0, 499, 17, 0, 0, 0, 13, 37, 0, 127, 0, 47,
     0, 113, 41, 2939, 0, 0, 139, 0, 0, 59, 2689, 103, 0, 647, 0,
     47, 0, 23, 137, 0, 0, 0, 251, 1097, 0, 29, 0, 665293, 0, 113,
     137, 31, 0, 0, 59, 0, 0, 233, 19, 191, 0, 17, 0, 41, 0,
     2863697, 13, 0, 0, 0, 5569, 498691, 0, 73, 0, 71, 0, 19, 17, 13,
     0, 0, 31, 0, 0, 157, 8297, 83, 0, 37, 0, 43, 0, 27961, 11329,
     0, 0, 0, 857, 79, 0, 61, 0, 29, 0, 13, 23, 67, 0, 0,
     20807, 0, 0, 31, 3881, 19, 0, 251, 0, 1777, 0, 171473, 127, 0, 0,
     0, 37, 223, 0, 17, 0, 13, 0, 109, 19, 2211919, 0, 0, 127, 0,
     0, 59, 229, 127, 0, 41, 0, 59, 0, 108247, 47, 0, 0, 0, 151,
     102043, 0, 13, 0, 564103, 0, 29, 61, 17, 0, 0, 53, 0, 0, 24391,
     13, 173, 0, 47, 0, 23, 0, 43, 79, 0, 0, 0, 977, 13, 0,
     127, 0, 8191, 0, 113, 29, 19, 0, 0, 18199, 0, 0, 17, 23, 59,
     0, 3527, 0, 4513, 0, 83, 31, 0, 0, 0, 19, 331, 0, 158759, 0,
     227, 0, 71, 4079, 29, 0, 0, 13, 0, 0, 227, 307, 41, 0, 19,
     0, 17, 0, 197, 193, 0, 0, 0, 13857619, 0, 0, 67, 0, 167, 0,
     269, 281, 16729, 0, 0, 191, 0, 0, 83, 47, 167, 0, 79, 0, 89,
     0, 13, 97, 0, 0, 0, 359, 19, 0, 179, 0, 257, 0, 113, 13,
     14588369, 0, 0, 1487, 0, 0, 128382299, 17, 439, 0, 1607773, 0, 13, 0, 233,
     23, 0, 0, 0, 3331, 107, 0, 2273, 0, 17, 0, 47, 1753, 1787, 0,
     0, 29, 0, 0, 41, 0, 37, 0, 13, 0, 59, 0, 251, 277, 0,
     0, 0, 137, 107, 0, 53, 0, 163, 0, 113, 31, 283, 0, 0, 47,
     0, 0, 3833, 2089, 13, 0, 499, 0, 19, 0, 61, 223, 0, 0, 0,
     17, 109, 0, 127, 0, 2833, 0, 233, 58043, 23, 0, 0, 19, 0, 0,
     13, 2689, 17, 0, 101, 0, 229, 0, 59, 127, 0, 0, 0, 13, 1327,
     0, 19, 0, 59, 0, 37, 7823, 4937, 0, 0, 137, 0, 0, 29, 5209,
     47, 0, 199, 0, 157, 0, 17, 107, 0, 0, 0, 61, 0, 0, 167,
     0, 419, 0, 113, 1427, 79, 0, 0, 17, 0, 0, 383, 29, 31, 0,
     283, 0, 193, 0, 107, 13, 0, 0, 0, 1881329, 17, 0, 89, 0, 181,
     0, 191, 47, 13, 0, 0, 929, 0, 0, 137, 347, 23, 0, 32353, 0,
     131, 0, 19, 127, 0, 0, 0, 2308693, 439, 0, 20873, 0, 61, 0, 13,
     101, 347, 0, 0, 23, 0, 0, 1319, 43, 389, 0, 257, 0, 0, 0,
     31]
  have sweep : ∀ i : Fin 601,
      let j := 330 * (i.val + 6)
      let q := qs[i.val]!
      j % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) → j % 8 ≠ 2 →
      (j = 24420 ∨ j = 118800 ∨ j = 142230 ∨ j = 174240 ∨ j = 199320) ∨
      (1 < q ∧ q < j+1 ∧ (j+1)%q = 0) ∨
      (1 < q ∧ q < 2*3^j-1 ∧ (2*3^j-1)%q = 0) ∨
      (1 < q ∧ q < 2*3^j+1 ∧ (2*3^j+1)%q = 0) ∨
      (1 < q ∧ q < (3^(j+1)-1)/2 ∧ ((3^(j+1)-1)/2)%q = 0) := by
    unfold qs
    decide +kernel
  obtain ⟨t, ht⟩ := h330
  let i : Fin 601 := ⟨t-6, by omega⟩
  have eq : 330 * (i.val + 6) = k := by dsimp [i]; omega
  have cert := sweep i
  dsimp only at cert
  rw [eq] at cert
  rcases cert hr h8 with e|e|e|e|e
  · exact e
  · exact (exclude p e).elim
  · exact (exclude l e).elim
  · exact (exclude u e).elim
  · exact (exclude s e).elim

/-- Only these five explicit exponents remain in the bounded interval. -/
def H1 : Prop := ∀ k : ℕ, (k = 24420 ∨ k = 118800 ∨ k = 142230 ∨ k = 174240 ∨ k = 199320) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime

/-- Unbounded remainder of this branch. -/
def H2 : Prop := ∀ k : ℕ, 200000 < k →
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    k % 8 ≠ 2 → k % 11 = 0 →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ¬ ((3^(k+1)-1)/2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R2_H1_R1.H1 := by
  intro small large k hk hr h8 h11 p l u s
  rcases le_or_gt k 200000 with h|h
  · exact small k (finite_sieve k hk h hr h8 h11 p l u s) l u s
  · exact large k h hr h8 h11 p l u s

end OMA.R_oeis_a249902_R2_H1_R1_H1_R1
