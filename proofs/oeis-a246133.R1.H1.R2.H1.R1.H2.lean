import OMAReductions.R_oeis_a246133_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Use p! times the desired binomial congruence and then test modulo p^6.
This needs no modular cancellation. Both products are evaluated using
a balanced multiplication tree. In a block of sixteen factors, pair the
outermost terms to give eight translates of the same quadratic.
-/
namespace CentralProducts

private def small (a : ℕ) : ℕ :=
  let t := a * (a + 15)
  (((t * (t + 14)) * ((t + 26) * (t + 36))) * (((t + 44) * (t + 50)) * ((t + 54) * (t + 56))))

private theorem small_eq (a : ℕ) : small a = a.ascFactorial 16 := by
  unfold small
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private def tree : ℕ → ℕ → ℕ
  | 0, a => small a
  | k+1, a => tree k a * tree k (a + 16 * 2^k)

private theorem tree_eq (k a : ℕ) : tree k a = a.ascFactorial (16 * 2^k) := by
  induction k generalizing a with
  | zero => simpa only [tree, pow_zero, mul_one] using small_eq a
  | succ k ih =>
    rw [tree, ih, ih, Nat.ascFactorial_mul_ascFactorial]
    congr 1
    ring

private def span (k a : ℕ) : ℕ :=
  if k < 4 then a.ascFactorial (2^k) else tree (k-4) a

private theorem span_eq (k a : ℕ) : span k a = a.ascFactorial (2^k) := by
  unfold span
  split
  · rfl
  · rename_i h
    rw [tree_eq]
    have hpow : 16 * 2^(k-4) = (2:ℕ)^k := by
      rw [show (16:ℕ) = 2^4 by decide, ← pow_add, show 4 + (k-4) = k by omega]
    rw [hpow]

private def allBlocks : List ℕ → ℕ → ℕ
  | [], _ => 1
  | k::ks, a => span k a * allBlocks ks (a+2^k)

private theorem blocks_eq (ks : List ℕ) (a : ℕ) :
    allBlocks ks a = a.ascFactorial (ks.map (fun k => (2:ℕ)^k)).sum := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [allBlocks, span_eq, ih, Nat.ascFactorial_mul_ascFactorial, List.map_cons, List.sum_cons]

private theorem exclude (p : ℕ) (hp : 0 < p) (ks : List ℕ)
    (hs : (ks.map (fun k => (2:ℕ)^k)).sum = p)
    (ht : 2 * allBlocks ks 1 % (p^6) ≠ allBlocks ks (p+1) % (p^6)) :
    ¬ p^6 ∣ Nat.centralBinom p - 2 := by
  intro hd
  have h := (Nat.modEq_iff_dvd' (Nat.two_le_centralBinom p hp)).mpr hd
  have ht' := h.mul_left p.factorial
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul p, ← Nat.ascFactorial_eq_factorial_mul_choose] at ht'
  apply ht
  rw [blocks_eq, blocks_eq, hs, Nat.one_ascFactorial, mul_comm 2]
  exact ht'

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 8192 in
private theorem case16843 : ¬ 16843^6 ∣ Nat.centralBinom 16843 - 2 :=
  exclude 16843 (by decide) [14, 8, 7, 6, 3, 1, 0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 8192 in
private theorem case2124679 : ¬ 2124679^6 ∣ Nat.centralBinom 2124679 - 2 :=
  exclude 2124679 (by decide) [20, 20, 14, 13, 11, 9, 8, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)

end CentralProducts

open CentralProducts

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R2_H1_R1.H2 := by
  rintro p (rfl | rfl)
  · exact case16843
  · exact case2124679
