import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3 (a = 1, m = 3k + 1, r = k)

Target: for `l ≥ 2`, `k ≥ 1`, no tie `N_k(3k+1) D_{k+1} = N_{k+1}(3k+1) D_k`, where
`N_r(m) = ∑_{i ≤ r} C(m, i)^l` and `D_r = ∑_{i ≤ r} C(r, i)^l`.

Proved completely in this reduction: the case `l = 2`. There `D_r = C(2r, r)` and
`(k + 1) D_{k+1} = 2 (2k + 1) D_k`, so a tie would give `(3k + 1) N_k = (k + 1) C(3k+1, k+1)^2`.
The ratio `C(3k+1, i) / C(3k+1, i+1) = (i + 1) / (3k + 1 - i) ≤ k / (2k + 2)` for `i < k` gives the
geometric prefix bound `(k + 2)(3k + 2) N_k ≤ (2k + 2)^2 C(3k+1, k)^2`, and then
`(k + 1)(k + 2)(3k + 2)(2k + 1)^2 - 4 (3k + 1)(k + 1)^3 = 4k^3 + 3k^2 > 0` shows
`(3k + 1) N_k < (k + 1) C(3k+1, k+1)^2`, a strict inequality.

Remaining hypotheses (numerically the sign of the difference is constant in `k` for `l = 2` and
changes only at small `k` for `l ≥ 3`):
* `H1`: the same no-tie statement for `l = 3`.
* `H2`: the same no-tie statement for `l ≥ 4`.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 3) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 3) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 3)


def H2 : Prop := ∀ l k : ℕ, 4 ≤ l → 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l)


lemma geom (k : ℕ) : ∀ j ≤ k,
    (k + 2) * (3 * k + 2) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 2 ≤
      (2 * k + 2) ^ 2 * ((3 * k + 1).choose j) ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp; nlinarith
  | succ j ih =>
    intro hj
    rw [sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have hc := Nat.choose_succ_right_eq (3 * k + 1) j
    have h2 : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have ht : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      calc (2 * k + 2) * (3 * k + 1).choose j ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := hc.symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have h3 := Nat.mul_le_mul h2 h2
    nlinarith [h1, h3]

theorem tie_two : ∀ k : ℕ, 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 2) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 2) := by
  intro k hk
  have hg := geom k k le_rfl
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i) ^ 2) (k + 1), Nat.sum_range_choose_sq,
    Nat.sum_range_choose_sq]
  have hD := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at hD
  have hc := Nat.choose_succ_right_eq (3 * k + 1) k
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hc
  have hc0 : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  generalize ∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ 2 = N at *
  generalize (3 * k + 1).choose (k + 1) = c1 at *
  generalize (3 * k + 1).choose k = c at *
  have hB : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  generalize (2 * k).choose k = B0 at *
  generalize (2 * (k + 1)).choose (k + 1) = B1 at *
  have key : (3 * k + 1) * N < (k + 1) * c1 ^ 2 := by
    have hpos : 0 < (k + 2) * (3 * k + 2) * (k + 1) ^ 2 := by positivity
    refine Nat.lt_of_mul_lt_mul_right (a := (k + 2) * (3 * k + 2) * (k + 1) ^ 2) ?_
    have e : (k + 1) * c1 ^ 2 * ((k + 2) * (3 * k + 2) * (k + 1) ^ 2) =
        (k + 1) * (k + 2) * (3 * k + 2) * (c * (2 * k + 1)) ^ 2 := by rw [← hc]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul_left ((3 * k + 1) * (k + 1) ^ 2) hg, mul_pos (mul_pos hc0 hc0) (by positivity : 0 < (k + 1) * (4 * k ^ 3 + 3 * k ^ 2))]
  apply ne_of_lt
  refine Nat.lt_of_mul_lt_mul_left (a := k + 1) ?_
  nlinarith [key, hD]

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 l k hl hk
  rcases (by omega : l = 2 ∨ l = 3 ∨ 4 ≤ l) with rfl | rfl | h4
  · exact tie_two k hk
  · exact h1 k hk
  · exact h2 l k h4 hk

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1
