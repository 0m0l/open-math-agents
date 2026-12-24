import OMAReductions.R_oeis_a399743_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R2_H3

open Finset

private theorem ico_split_left (k m : ℕ) (h : k < m) (f : ℕ → ℤ) :
    ∑ j ∈ Ico k m, f j = f k + ∑ j ∈ Ico (k + 1) m, f j := by
  have heq : Ico k m = insert k (Ico (k + 1) m) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hnot : k ∉ Ico (k + 1) m := by simp
  rw [heq, sum_insert hnot]

private theorem center_choose_double (n : ℕ) :
    ((2 * n + 2).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose n : ℤ) := by
  have h1 : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
    Nat.choose_succ_succ (2 * n + 1) n
  have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    have hsym := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
    simpa only [show 2 * n + 1 - n = n + 1 by omega] using hsym
  rw [h1, h2]
  push_cast
  ring

private theorem even_to_odd_step (n : ℕ) (z : ℕ → ℤ) :
    ∑ k ∈ range (n + 2), z k * ((2 * n + 2).choose k : ℤ) =
      ∑ k ∈ range (n + 1),
        (z k + if k + 1 = n + 1 then 2 * z (n + 1) else z (k + 1)) * ((2 * n + 1).choose k : ℤ) := by
  rw [sum_range_succ (fun k => z k * ((2 * n + 2).choose k : ℤ)) (n + 1)]
  rw [sum_range_succ' (fun k => z k * ((2 * n + 2).choose k : ℤ)) n]
  rw [center_choose_double n]
  have hpascal : ∀ k : ℕ,
      z (k + 1) * ((2 * n + 2).choose (k + 1) : ℤ) =
        z (k + 1) * ((2 * n + 1).choose k : ℤ) + z (k + 1) * ((2 * n + 1).choose (k + 1) : ℤ) := by
    intro k
    have hc : (2 * n + 2).choose (k + 1) = (2 * n + 1).choose k + (2 * n + 1).choose (k + 1) :=
      Nat.choose_succ_succ (2 * n + 1) k
    rw [hc, Nat.cast_add]
    ring
  simp_rw [hpascal, sum_add_distrib]
  simp_rw [add_mul]
  rw [sum_add_distrib]
  rw [sum_range_succ' (fun k => z k * ((2 * n + 1).choose k : ℤ)) n]
  rw [sum_range_succ (fun k => (if k + 1 = n + 1 then 2 * z (n + 1) else z (k + 1)) * ((2 * n + 1).choose k : ℤ)) n]
  have hinner : (∑ k ∈ range n,
      (if k + 1 = n + 1 then 2 * z (n + 1) else z (k + 1)) * ((2 * n + 1).choose k : ℤ)) =
      ∑ k ∈ range n, z (k + 1) * ((2 * n + 1).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    have hne : k + 1 ≠ n + 1 := by have := mem_range.mp hk; omega
    rw [if_neg hne]
  rw [hinner, if_pos rfl]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  ring

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R2.H3 := by
  intro m hm u c hum
  let z : ℕ → ℤ := fun k =>
    if k < m then (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c)
    else if k = m then c else 0
  change z m = c ∧
    (∀ k < m, z k + (if k + 1 = m then 2 * z m else z (k + 1)) = u k) ∧
    (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
      ∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ)
  have hzm : z m = c := by simp [z]
  have hadj : ∀ k < m, z k + (if k + 1 = m then 2 * z m else z (k + 1)) = u k := by
    intro k hk
    by_cases h1 : k + 1 = m
    · have hsing : Ico k m = {k} := by
        ext x
        simp only [mem_Ico, mem_singleton]
        omega
      have hzk : z k = u k - 2 * c := by
        dsimp only [z]
        rw [if_pos hk, hsing, sum_singleton, show m - k = 1 by omega]
        simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
        ring
      rw [if_pos h1, hzm, hzk]
      ring
    · have hk1 : k + 1 < m := by omega
      have hzk : z k = u k + (∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c) := by
        dsimp only [z]
        rw [if_pos hk, ico_split_left k m hk]
        simp only [Nat.sub_self, pow_zero, one_mul]
      have hzk1 : z (k + 1) = (∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - (k + 1)) * u j) + (-1 : ℤ) ^ (m - (k + 1)) * (2 * c) := by
        dsimp only [z]
        rw [if_pos hk1]
      have htail : (∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * u j) =
          - (∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - (k + 1)) * u j) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        have hkj : k + 1 ≤ j := (mem_Ico.mp hj).1
        rw [show j - k = (j - (k + 1)) + 1 by omega, pow_succ]
        ring
      have hpow : (-1 : ℤ) ^ (m - k) * (2 * c) = - ((-1 : ℤ) ^ (m - (k + 1)) * (2 * c)) := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [if_neg h1, hzk, hzk1, htail, hpow]
      ring
  refine ⟨hzm, hadj, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
  have hsub : n + 1 - 1 = n := by omega
  rw [show n + 1 + 1 = n + 2 by omega, h2n, hsub, even_to_odd_step n z]
  have hu_eq : (∑ k ∈ range (n + 1),
      (z k + if k + 1 = n + 1 then 2 * z (n + 1) else z (k + 1)) * ((2 * n + 1).choose k : ℤ)) =
      ∑ k ∈ range (n + 1), u k * ((2 * n + 1).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [hadj k (mem_range.mp hk)]
  rw [hu_eq]
  exact Fib743.adjacent_exchange n u hum

end OMA.P_oeis_a399743_R1_H1_R2_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R2.H3 :=
  OMA.P_oeis_a399743_R1_H1_R2_H3.prove_h3
