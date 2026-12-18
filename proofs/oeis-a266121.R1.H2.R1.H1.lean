import OMAReductions.R_oeis_a266121_R1_H2_R1
import Mathlib

/-! The first twenty-two terms of A266121 are `1, 3, 5, 4, 2, 8, 9, 7, 12, 6, 14, 24, 11, 13, 20,
16, 10, 26, 40, 17, 15, 39`. Each term is identified as the least admissible value by a kernel
check (`next_eq`), so `terms 21` is the explicit list `L` below (newest first), and every
`m ≤ 16` is read off among the first twenty-one terms. -/

namespace OMA.P_oeis_a266121_R1_H2_R1_H1

open OMA.S_oeis_a266121

instance fibDec : DecidablePred Fibbinary := fun x => inferInstanceAs (Decidable (x &&& (2 * x) = 0))

def L : List ℕ := [39, 15, 17, 40, 26, 10, 16, 20, 13, 11, 24, 14, 6, 12, 7, 9, 8, 2, 4, 5, 3, 1]

theorem next_eq {l : List ℕ} {v : ℕ} (hv : 0 < v ∧ v ∉ l ∧ Fibbinary (1 + v * l.headD 0))
    (hmin : ∀ j < v, ¬ (0 < j ∧ j ∉ l ∧ Fibbinary (1 + j * l.headD 0))) : next l = v := by
  unfold next
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro j hj
  by_contra h
  push_neg at h
  exact hmin j h hj

theorem check : ∀ k < 21,
    (0 < L.getD (20 - k) 0 ∧ L.getD (20 - k) 0 ∉ L.drop (21 - k) ∧
      Fibbinary (1 + L.getD (20 - k) 0 * (L.drop (21 - k)).headD 0)) ∧
    (∀ j < L.getD (20 - k) 0, ¬ (0 < j ∧ j ∉ L.drop (21 - k) ∧
      Fibbinary (1 + j * (L.drop (21 - k)).headD 0))) ∧
    L.drop (20 - k) = L.getD (20 - k) 0 :: L.drop (21 - k) := by
  decide +kernel

theorem terms_eq : ∀ k, k ≤ 21 → terms k = L.drop (21 - k) := by
  intro k
  induction k with
  | zero => intro _; decide +kernel
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := check k (by omega)
    have e : terms (k + 1) = next (terms k) :: terms k := rfl
    rw [e, ih (by omega), next_eq h1 h2, show 21 - (k + 1) = 20 - k by omega, h3]

theorem fin_check : ∀ m < 17, 1 ≤ m →
    ∃ n < 22, 1 ≤ n ∧ (L.drop (21 - n)).reverse.getD (n - 1) 0 = m := by
  decide +kernel

end OMA.P_oeis_a266121_R1_H2_R1_H1

open OMA.S_oeis_a266121 OMA.P_oeis_a266121_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a266121_R1_H2_R1.H1 := by
  intro m h1 h16
  obtain ⟨n, hn, h1n, hv⟩ := fin_check m (by omega) h1
  refine ⟨n, h1n, ?_⟩
  show (terms n).reverse.getD (n - 1) 0 = m
  rw [terms_eq n (by omega)]
  exact hv
