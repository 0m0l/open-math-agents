import OMAReductions.R_oeis_a085057_R1
import Mathlib

-- Step oeis-a085057.R1.H2
-- Credit: @faddat

namespace Step_oeis_a085057_R1_H2

open OMA.S_oeis_a085057

theorem sqfreePart_dvd {N m q : ℕ} (hN : N ≠ 0) (h : m * (q * q) = N) : sqfreePart N ∣ m := by
  have hm : m ≠ 0 := by rintro rfl; simp at h; exact hN h.symm
  have hq : q ≠ 0 := by rintro rfl; simp at h; exact hN h.symm
  have hppe : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hm
  unfold sqfreePart
  calc ∏ p ∈ N.primeFactors, p ^ (N.factorization p % 2)
      ∣ ∏ p ∈ N.primeFactors, p ^ m.factorization p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        apply pow_dvd_pow
        have hf : N.factorization p = m.factorization p + 2 * q.factorization p := by
          rw [← h, Nat.factorization_mul hm (mul_ne_zero hq hq), Nat.factorization_mul hq hq]
          simp only [Finsupp.add_apply]
          ring
        omega
    _ = ∏ p ∈ N.primeFactors ∩ m.primeFactors, p ^ m.factorization p := by
        symm
        apply Finset.prod_subset Finset.inter_subset_left
        intro p hp hpn
        have : p ∉ m.primeFactors := fun h' => hpn (Finset.mem_inter.mpr ⟨hp, h'⟩)
        rw [← Nat.support_factorization] at this
        rw [Finsupp.notMem_support_iff.mp this, pow_zero]
    _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
    _ = m := hppe

theorem leaf : ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {m : ℕ | IsValue n m},
    sqfreePart (2 * n).factorial ≤ m := by
  intro n _ m hm
  obtain ⟨A, hA, -, hmA⟩ := hm
  have hsplit : (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) * ∏ i ∈ A, i = (2 * n).factorial := by
    have hI : Finset.Icc 1 (2 * n) = Finset.Ico 1 (2 * n + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [Finset.prod_sdiff hA, hI, Finset.prod_Ico_id_eq_factorial]
  have hN : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have key : m * ((∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) * (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i)) =
      (2 * n).factorial := by
    rw [← hsplit, ← hmA]; ring
  have hd := sqfreePart_dvd hN key
  have hm0 : m ≠ 0 := by rintro rfl; simp at key; exact hN key.symm
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd

end Step_oeis_a085057_R1_H2

theorem OMA.solution : OMA.R_oeis_a085057_R1.H2 := by
  unfold OMA.R_oeis_a085057_R1.H2
  exact Step_oeis_a085057_R1_H2.leaf
