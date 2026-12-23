import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R2
import Mathlib.RingTheory.Radical.NatInt

-- Credit: @para1lel
/-! # The 2-full part and the radical of a finite product -/

open scoped BigOperators
open UniqueFactorizationMonoid (radical)

namespace Erdos367

private theorem B_two_mul_radical_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    B 2 n * radical n ^ 2 ∣ n ^ 2 := by
  have hB : B 2 n = ∏ p ∈ n.primeFactors,
      p ^ (if 2 ≤ n.factorization p then n.factorization p else 0) := by
    simp only [B, Nat.support_factorization, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    split <;> simp_all
  have hfact : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hfact]
  rw [hB, Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [← pow_add, ← pow_mul]
  apply pow_dvd_pow
  have hpos : n.factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  split <;> omega

/-- The product of the 2-full parts times the squared radical divides the squared product. -/
theorem prod_B_two_mul_radical_sq_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, B 2 (f i)) * radical (∏ i ∈ s, f i) ^ 2 ∣ (∏ i ∈ s, f i) ^ 2 := by
  have hrad := UniqueFactorizationMonoid.radical_prod_dvd (s := s) (f := f)
  calc
    _ ∣ (∏ i ∈ s, B 2 (f i)) * (∏ i ∈ s, radical (f i)) ^ 2 :=
      mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hrad 2)
    _ = (∏ i ∈ s, B 2 (f i) * radical (f i) ^ 2) := by
      rw [← Finset.prod_pow, Finset.prod_mul_distrib]
    _ ∣ _ := by
      rw [← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi =>
        B_two_mul_radical_sq_dvd (hf i hi).ne'

theorem prod_B_two_mul_radical_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, B 2 (f i)) * radical (∏ i ∈ s, f i) ^ 2 ≤ (∏ i ∈ s, f i) ^ 2 :=
  Nat.le_of_dvd (pow_pos (Finset.prod_pos hf) _) (prod_B_two_mul_radical_sq_dvd s f hf)

theorem prod_Ico_B_two_mul_radical_sq_dvd (n k : ℕ) (hn : 0 < n) :
    (∏ m ∈ Finset.Ico n (n + k), B 2 m) * radical (∏ m ∈ Finset.Ico n (n + k), m) ^ 2 ∣
      (∏ m ∈ Finset.Ico n (n + k), m) ^ 2 :=
  prod_B_two_mul_radical_sq_dvd (Finset.Ico n (n + k)) (fun m => m) fun _ hm =>
    hn.trans_le (Finset.mem_Ico.mp hm).1

theorem prod_Ico_B_two_mul_radical_sq_le (n k : ℕ) (hn : 0 < n) :
    (∏ m ∈ Finset.Ico n (n + k), B 2 m) * radical (∏ m ∈ Finset.Ico n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ico n (n + k), m) ^ 2 :=
  prod_B_two_mul_radical_sq_le (Finset.Ico n (n + k)) (fun m => m) fun _ hm =>
    hn.trans_le (Finset.mem_Ico.mp hm).1

end Erdos367

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R2.H2 := Erdos367.prod_Ico_B_two_mul_radical_sq_le
