import OMAReductions.R_Erdos307_erdos_307_R2

namespace OMA.R_Erdos307_erdos_307_R2_H2_R1

open Finset


/-- A positive return below twice the starting value is rigid on squarefree supports. -/
def H1 : Prop :=
  ∀ n k : ℕ, Squarefree n → 0 < k → k < 2 * n →
    n.primeFactors ⊆ k.primeFactors → k = n

/-- Search from the smaller product. The first iterate determines the entire
other support. The second iterate only needs to retain the starting primes
and pass a size cutoff. -/
def H2 : Prop :=
  let D := fun n : ℕ => ∑ p ∈ n.primeFactors, n / p
  ∃ n : ℕ, 1 < n ∧ n < D n ∧ Squarefree (D n * n) ∧
    D (D n) < 2 * n ∧ n.primeFactors ⊆ (D (D n)).primeFactors

theorem rigidity : H1 := by
  intro n k hn hk hlt hs
  have hd := (Nat.prod_primeFactors_dvd_iff hk.ne').mpr hs
  rw [Nat.prod_primeFactors_of_squarefree hn] at hd
  obtain ⟨t, rfl⟩ := hd
  have ht : t < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2] at hlt)
  have ht0 : t ≠ 0 := by intro h; simp [h] at hk
  rw [show t = 1 by omega, mul_one]

private theorem cofactor_sum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    (∑ p ∈ (a * b).primeFactors, a * b / p) =
      b * (∑ p ∈ a.primeFactors, a / p) + a * (∑ p ∈ b.primeFactors, b / p) := by
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union hc.disjoint_primeFactors, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [mul_comm a b, Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)]
  · exact sum_congr rfl fun p hp => Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)

theorem main : H1 → H2 → OMA.R_Erdos307_erdos_307_R2.H2 := by
  intro rigid search
  let D := fun n : ℕ => ∑ p ∈ n.primeFactors, n / p
  obtain ⟨n, hn, hnm, hsf, hlt, hs⟩ := search
  let m := D n
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := hn0.trans hnm
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hk : 0 < D m := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (hs hp)).2.2
  have hret : D m = n := rigid n _ (fun x hx => hsf x (hx.trans (dvd_mul_left n m))) hk hlt hs
  have hc := Nat.coprime_of_squarefree_mul hsf
  have hC : D (m * n) = m ^ 2 + n ^ 2 := by
    have he : D (m * n) = n * D m + m * D n := cofactor_sum_mul hm0.ne' hn0.ne' hc
    rw [he, hret]
    change n * n + m * m = m ^ 2 + n ^ 2
    ring
  have hne : (m * n).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (one_lt_mul_of_lt_of_le (hn.trans hnm) hn.le)
  let l := (m * n).primeFactors.max' hne
  have hl : l ∈ (m * n).primeFactors := max'_mem _ _
  refine ⟨(m * n).primeFactors, fun _ h => Nat.prime_of_mem_primeFactors h,
    l, hl, fun _ h => le_max' _ _ h, m + n, m - n, ?_⟩
  dsimp only
  rw [Nat.prod_primeFactors_of_squarefree hsf]
  change (m + n) ^ 2 = D (m * n) + 2 * (m * n) ∧
    (m - n) ^ 2 + 2 * (m * n) = D (m * n) ∧ _
  have hle : n ≤ m := hnm.le
  rw [hC, show (m + n + (m - n)) / 2 = m by omega,
    show (m + n - (m - n)) / 2 = n by omega]
  refine ⟨by ring, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    rw [ht, Nat.add_sub_cancel_left]
    ring
  · rcases (Nat.prime_of_mem_primeFactors hl).dvd_mul.mp
      (Nat.dvd_of_mem_primeFactors hl) with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, show l ∣ D m from hret.symm ▸ h⟩

end OMA.R_Erdos307_erdos_307_R2_H2_R1
