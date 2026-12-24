import OMAReductions.R_Erdos396_erdos_396_R23

namespace OMA.R_Erdos396_erdos_396_R23_H2_R1

open Finset

/-- A finite selection of carries gives a lower bound, by Kummer's formula. -/
def H1 : Prop :=
  ∀ (n p : ℕ) (s : Finset ℕ), p.Prime →
    (∀ j ∈ s, 0 < j ∧ p ^ j ≤ n % p ^ j + n % p ^ j) →
    s.card ≤ n.centralBinom.factorization p

/-- Search in the class -1 modulo a factorial power. Outside the primes of
the modulus, require squarefree shifts and just one upper-half residue
at some power of each prime divisor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (k + 1).factorial ^ ((k + 1) * (k + 1)) ∣ n + 1 ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem carries : H1 := by
  intro n p s hp hs
  let b := Nat.log p (n + n) + s.sup id + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < b by unfold b; omega)]
  apply card_le_card
  intro j hj
  have ht : j ≤ s.sup id := Finset.le_sup (f := id) hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(hs j hj).1, by unfold b; omega⟩, (hs j hj).2⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R23.H2 := by
  intro hc hex k _
  obtain ⟨n, hn, hd, hbig⟩ := hex k
  let L := (k + 1) * (k + 1)
  have hl : k + 1 ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have localBounds (p : ℕ) (hp : p.Prime) (hle : p ≤ k + 1) :
      L ≤ n.centralBinom.factorization p ∧
      ∀ i ≤ k, (n - i).factorization p ≤ k + 1 := by
    have hpow (j : ℕ) (hj : j ≤ L) : p ^ j ∣ n + 1 :=
      (pow_dvd_pow p hj).trans ((pow_dvd_pow_of_dvd
        (Nat.dvd_factorial hp.pos hle) L).trans hd)
    constructor
    · have h := hc n p (Ioc 0 L) hp (by
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Ioc.mp hj
        have ht : 1 < p ^ j := one_lt_pow₀ hp.one_lt hj₁.ne'
        have hz := Nat.mod_eq_zero_of_dvd (hpow j hj₂)
        rw [Nat.add_mod, Nat.mod_eq_of_lt ht] at hz
        have hm := Nat.mod_lt n (show 0 < p ^ j by omega)
        exact ⟨hj₁, by
          by_contra! hlt
          rw [Nat.mod_eq_of_lt (show n % p ^ j + 1 < p ^ j by omega)] at hz
          exact Nat.succ_ne_zero _ hz⟩)
      simpa using h
    · intro i hi
      by_contra! h
      have hdiv := (hp.pow_dvd_iff_le_factorization (show n - i ≠ 0 by omega)).mpr
        (show k + 1 ≤ (n - i).factorization p by omega)
      have hsub := Nat.dvd_sub (hpow (k + 1) hl) hdiv
      have hle' := Nat.le_of_dvd (show 0 < n + 1 - (n - i) by omega) hsub
      have ht : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      omega
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hle
    obtain ⟨ha, hb⟩ := localBounds p hp (by omega)
    rw [OMA.R_Erdos396_erdos_396_R23.descFactorial_factorization_eq_sum (by omega)]
    refine le_trans (Finset.sum_le_sum (g := fun _ => k + 1)
      (fun i hi => hb i (Nat.le_of_lt_succ (mem_range.mp hi)))) ?_
    simpa [L] using ha
  · intro i hi p hp _
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
    by_cases hle : p ≤ k + 1
    · obtain ⟨ha, hb⟩ := localBounds p hp hle
      exact (hb i hi).trans (hl.trans ha)
    by_cases hpi : p ∣ n - i
    · obtain ⟨hsq, j, hj, hr⟩ := hbig i hi p hp (by omega) hpi
      rw [hp.pow_dvd_iff_le_factorization (show n - i ≠ 0 by omega)] at hsq
      have h := hc n p {j} hp (by simpa [two_mul] using And.intro hj hr)
      rw [card_singleton] at h
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpi]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R23_H2_R1
