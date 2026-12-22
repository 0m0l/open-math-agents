import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1
import Mathlib

/-! A prime between half the least factorial index and that index detects
an isolated first summand modulo the square of the prime. -/

-- Credit: @kasugan0-haruka
open Finset Nat

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2

/-- The least chosen factorial cannot be isolated up to twice its index.
A Bertrand prime occurs once in its factorial and at least twice in every
factorial beyond twice the prime. -/
lemma second_index {S : Finset ℕ} {n m : ℕ} (hn : 2 ≤ n) (hmem : n ∈ S)
    (hmin : ∀ i ∈ S, n ≤ i) (hs : m^2 = ∑ i ∈ S, i.factorial) :
    ∃ j ∈ S, n < j ∧ j < 2*n := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.bertrand (n/2) (by omega)
  have hpn : p ≤ n := by omega
  have hnp : n < 2*p := by omega
  have hpow : n < p^2 := by nlinarith [hp.two_le, Nat.mul_le_mul_right p hp.two_le]
  have hv := Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hpow)
  have hdiv : n / p = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hval : n.factorial.factorization p = 1 := by
    simpa [show Ico 1 2 = {1} by decide, hdiv] using hv
  have hnd : ¬ p^2 ∣ n.factorial := by
    rw [hp.pow_dvd_iff_le_factorization n.factorial_ne_zero, hval]
    decide
  have h2p : p^2 ∣ (p*2).factorial := by
    rw [hp.pow_dvd_iff_le_factorization (p*2).factorial_ne_zero,
      Nat.factorization_factorial_mul hp]
    omega
  by_contra! hsep
  have ht : p^2 ∣ ∑ j ∈ S.erase n, j.factorial := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hjS⟩ := mem_erase.mp hj
    have hnear := hsep j hjS (by have := hmin j hjS; omega)
    exact h2p.trans (Nat.factorial_dvd_factorial (by omega))
  have ht1 : p ∣ ∑ j ∈ S.erase n, j.factorial :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans ht
  have he := Finset.add_sum_erase S Nat.factorial hmem
  have hpm : p ∣ m := hp.dvd_of_dvd_pow (n := 2) (by
    rw [hs, ← he]
    exact dvd_add (Nat.dvd_factorial hp.pos hpn) ht1)
  have hall : p^2 ∣ n.factorial + ∑ j ∈ S.erase n, j.factorial := by
    rw [he, ← hs]
    exact pow_dvd_pow_of_dvd hpm 2
  exact hnd ((Nat.dvd_add_left ht).mp hall)

/-- The odd branch consists of supports containing the unique odd factorial. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i) ∧ 1 ∈ S ∧
    a = ∑ i ∈ S, i.factorial ∧ ∃ m : ℕ, m^2 = a}

/-- For even nonempty sums it suffices to study supports with a second
index strictly between their least index and its double. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, ∃ n ∈ S, 2 ≤ n ∧ (∀ i ∈ S, n ≤ i) ∧
    (∃ j ∈ S, n < j ∧ j < 2*n) ∧ a = ∑ i ∈ S, i.factorial ∧ ∃ m : ℕ, m^2 = a}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1.H1 := by
  intro h1 h2
  refine ((h1.union h2).insert 0).subset ?_
  rintro a ⟨⟨S, hpos, ha⟩, m, hm⟩
  rcases S.eq_empty_or_nonempty with hem | hne
  · left
    simpa [hem] using ha
  · right
    by_cases hone : 1 ∈ S
    · exact Or.inl ⟨S, hpos, hone, ha, m, hm⟩
    · right
      let n := S.min' hne
      have hn : n ∈ S := S.min'_mem _
      have hmin : ∀ i ∈ S, n ≤ i := fun i hi => S.min'_le _ hi
      have hn2 : 2 ≤ n := by
        have h0 := hpos n hn
        have hno : n ≠ 1 := fun he => hone (he ▸ hn)
        omega
      exact ⟨S, n, hn, hn2, hmin, second_index hn2 hn hmin (hm.trans ha), ha, m, hm⟩

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2
