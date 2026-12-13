import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Choose.Factorization

/-! If the smallest factorial index is m, each prime p with p ≤ m < 2p
occurs exactly once in m!. Terms starting at (2p)! vanish modulo p².
Thus the next factorial index must lie strictly below 2p for every such
prime. Bertrand's postulate gives at least one such prime. -/

namespace OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R1

/-- Two factorials with the necessary bounds on their gap. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ m k : ℕ, 4 ≤ m ∧ m < k ∧
    (∀ p : ℕ, p.Prime → p ≤ m → m < 2*p → k < 2*p) ∧
    a = m.factorial + k.factorial ∧ a.Powerful}

/-- At least three factorials, with the same bounds on the two least indices. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ (m k : ℕ) (T : Finset ℕ), 4 ≤ m ∧ m < k ∧ T.Nonempty ∧
    (∀ n ∈ T, k < n) ∧ (∀ p : ℕ, p.Prime → p ≤ m → m < 2*p → k < 2*p) ∧
    a = m.factorial + k.factorial + ∑ n ∈ T, n.factorial ∧ a.Powerful}

private theorem next_lt {S : Finset ℕ} {m p : ℕ} (hm : m ∈ S)
    (hmin : ∀ n ∈ S, m ≤ n) (hpow : (∑ n ∈ S, n.factorial).Powerful)
    (hp : p.Prime) (hpm : p ≤ m) (hmp : m < 2*p) :
    ∃ n ∈ S.erase m, n < 2*p := by
  by_contra! h
  have hd : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
  have hd2 : p^2 ∣ (p+p).factorial :=
    (show p^2 ∣ p.factorial * p.factorial by exact pow_two p ▸ Nat.mul_dvd_mul hd hd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add p p)
  have htail : p^2 ∣ ∑ n ∈ S.erase m, n.factorial := by
    apply Finset.dvd_sum
    intro n hn
    exact hd2.trans (Nat.factorial_dvd_factorial (by have := h n hn; omega))
  have hsum := Finset.sum_erase_add S Nat.factorial hm
  have hpos := Nat.factorial_pos m
  have hdiv : p ∣ ∑ n ∈ S, n.factorial := by
    apply Finset.dvd_sum
    intro n hn
    exact Nat.dvd_factorial hp.pos (hpm.trans (hmin n hn))
  have hsq := hpow p (Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩)
  rw [← hsum] at hsq
  have hf := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero m)).mp
    ((Nat.dvd_add_right htail).mp hsq)
  have hp2 := hp.two_le
  have hlog : Nat.log p m < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr
    (by nlinarith [Nat.mul_le_mul_right p hp2])
  rw [Nat.factorization_factorial hp hlog] at hf
  have hi : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  simp [hi] at hf
  have := (Nat.div_lt_iff_lt_mul hp.pos).mpr hmp
  omega

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_ii_R1.H3 := by
  intro h₁ h₂
  refine (((Set.finite_singleton 0).union h₁).union h₂).subset ?_
  rintro a ⟨S, hfour, rfl, hpow⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact Or.inl (Or.inl (by simp))
  let m := S.min' hS
  have hm := S.min'_mem hS
  have hmin : ∀ n ∈ S, m ≤ n := fun n hn => S.min'_le n hn
  have hm4 := hfour m hm
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  obtain ⟨n, hn, _⟩ := next_lt hm hmin hpow hp (by omega) (by omega)
  let U := S.erase m
  have hU : U.Nonempty := ⟨n, hn⟩
  let k := U.min' hU
  have hk : k ∈ U := U.min'_mem hU
  obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
  have hmk : m < k := lt_of_le_of_ne (hmin k hkS) (Ne.symm hne)
  have hgap : ∀ q : ℕ, q.Prime → q ≤ m → m < 2*q → k < 2*q := by
    intro q hq hqm hmq
    obtain ⟨j, hj, hjq⟩ := next_lt hm hmin hpow hq hqm hmq
    exact (U.min'_le j hj).trans_lt hjq
  have hs := Finset.sum_erase_add S Nat.factorial hm
  have hu := Finset.sum_erase_add U Nat.factorial hk
  change (∑ n ∈ U, n.factorial) + m.factorial = _ at hs
  rcases (U.erase k).eq_empty_or_nonempty with hempty | htail
  · rw [hempty, Finset.sum_empty] at hu
    exact Or.inl (Or.inr ⟨m, k, hm4, hmk, hgap, by omega, hpow⟩)
  · refine Or.inr ⟨m, k, U.erase k, hm4, hmk, htail, ?_, hgap, by omega, hpow⟩
    intro j hj
    obtain ⟨hne', hj'⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (U.min'_le j hj') hne'.symm

end OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R1
