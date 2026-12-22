import OMAReductions.R_Erdos396_erdos_396_R34

namespace OMA.R_Erdos396_erdos_396_R34_H2_R1

/-- Local bound on a window immediately preceding a multiple of a high prime power.
Each shift has valuation at most k since p^(k+1) exceeds every offset 1 through k+1. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ^ (k + 1) ∣ n + 1 →
    (n.descFactorial (k + 1)).factorization p ≤ (k + 1)^2

/-- Find a window in a prescribed progression with squarefree parts above a
cutoff and one upper-half residue at a higher power of each such prime divisor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R34.H2 := by
  intro hlocal hw k
  obtain ⟨B, n, hkB, hkn, hprog, hlarge⟩ := hw k
  have carries (p : ℕ) (hp : p.Prime) (s : Finset ℕ)
      (hs : ∀ j ∈ s, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) :
      s.card ≤ n.centralBinom.factorization p := by
    let b := Nat.log p (n + n) + s.sup id + 1
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (show Nat.log p (n + n) < b by unfold b; omega)]
    apply Finset.card_le_card
    intro j hj
    have hj' : j ≤ s.sup id := Finset.le_sup (f := id) hj
    obtain ⟨h1, h2⟩ := hs j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by unfold b; omega⟩,
      by rwa [← two_mul]⟩
  have small (p : ℕ) (hp : p.Prime) (hb : p ≤ B) :
      (k + 1)^2 ≤ n.centralBinom.factorization p := by
    let m := (k + 1)^2
    have hc := carries p hp (Finset.Icc 1 m)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    apply hc
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    refine ⟨hj1, ?_⟩
    have hd := dvd_trans (pow_dvd_pow p hjm) (hprog p hp hb)
    have ht : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt ht] at hz
    have hl := Nat.mod_lt n (show 0 < p ^ j by omega)
    by_contra! h
    rw [Nat.mod_eq_of_lt (show n % p ^ j + 1 < p ^ j by omega)] at hz
    omega
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hb := hpk.trans hkB
    exact (hlocal k n p hkn hp (dvd_trans (pow_dvd_pow p (by nlinarith : k + 1 ≤ (k + 1)^2))
      (hprog p hp hb))).trans (small p hp hb)
  · intro p hp _ i hi
    have hi' := Finset.mem_range.mp hi
    have hn : n - i ≠ 0 := by omega
    by_cases hd : p ∣ n - i
    · by_cases hb : p ≤ B
      · apply le_trans _ (small p hp hb)
        by_contra! h
        have he : k + 1 ≤ (n - i).factorization p := by nlinarith
        have hd' := (hp.pow_dvd_iff_le_factorization hn).mpr he
        have hd'' : p ^ (k + 1) ∣ n + 1 :=
          dvd_trans (pow_dvd_pow p (by nlinarith : k + 1 ≤ (k + 1)^2)) (hprog p hp hb)
        have hs := Nat.le_of_dvd (show 0 < n + 1 - (n - i) by omega) (Nat.dvd_sub hd'' hd')
        have ht : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
        omega
      · obtain ⟨hsq, j, hj, hc⟩ := hlarge p hp (by omega) i hi hd
        rw [hp.pow_dvd_iff_le_factorization hn] at hsq
        have hl := carries p hp {j} (by simpa using And.intro (show 1 ≤ j by omega) hc)
        rw [Finset.card_singleton] at hl
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R34_H2_R1
