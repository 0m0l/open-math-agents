import OMAReductions.R_oeis_a370789_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction oeis-a370789.R1.H2.R1 of the odd nonsquare branch.
-- Credit: @kimihiro64
-- The restriction on exact prime powers is due to Garcia and Mills;
-- see Harmonic Seeds, Lemma 3, https://www.mathstat.dal.ca/FQ/Scanned/36-5/cohen.pdf.

namespace OMA.R_oeis_a370789_R1_H2_R1

open OMA.S_oeis_a370789 ArithmeticFunction

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def clean (n : ℕ) : Prop :=
  ∀ p : ℕ, p % 4 = 3 → Even (n.factorization p)

private theorem notTwoDvd {n : ℕ} (h : Odd n) : ¬ 2 ∣ n :=
  fun h' => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h')

private theorem vDvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : padicValNat 2 a ≤ padicValNat 2 b :=
  (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans h)

private theorem primeBound {p k : ℕ} (hp : p.Prime) (hpOdd : Odd p) :
    padicValNat 2 (k+1) ≤ padicValNat 2 (sigma 1 (p^k)) ∧
      (p % 4 = 3 → ¬ Even k → padicValNat 2 (k+1) < padicValNat 2 (sigma 1 (p^k))) := by
  by_cases ht : Even (k+1)
  · have hpos : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hne : sigma 1 (p^k) ≠ 0 := sigma_eq_zero.not.mpr (pow_ne_zero _ hp.ne_zero)
    have hgeom : sigma 1 (p^k) * (p-1) = p^(k+1)-1 := by
      rw [sigma_one_apply_prime_pow hp]
      have he := geom_sum_mul_add (p-1) (k+1)
      have hpp : p-1+1=p := by have := hp.two_le; omega
      rw [hpp] at he
      omega
    have hv := padicValNat.pow_two_sub_one hp.one_lt (notTwoDvd hpOdd)
      (by omega : k+1 ≠ 0) ht
    rw [← hgeom, padicValNat.mul hne hpos] at hv
    have hone : 1 ≤ padicValNat 2 (p+1) := by
      apply (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mp
      obtain ⟨z, hz⟩ := hpOdd
      exact ⟨z+1, by rw [pow_one]; omega⟩
    refine ⟨by omega, ?_⟩
    intro hmod _
    have htwo : 2 ≤ padicValNat 2 (p+1) := by
      apply (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mp
      exact ⟨(p+1)/4, by norm_num; omega⟩
    omega
  · have hv : padicValNat 2 (k+1) = 0 := padicValNat.eq_zero_of_not_dvd
      (notTwoDvd (Nat.not_even_iff_odd.mp ht))
    refine ⟨by simp [hv], ?_⟩
    intro _ hk
    obtain ⟨z,hz⟩ := Nat.not_even_iff_odd.mp hk
    exact (ht ⟨z+1, by omega⟩).elim

private theorem valBounds (d : ℕ) (hd : Odd d) :
    padicValNat 2 (sigma 0 d) ≤ padicValNat 2 (sigma 1 d) ∧
      (¬ clean d → padicValNat 2 (sigma 0 d) < padicValNat 2 (sigma 1 d)) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hop : Odd p := (Nat.odd_pow_iff hk.ne').mp hd
    obtain ⟨hw, hs⟩ := primeBound (k := k) hp hop
    rw [sigma_zero_apply_prime_pow hp]
    refine ⟨hw, ?_⟩
    intro hbad
    have bad : p % 4 = 3 ∧ ¬ Even k := by
      by_contra! h
      apply hbad
      intro q hq
      by_cases e : p=q
      · subst q
        simpa [hp.factorization_pow] using h hq
      · simp [hp.factorization_pow, Ne.symm e]
    exact hs bad.1 bad.2
  | zero => simp at hd
  | one => simp [clean]
  | coprime a b ha hb hc iha ihb =>
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp hd
    obtain ⟨haweak, hastrong⟩ := iha hoa
    obtain ⟨hbweak, hbstrong⟩ := ihb hob
    have nz (k n : ℕ) (h : n ≠ 0) : sigma k n ≠ 0 := sigma_eq_zero.not.mpr h
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, isMultiplicative_sigma.map_mul_of_coprime hc,
      padicValNat.mul (nz 0 a (by omega)) (nz 0 b (by omega)),
      padicValNat.mul (nz 1 a (by omega)) (nz 1 b (by omega))]
    refine ⟨by omega, ?_⟩
    intro hbad
    by_cases hca : clean a
    · have hcb : ¬ clean b := by
        intro hh
        apply hbad
        intro p hp
        rw [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0)]
        exact (hca p hp).add (hh p hp)
      have := hbstrong hcb
      omega
    · have := hastrong hca
      omega

private theorem oreClean {d : ℕ} (ho : Odd d) (hd : IsOre d) : clean d := by
  have hdiv : sigma 1 d ∣ d * sigma 0 d := by
    rw [sigma_one_apply, sigma_zero_apply]
    exact hd.2
  have ht : sigma 0 d ≠ 0 := sigma_eq_zero.not.mpr (ne_of_gt hd.1)
  have hineq := vDvd hdiv (mul_ne_zero (ne_of_gt hd.1) ht)
  rw [padicValNat.mul (ne_of_gt hd.1) ht, padicValNat.eq_zero_of_not_dvd (notTwoDvd ho),
    zero_add] at hineq
  exact not_not.mp (fun hn => (not_lt_of_ge hineq) ((valBounds d ho).2 hn))

def H1 : Prop := ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n →
  ¬ IsPrimePow d → ¬ IsSquare d → (∀ p : ℕ, p % 4 = 3 → Even (d.factorization p)) →
  3 ∣ d → ¬ IsOre d

def H2 : Prop := ∀ n : ℕ, Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n →
  ¬ IsPrimePow d → ¬ IsSquare d → (∀ p : ℕ, p % 4 = 3 → Even (d.factorization p)) →
  ¬ 3 ∣ d → ¬ IsOre d

theorem main : H1 → H2 → OMA.R_oeis_a370789_R1.H2 := by
  intro h1 h2 n hn hperf d hmem hlt hdn hpw hsq hore
  obtain ⟨q, hq⟩ := (Nat.mem_divisors.mp hmem).1
  have oddD : Odd d := (Nat.odd_mul.mp (by simpa only [hq] using hn : Odd (d*q))).1
  have hr := oreClean oddD hore
  by_cases h : 3 ∣ d
  · exact h1 n hn hperf d hmem hlt hdn hpw hsq hr h hore
  · exact h2 n hn hperf d hmem hlt hdn hpw hsq hr h hore

end OMA.R_oeis_a370789_R1_H2_R1
