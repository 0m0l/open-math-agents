import OMAStatements.S_oeis_a091340

-- Reduction oeis-a091340.R1: qualifying amicable pairs have matching parity.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a091340_R1

open OMA.S_oeis_a091340

private theorem oddGeomParity (p : ℕ) (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : p ^ (k + 1) % 2 = 1 := by
      obtain ⟨z, hz⟩ := hp.pow (n := k + 1)
      omega
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
    omega

private theorem sumFactorsMul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sopfr (a * b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul ha hb).sum_eq, List.sum_append]

private theorem evenSopfrOfOddSigma (n : ℕ) (hn : Odd n)
    (hs : Odd (ArithmeticFunction.sigma 1 n)) : Even (sopfr n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hop : Odd p := by
      by_contra! hp'
      exact (Nat.not_even_iff_odd.mpr hn)
        ((Nat.not_odd_iff_even.mp hp').pow_of_ne_zero hk.ne')
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
    have hh := oddGeomParity p hop k
    obtain ⟨z, hz⟩ := hs
    have hke : Even k := by
      have hmod : k % 2 = 0 := by omega
      exact ⟨k / 2, by omega⟩
    rw [sopfr, hp.primeFactorsList_pow, List.sum_replicate]
    simpa using hke.mul_right p
  | zero => simp at hn
  | one => simp [sopfr]
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨haOdd, hbOdd⟩ := Nat.odd_mul.mp hn
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    obtain ⟨haSigma, hbSigma⟩ := Nat.odd_mul.mp hs
    rw [sumFactorsMul (by omega : a ≠ 0) (by omega : b ≠ 0)]
    exact (iha haOdd haSigma).add (ihb hbOdd hbSigma)

private theorem evenSigmaIfOddDvd (n : ℕ) (ho : Odd n) (hd : sopfr n ∣ n) :
    Even (ArithmeticFunction.sigma 1 n) := by
  by_contra! h
  have hsum := evenSopfrOfOddSigma n ho (Nat.not_even_iff_odd.mp h)
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
    (dvd_trans (even_iff_two_dvd.mp hsum) hd))

private theorem sigmaDecompose {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.sigma 1 n = n + s n := by
  have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
  have hl : n ≤ ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le k) hm
  unfold s
  omega

private theorem paired {n : ℕ} (h : IsTerm n) : IsTerm (s n) := by
  obtain ⟨hpos, hneq, hswap, hdiv, hdiv'⟩ := h
  have hspos : 1 ≤ s n := by
    by_contra! h
    have hz : s n = 0 := by omega
    rw [hz, show s 0 = 0 by simp [s]] at hswap
    omega
  exact ⟨hspos, by rw [hswap]; exact Ne.symm hneq,
    by rw [hswap], hdiv', by rwa [hswap]⟩

private theorem oddPartner {n : ℕ} (h : IsTerm n) (ho : Odd n) : Odd (s n) := by
  obtain ⟨hpos, _, _, hdiv, _⟩ := h
  have hh := evenSigmaIfOddDvd n ho hdiv
  rw [sigmaDecompose (by omega : n ≠ 0)] at hh
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := hh
  refine ⟨s n / 2, ?_⟩
  omega

def H1 : Prop := {n : ℕ | IsTerm n ∧ Even n ∧ Even (s n)}.Finite

def H2 : Prop := {n : ℕ | IsTerm n ∧ Odd n ∧ Odd (s n)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091340.main := by
  intro h1 h2
  apply (h1.union h2).subset
  intro n hn
  change IsTerm n at hn
  rcases Nat.even_or_odd n with he | ho
  · have hse : Even (s n) := by
      by_contra! hnot
      have hp := oddPartner (paired hn) (Nat.not_even_iff_odd.mp hnot)
      rw [hn.2.2.1] at hp
      exact (Nat.not_even_iff_odd.mpr hp) he
    exact Or.inl ⟨hn, he, hse⟩
  · exact Or.inr ⟨hn, ho, oddPartner hn ho⟩

end OMA.R_oeis_a091340_R1
