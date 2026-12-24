import OMAReductions.R_oeis_a262439_R1

-- Reduction oeis-a262439.R1.H1.R1 of step oeis-a262439.R1.H1
-- Credit: @TexanJimBo

namespace OMA.R_oeis_a262439_R1_H1_R1

open Finset

/-- A prime dividing the binomial coefficient divides one of the h factors
of the falling factorial. This also gives the residue test for medium primes. -/
private lemma largeCarry {y h p : ℕ} (hp : p.Prime) (hy : h ≤ y)
    (hd : p ∣ y.choose h) : y % p < h := by
  have hd' : p ∣ y.descFactorial h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  rw [Nat.descFactorial_eq_prod_range] at hd'
  obtain ⟨i, hi, hpi⟩ := hp.prime.exists_mem_finset_dvd hd'
  have hi' := mem_range.mp hi
  calc
    y % p = (y - i + i) % p := by rw [Nat.sub_add_cancel (by omega : i ≤ y)]
    _ = i % p := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpi, zero_add, Nat.mod_mod]
    _ < h := (Nat.mod_le _ _).trans_lt hi'

/-- If the interval is empty of primes, the small and medium parts account
for the whole binomial coefficient. Above h, every exponent is at most one. -/
private lemma account {y h : ℕ} (hy : h ≤ y) (hs : y < (h + 1)^2)
    (empty : ∀ p : ℕ, p.Prime → y - h < p → p ≤ y → False) :
    y.choose h ≤ (∏ p ∈ (range (h + 1)).filter Nat.Prime,
      p ^ (y.choose h).factorization p) *
      ∏ p ∈ (Ioc h (y / 2)).filter (fun p => p.Prime ∧ y % p < h), p := by
  let b := y.choose h
  let s := b.primeFactors.filter (· ≤ h)
  let t := b.primeFactors.filter (fun p => ¬ p ≤ h)
  have split : (∏ p ∈ s, p ^ b.factorization p) * (∏ p ∈ t, p ^ b.factorization p) = b := by
    unfold s t
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.choose_ne_zero hy)
  have st : s ⊆ (range (h + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp, ph⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ph), Nat.prime_of_mem_primeFactors hp⟩
  have tt : t ⊆ (Ioc h (y / 2)).filter (fun p => p.Prime ∧ y % p < h) := by
    intro p hp
    obtain ⟨hb, ph⟩ := mem_filter.mp hp
    obtain ⟨pr, dv, nb⟩ := Nat.mem_primeFactors.mp hb
    have rem := largeCarry pr hy dv
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge ph, ?_⟩, pr, rem⟩
    have py : p ≤ y := by
      by_contra! lt
      exact (pr.factorization_pos_of_dvd nb dv).ne' (Nat.factorization_choose_eq_zero_of_lt lt)
    by_contra! gt
    rw [Nat.mod_eq_sub_mod py, Nat.mod_eq_of_lt (by omega : y - p < p)] at rem
    exact empty p pr (by omega) py
  calc
    y.choose h = _ := split.symm
    _ ≤ _ := by
      apply Nat.mul_le_mul
      · apply prod_le_prod_of_subset_of_one_le st (fun _ _ => Nat.zero_le _)
        intro p hp _
        exact Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos
      · calc
          (∏ p ∈ t, p ^ b.factorization p) ≤ ∏ p ∈ t, p := by
            apply prod_le_prod (fun _ _ => Nat.zero_le _)
            intro p hp
            obtain ⟨hb, ph⟩ := mem_filter.mp hp
            have pr := Nat.prime_of_mem_primeFactors hb
            have bound : b.factorization p ≤ 1 :=
              Nat.factorization_choose_le_one (hs.trans_le (Nat.pow_le_pow_left (by omega) 2))
            simpa using Nat.pow_le_pow_right pr.pos bound
          _ ≤ _ := prod_le_prod_of_subset_of_one_le tt (fun _ _ => Nat.zero_le _)
            (fun p hp _ => (mem_filter.mp hp).2.1.pos)

private lemma smallIntervals (n : ℕ) (hn : 1 ≤ n) (ht : n < 10) :
    ∃ p : ℕ, p.Prime ∧ 1 + n * (n + 1) / 2 < p ∧ p ≤ 1 + (n + 1) * (n + 2) / 2 := by
  interval_cases n
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨23, by decide⟩
  · exact ⟨31, by decide⟩
  · exact ⟨41, by decide⟩
  · exact ⟨47, by decide⟩

/-- Small primes. The exponent is the number of carries when adding h and y-h
in base p, by Kummer's theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let h := n + 1
    let y := 1 + h * (h + 1) / 2
    h.factorial * (∏ p ∈ (range (h + 1)).filter Nat.Prime,
      p ^ (y.choose h).factorization p) ≤ h ^ h

/-- Medium primes. These are precisely the primes above h having a multiple
in the window with cofactor at least two. No prime in the window contributes. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let h := n + 1
    let y := 1 + h * (h + 1) / 2
    2 ^ h * (∏ p ∈ (Ioc h (y / 2)).filter (fun p => p.Prime ∧ y % p < h), p) ≤ n ^ h

theorem main : H1 → H2 → OMA.R_oeis_a262439_R1.H1 := by
  intro small medium n hn
  by_cases ht : n < 10
  · exact smallIntervals n hn ht
  let h := n + 1
  let y := 1 + h * (h + 1) / 2
  have shift : y = 1 + n * h / 2 + h := by
    have mul : h * (h + 1) = n * h + h * 2 := by unfold h; ring
    unfold y
    rw [mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    omega
  have hy : h ≤ y := by omega
  have hs : y < (h + 1)^2 := by
    unfold y
    have : h * (h+1) / 2 ≤ h * (h+1) := Nat.div_le_self _ _
    nlinarith [show 0 < h by omega]
  by_contra no
  have empty : ∀ p : ℕ, p.Prime → y - h < p → p ≤ y → False := by
    intro p pr lo hi
    exact no ⟨p, pr, by change 1 + n * h / 2 < p; omega, hi⟩
  let a := ∏ p ∈ (range (h + 1)).filter Nat.Prime, p ^ (y.choose h).factorization p
  let b := ∏ p ∈ (Ioc h (y / 2)).filter (fun p => p.Prime ∧ y % p < h), p
  have upper : y.choose h ≤ a * b := account hy hs empty
  have lower : h * n < 2 * (y + 1 - h) := by rw [Nat.mul_comm h n]; omega
  have bad : (h * n)^h < (h * n)^h := calc
    (h * n)^h < (2 * (y + 1 - h))^h := Nat.pow_lt_pow_left lower (by omega)
    _ = 2^h * (y + 1 - h)^h := mul_pow _ _ _
    _ ≤ 2^h * y.descFactorial h := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial y h)
    _ = 2^h * (h.factorial * y.choose h) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^h * (h.factorial * (a * b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
    _ = (h.factorial * a) * (2^h * b) := by ring
    _ ≤ h^h * n^h := Nat.mul_le_mul (small n (by omega)) (medium n (by omega))
    _ = (h * n)^h := (mul_pow _ _ _).symm
  exact (lt_irrefl _ bad)

end OMA.R_oeis_a262439_R1_H1_R1
