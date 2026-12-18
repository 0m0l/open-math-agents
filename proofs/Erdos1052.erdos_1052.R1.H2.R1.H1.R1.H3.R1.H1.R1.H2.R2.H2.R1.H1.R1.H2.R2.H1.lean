import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
import Mathlib

/-! The selected odd factors of the shifted prime powers divide the product of the prime
powers of `n` with bases congruent to 1 modulo 4. Each even-exponent component in that product
is bounded by twice its odd half-shift. -/

open Finset

-- The square-root argument is the even-exponent case of
-- Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H1.
private theorem prime_mod_four_of_dvd_even_shift {q a e : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he : Even e) (hd : q ∣ 1 + a ^ e) :
    q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, rfl⟩ := he
  have hz := (ZMod.natCast_eq_zero_iff (1 + a ^ (j + j)) q).mpr hd
  push_cast at hz
  have hs : ((a : ZMod q) ^ j) ^ 2 = -1 := by
    rw [pow_two, ← pow_add]
    linear_combination hz
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have hodd := hq.eq_two_or_odd.resolve_left hq2
  omega

private theorem even_shift_mod_four {p e : ℕ} (hp : Odd p) (he : Even e) :
    (1 + p ^ e) % 4 = 2 := by
  obtain ⟨j, hj⟩ := he
  have he' : e = j * 2 := by omega
  have ho : (p ^ j) % 2 = 1 := Nat.odd_iff.mp hp.pow
  have hs : (p ^ j) ^ 2 % 4 = 1 := by
    have hm : (p ^ j) % 4 = 1 ∨ (p ^ j) % 4 = 3 := by omega
    rcases hm with hm | hm <;> rw [Nat.pow_mod, hm]
  rw [he', pow_mul, Nat.add_mod, hs]

private theorem dvd_prod_of_primeFactors_subset {a n : ℕ} {s : Finset ℕ}
    (ha : a ≠ 0) (hn : n ≠ 0) (hd : a ∣ n) (hs : a.primeFactors ⊆ s) :
    a ∣ ∏ p ∈ s, p ^ n.factorization p := by
  have hv := (Nat.factorization_le_iff_dvd ha hn).mpr hd
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      Nat.prod_primeFactors_pow_factorization ha
    _ ∣ ∏ p ∈ a.primeFactors, p ^ n.factorization p :=
      prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (hv p)
    _ ∣ _ := prod_dvd_prod_of_subset _ _ _ hs

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro n h hmin h3 _h61 hfour hsimple
  let t := padicValNat 2 n
  let power (p : ℕ) := p ^ n.factorization p
  let shift (p : ℕ) := 1 + power p
  let half (p : ℕ) := shift p / 2
  let A := n.primeFactors.filter (fun p => p % 4 = 1 ∧ Even (n.factorization p))
  let B := n.primeFactors.filter (fun p => p % 4 = 3 ∧ Even (n.factorization p))
  let E := A ∪ B
  let T := n.primeFactors.filter (fun p => p % 4 = 1)
  let R := n.primeFactors.filter
    (fun p => p % 4 = 1 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p))
  let S : Finset ℕ := {5, 13, 17, 37}
  let suppliers : Finset ℕ := {2, 3, 19}
  let budget := 305 * (2 ^ t + 1) * ∏ p ∈ E, half p
  change 305 * (2 ^ t + 1) * (∏ p ∈ B, half p) ≤
    40885 * 2 ^ A.card * ∏ p ∈ R, power p

  have hn := h.2.ne'
  have ht : n.factorization 2 = t := Nat.factorization_def _ Nat.prime_two
  have ht0 : t ≠ 0 := by omega
  have h19 := ((hsimple 19).mpr (by simp)).2.2
  have hmem {p : ℕ} (hp : n.factorization p ≠ 0) : p ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr hp
  have hsuppliers : suppliers ⊆ n.primeFactors := by
    intro p hp
    simp only [suppliers, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem (ht.trans_ne ht0)
    · exact hmem (by rw [h3]; decide)
    · exact hmem (by rw [h19]; decide)

  have hE {p : ℕ} (hp : p ∈ E) :
      p ∈ n.primeFactors ∧ (p % 4 = 1 ∨ p % 4 = 3) ∧ Even (n.factorization p) := by
    rcases mem_union.mp hp with ha | hb
    · obtain ⟨hm, hmod, he⟩ := mem_filter.mp ha
      exact ⟨hm, Or.inl hmod, he⟩
    · obtain ⟨hm, hmod, he⟩ := mem_filter.mp hb
      exact ⟨hm, Or.inr hmod, he⟩
  have hdisj : Disjoint suppliers E := by
    rw [disjoint_left]
    intro p hp he
    have hmod := (hE he).2.1
    have hexp := Nat.even_iff.mp (hE he).2.2
    simp only [suppliers, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num at hmod
    · simp [h3] at hexp
    · simp [h19] at hexp
  have hhalf_mod {p : ℕ} (hp : p ∈ E) : shift p % 4 = 2 := by
    have hmod := (hE hp).2.1
    exact even_shift_mod_four (Nat.odd_iff.mpr (by omega)) (hE hp).2.2
  have hhalf_eq {p : ℕ} (hp : p ∈ E) : 2 * half p = shift p :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by have := hhalf_mod hp; omega))

  -- The factors at 3 and 19 contribute 61 and 5, respectively.
  have hfixed : 305 * (2 ^ t + 1) ∣ ∏ p ∈ suppliers, shift p := by
    have heq : ∏ p ∈ suppliers, shift p = (1 + 2 ^ t) * (244 * 20) := by
      norm_num [suppliers, prod_insert, shift, power, ht, h3, h19]
    rw [heq]
    exact ⟨16, by ring⟩
  have hshifts : (∏ p ∈ E, half p) ∣ ∏ p ∈ E, shift p :=
    prod_dvd_prod_of_dvd _ _ fun p hp => ⟨2, by rw [mul_comm, hhalf_eq hp]⟩
  have hbudget₂ : budget ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    calc
      budget ∣ (∏ p ∈ suppliers, shift p) * ∏ p ∈ E, shift p :=
        mul_dvd_mul hfixed hshifts
      _ = ∏ p ∈ suppliers ∪ E, shift p := (prod_union hdisj).symm
      _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (union_subset hsuppliers fun _ hp => (hE hp).1)

  -- The binary shift and the even-power half-shifts have only primes that are 1 mod 4.
  have hbinaryOdd : Odd (2 ^ t + 1) := by
    rw [Nat.odd_iff, Nat.add_mod, Nat.pow_mod]
    simp [ht0]
  have hte : Even t := Nat.even_iff.mpr (by
    have hf : t % 4 = 0 := Nat.mod_eq_zero_of_dvd hfour
    omega)
  have hbudgetPrime {q : ℕ} (hq : q.Prime) (hd : q ∣ budget) : q % 4 = 1 := by
    rcases hq.dvd_mul.mp hd with hfixed | hprod
    · rcases hq.dvd_mul.mp hfixed with hc | hbinary
      · rcases hq.dvd_mul.mp (show q ∣ 61 * 5 from hc) with h61 | h5
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 61)).mp h61]
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5]
      · have hq2 : q ≠ 2 := by
          rintro rfl
          exact hbinaryOdd.not_two_dvd_nat hbinary
        exact prime_mod_four_of_dvd_even_shift hq hq2 hte (by simpa [add_comm] using hbinary)
    · obtain ⟨p, hp, hhalf⟩ := (Nat.prime_iff.mp hq).dvd_finsetProd_iff half |>.mp hprod
      have hodd : Odd (half p) := Nat.odd_iff.mpr (by
        have := hhalf_mod hp
        dsimp [half]
        omega)
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd.not_two_dvd_nat hhalf
      have hd' : q ∣ shift p := hhalf.trans ⟨2, by rw [mul_comm, hhalf_eq hp]⟩
      exact prime_mod_four_of_dvd_even_shift hq hq2 (hE hp).2.2 hd'

  have hbudget_dvd : budget ∣ n := by
    have hcop : Nat.Coprime 2 budget :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        have := hbudgetPrime Nat.prime_two hd
        omega
    exact hcop.symm.dvd_of_dvd_mul_left hbudget₂
  have hbudget_ne : budget ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hbudget_dvd)
  have hbudget_T : budget ∣ ∏ p ∈ T, power p :=
    dvd_prod_of_primeFactors_subset hbudget_ne hn hbudget_dvd (by
      intro q hq
      obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq', hd.trans hbudget_dvd, hn⟩,
        hbudgetPrime hq' hd⟩)
  have hTpos : 0 < ∏ p ∈ T, power p :=
    prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1) _
  have hbudget_le := Nat.le_of_dvd hTpos hbudget_T

  -- Split the available prime powers by exponent.
  have hS (p : ℕ) : p ∈ S ↔
      p ∈ n.primeFactors ∧ p % 4 = 1 ∧ n.factorization p = 1 := by
    constructor
    · intro hp
      have hf := (hsimple p).mpr (by
        simp only [S, mem_insert, mem_singleton] at hp ⊢
        tauto)
      have hmod : p % 4 = 1 := by
        simp only [S, mem_insert, mem_singleton] at hp
        omega
      exact ⟨hmem (by rw [hf.2.2]; decide), hmod, hf.2.2⟩
    · rintro ⟨hp, hmod, he⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp5 : 5 ≤ p := by have := hprime.two_le; omega
      have hf := (hsimple p).mp ⟨hprime, hp5, he⟩
      simp only [S, mem_insert, mem_singleton] at hf ⊢
      omega
  have hT : T = A ∪ (S ∪ R) := by
    ext p
    by_cases hp : p ∈ n.primeFactors
    · have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp))
      simp only [T, A, R, mem_filter, mem_union, hS, hp, true_and, Nat.even_iff, Nat.odd_iff]
      omega
    · simp [T, A, R, hS, hp]
  have hASR : Disjoint A (S ∪ R) := by
    simp only [disjoint_left, A, R, mem_union, mem_filter, hS, Nat.even_iff, Nat.odd_iff]
    intro p
    omega
  have hSR : Disjoint S R := by
    simp only [disjoint_left, R, mem_filter, hS]
    intro p
    omega
  have hSprod : ∏ p ∈ S, power p = 40885 := by
    calc
      _ = ∏ p ∈ S, p := prod_congr rfl fun p hp => by simp [power, ((hS p).mp hp).2.2]
      _ = _ := by norm_num [S, prod_insert]
  have hAB : Disjoint A B := by
    simp only [disjoint_left, A, B, mem_filter]
    intro p
    omega
  have hApos : 0 < ∏ p ∈ A, half p := by
    apply prod_pos
    intro p hp
    have hpos : 0 < power p := pow_pos (Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1) _
    dsimp [half, shift]
    omega
  have hAupper : (∏ p ∈ A, power p) ≤ 2 ^ A.card * ∏ p ∈ A, half p := by
    calc
      _ ≤ ∏ p ∈ A, 2 * half p := by
        apply prod_le_prod'
        intro p hp
        rw [hhalf_eq (mem_union_left _ hp)]
        exact Nat.le_add_left _ _
      _ = _ := by rw [prod_mul_distrib, prod_const]

  apply Nat.le_of_mul_le_mul_right _ hApos
  calc
    _ = budget := by dsimp [budget, E]; rw [prod_union hAB]; ac_rfl
    _ ≤ ∏ p ∈ T, power p := hbudget_le
    _ = (∏ p ∈ A, power p) * (40885 * ∏ p ∈ R, power p) := by
      rw [hT, prod_union hASR, prod_union hSR, hSprod]
    _ ≤ (2 ^ A.card * ∏ p ∈ A, half p) * (40885 * ∏ p ∈ R, power p) :=
      Nat.mul_le_mul_right _ hAupper
    _ = _ := by ac_rfl
