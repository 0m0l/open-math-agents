import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1

/-! For the remaining odd Markov numbers, all three quantities
`c`, `3*c-2` and `3*c+2` have at least two distinct prime factors
and each prime factor is one modulo four. A finite support and
discriminant check discharges the candidates below 8192. -/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H1_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
  (markov_add_identity markov_sub_identity)
open scoped BigOperators

private theorem sum_square_prime_mod_four {q : ℕ} {x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hy : ¬ (q : ℤ) ∣ y) (hs : (q : ℤ) ∣ x^2+y^2) :
    q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp h)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2) q).mpr hs
  push_cast at hz
  have hsquare : (x : ZMod q)^2 = -(y : ZMod q)^2 := eq_neg_of_add_eq_zero_left hz
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy0 hsquare
  have hOdd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega


private def admissible (n : ℕ) : Prop :=
  2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q % 4 = 1)

private instance (n : ℕ) : Decidable (admissible n) := by
  unfold admissible
  infer_instance


private def disc (a c : ℕ) : ℕ := (3*a*c)^2-4*(a^2+c^2)

private theorem entry_square_le {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) : a^2 ≤ c := by
  obtain ⟨ha, hab, hbc, he⟩ := ht
  have hc : 0 < c := (ha.trans_le hab).trans_le hbc
  have hA := Nat.pow_le_pow_left (hab.trans hbc) 2
  have hB := Nat.pow_le_pow_left hbc 2
  have hMul : (a*b)*(3*c) ≤ c*(3*c) := by nlinarith only [he, hA, hB]
  have hProd := Nat.le_of_mul_le_mul_right hMul (show 0 < 3*c by positivity)
  rw [pow_two]
  exact (Nat.mul_le_mul_left a hab).trans hProd

private theorem entry_lt {a b c U : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hU : c < U^2) :
    a < U := by
  by_contra! h
  exact (not_le_of_gt hU) ((Nat.pow_le_pow_left h 2).trans (entry_square_le ht))

private theorem square_discriminant {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) :
    (disc a c).sqrt^2 = disc a c ∧ 2*b+(disc a c).sqrt = 3*a*c := by
  obtain ⟨ha, _, hbc, he⟩ := ht
  have hAC : c ≤ a*c := by simpa using Nat.mul_le_mul_right c (show 1 ≤ a by omega)
  have hBound : 2*b ≤ 3*a*c := by rw [Nat.mul_assoc]; omega
  let z := 3*a*c-2*b
  have hZ : 3*a*c = 2*b+z := by dsimp [z]; omega
  have hSq := congrArg (fun n : ℕ => n^2) hZ
  have hMul := congrArg (fun n : ℕ => b*n) hZ
  have hDisc : (3*a*c)^2 = z^2+4*(a^2+c^2) := by nlinarith only [he,hSq,hMul]
  have hD : disc a c = z^2 := by dsimp [disc]; omega
  have hS : (disc a c).sqrt = z := by rw [hD, Nat.sqrt_eq']
  exact ⟨by rw [hS, hD], by rw [hS, hZ]⟩

private theorem all_primes_one_mod_four {n : ℕ} (hn : n ≠ 0)
    (hEach : ∀ q ∈ n.primeFactors, q%4=1) : n%4=1 := by
  have hF : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hC : (n : ZMod 4) = 1 := calc
    _ = ((∏ q ∈ n.primeFactors, q ^ n.factorization q : ℕ) : ZMod 4) := by rw [hF]
    _ = ∏ q ∈ n.primeFactors, (q : ZMod 4) ^ n.factorization q := by
      simp only [Nat.cast_prod, Nat.cast_pow]
    _ = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      rw [← ZMod.natCast_mod q 4, hEach q hq, Nat.cast_one, one_pow]
  have hOne : (1 : ZMod 4).val=1 := by decide
  simpa only [ZMod.val_natCast,hOne] using congrArg ZMod.val hC

private theorem admissible_of_shift {c n : ℕ} {x v : ℤ} (hn : 2 ≤ n) (ho : Odd n)
    (hNot : ¬ IsPrimePow n) (hCoprime : ∀ q, q.Prime → q ∣ n → ¬ q ∣ c)
    (hSquare : x^2+(c : ℤ)^2 = (n : ℤ)*v) : admissible n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, s, hs, hrs⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hNot
    exact Finset.one_lt_card.mpr ⟨r,hr,s,hs,hrs⟩
  · intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hne : q ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hd)
    have hqc := hCoprime q hp hd
    have hqZ : ¬ (q : ℤ) ∣ (c : ℤ) := by exact_mod_cast hqc
    have hnZ : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
    exact sum_square_prime_mod_four hp hne hqZ (by rw [hSquare]; exact dvd_mul_of_dvd_left hnZ v)

private theorem odd_support {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hc : Odd c)
    (hCard : 2 ≤ (c.primeFactors.erase 2).card)
    (hMod : ∀ q ∈ c.primeFactors, q ≠ 2 → q%4=1)
    (hNot : ¬ (IsPrimePow (3*c-2) ∨ IsPrimePow (3*c+2))) :
    c%4=1 ∧ admissible c ∧ admissible (3*c-2) ∧ admissible (3*c+2) := by
  have hcPos : 0 < c := (ht.1.trans_le ht.2.1).trans_le ht.2.2.1
  have hc2 : 2 ≤ c := by
    by_contra! h
    have hc1 : c = 1 := by omega
    simp [hc1] at hCard
  have hnot2 : 2 ∉ c.primeFactors := fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hEach (q : ℕ) (hq : q ∈ c.primeFactors) : q%4=1 :=
    hMod q hq (fun e => hnot2 (e ▸ hq))
  have hAd : admissible c := ⟨by simpa only [Finset.erase_eq_of_notMem hnot2] using hCard, hEach⟩
  have hcOdd := Nat.odd_iff.mp hc
  have hdOdd : Odd (3*c-2) := Nat.odd_iff.mpr (by omega)
  have heOdd : Odd (3*c+2) := Nat.odd_iff.mpr (by omega)
  have hNo (q : ℕ) (hq : q.Prime) (hShift : q ∣ 3*c-2 ∨ q ∣ 3*c+2) : ¬ q ∣ c := by
    intro hqC
    have hq2 : q ≠ 2 := fun e => hc.not_two_dvd_nat (e ▸ hqC)
    have hq3 : q ∣ 3*c := dvd_mul_of_dvd_right hqC 3
    have hd : q ∣ 2 := by
      rcases hShift with h | h
      · have h' := Nat.dvd_sub hq3 h
        rwa [show 3*c-(3*c-2)=2 by omega] at h'
      · have h' := Nat.dvd_sub h hq3
        rwa [show 3*c+2-3*c=2 by omega] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hdEq : ((b : ℤ)-a)^2+(c : ℤ)^2 = ((3*c-2 : ℕ) : ℤ)*((a : ℤ)*b) := by
    rw [Nat.cast_sub (show 2 ≤ 3*c by omega)]
    push_cast
    have h := markov_sub_identity ht.2.2.2
    linear_combination h
  have heEq : ((a : ℤ)+b)^2+(c : ℤ)^2 = ((3*c+2 : ℕ) : ℤ)*((a : ℤ)*b) := by
    push_cast
    have h := markov_add_identity ht.2.2.2
    linear_combination h
  exact ⟨all_primes_one_mod_four hcPos.ne' hEach,hAd,
    admissible_of_shift (by omega) hdOdd (fun h => hNot (Or.inl h))
      (fun q hp hq => hNo q hp (Or.inl hq)) hdEq,
    admissible_of_shift (by omega) heOdd (fun h => hNot (Or.inr h))
      (fun q hp hq => hNo q hp (Or.inr hq)) heEq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem finite_table (j : Fin 32) : ∀ i : Fin 64,
    let c := 4*(64*j.val+i.val)+1
    admissible c → admissible (3*c-2) → admissible (3*c+2) →
    ∀ a : Fin 91, 0 < a.val → (disc a.val c).sqrt^2 = disc a.val c →
      2*a.val+(disc a.val c).sqrt ≤ 3*a.val*c → 3*a.val*c ≤ 2*c+(disc a.val c).sqrt →
      c = 1325 ∧ a.val = 13 := by
  fin_cases j <;> decide +kernel

private theorem uniqueness_small {a b c a' b' t : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (ht' : IsNormalizedMarkovTriple a' b' c) (hc : c = 4*t+1) (hSmall : t < 2048)
    (hm : admissible c) (hd : admissible (3*c-2)) (he : admissible (3*c+2)) :
    a = a' ∧ b = b' := by
  have hTable := finite_table ⟨t/64, by omega⟩ ⟨t%64, Nat.mod_lt _ (by decide)⟩
  dsimp only at hTable
  rw [show 64*(t/64)+t%64 = t by omega, ← hc] at hTable
  have hFirst (x y : ℕ) (hxy : IsNormalizedMarkovTriple x y c) : x = 13 := by
    have hX : x < 91 := entry_lt hxy (by omega : c < 91^2)
    obtain ⟨hD,hBalance⟩ := square_discriminant hxy
    have hXY := hxy.2.1
    have hYC := hxy.2.2.1
    have hL : 2*x+(disc x c).sqrt ≤ 3*x*c := by omega
    have hU : 3*x*c ≤ 2*c+(disc x c).sqrt := by omega
    exact (hTable hm hd he ⟨x,hX⟩ hxy.1 hD hL hU).2
  have ha := hFirst a b ht
  have ha' := hFirst a' b' ht'
  have hb := (square_discriminant ht).2
  have hb' := (square_discriminant ht').2
  rw [ha] at hb
  rw [ha'] at hb'
  exact ⟨ha.trans ha'.symm, by omega⟩

/-- The first residue class of the remaining odd Markov numbers. -/
def H1 : Prop := ∀ a b c a' b' t : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c=4*t+1 → 2048 ≤ t → c%3=1 →
    (∀ n ∈ ({c, 3*c-2, 3*c+2} : Finset ℕ),
       2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q%4=1)) →
    a = a' ∧ b = b'

/-- The second residue class of the remaining odd Markov numbers. -/
def H2 : Prop := ∀ a b c a' b' t : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c=4*t+1 → 2048 ≤ t → c%3=2 →
    (∀ n ∈ ({c, 3*c-2, 3*c+2} : Finset ℕ),
       2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q%4=1)) →
    a = a' ∧ b = b'

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 a b c a' b' ht ht' _ hCard hMod hOdd hNot
  obtain ⟨hc4,hm,hd,he⟩ := odd_support ht hOdd hCard hMod hNot
  obtain ⟨t,hc⟩ : ∃ t : ℕ, c=4*t+1 := ⟨c/4,by omega⟩
  by_cases hSmall : t<2048
  · exact uniqueness_small ht ht' hc hSmall hm hd he
  have hZero : c%3 ≠0 := by
    intro h
    have hMem : 3 ∈ c.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_mod_eq_zero h,by omega⟩
    have hBad := hm.2 3 hMem
    norm_num at hBad
  have hSupports : ∀ n ∈ ({c, 3*c-2, 3*c+2} : Finset ℕ),
      2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q%4=1) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact hm
    · exact hd
    · exact he
  rcases (show c%3=1 ∨ c%3=2 by omega) with hz | ho
  · exact h1 a b c a' b' t ht ht' hc (by omega) hz hSupports
  · exact h2 a b c a' b' t ht ht' hc (by omega) ho hSupports

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H1_R1
