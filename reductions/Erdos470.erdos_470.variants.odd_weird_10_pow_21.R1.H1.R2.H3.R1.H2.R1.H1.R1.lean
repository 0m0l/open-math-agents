import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

/-!
Split the seven-prime case by divisibility by seven and the exponent of three.
Use primitive abundance to bound the additional primes from below, and use
the product of prime-power abundancy indices to bound them from above.
Deleting one copy of any prime gives the cofactor excess identity in each case.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1

open scoped BigOperators
open ArithmeticFunction

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def primeCeiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ primeCeiling p := by
  have hpos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, primeCeiling, div_le_div_iff₀ (pow_pos hpos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem primeCeiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeCeiling q ≤ primeCeiling p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq' : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [primeCeiling, primeCeiling, div_le_div_iff₀ (sub_pos.mpr hq') (sub_pos.mpr hp')]
  nlinarith only [hpq']

private theorem index_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, powerIndex p (n.factorization p) := by
  have hcast : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [Nat.abundancyIndex, ← sigma_one_apply,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow,
    Finset.prod_div_distrib]
  rw [← hcast]

private theorem tailIndex {n : ℕ} {s : Finset ℕ} {a : ℚ}
    (ha : n.Abundant) (hs : s ⊆ n.primeFactors)
    (hcore : (∏ p ∈ s, powerIndex p (n.factorization p)) ≤ a) :
    2 < a * (((n.primeFactors \ s).sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have h := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [index_eq_prod ha.pos.ne', ← Finset.prod_sdiff hs, mul_comm] at h
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact h.trans_le (mul_le_mul_of_nonneg_right hcore (Finset.prod_nonneg fun p _ =>
    powerIndex_nonneg p _))

private theorem tailProductBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map primeCeiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    have htail : 0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod :=
      List.prod_nonneg (by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact powerIndex_nonneg q _)
    have hbpos : (1 : ℚ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (primeCeiling_antitone hb.1 hb.2))
      ih htail (div_nonneg (by positivity) (sub_nonneg.mpr hbpos))

private theorem primeFloor {p lo hi : ℕ} (hp : p.Prime) (hle : lo ≤ p)
    (hgap : ∀ i : Fin (hi - lo), ¬ (lo + i.val).Prime) : hi ≤ p := by
  by_contra! hlt
  have hi' : p - lo < hi - lo := by omega
  have he : lo + (p - lo) = p := by omega
  exact hgap ⟨p - lo, hi'⟩ (he.symm ▸ hp)

private theorem successiveBounds {p a : ℕ} {ps bs : List ℕ}
    (hle : 2 ≤ a ∧ a ≤ p) (hps : (p :: ps).Pairwise (· < ·))
    (hprime : ∀ r ∈ ps, r.Prime)
    (hbs : (a :: bs).IsChain fun x y =>
      2 ≤ y ∧ ∀ i : Fin (y - (x + 1)), ¬ (x + 1 + i.val).Prime)
    (hlen : ps.length = bs.length) :
    List.Forall₂ (fun b q => 2 ≤ b ∧ b ≤ q) (a :: bs) (p :: ps) := by
  induction bs generalizing a p ps with
  | nil =>
    have he : ps = [] := List.length_eq_zero_iff.mp hlen
    subst ps
    exact .cons hle .nil
  | cons b bs ih =>
    cases ps with
    | nil => simp at hlen
    | cons q ps =>
      obtain ⟨hab, hchain⟩ := List.isChain_cons_cons.mp hbs
      obtain ⟨hpq, htail⟩ := List.pairwise_cons.mp hps
      have hqge : a + 1 ≤ q := by have := hpq q (by simp); omega
      have hq := primeFloor (hprime q (by simp)) hqge hab.2
      exact .cons hle (ih ⟨hab.1, hq⟩ htail (fun r hr => hprime r (by simp [hr]))
        hchain (by simpa using hlen))

private theorem tailHead {s : Finset ℕ} {k : ℕ} (h : s.card = k + 1) :
    ∃ p ps, s.sort = p :: ps ∧ p ∈ s ∧ ps.length = k := by
  have hlen : s.sort.length = k + 1 := (Finset.length_sort (· ≤ ·)).trans h
  obtain ⟨p, ps, hs, hp⟩ := List.length_eq_succ_iff.mp hlen
  exact ⟨p, ps, hs.symm, (Finset.mem_sort (· ≤ ·)).mp (by rw [← hs]; simp), hp⟩

private theorem leastTailLe {n : ℕ} {s : Finset ℕ} {a : ℚ}
    {p q b : ℕ} {ps qs : List ℕ}
    (ha : n.Abundant) (hs : s ⊆ n.primeFactors)
    (ht : (n.primeFactors \ s).sort = p :: ps) (hlen : ps.length = qs.length)
    (hcore : (∏ r ∈ s, powerIndex r (n.factorization r)) ≤ a) (ha0 : 0 ≤ a)
    (hq2 : 2 ≤ q)
    (hgap : ∀ i : Fin (q - (b + 1)), ¬ (b + 1 + i.val).Prime)
    (hchain : (q :: qs).IsChain fun x y =>
      2 ≤ y ∧ ∀ i : Fin (y - (x + 1)), ¬ (x + 1 + i.val).Prime)
    (hcut : a * ((q :: qs).map primeCeiling).prod ≤ 2) : p ≤ b := by
  have hprime (r : ℕ) (hr : r ∈ p :: ps) : r.Prime := by
    have hm : r ∈ n.primeFactors \ s := by simpa [← ht] using hr
    exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hm).1
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort (n.primeFactors \ s))
  rw [ht] at hsort
  by_contra! hgt
  have hp := primeFloor (hprime p (by simp)) (by omega) hgap
  have hbounds := successiveBounds ⟨hq2, hp⟩ hsort
    (fun r hr => hprime r (by simp [hr])) hchain hlen
  have hab := tailIndex ha hs hcore
  rw [ht] at hab
  exact (not_lt_of_ge hcut) (hab.trans_le
    (mul_le_mul_of_nonneg_left (tailProductBound n hbounds) ha0))

private theorem core35 {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  · exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩

private theorem core357 {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  · exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  · exact Nat.mem_primeFactors.mpr ⟨by decide, h7, hn⟩

private theorem core35Bound {n : ℕ} {a b : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a)
    (h5 : powerIndex 5 (n.factorization 5) ≤ b) :
    (∏ p ∈ ({3, 5} : Finset ℕ), powerIndex p (n.factorization p)) ≤ a * b := by
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  exact mul_le_mul h3 h5 (powerIndex_nonneg 5 _) ((powerIndex_nonneg 3 _).trans h3)

private theorem core357Bound {n : ℕ} {a b c : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a)
    (h5 : powerIndex 5 (n.factorization 5) ≤ b)
    (h7 : powerIndex 7 (n.factorization 7) ≤ c) :
    (∏ p ∈ ({3, 5, 7} : Finset ℕ), powerIndex p (n.factorization p)) ≤ a * (b * c) := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  exact mul_le_mul h3
    (mul_le_mul h5 h7 (powerIndex_nonneg 7 _) ((powerIndex_nonneg 5 _).trans h5))
    (mul_nonneg (powerIndex_nonneg 5 _) (powerIndex_nonneg 7 _)) ((powerIndex_nonneg 3 _).trans h3)

private theorem oneIndex (p : ℕ) (hp : p ≠ 0) :
    powerIndex p 1 = 1 + 1 / (p : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  simp [powerIndex, Finset.sum_range_succ, add_div, hp', add_comm]

private theorem threeSquareIndex : powerIndex 3 2 = 13 / 9 := by
  norm_num [powerIndex, Finset.sum_range_succ]

private theorem deficientDivisor {n d : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (hd : d ∣ n) (hsmall : d.primeFactors.card < 7) :
    sigma 1 d < 2 * d := by
  have hne : d ≠ n := by
    intro he
    rw [he, hc] at hsmall
    exact (lt_irrefl 7) hsmall
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change (∑ k ∈ d.properDivisors, k) < d at hdef
  omega

private theorem deficientPrimeExtension {n d q : ℕ} {s : Finset ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (hd : d ∣ n) (hd0 : d ≠ 0) (hs : d.primeFactors = s) (hcard : s.card ≤ 5)
    (hq : q ∈ n.primeFactors) (hqs : q ∉ s) :
    sigma 1 d * (q + 1) < 2 * (d * q) := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hcop : d.Coprime q := hprime.coprime_iff_not_dvd.mpr (fun h => hqs
    (hs ▸ Nat.mem_primeFactors.mpr ⟨hprime, h, hd0⟩)) |>.symm
  have hsmall : (d * q).primeFactors.card < 7 := by
    rw [Nat.primeFactors_mul hd0 hprime.ne_zero, hs, hprime.primeFactors]
    have hu := Finset.card_union_le s ({q} : Finset ℕ)
    simp only [Finset.card_singleton] at hu
    omega
  have hlt := deficientDivisor ha hprim hc
    (hcop.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hq)) hsmall
  have hsig : sigma 1 q = q + 1 := by
    simpa using sigma_one_apply_prime_pow hprime (i := 1)
  rwa [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig] at hlt

private theorem exponentsOn315 {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (h315 : 315 ∣ n) : n.factorization 5 = 1 ∧ n.factorization 7 = 1 := by
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h5pos := h5.factorization_pos_of_dvd ha.pos.ne' ((by decide : 5 ∣ 315).trans h315)
  have h7pos := h7.factorization_pos_of_dvd ha.pos.ne' ((by decide : 7 ∣ 315).trans h315)
  constructor
  · by_contra! he
    have h25 : 25 ∣ n := (h5.pow_dvd_iff_le_factorization ha.pos.ne').mpr (by omega : 2 ≤ _)
    have h1575 : 1575 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 25 63)
      h25 ((by decide : 63 ∣ 315).trans h315)
    have h := deficientDivisor ha hprim hc h1575 (by decide +kernel)
    rw [show sigma 1 1575 = 3224 by decide +kernel] at h
    omega
  · by_contra! he
    have h49 : 49 ∣ n := (h7.pow_dvd_iff_le_factorization ha.pos.ne').mpr (by omega : 2 ≤ _)
    have h2205 : 2205 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 49 45)
      h49 ((by decide : 45 ∣ 315).trans h315)
    have h := deficientDivisor ha hprim hc h2205 (by decide +kernel)
    rw [show sigma 1 2205 = 4446 by decide +kernel] at h
    omega

private theorem primeRangeOn315 {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (h315 : 315 ∣ n) (he3 : n.factorization 3 = 2)
    (he5 : n.factorization 5 = 1) (he7 : n.factorization 7 = 1) :
    (∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p = 7 ∨ 107 ≤ p) ∧
    (∃ p ∈ n.primeFactors, 107 ≤ p ∧ p ≤ 401) := by
  let s : Finset ℕ := {3, 5, 7}
  have hs : s ⊆ n.primeFactors :=
    core357 ha.pos.ne' ((by decide : 3 ∣ 315).trans h315)
      ((by decide : 5 ∣ 315).trans h315) ((by decide : 7 ∣ 315).trans h315)
  have hlower (p : ℕ) (hp : p ∈ n.primeFactors) (hps : p ∉ s) : 107 ≤ p := by
    have h := deficientPrimeExtension ha hprim hc h315 (by decide)
      (show (315 : ℕ).primeFactors = {3, 5, 7} by decide +kernel) (by decide) hp hps
    rw [show sigma 1 315 = 624 by decide +kernel] at h
    exact primeFloor (Nat.prime_of_mem_primeFactors hp) (show 105 ≤ p by omega)
      (by decide +kernel)
  have hcard : (n.primeFactors \ s).card = 4 := by
    rw [Finset.card_sdiff_of_subset hs, hc]
    decide
  obtain ⟨p, ps, ht, hp, hlen⟩ := tailHead (k := 3) hcard
  have hcore := core357Bound (n := n)
    (show powerIndex 3 (n.factorization 3) ≤ 13 / 9 by rw [he3, threeSquareIndex])
    (show powerIndex 5 (n.factorization 5) ≤ 6 / 5 by rw [he5, oneIndex 5 (by decide)]; norm_num)
    (show powerIndex 7 (n.factorization 7) ≤ 8 / 7 by rw [he7, oneIndex 7 (by decide)]; norm_num)
  have hupper := leastTailLe (b := 401) (q := 409) (qs := [419, 421, 431])
    ha hs ht (by simpa using hlen) hcore (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  obtain ⟨hpn, hps⟩ := Finset.mem_sdiff.mp hp
  refine ⟨?_, ⟨p, hpn, hlower p hpn hps, hupper⟩⟩
  intro q hq
  by_cases hqs : q ∈ s
  · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hqs
    tauto
  · exact Or.inr (Or.inr (Or.inr (hlower q hq hqs)))

private theorem upperWithSeven {n : ℕ} (ha : n.Abundant) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (he3 : n.factorization 3 = 1) :
    ∃ p ∈ n.primeFactors \ ({3, 5, 7} : Finset ℕ), p ≤ 131 ∧
      (n.factorization 5 = 1 → p ≤ 47) ∧
      (n.factorization 7 = 1 → p ≤ 73) ∧
      (n.factorization 5 = 1 → n.factorization 7 = 1 → p ≤ 37) := by
  let s : Finset ℕ := {3, 5, 7}
  have hs : s ⊆ n.primeFactors := core357 ha.pos.ne' h3 h5 h7
  have hcard : (n.primeFactors \ s).card = 4 := by
    rw [Finset.card_sdiff_of_subset hs, hc]
    decide
  obtain ⟨p, ps, ht, hp, hlen⟩ := tailHead (k := 3) hcard
  have ha3 : powerIndex 3 (n.factorization 3) ≤ 4 / 3 := by
    rw [he3, oneIndex 3 (by decide)]
    norm_num
  have ha5 : powerIndex 5 (n.factorization 5) ≤ 5 / 4 := by
    refine (powerIndex_le_ceiling (show 2 ≤ 5 by decide) (n.factorization 5)).trans ?_
    norm_num [primeCeiling]
  have ha7 : powerIndex 7 (n.factorization 7) ≤ 7 / 6 := by
    refine (powerIndex_le_ceiling (show 2 ≤ 7 by decide) (n.factorization 7)).trans ?_
    norm_num [primeCeiling]
  have ha5one (he : n.factorization 5 = 1) : powerIndex 5 (n.factorization 5) ≤ 6 / 5 := by
    rw [he, oneIndex 5 (by decide)]
    norm_num
  have ha7one (he : n.factorization 7 = 1) : powerIndex 7 (n.factorization 7) ≤ 8 / 7 := by
    rw [he, oneIndex 7 (by decide)]
    norm_num
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · exact leastTailLe (q := 137) (qs := [139, 149, 151])
      ha hs ht (by simpa using hlen) (core357Bound ha3 ha5 ha7) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  · intro he5
    exact leastTailLe (q := 53) (qs := [59, 61, 67])
      ha hs ht (by simpa using hlen) (core357Bound ha3 (ha5one he5) ha7) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  · intro he7
    exact leastTailLe (q := 79) (qs := [83, 89, 97])
      ha hs ht (by simpa using hlen) (core357Bound ha3 ha5 (ha7one he7)) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  · intro he5 he7
    exact leastTailLe (q := 41) (qs := [43, 47, 53])
      ha hs ht (by simpa using hlen) (core357Bound ha3 (ha5one he5) (ha7one he7)) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])

private theorem lowerWithSeven {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    ∀ p ∈ n.primeFactors \ ({3, 5, 7} : Finset ℕ),
      (25 ∣ n → 19 ≤ p) ∧ (49 ∣ n → 17 ≤ p) ∧ (25 ∣ n → 49 ∣ n → 29 ≤ p) := by
  intro p hp
  obtain ⟨hpn, hps⟩ := Finset.mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have h21 : 21 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 7) h3 h7
  have h15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) h3 h5
  refine ⟨?_, ?_, ?_⟩
  · intro h25
    have h525 : 525 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 25 21) h25 h21
    have h := deficientPrimeExtension ha hprim hc h525 (by decide)
      (by decide +kernel) (by decide) hpn hps
    rw [show sigma 1 525 = 992 by decide +kernel] at h
    exact primeFloor hprime (show 18 ≤ p by omega) (by decide +kernel)
  · intro h49
    have h735 : 735 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 49 15) h49 h15
    have h := deficientPrimeExtension ha hprim hc h735 (by decide)
      (by decide +kernel) (by decide) hpn hps
    rw [show sigma 1 735 = 1368 by decide +kernel] at h
    exact primeFloor hprime (show 14 ≤ p by omega) (by decide +kernel)
  · intro h25 h49
    have h147 : 147 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 49) h3 h49
    have h3675 : 3675 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 25 147)
      h25 h147
    have h := deficientPrimeExtension ha hprim hc h3675 (by decide)
      (by decide +kernel) (by decide) hpn hps
    rw [show sigma 1 3675 = 7068 by decide +kernel] at h
    exact primeFloor hprime (show 26 ≤ p by omega) (by decide +kernel)

private theorem smallOddPrime {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) (hlt : p < 17) :
    p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
  have checked : ∀ i : Fin 17, i.val.Prime → Odd i.val →
      i.val ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by decide +kernel
  exact checked ⟨p, hlt⟩ (Nat.prime_of_mem_primeFactors hp)
    (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))

private theorem supportWithOneFive {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 7) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hn7 : ¬ 7 ∣ n) (hn11 : ¬ 11 ∣ n) (hn13 : ¬ 13 ∣ n)
    (he3 : n.factorization 3 = 1) (he5 : n.factorization 5 = 1) :
    n.primeFactors = {3, 5, 17, 19, 23, 29, 31} := by
  have hs := core35 ha.pos.ne' h3 h5
  let tail := n.primeFactors \ ({3, 5} : Finset ℕ)
  have hcard : tail.card = 5 := by
    dsimp [tail]
    rw [Finset.card_sdiff_of_subset hs, hc]
    decide
  obtain ⟨a, as, hfirst, _, hlen⟩ := tailHead (k := 4) hcard
  obtain ⟨b, bs, hb, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨c, cs, hc', hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨d, ds, hd, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨e, es, he, hlen⟩ := List.length_eq_succ_iff.mp hlen
  have hlist : tail.sort = [a, b, c, d, e] := by
    rw [hfirst, ← hb, ← hc', ← hd, ← he, List.length_eq_zero_iff.mp hlen]
  have hmember {p : ℕ} (hp : p ∈ [a, b, c, d, e]) : p ∈ tail :=
    (Finset.mem_sort (· ≤ ·)).mp (by rwa [hlist])
  have htail {p : ℕ} (hp : p ∈ tail) : p.Prime ∧ 17 ≤ p := by
    obtain ⟨hpn, hps⟩ := Finset.mem_sdiff.mp hp
    have hdiv := Nat.dvd_of_mem_primeFactors hpn
    refine ⟨Nat.prime_of_mem_primeFactors hpn, ?_⟩
    by_contra! h
    have hsmall := smallOddPrime ho hpn h
    have h7 : p ≠ 7 := fun e => hn7 (e ▸ hdiv)
    have h11 : p ≠ 11 := fun e => hn11 (e ▸ hdiv)
    have h13 : p ≠ 13 := fun e => hn13 (e ▸ hdiv)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsmall hps
    omega
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort tail)
  rw [hlist] at hsort
  have hbase := successiveBounds (a := 17) (bs := [19, 23, 29, 31])
    ⟨by decide, (htail (hmember (by simp))).2⟩ hsort
    (fun q hq => (htail (hmember (by simp [hq]))).1) (by decide +kernel) rfl
  have he37 : e < 37 := by
    by_contra! he37
    have hbounds : List.Forall₂ (fun y p => 2 ≤ y ∧ y ≤ p) [17, 19, 23, 29, 37] [a, b, c, d, e] :=
      .cons (hbase.get (i := 0) (by decide) (by simp))
        (.cons (hbase.get (i := 1) (by decide) (by simp))
          (.cons (hbase.get (i := 2) (by decide) (by simp))
            (.cons (hbase.get (i := 3) (by decide) (by simp)) (.cons ⟨by decide, he37⟩ .nil))))
    have hcore := core35Bound (n := n)
      (show powerIndex 3 (n.factorization 3) ≤ 4 / 3 by rw [he3, oneIndex 3 (by decide)]; norm_num)
      (show powerIndex 5 (n.factorization 5) ≤ 6 / 5 by rw [he5, oneIndex 5 (by decide)]; norm_num)
    have h := tailIndex ha hs hcore
    have ht : (n.primeFactors \ ({3, 5} : Finset ℕ)).sort = [a, b, c, d, e] := hlist
    rw [ht] at h
    have hpos : (0 : ℚ) ≤ (4 / 3) * (6 / 5) := by norm_num
    have h' := h.trans_le (mul_le_mul_of_nonneg_left (tailProductBound n hbounds) hpos)
    norm_num [primeCeiling] at h'
  have hweak : [a, b, c, d, e].Pairwise (· ≤ ·) := hsort.imp fun h => h.le
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [hc]; decide)
  intro p hp
  by_cases hsmall : p ∈ ({3, 5} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
    rcases hsmall with rfl | rfl <;> decide
  have hpt : p ∈ tail := Finset.mem_sdiff.mpr ⟨hp, hsmall⟩
  have hpmem := (Finset.mem_sort (· ≤ ·)).mpr hpt
  rw [hlist] at hpmem
  have hpe : p ≤ e := hweak.rel_getLast hpmem
  obtain ⟨hpp, hp17⟩ := htail hpt
  have checked : ∀ i : Fin 20, (17 + i.val).Prime →
      17 + i.val ∈ ({3, 5, 17, 19, 23, 29, 31} : Finset ℕ) := by decide +kernel
  have hindex : p - 17 < 20 := by omega
  have hsum : 17 + (p - 17) = p := by omega
  exact hsum ▸ checked ⟨p - 17, hindex⟩ (hsum.symm ▸ hpp)

private theorem upperWithoutSeven {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 7) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hn7 : ¬ 7 ∣ n) :
    ∃ p ∈ n.primeFactors \ ({3, 5} : Finset ℕ), 11 ≤ p ∧ p ≤ 67 ∧
      (n.factorization 3 = 2 ∨ n.factorization 5 = 1 → p ≤ 41) ∧
      (n.factorization 3 = 2 → n.factorization 5 = 1 → p ≤ 29) := by
  have hs := core35 ha.pos.ne' h3 h5
  have hcard : (n.primeFactors \ ({3, 5} : Finset ℕ)).card = 5 := by
    rw [Finset.card_sdiff_of_subset hs, hc]
    decide
  obtain ⟨p, ps, ht, hp, hlen⟩ := tailHead (k := 4) hcard
  have hp11 : 11 ≤ p := by
    obtain ⟨hpn, hps⟩ := Finset.mem_sdiff.mp hp
    by_contra! hlt
    have hsmall := smallOddPrime ho hpn (by omega)
    have hp7 : p ≠ 7 := fun e => hn7 (e ▸ Nat.dvd_of_mem_primeFactors hpn)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsmall hps
    omega
  have ha3 : powerIndex 3 (n.factorization 3) ≤ 3 / 2 := by
    refine (powerIndex_le_ceiling (show 2 ≤ 3 by decide) (n.factorization 3)).trans ?_
    norm_num [primeCeiling]
  have ha5 : powerIndex 5 (n.factorization 5) ≤ 5 / 4 := by
    refine (powerIndex_le_ceiling (show 2 ≤ 5 by decide) (n.factorization 5)).trans ?_
    norm_num [primeCeiling]
  have ha3two (he : n.factorization 3 = 2) : powerIndex 3 (n.factorization 3) ≤ 13 / 9 := by
    rw [he, threeSquareIndex]
  have ha5one (he : n.factorization 5 = 1) : powerIndex 5 (n.factorization 5) ≤ 6 / 5 := by
    rw [he, oneIndex 5 (by decide)]
    norm_num
  refine ⟨p, hp, hp11, ?_, ?_, ?_⟩
  · exact leastTailLe (q := 71) (qs := [73, 79, 83, 89])
      ha hs ht (by simpa using hlen) (core35Bound ha3 ha5) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  · intro he
    have hcore : (∏ q ∈ ({3, 5} : Finset ℕ), powerIndex q (n.factorization q)) ≤ 65 / 36 := by
      rcases he with he3 | he5
      · exact (core35Bound (ha3two he3) ha5).trans (by norm_num)
      · exact (core35Bound ha3 (ha5one he5)).trans (by norm_num)
    exact leastTailLe (q := 43) (qs := [47, 53, 59, 61])
      ha hs ht (by simpa using hlen) hcore (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])
  · intro he3 he5
    exact leastTailLe (q := 31) (qs := [37, 41, 43, 47])
      ha hs ht (by simpa using hlen) (core35Bound (ha3two he3) (ha5one he5)) (by norm_num)
      (by decide) (by decide +kernel) (by decide +kernel) (by norm_num [primeCeiling])

private theorem elevenRestrictions {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hc : n.primeFactors.card = 7)
    (h35 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h11 : 11 ∣ n) :
    ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ (27 ∣ n ∧ 25 ∣ n) ∧
    (∀ p ∈ n.primeFactors \ ({3, 5, 11} : Finset ℕ),
      (25 ∣ n → 43 ≤ p) ∧ (27 ∣ n → 37 ≤ p)) := by
  have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr h35
  have h45 : 45 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 5) h9 h5
  have h495 : 495 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 45 11) h45 h11
  have reject {m : ℕ} (hm : m ∣ n) (hmc : m.primeFactors.card < 7)
      (hms : 2 * m ≤ sigma 1 m) : False :=
    (not_lt_of_ge hms) (deficientDivisor ha hprim hc hm hmc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h13
    have h6435 : 6435 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 495 13) h495 h13
    exact reject h6435 (by decide +kernel) (by decide +kernel)
  · intro h17
    have h8415 : 8415 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 495 17) h495 h17
    exact reject h8415 (by decide +kernel) (by decide +kernel)
  · rintro ⟨h27, h25⟩
    have h675 : 675 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 25) h27 h25
    have h7425 : 7425 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 675 11) h675 h11
    exact reject h7425 (by decide +kernel) (by decide +kernel)
  · intro p hp
    obtain ⟨hpn, hps⟩ := Finset.mem_sdiff.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    constructor
    · intro h25
      have h225 : 225 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 25) h9 h25
      have h2475 : 2475 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 225 11) h225 h11
      have h := deficientPrimeExtension ha hprim hc h2475 (by decide)
        (by decide +kernel) (by decide) hpn hps
      rw [show sigma 1 2475 = 4836 by decide +kernel] at h
      omega
    · intro h27
      have h135 : 135 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 5) h27 h5
      have h1485 : 1485 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 135 11) h135 h11
      have h := deficientPrimeExtension ha hprim hc h1485 (by decide)
        (by decide +kernel) (by decide) hpn hps
      rw [show sigma 1 1485 = 2880 by decide +kernel] at h
      exact primeFloor hprime (show 33 ≤ p by omega) (by decide +kernel)

private theorem cofactorExcess {n p : ℕ} (ha : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, m.Deficient) (hp : p ∈ n.primeFactors) :
    ∃ k > 0, sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  let u := ordCompl[p] n
  let e := n.factorization p - 1
  have he : e + 1 = n.factorization p :=
    Nat.sub_add_cancel (hprime.factorization_pos_of_dvd ha.pos.ne' hpdvd)
  let m := p ^ e * u
  have hfac : p ^ (e + 1) * u = n := by
    rw [he]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hmp : m * p = n := by
    rw [← hfac, pow_succ]
    dsimp [m]
    ac_rfl
  have hm : 0 < m := Nat.mul_pos (pow_pos hprime.pos _) (Nat.ordCompl_pos p ha.pos.ne')
  have hlt : m < n := by
    rw [← hmp]
    exact lt_mul_of_one_lt_right hm hprime.one_lt
  have hdef := hprim m (Nat.mem_properDivisors.mpr ⟨⟨p, hmp.symm⟩, hlt⟩)
  have hms : sigma 1 m < 2 * m := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change (∑ d ∈ m.properDivisors, d) < m at hdef
    omega
  have hcop : p.Coprime u := Nat.coprime_ordCompl hprime ha.pos.ne'
  have hpow : sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
    rw [sigma_one_apply_prime_pow hprime, sigma_one_apply_prime_pow hprime,
      Finset.sum_range_succ', pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]
  have hsig : sigma 1 n = sigma 1 m * p + sigma 1 u := by
    rw [← hfac, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (e + 1)), hpow]
    change (sigma 1 (p ^ e) * p + 1) * sigma 1 u = sigma 1 (p ^ e * u) * p + sigma 1 u
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e)]
    ring
  have hns : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  let k := 2 * m - sigma 1 m
  have hk : k + sigma 1 m = 2 * m := Nat.sub_add_cancel hms.le
  have hbalance : k * p + sigma 1 n = 2 * n + sigma 1 u := by
    calc
      k * p + sigma 1 n = (k + sigma 1 m) * p + sigma 1 u := by rw [hsig]; ring
      _ = 2 * n + sigma 1 u := by rw [hk, Nat.mul_assoc, hmp]
  refine ⟨k, Nat.sub_pos_of_lt hms, ?_⟩
  change sigma 1 n - 2 * n + k * p = sigma 1 u
  apply Nat.add_right_cancel (m := 2 * n)
  calc
    sigma 1 n - 2 * n + k * p + 2 * n = k * p + (sigma 1 n - 2 * n + 2 * n) := by ac_rfl
    _ = k * p + sigma 1 n := by rw [Nat.sub_add_cancel hns.le]
    _ = sigma 1 u + 2 * n := hbalance.trans (Nat.add_comm _ _)

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 315 ∣ n →
    n.factorization 3 = 2 → n.factorization 5 = 1 → n.factorization 7 = 1 →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p = 7 ∨ 107 ≤ p) →
    (∃ p ∈ n.primeFactors, 107 ≤ p ∧ p ≤ 401) →
    (∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n)) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → n.factorization 3 = 1 → 5 ∣ n → 7 ∣ n →
    (∃ p ∈ n.primeFactors \ ({3, 5, 7} : Finset ℕ), p ≤ 131 ∧
      (n.factorization 5 = 1 → p ≤ 47) ∧
      (n.factorization 7 = 1 → p ≤ 73) ∧
      (n.factorization 5 = 1 → n.factorization 7 = 1 → p ≤ 37)) →
    (∀ p ∈ n.primeFactors \ ({3, 5, 7} : Finset ℕ),
      (25 ∣ n → 19 ≤ p) ∧ (49 ∣ n → 17 ≤ p) ∧ (25 ∣ n → 49 ∣ n → 29 ≤ p)) →
    (∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n)) →
    n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → n.factorization 3 = 1 → 5 ∣ n → ¬ 7 ∣ n →
    (11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n) →
    (n.factorization 5 = 1 → 11 ∣ n ∨ 13 ∣ n ∨ n.primeFactors = {3, 5, 17, 19, 23, 29, 31}) →
    (∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n)) →
    n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 2 ≤ n.factorization 3 → 5 ∣ n → ¬ 7 ∣ n →
    (∃ p ∈ n.primeFactors \ ({3, 5} : Finset ℕ), 11 ≤ p ∧ p ≤ 67 ∧
      (n.factorization 3 = 2 ∨ n.factorization 5 = 1 → p ≤ 41) ∧
      (n.factorization 3 = 2 → n.factorization 5 = 1 → p ≤ 29)) →
    (11 ∣ n → ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ (27 ∣ n ∧ 25 ∣ n) ∧
      ∀ p ∈ n.primeFactors \ ({3, 5, 11} : Finset ℕ),
        (25 ∣ n → 43 ≤ p) ∧ (27 ∣ n → 37 ≤ p)) →
    (∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n)) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hsize ho ha hprim hc h3dvd h5dvd hsmall hlarge
  have h3pos := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3dvd
  have hcof : ∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n) :=
    fun _ hp => cofactorExcess ha hprim hp
  by_cases h7 : 7 ∣ n
  · by_cases he3 : n.factorization 3 = 1
    · exact h2 n hsize ho ha hprim hc he3 h5dvd h7 (upperWithSeven ha hc h3dvd h5dvd h7 he3)
        (lowerWithSeven ha hprim hc h3dvd h5dvd h7) hcof
    · have h3two : 2 ≤ n.factorization 3 := by omega
      have he3' := (hlarge h3two h7).1
      have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr h3two
      have h35 : 35 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5dvd h7
      have h315 : 315 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 35) h9 h35
      obtain ⟨he5, he7⟩ := exponentsOn315 ha hprim hc h315
      obtain ⟨hmin, hmax⟩ := primeRangeOn315 ha hprim hc h315 he3' he5 he7
      exact h1 n hsize ho ha hprim hc h315 he3' he5 he7 hmin hmax hcof
  · by_cases he3 : n.factorization 3 = 1
    · have hsmall' : 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n := by
        obtain ⟨p, hp, hd⟩ := hsmall he3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact (h7 hd).elim
        · exact Or.inl hd
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (Or.inl hd))
        · exact Or.inr (Or.inr (Or.inr hd))
      refine h3 n hsize ho ha hprim hc he3 h5dvd h7 hsmall' ?_ hcof
      intro he5
      by_cases h11 : 11 ∣ n
      · exact Or.inl h11
      by_cases h13 : 13 ∣ n
      · exact Or.inr (Or.inl h13)
      exact Or.inr (Or.inr (supportWithOneFive ho ha hc h3dvd h5dvd h7 h11 h13 he3 he5))
    · have h3two : 2 ≤ n.factorization 3 := by omega
      exact h4 n hsize ho ha hprim hc h3two h5dvd h7
        (upperWithoutSeven ho ha hc h3dvd h5dvd h7)
        (elevenRestrictions ha hprim hc h3two h5dvd) hcof

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1
