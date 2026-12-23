import OMAReductions.R_oeis_a056921_R1_H2_R1

/-!
# Reduction of step oeis-a056921.R1.H2.R1.H2: raise small-divisor cutoff to 2003 and split by structure

Target (`OMA.R_oeis_a056921_R1_H2_R1.H2`):
for every odd composite `n` not divisible by `5` and having no odd divisor in `[3, 999]`
other than `5`, we have `¬ n ∣ a (n - 1)`.

Proved here unconditionally:
1. A two-step tail-recursive modular recurrence `aAcc2 m fuel j x y` reduces `% m` at every
   step and satisfies `aAcc2 m fuel j (a (2*j) % m) (a (2*j + 1) % m) = (a (2*(j+fuel)) % m, a (2*(j+fuel) + 1) % m)`.
2. Using `OMA.R_oeis_a056921_R1_H2_R1.cast_zero`, if an odd `m` divides an odd `n` and
   `m ∣ a (n - 1)`, then `m ∣ a (m - 1)` or `m ∣ a (3 * m - 1)`.
3. A kernel `rfl` check (via `aAcc2` with small-divisor filtering by primes `≤ 43`) confirms
   that for every prime `p ∈ [1001, 1999]`, neither `p ∣ a (p - 1)` nor `p ∣ a (3 * p - 1)`
   holds. Since `2001 = 3 * 23 * 29` is composite and `2003` is prime, every prime factor `p`
   of a remaining odd composite `n` satisfies `2003 ≤ p` (and hence `n ≥ 2003^2 = 4012009`).
4. Remaining odd composites are split by arithmetic structure:
   - `H1`: non-squarefree odd composites with all prime factors `≥ 2003`,
   - `H2`: squarefree odd composites `n ≡ 1 (mod 4)` with all prime factors `≥ 2003`,
   - `H3`: squarefree odd composites `n ≡ 3 (mod 4)` with all prime factors `≥ 2003`.
-/

open OMA.S_oeis_a056921

namespace OMA.R_oeis_a056921_R1_H2_R1_H2_R1

private def aAcc2 (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x, y => (x, y)
  | fuel + 1, j, x, y =>
    let x' := ((j + 1) * y + x) % m
    let y' := (x' + y) % m
    aAcc2 m fuel (j + 1) x' y'

private lemma aAcc2_eq (m : ℕ) : ∀ fuel j : ℕ,
    aAcc2 m fuel j (a (2 * j) % m) (a (2 * j + 1) % m) =
      (a (2 * (j + fuel)) % m, a (2 * (j + fuel) + 1) % m)
  | 0, j => by simp [aAcc2]
  | fuel + 1, j => by
    have hx' : ((j + 1) * (a (2 * j + 1) % m) + a (2 * j) % m) % m = a (2 * (j + 1)) % m := by
      have he : 2 * (j + 1) = (2 * j) + 2 := by omega
      rw [he, a]
      have hmod : (2 * j + 2) % 2 = 0 := by omega
      have hdiv : (2 * j + 2) / 2 = j + 1 := by omega
      rw [if_pos hmod, hdiv]
      simp [Nat.add_mod, Nat.mul_mod]
    have hy' : (a (2 * (j + 1)) % m + a (2 * j + 1) % m) % m = a (2 * (j + 1) + 1) % m := by
      have he : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [he, a]
      have hmod : (2 * j + 1 + 2) % 2 ≠ 0 := by omega
      rw [if_neg hmod]
      have he2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [he2]
      simp [Nat.add_mod]
    simp only [aAcc2, hx', hy']
    rw [show j + (fuel + 1) = (j + 1) + fuel by omega]
    exact aAcc2_eq m fuel (j + 1)

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def hasSmallDiv (m : ℕ) : Bool :=
  smallPrimes.any (fun d => m % d == 0)

private lemma not_prime_of_hasSmallDiv {m : ℕ} (hm : 100 ≤ m) (h : hasSmallDiv m = true) :
    ¬ m.Prime := by
  simp only [hasSmallDiv, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨d, hd_mem, hd_mod⟩ := h
  have hd_bounds : 2 ≤ d ∧ d ≤ 43 := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hprime
  have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hd_mod
  rcases hprime.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def checkOddPrime (m : ℕ) : Bool :=
  if hasSmallDiv m then true
  else
    let k := (m - 1) / 2
    let p1 := aAcc2 m k 0 0 (1 % m)
    if p1.1 == 0 then false
    else
      let p2 := aAcc2 m m k p1.1 p1.2
      p2.1 != 0

private lemma checkOddPrime_spec {m : ℕ} (hm : 100 ≤ m) (hodd : m % 2 = 1)
    (hp : m.Prime) (h : checkOddPrime m = true) :
    a (m - 1) % m ≠ 0 ∧ a (3 * m - 1) % m ≠ 0 := by
  unfold checkOddPrime at h
  have hns : hasSmallDiv m = false := by
    cases hs : hasSmallDiv m
    · rfl
    · exact absurd hp (not_prime_of_hasSmallDiv hm hs)
  rw [hns] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have h0 : a (2 * 0) % m = 0 := by simp [a]
  have h1 : a (2 * 0 + 1) % m = 1 % m := by simp [a]
  have hp1 : aAcc2 m ((m - 1) / 2) 0 0 (1 % m) = (a (m - 1) % m, a m % m) := by
    have e := aAcc2_eq m ((m - 1) / 2) 0
    rw [h0, h1] at e
    have e1 : 2 * (0 + (m - 1) / 2) = m - 1 := by omega
    have e2 : m - 1 + 1 = m := by omega
    rw [e1, e2] at e
    exact e
  rw [hp1] at h
  by_cases hz1 : a (m - 1) % m = 0
  · simp [hz1] at h
  · have hbeq : (a (m - 1) % m == 0) = false := beq_false_of_ne hz1
    rw [hbeq] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hp2 : aAcc2 m m ((m - 1) / 2) (a (m - 1) % m) (a m % m) =
        (a (3 * m - 1) % m, a (3 * m) % m) := by
      have e := aAcc2_eq m m ((m - 1) / 2)
      have e0 : 2 * ((m - 1) / 2) = m - 1 := by omega
      have e0' : m - 1 + 1 = m := by omega
      have e1 : 2 * ((m - 1) / 2 + m) = 3 * m - 1 := by omega
      have e2 : 3 * m - 1 + 1 = 3 * m := by omega
      rw [e0, e0', e1, e2] at e
      exact e
    rw [hp2] at h
    simp only [bne_iff_ne, ne_eq] at h
    exact ⟨hz1, h⟩

private def checkOddRange : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, start => checkOddPrime start && checkOddRange count (start + 2)

private lemma checkOddRange_spec : ∀ count start m : ℕ,
    checkOddRange count start = true →
    100 ≤ start → start ≤ m → m < start + 2 * count → (m - start) % 2 = 0 →
    m % 2 = 1 → m.Prime →
    a (m - 1) % m ≠ 0 ∧ a (3 * m - 1) % m ≠ 0
  | 0, _, _, _, _, hlo, hhi, _, _, _ => by omega
  | count + 1, start, m, h, h100, hlo, hhi, hpar, hodd, hp => by
    simp only [checkOddRange, Bool.and_eq_true] at h
    by_cases heq : m = start
    · subst heq
      exact checkOddPrime_spec h100 hodd hp h.1
    · exact checkOddRange_spec count (start + 2) m h.2 (by omega) (by omega) (by omega)
        (by omega) hodd hp

private lemma odd_not_dvd_of_tbl (m : ℕ) (hm : Odd m)
    (h1 : a (m - 1) % m ≠ 0) (h2 : a (3 * m - 1) % m ≠ 0)
    {n : ℕ} (hn : Odd n) (hmn : m ∣ n) : ¬ m ∣ a (n - 1) := by
  intro hdvd
  obtain ⟨t, rfl⟩ := hmn
  have ht : Odd t := by
    rw [Nat.odd_iff]
    have h2n : (m * t) % 2 = 1 := Nat.odd_iff.mp hn
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have hmul := Nat.mul_mod m t 2
    rw [hm2, one_mul, Nat.mod_mod_of_dvd t (by norm_num : 2 ∣ 2)] at hmul
    omega
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  obtain ⟨u, rfl⟩ := ht
  rcases Nat.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hidx : m * (2 * (r + r) + 1) - 1 = (m - 1) + 4 * m * r := by
      have h : m * (2 * (r + r) + 1) = 4 * m * r + m := by ring_nf
      omega
    have hz : (a ((m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hd1 : m ∣ a (m - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (OMA.R_oeis_a056921_R1_H2_R1.cast_zero m r (m - 1) hm hz)
    exact h1 (Nat.mod_eq_zero_of_dvd hd1)
  · have hidx : m * (2 * (2 * r + 1) + 1) - 1 = (3 * m - 1) + 4 * m * r := by
      have h : m * (2 * (2 * r + 1) + 1) = 4 * m * r + 3 * m := by ring_nf
      omega
    have hz : (a ((3 * m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hd2 : m ∣ a (3 * m - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (OMA.R_oeis_a056921_R1_H2_R1.cast_zero m r (3 * m - 1) hm hz)
    exact h2 (Nat.mod_eq_zero_of_dvd hd2)

-- Kernel rfl check of all 135 primes in [1001, 1999] (500 odd numbers in 5 chunks of 100).
set_option maxRecDepth 100000 in
private lemma tbl_1001_1199 : checkOddRange 100 1001 = true := rfl
set_option maxRecDepth 100000 in
private lemma tbl_1201_1399 : checkOddRange 100 1201 = true := rfl
set_option maxRecDepth 100000 in
private lemma tbl_1401_1599 : checkOddRange 100 1401 = true := rfl
set_option maxRecDepth 100000 in
private lemma tbl_1601_1799 : checkOddRange 100 1601 = true := rfl
set_option maxRecDepth 100000 in
private lemma tbl_1801_1999 : checkOddRange 100 1801 = true := rfl

private lemma tbl_1001_1999 {m : ℕ} (hlo : 1001 ≤ m) (hhi : m ≤ 1999) (hm : Odd m) (hp : m.Prime) :
    a (m - 1) % m ≠ 0 ∧ a (3 * m - 1) % m ≠ 0 := by
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  by_cases h1 : m < 1201
  · exact checkOddRange_spec 100 1001 m tbl_1001_1199 (by omega) hlo h1 (by omega) hm2 hp
  · by_cases h2 : m < 1401
    · exact checkOddRange_spec 100 1201 m tbl_1201_1399 (by omega) (by omega) h2 (by omega) hm2 hp
    · by_cases h3 : m < 1601
      · exact checkOddRange_spec 100 1401 m tbl_1401_1599 (by omega) (by omega) h3 (by omega) hm2 hp
      · by_cases h4 : m < 1801
        · exact checkOddRange_spec 100 1601 m tbl_1601_1799 (by omega) (by omega) h4 (by omega) hm2 hp
        · exact checkOddRange_spec 100 1801 m tbl_1801_1999 (by omega) (by omega) (by omega) (by omega) hm2 hp

/-- Non-squarefree odd composites with all prime factors at least 2003. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → 2003 ≤ p) → ¬ n ∣ a (n - 1)

/-- Squarefree odd composites congruent to 1 mod 4 with all prime factors at least 2003. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → Squarefree n → n % 4 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ n → 2003 ≤ p) → ¬ n ∣ a (n - 1)

/-- Squarefree odd composites congruent to 3 mod 4 with all prime factors at least 2003. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → Squarefree n → n % 4 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n → 2003 ≤ p) → ¬ n ∣ a (n - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056921_R1_H2_R1.H2 := by
  intro h1 h2 h3 n ho hn1 hp h5 hnoSmall hdvd
  have hlarge : ∀ p : ℕ, p.Prime → p ∣ n → 2003 ≤ p := by
    intro p hpp hpn
    have hpo : Odd p := by
      rcases hpp.eq_two_or_odd with rfl | hodd
      · have hmod := Nat.odd_iff.mp ho
        have := Nat.dvd_iff_mod_eq_zero.mp hpn
        omega
      · exact Nat.odd_iff.mpr hodd
    have hp2mod : p % 2 = 1 := Nat.odd_iff.mp hpo
    have hp3 : 3 ≤ p := by
      have hp2 := hpp.two_le
      omega
    have hp5 : p ≠ 5 := by
      intro heq
      subst heq
      exact h5 hpn
    have hp1001 : 1001 ≤ p := by
      by_contra hlt
      exact hnoSmall p hpo hp3 (by omega) hp5 hpn
    have hp2000 : 2000 ≤ p := by
      by_contra hlt
      have ht := tbl_1001_1999 hp1001 (by omega) hpo hpp
      exact (odd_not_dvd_of_tbl p hpo ht.1 ht.2 ho hpn) (hpn.trans hdvd)
    by_contra hlt
    have hcases : p = 2000 ∨ p = 2001 ∨ p = 2002 := by omega
    rcases hcases with rfl | rfl | rfl
    · omega
    · have hnd : ¬ Nat.Prime 2001 := by norm_num
      exact hnd hpp
    · omega
  by_cases hsf : Squarefree n
  · rcases (by have := Nat.odd_iff.mp ho; omega : n % 4 = 1 ∨ n % 4 = 3) with hmod1 | hmod3
    · exact h2 n ho hn1 hp hsf hmod1 hlarge hdvd
    · exact h3 n ho hn1 hp hsf hmod3 hlarge hdvd
  · exact h1 n ho hn1 hp hsf hlarge hdvd

end OMA.R_oeis_a056921_R1_H2_R1_H2_R1
