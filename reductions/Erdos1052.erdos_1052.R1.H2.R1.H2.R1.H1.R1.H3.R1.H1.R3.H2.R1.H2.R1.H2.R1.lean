import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LucasPrimality

/-!
The exponent class 4 modulo 8 forces the chain
123827985096961, 61913992548481, 5471. The first two primes are 1 modulo 3 and exceed every listed w and 65537,
so both are simple. The last is a forbidden prime congruent to 2 modulo 3.

Three further valuation classes of the exponent of 3967 force forbidden
primes 163841, 29, and 11. This leaves the exponent 512 modulo 1024,
and the remaining classes with exponent divisible by 2048.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1

private lemma certify_prime {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1) (hall : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hall
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqv) ▸ htest f hf

private lemma prime_1573709 : Nat.Prime 1573709 := by
  apply certify_prime (a := 2) [(2, 2), (397, 1), (991, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_123827985096961 : Nat.Prime 123827985096961 := by
  apply certify_prime (a := 7) [(2, 8), (3, 1), (5, 1), (31, 1), (661, 1), (1573709, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1573709
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_61913992548481 : Nat.Prime 61913992548481 := by
  apply certify_prime (a := 11) [(2, 7), (3, 1), (5, 1), (31, 1), (661, 1), (1573709, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1573709
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_163841 : Nat.Prime 163841 := by
  apply certify_prime (a := 3) [(2, 15), (5, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact by norm_num
    · exact by norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_132120577 : Nat.Prime 132120577 := by
  apply certify_prime (a := 5) [(2, 21), (3, 2), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_943718401 : Nat.Prime 943718401 := by
  apply certify_prime (a := 7) [(2, 22), (3, 2), (5, 2)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma component_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hq : q.Prime) (h2 : q ≠ 2)
    (h : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hf := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hf
  exact (hq.dvd_mul.mp (h.trans hf)).resolve_left
    (fun hd2 => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

private lemma exponent_factor {p k r e : ℕ} (he : e % k = r)
    (hk : (3967 : ZMod p) ^ k = 1) (hr : 1 + (3967 : ZMod p) ^ r = 0) :
    p ∣ 1 + 3967 ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have h := Nat.mod_add_div e k
  rw [he] at h
  rw [← h, pow_add, pow_mul, hk, one_pow, mul_one]
  exact hr

private lemma shift_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (he : n.factorization p = 1)
    (hq : q.Prime) (h2 : q ≠ 2) (hqd : q ∣ p + 1) : q ∣ n := by
  apply component_prime hn hp hpd hq h2
  simpa [he, add_comm] using hqd

private theorem excluded_layers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3967 : 3967 ∣ n)
    (hsimple : ∀ p : ℕ, p.Prime → p ∣ n → 65537 < p → p % 3 = 1 →
      n.factorization p = 1)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p % 3 = 2 →
      p = 65537 ∨ 2097153 ≤ p) :
    n.factorization 3967 % 8 ≠ 4 ∧
    n.factorization 3967 % 32768 ≠ 16384 ∧
    n.factorization 3967 % 1048576 ≠ 524288 ∧
    n.factorization 3967 % 4194304 ≠ 2097152 := by
  have supply {p k r : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
      (he : n.factorization 3967 % k = r) (hk : (3967 : ZMod p) ^ k = 1)
      (hr : 1 + (3967 : ZMod p) ^ r = 0) : p ∣ n :=
    component_prime hn (by norm_num) h3967 hp h2 (exponent_factor he hk hr)
  have forbidden {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (h2 : p ≠ 2) (h5 : p ≠ 5)
      (h3 : p % 3 = 2) (hne : p ≠ 65537) (hlt : p < 2097153) : False :=
    (hbad p hp hdvd h2 h5 h3).elim hne hlt.not_ge
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have hp := prime_123827985096961
    have hq := prime_61913992548481
    have hpd := supply hp (by decide) he (by reduce_mod_char) (by reduce_mod_char)
    have hqd := shift_prime hn hp hpd (hsimple _ hp hpd (by decide) (by decide))
      hq (by decide) (by decide)
    have hrd : 5471 ∣ n := shift_prime hn hq hqd (hsimple _ hq hqd (by decide) (by decide))
      (by norm_num) (by decide) (by decide)
    exact forbidden (by norm_num) hrd (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro he
    have hp := prime_163841
    have hd := supply hp (by decide) he (by reduce_mod_char) (by reduce_mod_char)
    exact forbidden hp hd (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro he
    have hp := prime_132120577
    have hd := supply hp (by decide) he (by reduce_mod_char) (by reduce_mod_char)
    have h29 : 29 ∣ n := shift_prime hn hp hd (hsimple _ hp hd (by decide) (by decide))
      (by norm_num) (by decide) (by decide)
    exact forbidden (by norm_num) h29 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro he
    have hp := prime_943718401
    have hd := supply hp (by decide) he (by reduce_mod_char) (by reduce_mod_char)
    have h11 : 11 ∣ n := shift_prime hn hp hd (hsimple _ hp hd (by decide) (by decide))
      (by norm_num) (by decide) (by decide)
    exact forbidden (by norm_num) h11 (by decide) (by decide) (by decide) (by decide) (by decide)


private lemma first_bound (w : ℕ) (hw : w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ)) :
    w ≤ 35311 ∧ w % 3 = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma second_bound (w : ℕ) (hw : w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ)) :
    w ≤ 35311 ∧ w % 3 = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma support_constraints {n : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q)
    (casesS : (∃ w : ℕ, S = {3967, 65537, w} ∧ w ≤ 35311 ∧ w % 3 = 1) ∨
      (∃ z w : ℕ, S = {3967, z, w} ∧ z % 3 = 2 ∧ 2097153 ≤ z ∧ w ≤ 35311 ∧ w % 3 = 1)) :
    (∀ p : ℕ, p.Prime → p ∣ n → 65537 < p → p % 3 = 1 → n.factorization p = 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p % 3 = 2 → p = 65537 ∨ 2097153 ≤ p) := by
  have hsimple (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) (hl : 65537 < p)
      (h1mod : p % 3 = 1) : n.factorization p = 1 := by
    have hno : p ∉ S := by
      intro hm
      rcases casesS with ⟨w, h, hw, _⟩ | ⟨z, w, h, hz, _, hw, _⟩
      · rw [h] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> omega
      · rw [h] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> omega
    have hpos := hp.factorization_pos_of_dvd hn.ne' hpd
    have hlt : ¬ 2 ≤ n.factorization p := fun he => hno ((hS p).mpr
      ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hn.ne').mpr he⟩)
    omega
  have hbad (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hp3 : p % 3 = 2) : p = 65537 ∨ 2097153 ≤ p := by
    have hm := (hmod p hp hp2 hp5 hp3 hpd).1
    rcases casesS with ⟨w, h, _, hw⟩ | ⟨z, w, h, _, hz, _, hw⟩
    · rw [h] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    · rw [h] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
  exact ⟨hsimple, hbad⟩

/-- Bound the binary exponent in the remaining isolated low layer. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    n.factorization 3967 % 1024 = 512 →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 → n.factorization 19423 = 1 →
    (∃ q0 ∈ n.primeFactors, n.factorization q0 = 1 ∧ q0 ≠ 63487 ∧ 31 ∣ q0 + 1) →
    ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
      ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ)) ∨
     (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
      ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ))) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent in the remaining higher layers. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card = 3 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q) ∧ 15292 ≤ q) →
    (2048 ∣ n.factorization 3967 ∧
      n.factorization 3967 % 32768 ≠ 16384 ∧
      n.factorization 3967 % 1048576 ≠ 524288 ∧
      n.factorization 3967 % 4194304 ≠ 2097152) →
    7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 → n.factorization 19423 = 1 →
    (∃ q0 ∈ n.primeFactors, n.factorization q0 = 1 ∧ q0 ≠ 63487 ∧ 31 ∣ q0 + 1) →
    ((padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ Even (n.factorization 65537) ∧
      ∃ w ∈ S, S = {3967, 65537, w} ∧ w ∈ ({20089, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22129, 22531, 23011, 23509, 23581, 23929, 24391, 25609, 26029, 27361, 29671, 30781, 35311} : Finset ℕ)) ∨
     (64 ∣ padicValNat 2 n ∧ padicValNat 2 n % 4096 ≠ 2048 ∧ padicValNat 2 n % 8192 ≠ 4096 ∧
      ∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧ w ∈ ({15319, 15331, 15349, 15391, 15619, 15661, 15667, 15739, 15787, 15991, 16087, 16189, 16519, 16651, 16729, 17029, 17191, 17449, 17839, 18121, 18451, 18679, 18979, 19141, 20641, 20809, 21031, 21169, 21859, 22531, 23011, 23509, 24391, 25609, 26029} : Finset ℕ))) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod layers
    h7933 h8191 h16381 h19423 e7933 e8191 e16381 e19423 h31source hbranch
  have h3967d : 3967 ∣ n :=
    (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS 3967).mp h3967).2.2
  have casesS : (∃ w : ℕ, S = {3967, 65537, w} ∧ w ≤ 35311 ∧ w % 3 = 1) ∨
      (∃ z w : ℕ, S = {3967, z, w} ∧ z % 3 = 2 ∧ 2097153 ≤ z ∧ w ≤ 35311 ∧ w % 3 = 1) := by
    rcases hbranch with ⟨_, _, _, w, _, hwS, hw⟩ | ⟨_, _, _, z, w, hwS, hz, _, _, hzmin, hw⟩
    · exact Or.inl ⟨w, hwS, first_bound w hw⟩
    · exact Or.inr ⟨z, w, hwS, hz, hzmin, second_bound w hw⟩
  obtain ⟨hsimple, hbad⟩ := support_constraints hn.2 hS hmod casesS
  obtain ⟨hno4, hno16384, hno524288, hno2097152⟩ := excluded_layers hn h3967d hsimple hbad
  rcases layers with low | middle | high
  · exact (hno4 low).elim
  · exact (hA1 n hn S hS h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod middle
      h7933 h8191 h16381 h19423 e7933 e8191 e16381 e19423 h31source hbranch).trans (le_max_left ..)
  · exact (hA2 n hn S hS h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod
      ⟨high, hno16384, hno524288, hno2097152⟩ h7933 h8191 h16381 h19423
      e7933 e8191 e16381 e19423 h31source hbranch).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1
