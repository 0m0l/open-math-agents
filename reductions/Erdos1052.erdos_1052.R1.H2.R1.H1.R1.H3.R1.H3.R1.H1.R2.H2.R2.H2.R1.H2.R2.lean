import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R2
-- Credit: @sflicht

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2

/-- An exact-order prime of the 29-component cannot terminate at 17 or 29. -/
def H1 : Prop :=
  ∀ r t : ℕ, r.Prime → 29 < r → 10 ≤ t →
    orderOf (29 : ZMod r) = 2^(t+1) → padicValNat 2 (r-1) = t+1 →
    ¬29 ∣ r+1 ∧ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q ∣ r+1 ∧ q < r


/-- Bound the binary exponent after the factor and successor exclusions. -/
def H2 : Prop :=
  ∃A : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let e := n.factorization 29
    let t := padicValNat 2 e
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 16384 ∣ e → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) →
    (∀ k ∈ ([23, 30, 32, 34, 48, 55, 58, 77, 79, 84, 150, 174, 228, 431] : List ℕ), e % (2 * 2^k) ≠ 2^k) →
    (∀ r ∈ n.primeFactors, 29 < r → orderOf (29 : ZMod r) = 2^(t+1) →
      padicValNat 2 (r-1) = t+1 → ¬29 ∣ r+1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 29 ∧ q < r ∧ q ∣ r+1 ∧
        ∀ s ∈ n.primeFactors, q ∣ 1+s^n.factorization s → s=r) → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

set_option maxHeartbeats 4000000 in
theorem prime_large_seed : Nat.Prime 227947254219534337 := by
  refine lucas_primality 227947254219534337 (5 : ZMod 227947254219534337) ?_ (fun q hq hd => ?_)
  · rw [show 227947254219534337 - 1 = 227947254219534336 from by norm_num]
    reduce_mod_char
  · have e : 227947254219534337 - 1 = [2^12, 3^1, 29^1, 149^1, 60397^1, 71081^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 2 = 113973627109767168 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 113973627109767168 = ((227947254219534336 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 3 = 75982418073178112 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 75982418073178112 = ((227878293239727042 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 29 = 7860250145501184 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 7860250145501184 = ((116254055958704207 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 149 = 1529847343755264 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 1529847343755264 = ((65279019339969074 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 60397)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 60397 = 3774148620288 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 3774148620288 = ((142232620291015480 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71081)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (227947254219534337 - 1) / 71081 = 3206866169856 from by norm_num]
      have eval : (5 : ZMod 227947254219534337) ^ 3206866169856 = ((55501115047669847 : ℕ) : ZMod 227947254219534337) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)

private theorem simple_factor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ c, c ∈ ({17,29}:Finset ℕ) ↔ c.Prime ∧ c ≠ 2 ∧ c^2 ∣ n)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h17 : p ≠ 17) (h29 : p ≠ 29) :
    n.factorization p = 1 := by
  have hpos := fact_pos hp
  have prime := Nat.prime_of_mem_primeFactors hp
  by_contra off
  have hs := (rep p).mpr ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  simpa [h17,h29] using hs

set_option maxRecDepth 10000 in
theorem phase_ten_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 10 := by
  intro ht
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k:=k)
    (by decide : 2 ≠ 1) (by omega : n.factorization 29 ≠ 0)
  have hlo : 1024 ∣ n.factorization 29 := (powcrit 10).mpr (by omega)
  have hhi : ¬2048 ∣ n.factorization 29 := fun h => by
    have := (powcrit 11).mp h
    omega
  have hres : n.factorization 29 % (2*1024) = 1024 := by omega
  have hdseed : 227947254219534337 ∣ 1 + 29^1024 := by decide
  have hdlarge := hdseed.trans (one_add_pow_dvd_of_odd_mul hres)
  have memlarge : 227947254219534337 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_large_seed, dvd_of_dvd_two_mul (cop2 prime_large_seed (by decide))
        (dvd_two_mul_of_src hn mem29 hdlarge), hn.2.ne'⟩
  have hlarge := simple_factor hn rep memlarge (by decide) (by decide) (by decide)
  have hdsmall : 389 ∣ 1 + 227947254219534337 ^ n.factorization 227947254219534337 := by
    rw [hlarge, pow_one]
    decide
  have p389 : Nat.Prime 389 := by norm_num
  have mem389 : 389 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨p389, dvd_of_dvd_two_mul (cop2 p389 (by decide)) (dvd_two_mul_of_src hn memlarge hdsmall), hn.2.ne'⟩
  have hsmall := simple_factor hn rep mem389 (by decide) (by decide) (by decide)
  have heq := unique 389 mem389 (by decide) (by simp [hsmall])
  omega


set_option maxHeartbeats 4000000 in
theorem prime_twelve_seed : Nat.Prime 13055969845249 := by
  refine lucas_primality 13055969845249 (13 : ZMod 13055969845249) ?_ (fun p hp hd => ?_)
  · rw [show 13055969845249 - 1 = 13055969845248 from by norm_num]
    reduce_mod_char
  · have e : 13055969845249 - 1 = [2^13, 3^1, 11^1, 761^1, 63463^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 2 = 6527984922624 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 6527984922624 = ((13055969845248 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 3 = 4351989948416 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 4351989948416 = ((12579634893834 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 11 = 1186906349568 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 1186906349568 = ((4653458802804 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 761 = 17156333568 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 17156333568 = ((7257346329646 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpx)
      subst eq
      rw [show (13055969845249 - 1) / 63463 = 205725696 from by norm_num]
      have eval : (13 : ZMod 13055969845249) ^ 205725696 = ((8466155053052 : ℕ) : ZMod 13055969845249) := by
        push_cast
        reduce_mod_char
      rw [eval]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 20000 in
theorem phase_twelve_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (five : n.factorization 5 = 1) :
    padicValNat 2 (n.factorization 29) ≠ 12 := by
  intro ht
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k:=k)
    (by decide : 2 ≠ 1) (by omega : n.factorization 29 ≠ 0)
  have hlo : 4096 ∣ n.factorization 29 := (powcrit 12).mpr (by omega)
  have hhi : ¬8192 ∣ n.factorization 29 := fun h => by
    have := (powcrit 13).mp h
    omega
  have hres : n.factorization 29 % (2*4096) = 4096 := by omega
  have hdseed : 13055969845249 ∣ 1 + 29^4096 := by
    decide
  have hdlarge := hdseed.trans (one_add_pow_dvd_of_odd_mul hres)
  have memlarge : 13055969845249 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_twelve_seed, dvd_of_dvd_two_mul (cop2 prime_twelve_seed (by decide))
        (dvd_two_mul_of_src hn mem29 hdlarge), hn.2.ne'⟩
  have hlarge := simple_factor hn rep memlarge (by decide) (by decide) (by decide)
  have hd25 : 25 ∣ 1 + 13055969845249 ^ n.factorization 13055969845249 := by
    rw [hlarge, pow_one]
    decide
  have hn25 : 25 ∣ n := dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn memlarge hd25)
  have h5 : 2 ≤ n.factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp hn25
  omega


private theorem successor_obstruction {n d q c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (hq : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (q29 : q ≠ 29)
    (hc : c.Prime) (c2 : c ≠ 2) (c17 : c ≠ 17) (c29 : c ≠ 29)
    (to5 : c % 3 = 2) (off5 : c ≠ 5) (seed : q ∣ 1 + 29^d)
    (link : c ∣ 1 + q) (phase : n.factorization 29 % (2*d) = d) : False := by
  have hi := (rep 29).mp (by simp)
  have hepos : 2 ≤ n.factorization 29 := (hi.1.pow_dvd_iff_le_factorization hn.2.ne').mp hi.2.2
  have m29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hi.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq q2)
      (dvd_two_mul_of_src hn m29 (seed.trans (one_add_pow_dvd_of_odd_mul phase))), hn.2.ne'⟩
  have eqone := simple_factor hn rep mq q2 q17 q29
  have mc : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hc, dvd_of_dvd_two_mul (cop2 hc c2)
      (dvd_two_mul_of_src hn mq (by simpa only [eqone, pow_one] using link)), hn.2.ne'⟩
  exact off5 (unique c mc to5 (by simp [simple_factor hn rep mc c2 c17 c29]))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem phase_eleven_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 11 := by
  intro ht
  have he : n.factorization 29 ≠ 0 := by
    intro zero
    simp [zero] at ht
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k := k) (by decide : 2 ≠ 1) he
  have hlo : 2048 ∣ n.factorization 29 := (powcrit 11).mpr (by omega)
  have hhi : ¬4096 ∣ n.factorization 29 := fun h => by
    have := (powcrit 12).mp h
    omega
  exact successor_obstruction (d := 2048) (q := 8441857) (c := 47)
    hn rep unique (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem phase_thirteen_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    padicValNat 2 (n.factorization 29) ≠ 13 := by
  intro ht
  have he : n.factorization 29 ≠ 0 := by
    intro zero
    simp [zero] at ht
  have powcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k := k) (by decide : 2 ≠ 1) he
  have hlo : 8192 ∣ n.factorization 29 := (powcrit 13).mpr (by omega)
  have hhi : ¬16384 ∣ n.factorization 29 := fun h => by
    have := (powcrit 14).mp h
    omega
  exact successor_obstruction (d := 8192) (q := 147457) (c := 4337)
    hn rep unique (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem exclude_odd_multiple {n t m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (hm3 : m % 3 = 2) (hc : Nat.Coprime m (2*5*17*29))
    (hm : m ∣ 1 + 29 ^ (2 ^ t)) :
    n.factorization 29 % (2 * 2 ^ t) ≠ 2 ^ t := by
  intro phase
  obtain ⟨q, hq, hqm, hq3⟩ := exists_prime_mod3 m hm3
  have avoid : ¬ q ∣ 2*5*17*29 := by
    intro h
    have bad := Nat.dvd_gcd hqm h
    rw [hc.gcd_eq_one] at bad
    exact hq.not_dvd_one bad
  have off2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have off17 : q ≠ 17 := by rintro rfl; exact avoid (by decide)
  have off29 : q ≠ 29 := by rintro rfl; exact avoid (by decide)
  have h29 := (rep 29).mp (by simp)
  have e29 : 2 ≤ n.factorization 29 :=
    (h29.1.pow_dvd_iff_le_factorization hn.2.ne').mp h29.2.2
  have mem29 : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h29.1, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have src := hqm.trans (hm.trans (one_add_pow_dvd_of_odd_mul phase))
  have memq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq off2) (dvd_two_mul_of_src hn mem29 src), hn.2.ne'⟩
  have simple : n.factorization q = 1 := by
    have pos := fact_pos memq
    by_contra hne
    have inRep := (rep q).mpr
      ⟨hq, off2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simpa [off17, off29] using inRep
  have eqFive := unique q memq hq3 (by simp [simple])
  apply avoid
  rw [eqFive]
  decide


theorem dyadic_residue (t m : Nat) :
    29^(2^t) % m = Nat.rec (29 % m) (fun _ x => x*x % m) t := by
  induction t with
  | zero => simp only [Nat.pow_zero, Nat.pow_one]; rfl
  | succ t ih =>
    rw [Nat.pow_succ 2, Nat.pow_mul, Nat.pow_two, Nat.mul_mod, ih]

theorem dyadic_divisor {t m : Nat} (h : Nat.rec (29 % m) (fun _ x => x*x % m) t + 1 = m) :
    m ∣ 1 + 29^(2^t) := by
  have e := dyadic_residue t m
  have hm : 1 + 29^(2^t) % m = m := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_add_mod, hm, Nat.mod_self]


set_option maxRecDepth 10000 in
private theorem forbidden_layers {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({17,29}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (unique : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5) :
    ∀ k ∈ ([23, 30, 32, 34, 48, 55, 58, 77, 79, 84, 150, 174, 228, 431] : List ℕ), n.factorization 29 % (2 * 2^k) ≠ 2^k := by
  intro k hk
  have rows : ∀ i ∈ ([23, 30, 32, 34, 48, 55, 58, 77, 79, 84, 150, 174, 228, 431] : List ℕ),
      ∃ m : ℕ, m % 3 = 2 ∧ Nat.Coprime m (2*5*17*29) ∧ m ∣ 1+29^(2^i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨77153651654657, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨857275472281601, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨54339926228993, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨649156475402321921, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨7594194871653498881, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨4179340454199820289, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨40928713413543067649, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨18042613394838533117902323713, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨1466427019192545188918591489, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨193428131138340667952988161, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨8637703036256469200164746687108344565388382568449, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨403812575018161714177424441654106469883537758695379173377, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨100075322028463174917803960003016869060541080096470605049856601245089793, by decide, by decide, dyadic_divisor (by decide)⟩
    · exact ⟨77634751435382816068195597156006343696220238110522864104773428257209396618557517445119283370915908186726953906919300011211276419073, by decide, by decide, dyadic_divisor (by decide)⟩
  obtain ⟨m,hr,hc,hd⟩ := rows k hk
  exact exclude_odd_multiple hn rep unique hr hc hd


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (le_fact_of_sq two_src)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H2 := by
  rintro structureLemma ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro n _a _s hn rep three phase s1 base five unique no5 bcuts suppliers forbidden
  let e := n.factorization 29
  let t := padicValNat 2 e
  have at29 := (rep 29).mp (by simp)
  have he : 2 ≤ e := (at29.1.pow_dvd_iff_le_factorization hn.2.ne').mp at29.2.2
  have hcrit := fun k => Nat.pow_dvd_iff_le_padicValNat (k := k)
    (by decide : 2 ≠ 1) (by omega : e ≠ 0)
  have h10 : 10 ≤ t := (hcrit 10).mp base
  have n10 := phase_ten_impossible hn rep unique
  have n11 := phase_eleven_impossible hn rep unique
  have n12 := phase_twelve_impossible hn rep five
  have n13 := phase_thirteen_impossible hn rep unique
  change t ≠ 10 at n10
  change t ≠ 11 at n11
  change t ≠ 12 at n12
  change t ≠ 13 at n13
  have high : 16384 ∣ e := (hcrit 14).mpr (by omega)
  apply bound n hn rep three phase s1 high five unique no5 bcuts suppliers forbidden
    (forbidden_layers hn rep unique)
  intro r hr hr29 hord hval
  have pr := Nat.prime_of_mem_primeFactors hr
  obtain ⟨off, q, pq, q2, q17, q29, divides, lt⟩ :=
    structureLemma r t pr hr29 h10 hord hval
  have sr := simple_factor hn rep hr (by omega) (by omega) (by omega)
  have d : q ∣ 1 + r^n.factorization r := by simpa [sr, Nat.add_comm] using divides
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pq, dvd_of_dvd_two_mul (cop2 pq q2) (dvd_two_mul_of_src hn hr d), hn.2.ne'⟩
  have sq := simple_factor hn rep mq q2 q17 q29
  refine ⟨off, q, mq, q2, q17, q29, lt, divides, ?_⟩
  intro s hs hds
  by_contra hne
  have twice := le_fact_of_sq hn.2.ne' pq q2 (two_src hn hs hr hne hds d)
  omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R2
