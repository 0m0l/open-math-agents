import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2
-- Credit: @ApolloLaboratory

/-!
# F_8 and Phi_26(2^256) Kernel Pinning, [4, 16] Cardinality Band, 5815 Floor, and Dyadic Crossing

In step H2 (`13313, 39937 ∈ S`, `padicValNat 2 n % 512 = 256`, `13 ∣ padicValNat 2 n`,
`64 ∣ n.factorization 13313`, `n.factorization 13313 % 256 ≠ 128`,
`64 ∣ n.factorization 39937`, `n.factorization 39937 % 256 ≠ 128`), we prove unconditionally:

1. **Lucas primality of `3853149761` and Brent-Pollard's `F_8` prime `1238926361552897`**:
   from `2^256 + 1 ∣ 2^a + 1` and `3 ∣ 1238926361552897 + 1` (`3` saturated by simple `5`),
   `1238926361552897 ∈ S` with `n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ ...`.
2. **Fourth distinct repeated prime from `2^3328 + 1`**:
   from `a % 512 = 256` and `13 ∣ a` we get `2^3328 + 1 ∣ 2^a + 1`. The cofactor
   `C = (2^3328 + 1) / ((2^256 + 1) * 13313 * 39937)` satisfies `C % 3 = 2` and is coprime to
   `(2^256 + 1) * 13313 * 39937`, yielding a fourth distinct prime
   `r ∈ S \ {13313, 39937, 1238926361552897}` with `r % 3 = 2` and `Even (n.factorization r)`.
3. **Sharp `[4, 16]` cardinality band, `5815 <= z` kernel floor, and `q < 2223` unlisted floor**:
   `{13313, 39937, 1238926361552897, r} ⊆ S` gives `4 <= S.card <= 16`, upgrading `128 <= z` by
   45x to `5815 <= z` for every `z ∈ S`, and establishing the unitary-budget inequality and
   `small_floor_2223`.
4. **Exhaustive 4-way crossing (`H1..H4`)** of `n.factorization 13313 % 128 = 64 ∨ 256 ∣ ...`
   with `n.factorization 39937 % 128 = 64 ∨ 256 ∣ ...`.
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (7 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]; reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (7 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (7 : ZMod 3853149761) ^ 770629952 = ((2509364012 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (7 : ZMod 3853149761) ^ 5359040 = ((1004799552 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (7 : ZMod 3853149761) ^ 230080 = ((2462010932 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]; reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 =
          ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 =
          ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 =
          ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem dvd_pow_add_one {r z d : ℕ} (h : ((z : ℕ) : ZMod r) ^ d + 1 = 0) :
    r ∣ z ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem ufac {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm] at hd
  exact hd

theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  have e2 : e = d * (2 * (e / (2 * d)) + 1) := by
    calc e = 2 * d * (e / (2 * d)) + d := hdm.symm
      _ = d * (2 * (e / (2 * d)) + 1) := by ring
  have hodd : Odd (2 * (e / (2 * d)) + 1) := ⟨e / (2 * d), rfl⟩
  have hd := hodd.nat_add_dvd_pow_add_pow (z ^ d) 1
  rwa [one_pow, ← pow_mul, ← e2] at hd

theorem odd_dvd_of_two_mul {n r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) : r ∣ n :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hd

theorem eq_one_of_pos_not_two {e : ℕ} (h1 : 0 < e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem even_two_of_48 {n : ℕ} (ha48 : 48 ≤ padicValNat 2 n) : 2 ∣ n := by
  have hex : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact lt_of_lt_of_le (by decide : 0 < 48) ha48
  exact Nat.dvd_of_factorization_pos hex.ne'

theorem simple_of_lt_floor {n q B : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, B ≤ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < B) (hqn : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 := by
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hout : q ∉ S := fun hqS => (Nat.not_le.mpr hlt) (hfloor q hqS)
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hout ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  exact ⟨hmem, eq_one_of_pos_not_two hpos hno2⟩

theorem no_two_sources_of_simple_odd {n p u r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hu : u ∈ n.primeFactors) (hpu : p ≠ u)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrv1 : n.factorization r = 1)
    (hrp : r ∣ 1 + p ^ n.factorization p)
    (hru : r ∣ 1 + u ^ n.factorization u) : False := by
  have hsub : ({p, u} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact (Finset.mem_singleton.mp hx) ▸ hu
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Finset.prod_pair hpu] at hdvd
  have hsq : r ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul hrp hru).trans hdvd
  have hcop : (r ^ 2).Coprime 2 :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2)).pow_left 2
  have hr2n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  have hle := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp hr2n
  omega

theorem mem_S_of_mod3_two {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor128 : ∀ z ∈ S, 128 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hqn : q ∣ n) (h3q : 3 ∣ 1 + q) :
    q ∈ S := by
  by_contra hqS
  obtain ⟨_, h3v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h3
  obtain ⟨h5pf, h5v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h5
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hqS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  have hqv1 : n.factorization q = 1 := eq_one_of_pos_not_two hpos hno2
  exact no_two_sources_of_simple_odd hn hqpf h5pf hq5 (r := 3) (by norm_num) (by norm_num) h3v1
    (by simpa [hqv1] using h3q) (by rw [h5v1]; norm_num)

theorem not_mod4_two_of_5_dvd_sq_add_one {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor128 : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hz : z.Prime) (hz19 : z ≠ 19) (hzn : z ∣ n)
    (h5z : 5 ∣ z ^ 2 + 1) :
    n.factorization z % 4 ≠ 2 := by
  intro hm4
  obtain ⟨_, h5v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h5
  obtain ⟨h19pf, h19v1⟩ := simple_of_lt_floor hn hS hfloor128 (by norm_num) (by norm_num) (by norm_num) h19
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have h5_zv : 5 ∣ 1 + z ^ n.factorization z := by
    rw [add_comm]
    exact h5z.trans (layer (d := 2) hm4)
  exact no_two_sources_of_simple_odd hn hzpf h19pf hz19 (r := 5) (by norm_num) (by norm_num) h5v1
    h5_zv (by rw [h19v1]; norm_num)

theorem exists_prime_mod3_two : ∀ m : ℕ, m % 3 = 2 → ∃ r, r.Prime ∧ r ∣ m ∧ r % 3 = 2
  | m => fun hm => by
    have hm2 : 2 ≤ m := by omega
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    by_cases hp2 : m.minFac % 3 = 2
    · exact ⟨m.minFac, hp, hpm, hp2⟩
    have hp0 : m.minFac % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ m.minFac := Nat.dvd_of_mod_eq_zero h0
      have h3m : 3 ∣ m := h3p.trans hpm
      omega
    have hp1 : m.minFac % 3 = 1 := by omega
    have hk_lt : m / m.minFac < m := Nat.div_lt_self (by omega) hp.one_lt
    have heq : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpm
    have hk2 : (m / m.minFac) % 3 = 2 := by
      have hmod : (m.minFac * (m / m.minFac)) % 3 = 2 := by rw [heq]; exact hm
      rw [Nat.mul_mod, hp1] at hmod
      omega
    obtain ⟨r, hrp, hrk, hr3⟩ := exists_prime_mod3_two (m / m.minFac) hk2
    exact ⟨r, hrp, hrk.trans ⟨m.minFac, by rw [mul_comm, heq]⟩, hr3⟩
termination_by m => m
decreasing_by exact hk_lt

theorem seed_3328_dvd {a : ℕ} (ha512 : a % 512 = 256) (h13 : 13 ∣ a) :
    2 ^ 3328 + 1 ∣ 2 ^ a + 1 := by
  have h256 : 256 ∣ a := ⟨2 * (a / 512) + 1, by omega⟩
  have h3328 : 3328 ∣ a := by
    have hmul := (by decide : (256 : ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd h256 h13
    simpa using hmul
  obtain ⟨t, ht⟩ := h3328
  have ht_odd : Odd t := ⟨t / 2, by omega⟩
  have hd := ht_odd.nat_add_dvd_pow_add_pow (2 ^ 3328) 1
  rwa [one_pow, ← pow_mul, ← ht] at hd

theorem base_seven_prods :
    (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (1 + p)) = 3990 * 4194304 ∧
    2 * (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p) = 3990 * 4196191 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num

theorem extra_simple_budget {n : ℕ} {S U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 5815 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hU_sub : U ⊆ n.primeFactors)
    (hU_disj : ∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hU_simple : ∀ q ∈ U, n.factorization q = 1) :
    4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q := by
  classical
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hBU_disj : Disjoint B U := by
    refine Finset.disjoint_right.mpr ?_
    intro q hqU hqB
    apply hU_disj q hqU
    dsimp only [B] at hqB
    simp only [mem_insert, mem_singleton] at hqB ⊢
    exact Or.inr hqB
  have hB_info : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    dsimp only [B] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h3
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h5
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h7
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h19
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h31
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h223
    · exact simple_of_lt_floor hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h607
  let T := B ∪ U
  have hT_sub : T ⊆ n.primeFactors :=
    Finset.union_subset (fun p hp => (hB_info p hp).1) hU_sub
  have hT_simple : ∀ p ∈ T, n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpB | hpU
    · exact (hB_info p hpB).2
    · exact hU_simple p hpU
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_two_of_48 ha48, hn.2.ne'⟩
  have h2_not_T : 2 ∉ T := by
    intro h2T
    rcases Finset.mem_union.mp h2T with h2B | h2U
    · dsimp only [B] at h2B
      simp only [mem_insert, mem_singleton] at h2B
      norm_num at h2B
    · exact hU_disj 2 h2U (by simp)
  let R := n.primeFactors \ T
  have h2_R : 2 ∈ R := Finset.mem_sdiff.mpr ⟨h2_mem, h2_not_T⟩
  have hR_strict :
      ∏ p ∈ R, p ^ n.factorization p < ∏ p ∈ R, (1 + p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase R _ h2_R, ← Finset.mul_prod_erase R _ h2_R]
    have hle :
        ∏ p ∈ R.erase 2, p ^ n.factorization p ≤
          ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_add_left _ 1)
    have hpos_rhs : 0 < ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
    have hlt2 : 2 ^ n.factorization 2 < 1 + 2 ^ n.factorization 2 := by
      rw [add_comm]
      exact Nat.lt_succ_self (2 ^ n.factorization 2)
    calc
      2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, p ^ n.factorization p
        ≤ 2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_le_mul_left _ hle
      _ < (1 + 2 ^ n.factorization 2) * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_lt_mul_of_pos_right hlt2 hpos_rhs
  have hsplit_num :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) = 2 * n := by
    have heqT : ∏ p ∈ T, (1 + p ^ n.factorization p) = ∏ p ∈ T, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsplit_den :
      (∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) = n := by
    have heqT : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hT_pos : 0 < ∏ p ∈ T, (1 + p) := Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
  have hmain_lt :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p) <
        (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := by
    calc
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p)
        < (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) :=
          Nat.mul_lt_mul_of_pos_left hR_strict hT_pos
      _ = 2 * n := hsplit_num
      _ = 2 * ((∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p)) := by rw [hsplit_den]
      _ = (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := (mul_assoc _ _ _).symm
  have hT_ineq : ∏ p ∈ T, (1 + p) < 2 * ∏ p ∈ T, p :=
    lt_of_mul_lt_mul_right hmain_lt (Nat.zero_le _)
  rw [Finset.prod_union hBU_disj, Finset.prod_union hBU_disj] at hT_ineq
  obtain ⟨hB1, hB0⟩ := base_seven_prods
  change ∏ p ∈ B, (1 + p) = 3990 * 4194304 at hB1
  change 2 * ∏ p ∈ B, p = 3990 * 4196191 at hB0
  rw [hB1, mul_assoc] at hT_ineq
  have hrhs : 2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = 3990 * (4196191 * ∏ p ∈ U, p) := by
    calc
      2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = (2 * ∏ p ∈ B, p) * ∏ p ∈ U, p := (mul_assoc _ _ _).symm
      _ = (3990 * 4196191) * ∏ p ∈ U, p := by rw [hB0]
      _ = 3990 * (4196191 * ∏ p ∈ U, p) := mul_assoc _ _ _
  rw [hrhs] at hT_ineq
  exact lt_of_mul_lt_mul_left hT_ineq (Nat.zero_le _)

theorem small_floor_2223 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 5815 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2223) :
    q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
  by_contra hnot
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hnot (by simp)
  obtain ⟨hq_pf, hq_v1⟩ :=
    simple_of_lt_floor hn hS hfloor hq hq2 (lt_trans hlt (by norm_num)) hqn
  have hlt_bud := extra_simple_budget (U := {q}) hn hS ha48 hfloor
    h3 h5 h7 h19 h31 h223 h607
    (Finset.singleton_subset_iff.mpr hq_pf)
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
  simp only [Finset.prod_singleton] at hlt_bud
  clear * - hlt hlt_bud
  omega

theorem card_le_16_of_pair {S : Finset ℕ}
    (hA : 13313 ∈ S) (hB : 39937 ∈ S)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 16 := by
  by_contra hgt
  have hk17 : 17 ≤ S.card := Nat.lt_of_not_ge hgt
  have hkq : (17 : ℚ) ≤ S.card := by exact_mod_cast hk17
  let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({13313, 39937} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hA
    · exact hB
  have hpair : ∏ z ∈ ({13313, 39937} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun z hz => zero_le_one.trans (hone z (hsub hz)))
      (fun z hz _ => hone z hz)
  rw [Finset.prod_pair (by norm_num)] at hpair
  have hfA : (13314 / 13294 : ℚ) ≤ f 13313 := by
    have h1 : (S.card : ℚ) + 3 ≤ 13313 := by exact_mod_cast hadm 13313 hA
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfB : (39938 / 39918 : ℚ) ≤ f 39937 := by
    have h1 : (S.card : ℚ) + 3 ≤ 39937 := by exact_mod_cast hadm 39937 hB
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmul : (13314 / 13294 : ℚ) * (39938 / 39918 : ℚ) ≤ 2101 / 2097 :=
    (mul_le_mul hfA hfB (by norm_num) (zero_le_one.trans (hone 13313 hA))).trans
      (hpair.trans hprod)
  norm_num at hmul

theorem floor_5815_of_four {S : Finset ℕ} {z : ℕ}
    (hA : 13313 ∈ S) (hB : 39937 ∈ S) (hz : z ∈ S)
    (hc4 : 4 ≤ S.card)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    5815 ≤ z := by
  by_cases hzA : z = 13313
  · omega
  by_cases hzB : z = 39937
  · omega
  have hkq : (4 : ℚ) ≤ S.card := by exact_mod_cast hc4
  let f : ℕ → ℚ := fun w => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({13313, 39937, z} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hz
  have htri : ∏ w ∈ ({13313, 39937, z} : Finset ℕ), f w ≤ ∏ w ∈ S, f w :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun w hw => zero_le_one.trans (hone w (hsub hw)))
      (fun w hw _ => hone w hw)
  have hne1 : (13313 : ℕ) ∉ ({39937, z} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    push Not
    exact ⟨by norm_num, fun h => hzA h.symm⟩
  have hne2 : (39937 : ℕ) ∉ ({z} : Finset ℕ) := by
    simp only [mem_singleton]
    exact fun h => hzB h.symm
  rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton] at htri
  have hfA : (13314 / 13307 : ℚ) ≤ f 13313 := by
    have h1 : (S.card : ℚ) + 3 ≤ 13313 := by exact_mod_cast hadm 13313 hA
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfB : (39938 / 39931 : ℚ) ≤ f 39937 := by
    have h1 : (S.card : ℚ) + 3 ≤ 39937 := by exact_mod_cast hadm 39937 hB
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hzad : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
  have hzden6 : (0 : ℚ) < (z : ℚ) - 6 := by linarith
  have hfz : ((z : ℚ) + 1) / ((z : ℚ) - 6) ≤ f z := by
    dsimp [f]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hfz_nn : (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 6) := by positivity
  have hmul : (13314 / 13307 : ℚ) * ((39938 / 39931 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 6))) ≤
      2101 / 2097 := by
    have hm1 : (39938 / 39931 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 6)) ≤ f 39937 * f z :=
      mul_le_mul hfB hfz hfz_nn (zero_le_one.trans (hone 39937 hB))
    have hm2 : (13314 / 13307 : ℚ) * ((39938 / 39931 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 6))) ≤
        f 13313 * (f 39937 * f z) :=
      mul_le_mul hfA hm1 (by positivity) (zero_le_one.trans (hone 13313 hA))
    exact hm2.trans (htri.trans hprod)
  rw [← mul_assoc, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by norm_num)] at hmul
  have hzq : (5814 : ℚ) < z := by linarith
  have hznat : 5814 < z := by exact_mod_cast hzq
  omega

theorem not_dvd_unlisted_2223 {n r : ℕ}
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hr : r.Prime) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) :
    ¬ r ∣ n :=
  fun hrn => hne (hSmall2223 r hr hrn hlt)

theorem sieve_2223 {n z d r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hz : z.Prime) (hzn : z ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hrd : r ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  exact not_dvd_unlisted_2223 hSmall2223 hr hlt hne
    (odd_dvd_of_two_mul hr hr2 ((hrd.trans (layer hl)).trans (ufac hn hz hzn)))

theorem split_F8 {e : ℕ} (hev : Even e) (k2 : e % 4 ≠ 2) (k4 : e % (2 * 4) ≠ 4)
    (k16 : e % (2 * 16) ≠ 16) (k32 : e % (2 * 32) ≠ 32) :
    e % 16 = 8 ∨ 64 ∣ e := by
  obtain ⟨k, rfl⟩ := hev
  omega

theorem split_64_no128 {e : ℕ} (d64 : 64 ∣ e) (k128 : e % 256 ≠ 128) :
    e % 128 = 64 ∨ 256 ∣ e := by
  obtain ⟨k, rfl⟩ := d64
  omega

/-- Subgoal 1: `n.factorization 13313 % 128 = 64` and `n.factorization 39937 % 128 = 64`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    padicValNat 2 n ≤ A

/-- Subgoal 2: `n.factorization 13313 % 128 = 64` and `256 ∣ n.factorization 39937`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    256 ∣ n.factorization 39937 →
    padicValNat 2 n ≤ A

/-- Subgoal 3: `256 ∣ n.factorization 13313` and `n.factorization 39937 % 128 = 64`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    256 ∣ n.factorization 13313 →
    n.factorization 39937 % 128 = 64 →
    padicValNat 2 n ≤ A

/-- Subgoal 4: `256 ∣ n.factorization 13313` and `256 ∣ n.factorization 39937`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    256 ∣ n.factorization 13313 →
    256 ∣ n.factorization 39937 →
    padicValNat 2 n ≤ A

theorem dvd_one_add_of_mod3_two {r : ℕ} (hr3 : r % 3 = 2) : 3 ∣ 1 + r :=
  ⟨(1 + r) / 3, by omega⟩

set_option maxHeartbeats 800000 in
theorem exists_prime_cofactor_3328 :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r % 3 = 2 ∧
      r ∣ 2 ^ 3328 + 1 ∧
      ¬ r ∣ (2 ^ 256 + 1) * 13313 * 39937 := by
  let D : ℕ := (2 ^ 256 + 1) * 13313 * 39937
  let C : ℕ := (2 ^ 3328 + 1) / D
  have hC_dvd : C ∣ 2 ^ 3328 + 1 := by decide +kernel
  have hC_mod3 : C % 3 = 2 := by decide +kernel
  have hC_cop : C.Coprime D := by decide +kernel
  have hC_no2 : ¬ 2 ∣ C := by decide +kernel
  have hC_no5 : ¬ 5 ∣ C := by decide +kernel
  obtain ⟨r, hrp, hrC, hr3⟩ := exists_prime_mod3_two C hC_mod3
  refine ⟨r, hrp, ?_, ?_, hr3, hrC.trans hC_dvd, ?_⟩
  · rintro rfl; exact hC_no2 hrC
  · rintro rfl; exact hC_no5 hrC
  · intro hrD
    exact hrp.ne_one (Nat.eq_one_of_dvd_coprimes hC_cop hrC hrD)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl _hSmall
    ha48 _ hthick _ _ hA hB hDvd _ ha512 h13a hA64 kA128 hB64 kB128
  have hev2 : 2 ∣ n := even_two_of_48 ha48
  have h2_seed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    have hu := ufac hn Nat.prime_two hev2
    rwa [Nat.factorization_def n Nat.prime_two] at hu
  have hF8_dvd_seed : 2 ^ 256 + 1 ∣ 2 ^ padicValNat 2 n + 1 := layer (d := 256) ha512
  have h123_dvd_F8 : 1238926361552897 ∣ 2 ^ 256 + 1 :=
    dvd_pow_add_one (by push_cast; reduce_mod_char)
  have h123_n : 1238926361552897 ∣ n :=
    odd_dvd_of_two_mul prime_1238926361552897 (by norm_num)
      ((h123_dvd_F8.trans hF8_dvd_seed).trans h2_seed)
  have h123_S : 1238926361552897 ∈ S :=
    mem_S_of_mod3_two hn hS (fun z hz => (hadm1 z hz).1) h3 h5
      prime_1238926361552897 (by norm_num) (by norm_num) h123_n (by norm_num)
  have hsub3 : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact h123_S
  have h3328_seed : 2 ^ 3328 + 1 ∣ 2 ^ padicValNat 2 n + 1 := seed_3328_dvd ha512 h13a
  obtain ⟨r, hrp, hr2, hr5, hr3, hr3328, hr_notD⟩ := exists_prime_cofactor_3328
  have hr_seed : r ∣ 2 ^ padicValNat 2 n + 1 := hr3328.trans h3328_seed
  have hr_n : r ∣ n := odd_dvd_of_two_mul hrp hr2 (hr_seed.trans h2_seed)
  have hr_S : r ∈ S :=
    mem_S_of_mod3_two hn hS (fun z hz => (hadm1 z hz).1) h3 h5 hrp hr2 hr5 hr_n
      (dvd_one_add_of_mod3_two hr3)
  have hr_not3 : r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) := by
    intro hr_in
    apply hr_notD
    simp only [mem_insert, mem_singleton] at hr_in
    rcases hr_in with rfl | rfl | rfl
    · exact (dvd_mul_left 13313 (2 ^ 256 + 1)).trans (dvd_mul_right _ 39937)
    · exact dvd_mul_left 39937 ((2 ^ 256 + 1) * 13313)
    · exact (h123_dvd_F8.trans (dvd_mul_right _ 13313)).trans (dvd_mul_right _ 39937)
  have hev_all : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hEnl S (Finset.Subset.refl S)
      (fun z hz => ⟨((hS z).mp hz).1, (hadm1 z hz).1, (hadm1 z hz).2⟩) hadm2).2
  have hr_even : Even (n.factorization r) := hev_all r hr_S hr3
  have hr_ex : ∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1 :=
    ⟨r, hr_S, hr_not3, hr3, hr_even, hr_seed⟩
  have hc4 : 4 ≤ S.card := by
    have hsub4 : insert r ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hr_S hsub3
    have hcard4 : (insert r ({13313, 39937, 1238926361552897} : Finset ℕ)).card = 4 := by
      rw [Finset.card_insert_of_notMem hr_not3,
        Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; norm_num),
        Finset.card_insert_of_notMem (by simp only [mem_singleton]; norm_num),
        Finset.card_singleton]
    rw [← hcard4]
    exact Finset.card_le_card hsub4
  have hc16 : S.card ≤ 16 := card_le_16_of_pair hA hB (fun z hz => (hadm1 z hz).2) hadm2
  have hfloor5815 : ∀ z ∈ S, 5815 ≤ z := fun z hz =>
    floor_5815_of_four hA hB hz hc4 (fun w hw => (hadm1 w hw).2) hadm2
  have hadm5815 : ∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨hfloor5815 z hz, (hadm1 z hz).2⟩
  have hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) :=
    fun q hqp hqn hlt =>
      small_floor_2223 hn hS ha48 hfloor5815 h3 h5 h7 h19 h31 h223 h607 hqp hqn hlt
  have hBud : ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q :=
    fun U hUs hUd hUv =>
      extra_simple_budget hn hS ha48 hfloor5815 h3 h5 h7 h19 h31 h223 h607 hUs hUd hUv
  have hev123 : Even (n.factorization 1238926361552897) :=
    hev_all 1238926361552897 h123_S (by norm_num)
  have k123_2 : n.factorization 1238926361552897 % 4 ≠ 2 :=
    not_mod4_two_of_5_dvd_sq_add_one hn hS (fun z hz => (hadm1 z hz).1) h5 h19
      prime_1238926361552897 (by norm_num) h123_n
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
  have h123_split : n.factorization 1238926361552897 % 16 = 8 ∨
      64 ∣ n.factorization 1238926361552897 :=
    split_F8 hev123 k123_2
      (sieve_2223 (d := 4) (r := 17) hn hSmall2223 prime_1238926361552897 h123_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 16) (r := 929) hn hSmall2223 prime_1238926361552897 h123_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
      (sieve_2223 (d := 32) (r := 257) hn hSmall2223 prime_1238926361552897 h123_n
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [mem_insert, mem_singleton]; norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)))
  rcases split_64_no128 hA64 kA128 with hA_mod | hA_div
  · rcases split_64_no128 hB64 kB128 with hB_mod | hB_div
    · exact (hA1 n hn hnsf S hS hadm5815 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc4 hc16 hsub3 hr_ex hDvd ha512 h13a h123_split hA_mod hB_mod).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn hnsf S hS hadm5815 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc4 hc16 hsub3 hr_ex hDvd ha512 h13a h123_split hA_mod hB_div).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))
  · rcases split_64_no128 hB64 kB128 with hB_mod | hB_div
    · exact (hA3 n hn hnsf S hS hadm5815 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc4 hc16 hsub3 hr_ex hDvd ha512 h13a h123_split hA_div hB_mod).trans
        ((le_max_left A3 A4).trans (le_max_right _ _))
    · exact (hA4 n hn hnsf S hS hadm5815 hadm2 h3 h5 h7 h19 h31 h223 h607 hEnl hSmall2223 hBud
        hthick hc4 hc16 hsub3 hr_ex hDvd ha512 h13a h123_split hA_div hB_div).trans
        ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
