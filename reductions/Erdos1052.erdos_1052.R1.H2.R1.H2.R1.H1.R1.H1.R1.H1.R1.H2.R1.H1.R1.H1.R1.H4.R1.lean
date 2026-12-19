import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4
-- Credit: @ApolloLaboratory

/-!
# Unitary-Budget Floor 2223, 3-mod-4 Supplier Pinning, 27-Prime Sieve, and P/Q High-Layer Elimination

In step H4 (`S = {274177, 67280421310721, w}` with `3188 <= w <= 27508`, `a % 128 = 64`,
`v(274177) % 256 = 128 ∨ 2048 ∣ v(274177)`, `1024 ∣ v(67280421310721)`, and
`v(67280421310721) % 4096 ≠ 2048`), we prove unconditionally:

1. **Pure integer unitary-budget inequality and 2223 small-prime floor**: since all seven primes
   `{3, 5, 7, 19, 31, 223, 607}` lie below `3188`, they are simple in `n`, forcing every finite
   subset `U` of extra simple odd primes of `n` to satisfy
   `4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q`, and upgrading the unlisted small-prime
   floor from `q < 2100` to `q < 2223`.
2. **Quadratic non-residue supplier pinning for `{31, 223, 607}`**: since `r % 4 = 3` implies
   `¬ r ∣ 1 + x ^ (2 * k)`, none of `2 ^ a + 1`, `1 + 274177 ^ v`, or `1 + 67280421310721 ^ v`
   can be divisible by `31`, `223`, or `607`. Hence when `Even (n.factorization w)`, each
   `r ∈ {31, 223, 607}` has a simple supplier `q >= 2223` with `r ∣ q + 1`, whereas when
   `Odd (n.factorization w)` we have `w % 3 = 1` and each `r` is supplied either by `w` or by a
   simple prime `q >= 2223`.
3. **Eleven additional odd-prime exclusions on `padicValNat 2 n`** (`{127, 131, 157, 163, 167,
   181, 191, 223, 227, 233, 257}`, giving 27 excluded odd primes total), **elimination of
   layers `{16384, 32768, 65536}` of `274177`** (via `65537`, `2424833`, and `786433`), and
   **elimination of layers `{8192, 16384, 32768}` of `Q = 67280421310721`** (via `3391489`,
   `65537`, and `1376257`), crossing `w`-parity with the surviving `Q`-layers
   `{1024 mod 2048, 4096 mod 8192}` versus `65536 ∣ v(Q)`.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
  (prime_67280421310721 companion_facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
  (dvd_pow_add_one ufac layer odd_dvd_of_two_mul not_mem_triple eq_one_of_pos_not_two
   even_two_of_48 dbl_dvd mod_or_dbl_dvd sieve_triple_c3 sieve_triple_unlisted
   kill_a_c3 kill_a_c5 kill_a_unlisted)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

theorem sieve_triple_c5 {n z d q w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hc5 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 19 → p ∣ n → 5 ∣ p + 1 → p ∈ S)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hz : z.Prime) (hzn : z ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ z ^ d + 1) (h5q : 5 ∣ q + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hqn : q ∣ n := odd_dvd_of_two_mul hq hq2 ((hqd.trans (layer hl)).trans (ufac hn hz hzn))
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2 (hc5 q hq hq2 hq19 hqn h5q)

theorem simple_of_lt_3188 {n q w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
    (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 3188) (hqn : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 := by
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hout : q ∉ S := by
    intro hqS
    rw [hS_eq] at hqS
    simp only [mem_insert, mem_singleton] at hqS
    rcases hqS with rfl | rfl | rfl
    · norm_num at hlt
    · norm_num at hlt
    · clear * - hlt hw_lo; omega
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hout ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  exact ⟨hmem, eq_one_of_pos_not_two hpos hno2⟩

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

theorem extra_simple_budget {n w : ℕ} {S U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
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
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h3
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h5
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h7
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h19
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h31
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h223
    · exact simple_of_lt_3188 hn hS hw_lo hS_eq (by norm_num) (by norm_num) (by norm_num) h607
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

theorem small_floor_2223 {n q w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2223) :
    q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
  by_contra hnot
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hnot (by simp)
  obtain ⟨hq_pf, hq_v1⟩ :=
    simple_of_lt_3188 hn hS hw_lo hS_eq hq hq2 (lt_trans hlt (by norm_num)) hqn
  have hlt_bud := extra_simple_budget (U := {q}) hn hS ha48 hw_lo hS_eq
    h3 h5 h7 h19 h31 h223 h607
    (Finset.singleton_subset_iff.mpr hq_pf)
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
  simp only [Finset.prod_singleton] at hlt_bud
  clear * - hlt hlt_bud
  omega

theorem not_dvd_one_add_even_pow {r x e : ℕ}
    (hr : r.Prime) (hm4 : r % 4 = 3) (heven : Even e) :
    ¬ r ∣ 1 + x ^ e := by
  intro hdvd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, rfl⟩ := heven
  have hz : ((1 + x ^ (k + k) : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
  push_cast at hz
  let y : ZMod r := (x : ZMod r) ^ k
  have hy2 : y ^ 2 = -1 := by
    dsimp only [y]
    have hpow : (x : ZMod r) ^ (k + k) = ((x : ZMod r) ^ k) ^ 2 := by ring
    rw [hpow] at hz
    linear_combination hz
  have hneg1_ne0 : (-1 : ZMod r) ≠ 0 := by
    intro h0
    have h10 : (1 : ZMod r) = 0 := neg_eq_zero.mp h0
    exact one_ne_zero h10
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy2
    exact hneg1_ne0 hy2.symm
  have hfermat := ZMod.pow_card_sub_one_eq_one hy0
  have hr1 : r - 1 = 2 * (2 * (r / 4) + 1) := by omega
  rw [hr1, pow_mul, hy2] at hfermat
  have hodd : Odd (2 * (r / 4) + 1) := ⟨r / 4, rfl⟩
  rw [hodd.neg_one_pow] at hfermat
  have h2z : ((2 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination -hfermat
  have hr2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2z
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
  omega

theorem even_of_mod128_64 {a : ℕ} (ha : a % 128 = 64) : Even a :=
  ⟨a / 2, by omega⟩

theorem even_of_P_high {e : ℕ} (h : e % 256 = 128 ∨ 2048 ∣ e) : Even e := by
  rcases h with h128 | ⟨k, rfl⟩
  · exact ⟨e / 2, by omega⟩
  · exact ⟨1024 * k, by ring⟩

theorem even_of_dvd_1024 {e : ℕ} (h : 1024 ∣ e) : Even e := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨512 * k, by ring⟩

theorem w_mod3_eq_one {w : ℕ} (hwp : w.Prime) (hw_lo : 3188 ≤ w) (hne2 : w % 3 ≠ 2) :
    w % 3 = 1 := by
  have hnot0 : w % 3 ≠ 0 := by
    intro hm0
    have h3w : 3 ∣ w := Nat.dvd_of_mod_eq_zero hm0
    have hweq : w = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hwp).mp h3w |>.symm
    omega
  omega

theorem supplier_of_mod4_three {n r w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 128 = 64)
    (hw_lo : 3188 ≤ w) (hS_eq : S = {274177, 67280421310721, w})
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (heP : Even (n.factorization 274177))
    (heQ : Even (n.factorization 67280421310721))
    (hr_mem : r ∈ ({31, 223, 607} : Finset ℕ)) :
    (Odd (n.factorization w) ∧ r ∣ 1 + w ^ n.factorization w) ∨
    (∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) := by
  have hr_facts : r.Prime ∧ r % 4 = 3 ∧ r ∣ n := by
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, h31⟩
    · exact ⟨by norm_num, by norm_num, h223⟩
    · exact ⟨by norm_num, by norm_num, h607⟩
  obtain ⟨hrp, hrm4, hrn⟩ := hr_facts
  have hr_prod : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hrn 2
  obtain ⟨q, hq_pf, hr_q⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp hr_prod
  obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq_pf
  have hq_not_even : ¬ Even (n.factorization q) :=
    fun hev => not_dvd_one_add_even_pow hrp hrm4 hev hr_q
  have hq_odd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hq_not_even
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at hq_not_even
    exact hq_not_even (even_of_mod128_64 ha)
  by_cases hqS : q ∈ S
  · rw [hS_eq] at hqS
    simp only [mem_insert, mem_singleton] at hqS
    rcases hqS with rfl | rfl | rfl
    · exact False.elim (hq_not_even heP)
    · exact False.elim (hq_not_even heQ)
    · exact Or.inl ⟨hq_odd, hr_q⟩
  · have hpos : 0 < n.factorization q := hqp.factorization_pos_of_dvd hn.2.ne' hqn
    have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
    have hqv1 : n.factorization q = 1 := eq_one_of_pos_not_two hpos hno2
    rw [hqv1, pow_one, add_comm] at hr_q
    have hq_ge : 2223 ≤ q := by
      by_contra hlt
      have hsmall := small_floor_2223 hn hS ha48 hw_lo hS_eq
        h3 h5 h7 h19 h31 h223 h607 hqp hqn (Nat.lt_of_not_ge hlt)
      simp only [mem_insert, mem_singleton] at hsmall hr_mem
      rcases hr_mem with rfl | rfl | rfl <;>
        rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hr_q
    exact Or.inr ⟨q, hq_pf, hq_ge, hqv1, hr_q⟩

theorem split_P_high_3 {e : ℕ}
    (h : e % 256 = 128 ∨ 2048 ∣ e)
    (k16384 : e % (2 * 16384) ≠ 16384)
    (k32768 : e % (2 * 32768) ≠ 32768)
    (k65536 : e % (2 * 65536) ≠ 65536) :
    e % 256 = 128 ∨ e % 4096 = 2048 ∨ e % 8192 = 4096 ∨ e % 16384 = 8192 ∨ 131072 ∣ e := by
  rcases h with h128 | d2048
  · exact Or.inl h128
  rcases mod_or_dbl_dvd (by decide) d2048 with h2048 | d4096
  · exact Or.inr (Or.inl h2048)
  rcases mod_or_dbl_dvd (by decide) d4096 with h4096 | d8192
  · exact Or.inr (Or.inr (Or.inl h4096))
  rcases mod_or_dbl_dvd (by decide) d8192 with h8192 | d16384
  · exact Or.inr (Or.inr (Or.inr (Or.inl h8192)))
  have d32768 := dbl_dvd (by decide) d16384 k16384
  have d65536 := dbl_dvd (by decide) d32768 k32768
  exact Or.inr (Or.inr (Or.inr (Or.inr (dbl_dvd (by decide) d65536 k65536))))

theorem split_Q_high {e : ℕ}
    (d1024 : 1024 ∣ e)
    (k2048 : e % 4096 ≠ 2048)
    (k8192 : e % (2 * 8192) ≠ 8192)
    (k16384 : e % (2 * 16384) ≠ 16384)
    (k32768 : e % (2 * 32768) ≠ 32768) :
    (e % 2048 = 1024 ∨ e % 8192 = 4096) ∨ 65536 ∣ e := by
  rcases mod_or_dbl_dvd (by decide) d1024 with h1024 | d2048
  · exact Or.inl (Or.inl h1024)
  have d4096 := dbl_dvd (by decide) d2048 k2048
  rcases mod_or_dbl_dvd (by decide) d4096 with h4096 | d8192
  · exact Or.inl (Or.inr h4096)
  have d16384 := dbl_dvd (by decide) d8192 k8192
  have d32768 := dbl_dvd (by decide) d16384 k16384
  exact Or.inr (dbl_dvd (by decide) d32768 k32768)

/-- Subgoal 1: `Even (n.factorization w)` (forcing simple suppliers `≥ 2223` for all three of
`31`, `223`, `607`) and `v(Q) ∈ {1024 mod 2048, 4096 mod 8192}`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w} ∧
      Even (n.factorization w)) →
    (∀ r ∈ ({31, 223, 607} : Finset ℕ),
      ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ n.factorization 274177 % 4096 = 2048 ∨
      n.factorization 274177 % 8192 = 4096 ∨ n.factorization 274177 % 16384 = 8192 ∨
      131072 ∣ n.factorization 274177) →
    (n.factorization 67280421310721 % 2048 = 1024 ∨
      n.factorization 67280421310721 % 8192 = 4096) →
    padicValNat 2 n ≤ A

/-- Subgoal 2: `Even (n.factorization w)` (forcing simple suppliers `≥ 2223` for all three of
`31`, `223`, `607`) and `65536 ∣ n.factorization 67280421310721`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w} ∧
      Even (n.factorization w)) →
    (∀ r ∈ ({31, 223, 607} : Finset ℕ),
      ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ n.factorization 274177 % 4096 = 2048 ∨
      n.factorization 274177 % 8192 = 4096 ∨ n.factorization 274177 % 16384 = 8192 ∨
      131072 ∣ n.factorization 274177) →
    65536 ∣ n.factorization 67280421310721 →
    padicValNat 2 n ≤ A

/-- Subgoal 3: `Odd (n.factorization w)` (`w % 3 = 1`, each of `31`, `223`, `607` supplied by `w`
or a simple prime `≥ 2223`) and `v(Q) ∈ {1024 mod 2048, 4096 mod 8192}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ w % 3 = 1 ∧ S = {274177, 67280421310721, w} ∧
      Odd (n.factorization w) ∧
      ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ n.factorization 274177 % 4096 = 2048 ∨
      n.factorization 274177 % 8192 = 4096 ∨ n.factorization 274177 % 16384 = 8192 ∨
      131072 ∣ n.factorization 274177) →
    (n.factorization 67280421310721 % 2048 = 1024 ∨
      n.factorization 67280421310721 % 8192 = 4096) →
    padicValNat 2 n ≤ A

/-- Subgoal 4: `Odd (n.factorization w)` (`w % 3 = 1`, each of `31`, `223`, `607` supplied by `w`
or a simple prime `≥ 2223`) and `65536 ∣ n.factorization 67280421310721`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ w % 3 = 1 ∧ S = {274177, 67280421310721, w} ∧
      Odd (n.factorization w) ∧
      ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ n.factorization 274177 % 4096 = 2048 ∨
      n.factorization 274177 % 8192 = 4096 ∨ n.factorization 274177 % 16384 = 8192 ∨
      131072 ∣ n.factorization 274177) →
    65536 ∣ n.factorization 67280421310721 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn _ S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall
    ha48 ha _ hm hwEx hNoP16 hPhigh hQ1024 kQ2048
  obtain ⟨w, hwp, hw_lo, hw_hi, hS_eq⟩ := hwEx
  have hev2 : 2 ∣ n := even_two_of_48 ha48
  obtain ⟨hseed, _, hc3, hc5⟩ :=
    companion_facts hn hS (fun z hz => (hadm1 z hz).1) hev2 h5 h19
  have hpP : Nat.Prime 274177 := by norm_num
  have hdP : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans hm
  have hQmem : 67280421310721 ∈ S := by
    rw [hS_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hdQ : 67280421310721 ∣ n :=
    (dvd_pow_self 67280421310721 (by decide : 2 ≠ 0)).trans ((hS 67280421310721).mp hQmem).2.2
  have hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) :=
    fun q hqp hqn hlt =>
      small_floor_2223 hn hS ha48 hw_lo hS_eq h3 h5 h7 h19 h31 h223 h607 hqp hqn hlt
  have hBud : ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q :=
    fun U hUs hUd hUv =>
      extra_simple_budget hn hS ha48 hw_lo hS_eq h3 h5 h7 h19 h31 h223 h607 hUs hUd hUv
  have kP16384 : n.factorization 274177 % (2 * 16384) ≠ 16384 :=
    sieve_triple_c3 (d := 16384) hn hc3 hw_hi hS_eq hpP hdP
      (q := 65537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kP32768 : n.factorization 274177 % (2 * 32768) ≠ 32768 :=
    sieve_triple_c3 (d := 32768) hn hc3 hw_hi hS_eq hpP hdP
      (q := 2424833) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kP65536 : n.factorization 274177 % (2 * 65536) ≠ 65536 :=
    sieve_triple_unlisted (d := 65536) hn hS hSmall hw_hi hS_eq hpP hdP
      (q := 786433) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
      (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have kQ8192 : n.factorization 67280421310721 % (2 * 8192) ≠ 8192 :=
    sieve_triple_c5 (d := 8192) hn hc5 hw_hi hS_eq prime_67280421310721 hdQ
      (q := 3391489) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kQ16384 : n.factorization 67280421310721 % (2 * 16384) ≠ 16384 :=
    sieve_triple_c3 (d := 16384) hn hc3 hw_hi hS_eq prime_67280421310721 hdQ
      (q := 65537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kQ32768 : n.factorization 67280421310721 % (2 * 32768) ≠ 32768 :=
    sieve_triple_unlisted (d := 32768) hn hS hSmall hw_hi hS_eq prime_67280421310721 hdQ
      (q := 1376257) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
      (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNoP27 : ∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113,
      127, 131, 157, 163, 167, 181, 191, 223, 227, 233, 257} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNoP16 3 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 5 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 7 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 13 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 17 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 23 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 31 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 37 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 43 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 59 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 61 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 67 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 73 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 83 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 103 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact hNoP16 113 (by simp only [mem_insert, mem_singleton]; norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨63, rfl⟩
        (q := 422657) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨65, rfl⟩
        (q := 100609) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨78, rfl⟩
        (q := 40193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨81, rfl⟩
        (q := 1502209) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_unlisted hn hS hSmall ha hseed hw_hi hS_eq ⟨83, rfl⟩
        (q := 128257) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char))
        (r := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨90, rfl⟩
        (q := 46337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨95, rfl⟩
        (q := 244481) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨111, rfl⟩
        (q := 57089) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_unlisted hn hS hSmall ha hseed hw_hi hS_eq ⟨113, rfl⟩
        (q := 174337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char))
        (r := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨116, rfl⟩
        (q := 119297) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨128, rfl⟩
        (q := 1579009) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have heP : Even (n.factorization 274177) := even_of_P_high hPhigh
  have heQ : Even (n.factorization 67280421310721) := even_of_dvd_1024 hQ1024
  have hmod2_S : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hN S (Finset.Subset.refl S)
      (fun z hz => ⟨((hS z).mp hz).1, (hadm1 z hz).1, (hadm1 z hz).2⟩) hadm2).2
  have hP5 := split_P_high_3 hPhigh kP16384 kP32768 kP65536
  have hQsplit := split_Q_high hQ1024 kQ2048 kQ8192 kQ16384 kQ32768
  rcases Nat.even_or_odd (n.factorization w) with hw_ev | hw_odd
  · have hsup_ev : ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1 := by
      intro r hr
      rcases supplier_of_mod4_three hn hS ha48 ha hw_lo hS_eq
          h3 h5 h7 h19 h31 h223 h607 heP heQ hr with ⟨hwo, _⟩ | hsim
      · exact False.elim ((Nat.not_odd_iff_even.mpr hw_ev) hwo)
      · exact hsim
    rcases hQsplit with hQmid | hQ65536
    · exact (hA1 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
        ⟨w, hwp, hw_lo, hw_hi, hS_eq, hw_ev⟩ hsup_ev hNoP27 hP5 hQmid).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
        ⟨w, hwp, hw_lo, hw_hi, hS_eq, hw_ev⟩ hsup_ev hNoP27 hP5 hQ65536).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))
  · have hwS : w ∈ S := by
      rw [hS_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hw_not2 : w % 3 ≠ 2 := fun hm2 =>
      (Nat.not_even_iff_odd.mpr hw_odd) (hmod2_S w hwS hm2)
    have hw_mod3 : w % 3 = 1 := w_mod3_eq_one hwp hw_lo hw_not2
    have hsup_odd : ∀ r ∈ ({31, 223, 607} : Finset ℕ),
        r ∣ 1 + w ^ n.factorization w ∨
        ∃ q ∈ n.primeFactors, 2223 ≤ q ∧ n.factorization q = 1 ∧ r ∣ q + 1 := by
      intro r hr
      rcases supplier_of_mod4_three hn hS ha48 ha hw_lo hS_eq
          h3 h5 h7 h19 h31 h223 h607 heP heQ hr with ⟨_, hrw⟩ | hsim
      · exact Or.inl hrw
      · exact Or.inr hsim
    rcases hQsplit with hQmid | hQ65536
    · exact (hA3 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
        ⟨w, hwp, hw_lo, hw_hi, hw_mod3, hS_eq, hw_odd, hsup_odd⟩
        hNoP27 hP5 hQmid).trans
        ((le_max_left A3 A4).trans (le_max_right _ _))
    · exact (hA4 n hn S hS h3 h5 h7 h19 h31 h223 h607 hSmall2223 hBud ha48 ha hm
        ⟨w, hwp, hw_lo, hw_hi, hw_mod3, hS_eq, hw_odd, hsup_odd⟩
        hNoP27 hP5 hQ65536).trans
        ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
