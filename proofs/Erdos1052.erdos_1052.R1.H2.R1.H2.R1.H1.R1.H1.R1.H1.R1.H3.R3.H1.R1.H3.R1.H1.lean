import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Elimination of the F_14 stratum in the two-prime thick kernel

Complete proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H3.R1.H1`.
Credit: @ApolloLaboratory
-/

namespace Erdos1052F14Proof

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor)

lemma foldl_sq_mod (p : ℕ) (m : ℕ) (a : ℕ) :
    (List.replicate m ()).foldl (fun x _ => (x * x) % p) (a % p) = a ^ (2 ^ m) % p := by
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    have hstep : (a % p * (a % p)) % p = (a * a) % p := by
      rw [← Nat.mul_mod]
    rw [hstep, ih (a * a), ← sq, ← pow_mul, ← pow_succ']

lemma dvd_pow_two_pow_add_one {p a m : ℕ} (hp : 1 < p)
    (hsq : (List.replicate m ()).foldl (fun x _ => (x * x) % p) (a % p) = p - 1) :
    p ∣ a ^ (2 ^ m) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← foldl_sq_mod p m a, hsq,
    Nat.mod_eq_of_lt hp, show p - 1 + 1 = p by omega, Nat.mod_self]

lemma foldl_pow_mod (p b : ℕ) (digs : List ℕ) (acc e : ℕ)
    (hacc : acc = b ^ e % p) :
    digs.foldl (fun x v => (x ^ 16 * b ^ v) % p) acc =
      b ^ (digs.foldl (fun n v => 16 * n + v) e) % p := by
  induction digs generalizing acc e with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [hacc]
    calc ((b ^ e % p) ^ 16 * b ^ v) % p
        = (((b ^ e % p) ^ 16) % p * (b ^ v % p)) % p := Nat.mul_mod _ _ _
      _ = ((b ^ e) ^ 16 % p * (b ^ v % p)) % p := by rw [← Nat.pow_mod]
      _ = ((b ^ e) ^ 16 * b ^ v) % p := (Nat.mul_mod _ _ _).symm
      _ = b ^ (16 * e + v) % p := by rw [← pow_mul, mul_comm e 16, ← pow_add]

lemma pow_mod_of_digs {p b e r : ℕ} (digs : List ℕ)
    (he : digs.foldl (fun n v => 16 * n + v) 0 = e)
    (hr : digs.foldl (fun x v => (x ^ 16 * b ^ v) % p) (1 % p) = r) :
    b ^ e % p = r := by
  have h := foldl_pow_mod p b digs (1 % p) 0 (by simp)
  rw [he, hr] at h
  exact h.symm

lemma zmod_pow_eq_of_digs {p a e r : ℕ} (digs : List ℕ)
    (he : digs.foldl (fun n v => 16 * n + v) 0 = e)
    (hr : digs.foldl (fun x v => (x ^ 16 * a ^ v) % p) (1 % p) = r) :
    ((a : ZMod p) ^ e) = (r : ZMod p) := by
  have h := pow_mod_of_digs (p := p) (b := a) (e := e) digs he hr
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (r : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) h
  rw [ZMod.natCast_mod] at h1
  simpa using h1

lemma dvd_mem_of_list_prod_pow {hs : List (ℕ × ℕ)} (hpr : ∀ x ∈ hs, x.1.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ (hs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ hs, q = x.1 := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hqd : q ∣ x.1 := hq.dvd_of_dvd_pow hqx
      have hx : x.1.Prime := hpr x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqd⟩
    · obtain ⟨y, hy, rfl⟩ := ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs
      exact ⟨y, List.mem_cons_of_mem x hy, rfl⟩

lemma prime_of_lucas {p g : ℕ} (hp2 : 2 ≤ p) (hs : List (ℕ × ℕ))
    (hprod : p - 1 = (hs.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ hs, x.1.Prime)
    (b1 : List ℕ)
    (hb1e : b1.foldl (fun n v => 16 * n + v) 0 = p - 1)
    (hb1r : b1.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) = 1)
    (hsub : ∀ x ∈ hs, ∃ bs : List ℕ,
      bs.foldl (fun n v => 16 * n + v) 0 = (p - 1) / x.1 ∧
      bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · simpa using zmod_pow_eq_of_digs b1 hb1e hb1r
  · intro q hq hqd
    rw [hprod] at hqd
    obtain ⟨x, hxmem, rfl⟩ := dvd_mem_of_list_prod_pow hpr hq hqd
    obtain ⟨bs, hbse, hbsr⟩ := hsub x hxmem
    intro heq
    apply hbsr
    have hpow := zmod_pow_eq_of_digs (p := p) (a := g) (e := (p - 1) / x.1) bs hbse rfl
    rw [heq] at hpow
    have hcast : ((bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) : ℕ) : ZMod p) =
        ((1 : ℕ) : ZMod p) := by simpa using hpow.symm
    have hlt : bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) < p := by
      rw [← pow_mod_of_digs bs hbse rfl]
      exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod ⊢
    exact hmod

set_option maxHeartbeats 800000 in
lemma prime_603867617 : Nat.Prime 603867617 := by
  refine prime_of_lucas (g := 3) (by decide) [(2, 5), (11, 1), (1715533, 1)] (by decide) ?_ [2, 3, 15, 14, 4, 9, 14, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[1, 1, 15, 15, 2, 4, 15, 0], by decide, by decide⟩
    · exact ⟨[3, 4, 5, 10, 9, 10, 0], by decide, by decide⟩
    · exact ⟨[1, 6, 0], by decide, by decide⟩

set_option maxHeartbeats 800000 in
lemma prime_9661881871 : Nat.Prime 9661881871 := by
  refine prime_of_lucas (g := 11) (by decide) [(2, 1), (3, 2), (5, 1), (127, 1), (845309, 1)] (by decide) ?_ [2, 3, 15, 14, 4, 9, 14, 0, 14] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 1, 15, 15, 2, 4, 15, 0, 7], by decide, by decide⟩
    · exact ⟨[11, 15, 15, 6, 13, 15, 5, 10], by decide, by decide⟩
    · exact ⟨[7, 3, 2, 13, 11, 9, 3, 6], by decide, by decide⟩
    · exact ⟨[4, 8, 8, 13, 10, 15, 2], by decide, by decide⟩
    · exact ⟨[2, 12, 10, 6], by decide, by decide⟩

set_option maxHeartbeats 800000 in
lemma prime_2937316727 : Nat.Prime 2937316727 := by
  refine prime_of_lucas (g := 5) (by decide) [(2, 1), (2833, 1), (518411, 1)] (by decide) ?_ [10, 15, 1, 3, 14, 5, 7, 6] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[5, 7, 8, 9, 15, 2, 11, 11], by decide, by decide⟩
    · exact ⟨[15, 13, 2, 1, 6], by decide, by decide⟩
    · exact ⟨[1, 6, 2, 2], by decide, by decide⟩

set_option maxHeartbeats 800000 in
lemma prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  refine prime_of_lucas (g := 2) (by decide) [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide) ?_ [10, 9, 0, 2, 1, 5, 11, 13, 5, 8, 11, 14, 13, 4, 12] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2937316727
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[5, 4, 8, 1, 0, 10, 13, 14, 10, 12, 5, 15, 6, 10, 6], by decide, by decide⟩
    · exact ⟨[13, 0, 0, 2, 9, 0, 14, 9, 0, 10, 12, 3, 7, 12], by decide, by decide⟩
    · exact ⟨[1, 14, 1, 1, 1, 7, 15, 8, 6, 9, 7, 3, 4], by decide, by decide⟩
    · exact ⟨[12, 7, 14, 6, 10, 11, 10, 3, 13, 11, 5, 4], by decide, by decide⟩
    · exact ⟨[15, 7, 2, 0, 0, 1, 4], by decide, by decide⟩

set_option maxHeartbeats 800000 in
lemma prime_643620696810643 : Nat.Prime 643620696810643 := by
  refine prime_of_lucas (g := 2) (by decide) [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide) ?_ [2, 4, 9, 5, 14, 9, 15, 0, 0, 14, 4, 9, 2] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 2, 4, 10, 15, 4, 15, 8, 0, 7, 2, 4, 9], by decide, by decide⟩
    · exact ⟨[12, 3, 1, 15, 8, 10, 5, 5, 10, 1, 8, 6], by decide, by decide⟩
    · exact ⟨[4, 9, 11, 15, 5, 2, 8, 5, 2, 6, 14], by decide, by decide⟩
    · exact ⟨[2, 15, 12, 14, 10, 3, 14, 12, 2], by decide, by decide⟩
    · exact ⟨[6, 13, 5, 6, 10, 9, 14], by decide, by decide⟩

set_option maxHeartbeats 800000 in
lemma prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  refine prime_of_lucas (g := 10) (by decide) [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide) ?_ [1, 13, 8, 8, 12, 12, 10, 4, 10, 8, 14, 6, 13, 4, 4, 7, 8, 12, 8] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_643620696810643
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[14, 12, 4, 6, 6, 5, 2, 5, 4, 7, 3, 6, 10, 2, 3, 12, 6, 4], by decide, by decide⟩
    · exact ⟨[9, 13, 8, 4, 4, 3, 6, 14, 2, 15, 7, 9, 12, 1, 7, 13, 9, 8], by decide, by decide⟩
    · exact ⟨[10, 4, 10, 2, 9, 12, 11, 8, 4, 0, 4, 9, 5, 8], by decide, by decide⟩
    · exact ⟨[12, 14, 10, 9, 1, 8], by decide, by decide⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
lemma prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  refine prime_of_lucas (g := 5) (by decide) [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide) ?_ [1, 3, 8, 8, 5, 7, 1, 6, 5, 7, 3, 11, 15, 9, 11, 10, 7, 3, 1, 7, 13, 4, 6, 12, 14, 9, 8, 14, 4, 15, 7, 1, 8, 14, 14, 12, 12, 4, 12, 3, 13, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_761145015334071629
    · exact prime_8717008205877092841673
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[9, 12, 4, 2, 11, 8, 11, 2, 11, 9, 13, 15, 12, 13, 13, 3, 9, 8, 11, 14, 10, 3, 6, 7, 4, 12, 7, 2, 7, 11, 8, 12, 7, 7, 6, 6, 2, 6, 1, 14, 8, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[6, 8, 2, 12, 7, 11, 2, 1, 13, 1, 3, 15, 13, 14, 8, 13, 1, 0, 7, 15, 1, 7, 9, 10, 3, 2, 15, 6, 15, 13, 0, 8, 4, 15, 9, 9, 6, 14, 11, 15, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[2, 0, 14, 7, 3, 13, 6, 2, 13, 14, 4, 13, 14, 0, 12, 5, 5, 14, 10, 14, 8, 5, 13, 8, 2, 4, 7, 0, 15, 14, 10, 1, 15, 5, 7, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 13, 9, 6, 1, 13, 6, 3, 13, 8, 8, 13, 15, 14, 8, 7, 7, 14, 7, 1, 2, 13, 2, 2, 11, 1, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[10, 9, 4, 14, 4, 8, 0, 7, 0, 10, 15, 10, 5, 3, 12, 10, 8, 8, 14, 5, 13, 5, 0, 0, 0, 0], by decide, by decide⟩

lemma simple_of_not_mem_S {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpnotS : p ∉ S) :
    n.factorization p = 1 := by
  have hpos := (sum_udiv_of_isUnitaryPerfect hn).1
  have h1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hpn
  have hlt2 : n.factorization p < 2 := by
    by_contra hge2
    have hsq : p ^ 2 ∣ n := (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd n p)
    exact hpnotS ((hS p).mpr ⟨hp, hp2, hsq⟩)
  omega

lemma mem_S_of_mod3_eq_two {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hp3 : p % 3 = 2) (hp5 : p ≠ 5) :
    p ∈ S := by
  by_contra hpnotS
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpfac := simple_of_not_mem_S hn hS hp hp2 hpn hpnotS
  have h5prime : Nat.Prime 5 := by decide
  have h5notS : 5 ∉ S := fun h5S => by have := (hmin 5 h5S).1; omega
  have h5fac := simple_of_not_mem_S hn hS h5prime (by decide) h5 h5notS
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨h5prime, h5, hpos.ne'⟩
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, 5} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hp5, hs] at h1
    exact h1
  have h3p : 3 ∣ 1 + p ^ n.factorization p := by
    rw [hpfac, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h35 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5fac, pow_one]
    decide
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul h3p h35).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := (hmin 3 h3S).1
  omega

lemma not_mem_S_of_mod3_eq_one {z w p : ℕ} {S : Finset ℕ}
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (hp1 : p % 3 = 1) (hpbig : 40421 < p) : p ∉ S := by
  intro hpS
  rw [hSw] at hpS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
  rcases hpS with rfl | rfl <;> omega

lemma fermat_prime_dvd_n {n p m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h48 : 48 ≤ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : (List.replicate m ()).foldl (fun x _ => (x * x) % p) (2 % p) = p - 1)
    (ha : padicValNat 2 n % (2 * 2 ^ m) = 2 ^ m) : p ∣ n := by
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) (h2fac ▸ h48)))
  have hp1 : 1 < p := hp.one_lt
  have hpf : p ∣ 2 ^ (2 ^ m) + 1 := dvd_pow_two_pow_add_one hp1 hsq
  have hpa : p ∣ 2 ^ padicValNat 2 n + 1 :=
    hpf.trans (odd_multiple_factor (b := 2) (d := 2 ^ m) (m := padicValNat 2 n) ha)
  have hpcop : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  exact component_divisor hn Nat.prime_two h2n hpcop (by rwa [h2fac])

lemma simple_step_dvd {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpnotS : p ∉ S)
    (hqcop : q.Coprime 2) (hqd : q ∣ p + 1) : q ∣ n := by
  have hpfac := simple_of_not_mem_S hn hS hp hp2 hpn hpnotS
  exact component_divisor hn hp hpn hqcop (by rwa [hpfac, pow_one])

set_option maxHeartbeats 800000 in
lemma kill_f14 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 32768 = 16384) : False := by
  have hp1 : 116928085873074369829035993834596371340386703423373313 ∣ n :=
    fermat_prime_dvd_n (m := 14) hn h48
      prime_116928085873074369829035993834596371340386703423373313
      (by decide) (by decide) ha
  have hn1 : 116928085873074369829035993834596371340386703423373313 ∉ S :=
    not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide) (by decide)
  have hp2 : 9661881871 ∣ n :=
    simple_step_dvd hn hS
      prime_116928085873074369829035993834596371340386703423373313
      (by decide) hp1 hn1 (by decide) (by decide)
  have hn2 : 9661881871 ∉ S :=
    not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide) (by decide)
  have hp3 : 603867617 ∣ n :=
    simple_step_dvd hn hS prime_9661881871 (by decide) hp2 hn2 (by decide) (by decide)
  have hm3 : 603867617 ∈ S :=
    mem_S_of_mod3_eq_two hn hS hmin h5 prime_603867617 (by decide) hp3 (by decide) (by decide)
  rw [hSw] at hm3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
  rcases hm3 with h3z | h3w
  · exact absurd (h3z ▸ hzmod) (by decide)
  · exact absurd (h3w ▸ hwhi) (by decide)

end Erdos1052F14Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hmin _ _ h5 _ _ _ _ _ _ _ h48 ha _ z w hSw _ _ hzmod _ _ _ hwhi
  exact False.elim (Erdos1052F14Proof.kill_f14 hn hS hmin h5 h48 hSw hzmod hwhi ha)
