import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.A284760

open Finset

private theorem mul_add_pow_truncated {R : Type*} [CommRing R] (a b c : R)
    {k l : ℕ} (hl : l ≤ k + 1) (hzero : c * a ^ l = 0) :
    c * (a + b) ^ k = ∑ i ∈ range l, c * (a ^ i * b ^ (k - i) * (k.choose i : R)) := by
  rw [add_pow, mul_sum]
  symm
  apply sum_subset (range_mono hl)
  intro i _ hi
  have hli : l ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
  have hz : c * a ^ i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hli
    rw [pow_add, ← mul_assoc, hzero, zero_mul]
  rw [← mul_assoc, ← mul_assoc, hz, zero_mul, zero_mul]

private theorem sum_reflected {R : Type*} [CommRing R] (n k : ℕ) :
    (∑ i ∈ Ico 1 n, ((n : R) - (i : R)) ^ k) = ∑ i ∈ Ico 1 n, (i : R) ^ k := by
  calc
    _ = ∑ i ∈ Ico 1 n, ((n - i : ℕ) : R) ^ k := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le]
    _ = _ := by
      simpa using sum_Ico_reflect (fun j => (j : R) ^ k) 1 (m := n) (n := n) (by omega)

private theorem paired_cubic {R : Type*} [CommRing R]
    (q x : R) {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hzero : q ^ 4 = 0) :
    x ^ k + (q - x) ^ k =
      (k : R) * q * x ^ (k - 1) - (k.choose 2 : R) * q ^ 2 * x ^ (k - 2) +
        (k.choose 3 : R) * q ^ 3 * x ^ (k - 3) := by
  obtain ⟨j, hj⟩ := ho
  have ho : Odd k := ⟨j, hj⟩
  have h1 : Even (k - 1) := ⟨j, by omega⟩
  have h2 : Odd (k - 2) := ⟨j - 1, by omega⟩
  have h3 : Even (k - 3) := ⟨j - 1, by omega⟩
  rw [sub_eq_add_neg, ← one_mul ((q + -x) ^ k)]
  rw [mul_add_pow_truncated q (-x) 1 (k := k) (l := 4) (by omega) (by simpa)]
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
    ho.neg_pow, h1.neg_pow, h2.neg_pow, h3.neg_pow]
  ring

private theorem paired_linear_scaled {R : Type*} [CommRing R]
    (q x : R) {k : ℕ} (hk : 1 ≤ k) (ho : Odd k) (hzero : q ^ 4 = 0) :
    q ^ 2 * (x ^ k + (q - x) ^ k) = (k : R) * q ^ 3 * x ^ (k - 1) := by
  obtain ⟨j, hj⟩ := ho
  have he : Even (k - 1) := ⟨j, by omega⟩
  have ho : Odd k := ⟨j, hj⟩
  have hz : q ^ 2 * q ^ 2 = 0 := by rw [← pow_add]; exact hzero
  rw [mul_add, sub_eq_add_neg, mul_add_pow_truncated q (-x) (q ^ 2) (l := 2) (by omega) hz]
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
    ho.neg_pow, he.neg_pow]
  ring

def powerSum (R : Type*) [CommRing R] (n k : ℕ) : R :=
  ∑ i ∈ Ico 1 n, (i : R) ^ k

/-- Pair opposite residues twice to remove the remaining odd moment
from the cubic truncation. -/
theorem quartic_pairing {R : Type*} [CommRing R] (n k : ℕ)
    (hk : 3 ≤ k) (ho : Odd k) (hn : (n : R) ^ 4 = 0) :
    4 * powerSum R n k =
      2 * (k : R) * (n : R) * powerSum R n (k - 1) -
        (k.choose 3 : R) * (n : R) ^ 3 * powerSum R n (k - 3) := by
  have hc := sum_congr (s₁ := Ico 1 n) rfl
    (fun i _ => paired_cubic (n : R) (i : R) hk ho hn)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hc
  have hl := sum_congr (s₁ := Ico 1 n) rfl
    (fun i _ => paired_linear_scaled (n : R) (i : R)
      (k := k - 2) (by omega) (by
        obtain ⟨j, hj⟩ := ho
        exact ⟨j - 1, by omega⟩) hn)
  simp only [mul_add, ← mul_sum, sum_add_distrib, sum_reflected,
    show k - 2 - 1 = k - 3 by omega] at hl
  have hab : (k.choose 2 : R) * (↑(k - 2) : R) = 3 * (k.choose 3 : R) := by
    have hnat : k.choose 2 * (k - 2) = 3 * k.choose 3 :=
      (Nat.choose_succ_right_eq k 2).symm.trans (Nat.mul_comm _ _)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun x : ℕ => (x : R)) hnat
  unfold powerSum
  linear_combination 2 * hc - (k.choose 2 : R) * hl -
    (n : R) ^ 3 * (∑ i ∈ Ico 1 n, (i : R) ^ (k - 3)) * hab

/-- The quartic divisibility test for A284760 is equivalent to the vanishing
of a linear combination of two even moments at any divisor of n^4. -/
theorem quartic_dvd_iff_even_moments (n m : ℕ) (hn : 5 ≤ n) (ho : Odd n)
    (hm : m ∣ n ^ 4) :
    m ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      2 * (↑(n - 2) : ZMod m) * (n : ZMod m) *
          powerSum (ZMod m) n (n - 3) -
        ((n - 2).choose 3 : ZMod m) * (n : ZMod m) ^ 3 *
          powerSum (ZMod m) n (n - 5) = 0 := by
  have hnzero : (n : ZMod m) ^ 4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hm
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hpair := quartic_pairing (R := ZMod m) n (n - 2) (by omega) hodd hnzero
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 3 = n - 5 by omega] at hpair
  rw [← hpair, ← ZMod.natCast_eq_zero_iff]
  push_cast
  change powerSum (ZMod m) n (n - 2) = 0 ↔
    4 * powerSum (ZMod m) n (n - 2) = 0
  have hc : Nat.Coprime 4 m := Nat.Coprime.of_dvd_right hm (ho.coprime_two_left.pow 2 4)
  have hu : IsUnit (4 : ZMod m) := (ZMod.isUnit_iff_coprime 4 _).mpr hc
  exact ⟨fun h => by rw [h, mul_zero], fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm)⟩

private theorem sum_range_blocks {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (q t : ℕ) :
    (∑ i ∈ range (q * t), f i) = ∑ j ∈ range t, ∑ i ∈ range q, f (j * q + i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, Nat.mul_comm q t]

def rangeMoment (R : Type*) [CommRing R] (q k : ℕ) : R :=
  ∑ i ∈ range q, (i : R) ^ k

theorem powerSum_eq_rangeMoment {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 0 < n) (hk : k ≠ 0) : powerSum R n k = rangeMoment R n k := by
  unfold powerSum rangeMoment
  rw [sum_range_eq_add_Ico _ hn]
  simp [hk]

/-- Decompose a scaled power sum into blocks and keep terms through
quadratic degree in the block shifts. -/
theorem scaled_rangeMoment_blocks {R : Type*} [CommRing R] (q t k : ℕ) (c : R)
    (hk : 2 ≤ k) (hq : c * (q : R) ^ 3 = 0) :
    c * rangeMoment R (q * t) k =
      c * ((t : R) * rangeMoment R q k) +
      c * ((k : R) * (q : R) * rangeMoment R t 1 * rangeMoment R q (k - 1)) +
      c * ((k.choose 2 : R) * (q : R) ^ 2 * rangeMoment R t 2 * rangeMoment R q (k - 2)) := by
  unfold rangeMoment
  rw [sum_range_blocks]
  have hterm (j i : ℕ) : c * (((j * q + i : ℕ) : R)) ^ k =
      c * (i : R) ^ k + c * ((k : R) * (q : R) * (j : R) * (i : R) ^ (k - 1)) +
        c * ((k.choose 2 : R) * (q : R) ^ 2 * (j : R) ^ 2 * (i : R) ^ (k - 2)) := by
    have hz : c * ((j : R) * (q : R)) ^ 3 = 0 := by
      rw [mul_pow, mul_left_comm, hq, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul]
    rw [mul_add_pow_truncated _ _ c (l := 3) (by omega) hz]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
    ring
  conv_lhs => simp only [mul_sum, hterm]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, pow_one, sum_const,
    card_range, nsmul_eq_mul]

private theorem block_indices {R : Type*} [CommRing R] (t : ℕ) :
    3 * (rangeMoment R t 1 + rangeMoment R t 2) = (t : R) ^ 3 - (t : R) := by
  induction t with
  | zero => simp [rangeMoment]
  | succ t ih =>
    simp only [rangeMoment, sum_range_succ, Nat.cast_succ, pow_one] at *
    linear_combination ih

private theorem scaled_odd_moment {R : Type*} [CommRing R] (q k : ℕ)
    (hqpos : 0 < q) (hk : 2 ≤ k) (ho : Odd k) (hq : (q : R) ^ 4 = 0) :
    2 * (q : R) ^ 2 * rangeMoment R q k =
      (k : R) * (q : R) ^ 3 * rangeMoment R q (k - 1) := by
  rw [← powerSum_eq_rangeMoment hqpos (by omega : k ≠ 0),
    ← powerSum_eq_rangeMoment hqpos (by omega : k - 1 ≠ 0)]
  have hs := sum_congr (s₁ := Ico 1 q) rfl
    (fun i _ => paired_linear_scaled (q : R) (i : R) (k := k) (by omega) ho hq)
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_reflected] at hs
  unfold powerSum
  linear_combination hs

private theorem scaled_constant_moment {R : Type*} [CommRing R] (q t k : ℕ)
    (hk : 2 ≤ k) (hq : (q : R) ^ 4 = 0) :
    (q : R) ^ 3 * rangeMoment R (q * t) k =
      (q : R) ^ 3 * (t : R) * rangeMoment R q k := by
  have hz (i : ℕ) : (q : R) ^ 3 * (q : R) ^ (i + 1) = 0 := by
    rw [← pow_add, show 3 + (i + 1) = 4 + i by omega, pow_add, hq, zero_mul]
  have hs := scaled_rangeMoment_blocks q t k ((q : R) ^ 3) hk (hz 2)
  have hz0 : (q : R) ^ 3 * (q : R) = 0 := by simpa using hz 0
  linear_combination hs + (k : R) * rangeMoment R t 1 * rangeMoment R q (k - 1) * hz0 +
    (k.choose 2 : R) * rangeMoment R t 2 * rangeMoment R q (k - 2) * hz 1

private theorem local_even_moment {R : Type*} [CommRing R] (q t k : ℕ)
    (hqpos : 0 < q) (hk : 5 ≤ k) (ho : Odd k) (hq : (q : R) ^ 4 = 0) :
    6 * (q : R) * rangeMoment R (q * t) (k - 1) =
      6 * (q : R) * (t : R) * rangeMoment R q (k - 1) +
        (↑(k - 1) : R) * (↑(k - 2) : R) * (q : R) ^ 3 *
          ((t : R) ^ 3 - t) * rangeMoment R q (k - 3) := by
  have hblock := scaled_rangeMoment_blocks q t (k - 1) (q : R) (by omega)
    (by simpa only [← pow_succ'] using hq)
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at hblock
  have hod : Odd (k - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hodd := scaled_odd_moment q (k - 2) hqpos (by omega) hod hq
  rw [show k - 2 - 1 = k - 3 by omega] at hodd
  have hi := block_indices (R := R) t
  have hc : 2 * ((k - 1).choose 2 : R) = (↑(k - 1) : R) * (↑(k - 2) : R) := by
    have hh := Nat.choose_succ_right_eq (k - 1) 1
    rw [Nat.choose_one_right, show k - 1 - 1 = k - 2 by omega, Nat.mul_comm _ (1 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  linear_combination 6 * hblock + 3 * (↑(k - 1) : R) * rangeMoment R t 1 * hodd +
    3 * (q : R) ^ 3 * rangeMoment R t 2 * rangeMoment R q (k - 3) * hc +
    (↑(k - 1) : R) * (↑(k - 2) : R) * (q : R) ^ 3 * rangeMoment R q (k - 3) * hi

/-- Local quartic pairing identity at q, with n = q t. The integer
factor 6 avoids division in the coefficient ring. -/
theorem local_quartic_pairing {R : Type*} [CommRing R] (q t k : ℕ)
    (hqpos : 0 < q) (htpos : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (hq : (q : R) ^ 4 = 0) :
    24 * rangeMoment R (q * t) k =
      6 * (t : R) ^ 2 * (q : R) *
        (2 * (k : R) * rangeMoment R q (k - 1) +
          (k.choose 3 : R) * ((t : R) ^ 2 - 2) * (q : R) ^ 2 * rangeMoment R q (k - 3)) := by
  have hn := Nat.mul_pos hqpos htpos
  have hp := quartic_pairing (R := R) (q * t) k (by omega) ho
    (by rw [Nat.cast_mul, mul_pow, hq, zero_mul])
  rw [powerSum_eq_rangeMoment hn (by omega : k ≠ 0),
    powerSum_eq_rangeMoment hn (by omega : k - 1 ≠ 0),
    powerSum_eq_rangeMoment hn (by omega : k - 3 ≠ 0), Nat.cast_mul] at hp
  have he := local_even_moment q t k hqpos hk ho hq
  have hd := scaled_constant_moment q t (k - 3) (by omega) hq
  have h2 : 2 * (k.choose 2 : R) = (k : R) * (↑(k - 1) : R) := by
    have hh := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right, Nat.mul_comm _ (1 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  have h3 : 3 * (k.choose 3 : R) = (k.choose 2 : R) * (↑(k - 2) : R) := by
    have hh := Nat.choose_succ_right_eq k 2
    rw [Nat.mul_comm _ (2 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  have hcoef : (k : R) * (↑(k - 1) : R) * (↑(k - 2) : R) = 6 * (k.choose 3 : R) := by
    linear_combination -(↑(k - 2) : R) * h2 - 2 * h3
  linear_combination 6 * hp + 2 * (k : R) * (t : R) * he -
    6 * (k.choose 3 : R) * (t : R) ^ 3 * hd +
    2 * (q : R) ^ 3 * (t : R) * ((t : R) ^ 3 - t) *
      rangeMoment R q (k - 3) * hcoef

def localEvenBracket (q t k : ℕ) : ℤ :=
  2 * (k : ℤ) * rangeMoment ℤ q (k - 1) +
    (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3)

/-- For a factor q of n coprime to both n/q and 6, test q^4-divisibility
using two moments of length q modulo q^3. -/
theorem local_quartic_dvd_iff (q t k : ℕ)
    (hqpos : 0 < q) (htpos : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (hc : Nat.Coprime 24 q) (htq : t.Coprime q) :
    q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) ↔
      (q : ℤ) ^ 3 ∣ localEvenBracket q t k := by
  let R := ZMod (q ^ 4)
  have hz : (q : R) ^ 4 = 0 := by
    change (q : ZMod (q ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hp := local_quartic_pairing (R := R) q t k hqpos htpos hk ho hz
  have hb : (↑(localEvenBracket q t k) : R) =
      2 * (k : R) * rangeMoment R q (k - 1) +
        (k.choose 3 : R) * ((t : R) ^ 2 - 2) * (q : R) ^ 2 * rangeMoment R q (k - 3) := by
    change Int.castRingHom R (localEvenBracket q t k) = _
    simp only [localEvenBracket, rangeMoment, map_add, map_mul, map_sub, map_pow, map_sum,
      map_natCast, map_ofNat]
  rw [← hb, mul_assoc (6 * (t : R) ^ 2)] at hp
  have hu : IsUnit (24 : R) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right 4)
  have h6 := Nat.Coprime.of_dvd_left (by decide : 6 ∣ 24) hc
  have hu6 : IsUnit (6 : R) := (ZMod.isUnit_iff_coprime _ _).mpr (h6.pow_right 4)
  have hut : IsUnit (t : R) := (ZMod.isUnit_iff_coprime _ _).mpr (htq.pow_right 4)
  have hs : (q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k)) ↔ rangeMoment R (q * t) k = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change powerSum R (q * t) k = 0 ↔ _
    rw [powerSum_eq_rangeMoment (Nat.mul_pos hqpos htpos) (by omega : k ≠ 0)]
  have heq : rangeMoment R (q * t) k = 0 ↔
      (q : R) * (↑(localEvenBracket q t k) : R) = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hp
      exact (hu6.mul (hut.pow _)).mul_left_cancel (hp.symm.trans (mul_zero _).symm)
    · intro h
      rw [h, mul_zero] at hp
      exact hu.mul_left_cancel (hp.trans (mul_zero _).symm)
  rw [hs, heq]
  change ((q : ℕ) : ZMod (q ^ 4)) * (↑(localEvenBracket q t k) : ZMod (q ^ 4)) = 0 ↔ _
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, pow_succ', mul_dvd_mul_iff_left (by positivity : (q : ℤ) ≠ 0)]

/-- A positive complete residue moment over a prime field vanishes
unless the exponent is divisible by the size of the unit group. -/
theorem rangeMoment_prime (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    rangeMoment (ZMod p) p k = if p - 1 ∣ k then -1 else 0 := by
  classical
  have he (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    have hv : (ZMod.finEquiv p i).val = i.val := by
      cases p with
      | zero => exact Fin.elim0 i
      | succ _ => rfl
    rw [← hv, ZMod.natCast_zmod_val]
  have hs : rangeMoment (ZMod p) p k = ∑ x : ZMod p, x ^ k := by
    unfold rangeMoment
    rw [← Fin.sum_univ_eq_sum_range (fun i => (i : ZMod p) ^ k)]
    have hh := (ZMod.finEquiv p).toEquiv.sum_comp (fun x : ZMod p => x ^ k)
    change (∑ i : Fin p, (ZMod.finEquiv p i) ^ k) = _ at hh
    simpa only [he] using hh
  rw [hs]
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map e = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! isUnit_iff_ne_zero
  rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk, add_zero,
    ← hmap, sum_map]
  simpa [e, ZMod.card] using FiniteField.sum_pow_units (ZMod p) k

private theorem map_rangeMoment {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n k : ℕ) : f (rangeMoment R n k) = rangeMoment S n k := by
  simp [rangeMoment, map_sum]

private theorem prime_dvd_rangeMoment (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0)
    (hdiv : ¬ p - 1 ∣ k) : (p : ℤ) ∣ rangeMoment ℤ p k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod p) (rangeMoment ℤ p k) = 0
  rw [map_rangeMoment, rangeMoment_prime p k hk, if_neg hdiv]

/-- One step in the lift from a complete residue block of length p^(a+1)
to one of length p^(a+2), without restricting the parity of the exponent. -/
theorem rangeMoment_primePow_step (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) :
    (p : ℤ) ^ (a + 2) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ (a + 2))
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq2 : (q : R) ^ 2 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ (a + 2))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hq3 : (q : R) ^ 3 = 0 := by rw [pow_succ _ 2, hq2, zero_mul]
  have hlin : (p : ℤ) ∣ rangeMoment ℤ p 1 :=
    prime_dvd_rangeMoment p 1 (by decide) (fun h => by
      have hh := Nat.le_of_dvd Nat.zero_lt_one h
      omega)
  obtain ⟨z, hz⟩ := hlin
  have hlinzero : (q : R) * rangeMoment R p 1 = 0 := by
    have hc := congrArg (Int.castRingHom R) hz
    simp only [map_rangeMoment, map_mul, map_natCast] at hc
    rw [hc, ← mul_assoc, ← Nat.cast_mul, hqprod]
    change (↑(p ^ (a + 2)) : ZMod (p ^ (a + 2))) * _ = 0
    rw [ZMod.natCast_self, zero_mul]
  have hstep := scaled_rangeMoment_blocks q p k (1 : R) hk (by simpa using hq3)
  simp only [one_mul, hq2, mul_zero, zero_mul, add_zero, hqprod] at hstep
  have hstep' : rangeMoment R (p ^ (a + 2)) k =
      (p : R) * rangeMoment R (p ^ (a + 1)) k := by
    change rangeMoment R (p ^ (a + 2)) k = (p : R) * rangeMoment R q k
    linear_combination hstep + (k : R) * rangeMoment R q (k - 1) * hlinzero
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep'

/-- A complete moment modulo a prime power is the prime moment times
the number of lifts, at the same precision as that prime power. -/
theorem rangeMoment_primePow_congr (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) :
    (p : ℤ) ^ (a + 1) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step p a k hp hk
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

/-- The nonexceptional moments vanish modulo the full prime power. -/
theorem primePow_dvd_rangeMoment (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) (hdiv : ¬ p - 1 ∣ k) :
    (p : ℤ) ^ (a + 1) ∣ rangeMoment ℤ (p ^ (a + 1)) k := by
  have hbase := prime_dvd_rangeMoment p k (by omega) hdiv
  have hmul := mul_dvd_mul_left ((p : ℤ) ^ a) hbase
  rw [← pow_succ] at hmul
  have hh := dvd_add (rangeMoment_primePow_congr p a k hp hk) hmul
  rwa [sub_add_cancel] at hh

/-- Away from the exceptional lower exponents, the local criterion
requires only the upper even moment, at precision q^3 for q = p^(a+1). -/
theorem local_quartic_dvd_iff_upper_moment (p a t k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (ht : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (h24 : Nat.Coprime 24 p) (htp : t.Coprime p)
    (hkp : (2 * k).Coprime p) (hexp : ¬ p - 1 ∣ k - 3) :
    let q := p ^ (a + 1)
    q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) ↔
      (q : ℤ) ^ 3 ∣ rangeMoment ℤ q (k - 1) := by
  let q := p ^ (a + 1)
  change q ^ 4 ∣ _ ↔ _
  have hq : 0 < q := pow_pos (by omega) _
  rw [local_quartic_dvd_iff q t k hq ht hk ho (h24.pow_right _) (htp.pow_right _)]
  have hd : (q : ℤ) ∣ rangeMoment ℤ q (k - 3) := by
    simpa only [q, Nat.cast_pow] using
      primePow_dvd_rangeMoment p a (k - 3) hp (by omega) hexp
  have hc : (q : ℤ) ^ 3 ∣
      (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3) := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨(k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * z, ?_⟩
    rw [hz]
    ring
  unfold localEvenBracket
  rw [Int.dvd_add_left hc]
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let R := ZMod (q ^ 3)
  change Int.castRingHom R (2 * (k : ℤ) * rangeMoment ℤ q (k - 1)) = 0 ↔
    Int.castRingHom R (rangeMoment ℤ q (k - 1)) = 0
  simp only [map_mul, map_natCast, map_ofNat, map_rangeMoment]
  have hu : IsUnit (↑(2 * k : ℕ) : R) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hkp.pow_right (a + 1)).pow_right 3)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩

/-- The linear pairing formula for a positive odd exponent, in any
coefficient ring where the square of the block length vanishes. -/
theorem odd_rangeMoment_linear {R : Type*} [CommRing R] (q k : ℕ)
    (hqpos : 0 < q) (hk : 3 ≤ k) (ho : Odd k) (hq : (q : R) ^ 2 = 0) :
    2 * rangeMoment R q k = (k : R) * (q : R) * rangeMoment R q (k - 1) := by
  obtain ⟨j, hj⟩ := ho
  have he : Even (k - 1) := ⟨j, by omega⟩
  have ho : Odd k := ⟨j, hj⟩
  have hterm (x : R) : x ^ k + ((q : R) - x) ^ k =
      (k : R) * (q : R) * x ^ (k - 1) := by
    rw [sub_eq_add_neg, ← one_mul (((q : R) + -x) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 2) (by omega) (by simpa)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
      ho.neg_pow, he.neg_pow]
    ring
  rw [← powerSum_eq_rangeMoment hqpos (by omega : k ≠ 0),
    ← powerSum_eq_rangeMoment hqpos (by omega : k - 1 ≠ 0)]
  have hs := sum_congr (s₁ := Ico 1 q) rfl (fun i _ => hterm (i : R))
  simp only [sum_add_distrib, ← mul_sum, sum_reflected] at hs
  unfold powerSum
  linear_combination hs

/-- A nonexceptional lower even moment forces one additional factor
of the block length in the odd moment. -/
theorem square_dvd_odd_rangeMoment (q k : ℕ) (hq : 0 < q)
    (hqodd : Odd q) (hk : 3 ≤ k) (hodd : Odd k)
    (he : (q : ℤ) ∣ rangeMoment ℤ q (k - 1)) :
    (q : ℤ) ^ 2 ∣ rangeMoment ℤ q k := by
  let R := ZMod (q ^ 2)
  have hz : (q : R) ^ 2 = 0 := by
    change (q : ZMod (q ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  obtain ⟨z, hz'⟩ := he
  have heq := congrArg (Int.castRingHom R) hz'
  simp only [map_rangeMoment, map_mul, map_natCast] at heq
  have hpair := odd_rangeMoment_linear (R := R) q k hq hk hodd hz
  have hmul : 2 * rangeMoment R q k = 0 := by
    rw [hpair, heq]
    linear_combination (k : R) * (z : R) * hz
  have hu : IsUnit (2 : R) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (hqodd.coprime_two_left.pow_right 2)
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ q k) = 0
  rw [map_rangeMoment]
  exact hu.mul_left_cancel (hmul.trans (mul_zero _).symm)

private theorem rangeMoment_blocks_cubic {R : Type*} [CommRing R] (q t k : ℕ)
    (hk : 3 ≤ k) (hq : (q : R) ^ 4 = 0) :
    rangeMoment R (q * t) k =
      (t : R) * rangeMoment R q k +
      (k : R) * (q : R) * rangeMoment R t 1 * rangeMoment R q (k - 1) +
      (k.choose 2 : R) * (q : R) ^ 2 * rangeMoment R t 2 * rangeMoment R q (k - 2) +
      (k.choose 3 : R) * (q : R) ^ 3 * rangeMoment R t 3 * rangeMoment R q (k - 3) := by
  unfold rangeMoment
  rw [sum_range_blocks]
  have hterm (j i : ℕ) : (((j * q + i : ℕ) : R)) ^ k =
      (i : R) ^ k + (k : R) * (q : R) * (j : R) * (i : R) ^ (k - 1) +
        (k.choose 2 : R) * (q : R) ^ 2 * (j : R) ^ 2 * (i : R) ^ (k - 2) +
        (k.choose 3 : R) * (q : R) ^ 3 * (j : R) ^ 3 * (i : R) ^ (k - 3) := by
    have hz : ((j : R) * (q : R)) ^ 4 = 0 := by rw [mul_pow, hq, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul, ← one_mul (((j : R) * (q : R) + (i : R)) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 4) (by omega) (by simpa)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
    ring
  simp only [hterm, sum_add_distrib, ← mul_sum, ← sum_mul, pow_one, sum_const,
    card_range, nsmul_eq_mul]

/-- The nonexceptional lower moment makes the lift of an even moment
accurate to two extra p-adic digits. -/
theorem rangeMoment_primePow_step_sharp (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + 4) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ (a + 4))
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq : 0 < q := pow_pos (by omega) _
  have hqodd : Odd q := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hq4 : (q : R) ^ 4 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ (a + 4))) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hlower : (q : ℤ) ∣ rangeMoment ℤ q (k - 2) := by
    simpa only [q, Nat.cast_pow] using
      primePow_dvd_rangeMoment p a (k - 2) (by omega) (by omega) hexp
  have hodd : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hmid : (q : ℤ) ^ 2 ∣ rangeMoment ℤ q (k - 1) :=
    square_dvd_odd_rangeMoment q (k - 1) hq hqodd (by omega) hodd
      (by rwa [show k - 1 - 1 = k - 2 by omega])
  have hind (i : ℕ) (hi : 0 < i) (hi' : i ≤ 3) : (p : ℤ) ∣ rangeMoment ℤ p i :=
    prime_dvd_rangeMoment p i hi.ne' (fun h => by
      have hh := Nat.le_of_dvd hi h
      omega)
  have hn : (↑(p ^ (a + 4)) : ℤ) ∣ (p : ℤ) * (q : ℤ) ^ 3 := by
    simp only [q, Nat.cast_pow, ← pow_mul, ← pow_succ']
    exact pow_dvd_pow (p : ℤ) (by omega)
  have vanish (x : ℤ) (hx : (p : ℤ) * (q : ℤ) ^ 3 ∣ x) : Int.castRingHom R x = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hn.trans hx)
  have h1 := vanish ((k : ℤ) * (q : ℤ) * rangeMoment ℤ p 1 * rangeMoment ℤ q (k - 1)) (by
    obtain ⟨u, hu⟩ := hind 1 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hmid
    refine ⟨(k : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h2 := vanish ((k.choose 2 : ℤ) * (q : ℤ) ^ 2 *
      rangeMoment ℤ p 2 * rangeMoment ℤ q (k - 2)) (by
    obtain ⟨u, hu⟩ := hind 2 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hlower
    refine ⟨(k.choose 2 : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h3 := vanish ((k.choose 3 : ℤ) * (q : ℤ) ^ 3 *
      rangeMoment ℤ p 3 * rangeMoment ℤ q (k - 3)) (by
    obtain ⟨u, hu⟩ := hind 3 (by decide) (by decide)
    refine ⟨(k.choose 3 : ℤ) * u * rangeMoment ℤ q (k - 3), ?_⟩
    rw [hu]
    ring)
  simp only [map_mul, map_pow, map_natCast, map_rangeMoment] at h1 h2 h3
  have hstep := rangeMoment_blocks_cubic q p k (by omega) hq4
  rw [h1, h2, h3, add_zero, add_zero, add_zero, hqprod] at hstep
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep

theorem rangeMoment_primePow_congr_sharp (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + 3) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step_sharp p a k hp hk he hexp
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

/-- At every prime-power factor in the nonexceptional case, quartic
divisibility forces the prime moment itself to vanish modulo p^3. -/
theorem prime_cube_dvd_of_local_quartic (p a t k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (ht : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (h24 : Nat.Coprime 24 p) (htp : t.Coprime p)
    (hkp : (2 * k).Coprime p) (hexp : ¬ p - 1 ∣ k - 3)
    (hd : (p ^ (a + 1)) ^ 4 ∣ (∑ i ∈ Ico 1 (p ^ (a + 1) * t), i ^ k)) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (k - 1) := by
  have hlocal := (local_quartic_dvd_iff_upper_moment p a t k (by omega) ht hk ho
    h24 htp hkp hexp).mp hd
  rw [Nat.cast_pow, ← pow_mul] at hlocal
  have hprec : (p : ℤ) ^ (a + 3) ∣ rangeMoment ℤ (p ^ (a + 1)) (k - 1) :=
    (pow_dvd_pow (p : ℤ) (by omega : a + 3 ≤ (a + 1) * 3)).trans hlocal
  have he : Even (k - 1) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, by omega⟩
  have hsharp := rangeMoment_primePow_congr_sharp p a (k - 1) hp (by omega) he
    (by rwa [show k - 1 - 2 = k - 3 by omega])
  have hmul := dvd_sub hprec hsharp
  rw [sub_sub_cancel, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hmul
  exact hmul

private theorem quartic_coprime_coefficients (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n) :
    Nat.Coprime 24 p ∧ (2 * (n - 2)).Coprime p := by
  have hprime : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h24 : Nat.Coprime 24 p := (hprime.coprime_iff_not_dvd.mpr (by
    intro h
    change p ∣ 2 ^ 3 * 3 at h
    rcases hprime.dvd_mul.mp h with h | h
    · exact hp2 (hprime.dvd_of_dvd_pow h)
    · exact hp3 h)).symm
  have hkp : (2 * (n - 2)).Coprime p := (hprime.coprime_iff_not_dvd.mpr (by
    intro h
    rcases hprime.dvd_mul.mp h with h | h
    · exact hp2 h
    · apply hp2
      have hh := Nat.dvd_sub hpn h
      rwa [show n - (n - 2) = 2 by omega] at hh)).symm
  exact ⟨h24, hkp⟩

/-- A284760's original vanishing premise implies the prime-cube test
at each exact prime-power factor with a nonexceptional lower exponent. -/
private theorem prime_cube_dvd_of_quartic_zero_of_nonexceptional (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hexp : ¬ p - 1 ∣ n - 5)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpq : p ∣ q := by simp [q, pow_succ]
  have hpn : p ∣ n := hpq.trans hqn
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp hpn
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ (n - 2)) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hres := prime_cube_dvd_of_local_quartic p a t (n - 2) hp ht (by omega)
    hodd h24 htp hkp (by rwa [show n - 2 - 3 = n - 5 by omega]) hlocal
  rwa [show n - 2 - 1 = n - 3 by omega] at hres

private theorem dvd_odd_rangeMoment (q k : ℕ) (hq : 0 < q)
    (hqodd : Odd q) (hk : 3 ≤ k) (ho : Odd k) :
    (q : ℤ) ∣ rangeMoment ℤ q k := by
  have hp := odd_rangeMoment_linear (R := ZMod q) q k hq hk ho (by simp)
  have hzero : (2 : ZMod q) * rangeMoment (ZMod q) q k = 0 := by
    simpa [ZMod.natCast_self] using hp
  have hu : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr hqodd.coprime_two_left
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod q) (rangeMoment ℤ q k) = 0
  rw [map_rangeMoment]
  exact hu.mul_left_cancel (hzero.trans (mul_zero _).symm)

/-- In an even moment, one extra digit survives a prime-power lift,
including at the exceptional lower exponents. -/
theorem rangeMoment_primePow_step_two_digits (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    (p : ℤ) ^ (a + 3) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ (a + 3))
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq : 0 < q := pow_pos (by omega) _
  have hqodd : Odd q := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hq3 : (q : R) ^ 3 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ (a + 3))) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have ho : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hmid := dvd_odd_rangeMoment q (k - 1) hq hqodd (by omega) ho
  have hind (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2) : (p : ℤ) ∣ rangeMoment ℤ p i :=
    prime_dvd_rangeMoment p i hi.ne' (fun h => by
      have hh := Nat.le_of_dvd hi h
      omega)
  have hn : (↑(p ^ (a + 3)) : ℤ) ∣ (p : ℤ) * (q : ℤ) ^ 2 := by
    simp only [q, Nat.cast_pow, ← pow_mul, ← pow_succ']
    exact pow_dvd_pow (p : ℤ) (by omega)
  have vanish (x : ℤ) (hx : (p : ℤ) * (q : ℤ) ^ 2 ∣ x) : Int.castRingHom R x = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hn.trans hx)
  have h1 := vanish ((k : ℤ) * (q : ℤ) * rangeMoment ℤ p 1 * rangeMoment ℤ q (k - 1)) (by
    obtain ⟨u, hu⟩ := hind 1 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hmid
    refine ⟨(k : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h2 := vanish ((k.choose 2 : ℤ) * (q : ℤ) ^ 2 *
      rangeMoment ℤ p 2 * rangeMoment ℤ q (k - 2)) (by
    obtain ⟨u, hu⟩ := hind 2 (by decide) (by decide)
    refine ⟨(k.choose 2 : ℤ) * u * rangeMoment ℤ q (k - 2), ?_⟩
    rw [hu]
    ring)
  simp only [map_mul, map_pow, map_natCast, map_rangeMoment] at h1 h2
  have hstep := scaled_rangeMoment_blocks q p k (1 : R) (by omega) (by simpa using hq3)
  simp only [one_mul, h1, h2, add_zero, hqprod] at hstep
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep

theorem rangeMoment_primePow_congr_two_digits (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    (p : ℤ) ^ (a + 2) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step_two_digits p a k hp hk he
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

private theorem int_dvd_mul_of_coprime_iff (m c : ℕ) (x : ℤ)
    (hc : c.Coprime m) : (m : ℤ) ∣ (c : ℤ) * x ↔ (m : ℤ) ∣ x := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩

/-- The weaker prime-square obstruction applies to every exact
prime-power factor p ≥ 5, with no restriction on the lower exponent. -/
theorem prime_square_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (n - 3) := by
  let q := p ^ (a + 1)
  let k := n - 2
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpq : p ∣ q := by simp [q, pow_succ]
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp (hpq.trans hqn)
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hodd : Odd k := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by dsimp [k]; omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hbr := (local_quartic_dvd_iff q t k (pow_pos (by omega) _) ht hk hodd
    (h24.pow_right _) (htp.pow_right _)).mp hlocal
  have hprec : (p : ℤ) ^ (a + 2) ∣ localEvenBracket q t k :=
    (show (p : ℤ) ^ (a + 2) ∣ (q : ℤ) ^ 3 by
      simp only [q, Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)).trans hbr
  have hcorr : (p : ℤ) ^ (a + 2) ∣
      (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3) := by
    have hh : (p : ℤ) ^ (a + 2) ∣ (q : ℤ) ^ 2 := by
      simp only [q, Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
  unfold localEvenBracket at hprec
  rw [Int.dvd_add_left hcorr] at hprec
  have hvanish : (p : ℤ) ^ (a + 2) ∣ rangeMoment ℤ q (k - 1) := by
    rw [← Nat.cast_pow]
    refine (int_dvd_mul_of_coprime_iff _ (2 * k) _ (hkp.pow_right _)).mp ?_
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hprec
  have he : Even (k - 1) := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  have hlift := rangeMoment_primePow_congr_two_digits p a (k - 1) hp (by omega) he
  have hmul := dvd_sub hvanish hlift
  rw [sub_sub_cancel, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hmul
  rwa [show k - 1 = n - 3 by dsimp [k]; omega] at hmul

private theorem sum_doubling_mod {R : Type*} [AddCommMonoid R]
    (p : ℕ) (hp : 0 < p) (ho : Odd p) (f : ℕ → R) :
    (∑ i ∈ range p, f (2 * i % p)) = ∑ i ∈ range p, f i := by
  apply sum_bij (fun i _ => 2 * i % p)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro i hi j hj hh
    have hc : p.Coprime 2 := ho.coprime_two_right
    have hm : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime hc hh
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using hm
  · intro j hj
    have hjp := mem_range.mp hj
    by_cases hje : j % 2 = 0
    · have h : 2 * (j / 2) = j := by omega
      refine ⟨j / 2, mem_range.mpr (by omega), ?_⟩
      rw [h, Nat.mod_eq_of_lt hjp]
    · obtain ⟨s, hs⟩ := ho
      have h : 2 * ((j + p) / 2) = j + p := by omega
      refine ⟨(j + p) / 2, mem_range.mpr (by omega), ?_⟩
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hjp]
  · intro i _
    rfl

private def carryMoment (R : Type*) [CommRing R] (p k : ℕ) : R :=
  ∑ i ∈ range p, (↑(2 * i / p) : R) * (i : R) ^ k

private theorem doubling_moment {R : Type*} [CommRing R] (p k : ℕ)
    (hp : 0 < p) (ho : Odd p) (hk : k ≠ 0) (hz : (p : R) ^ 2 = 0) :
    rangeMoment R p k = (2 : R) ^ k * rangeMoment R p k -
      (k : R) * (p : R) * (2 : R) ^ (k - 1) * carryMoment R p (k - 1) := by
  have hterm (i : ℕ) : (↑(2 * i % p) : R) ^ k =
      (2 : R) ^ k * (i : R) ^ k -
      ((k : R) * (p : R) * (2 : R) ^ (k - 1)) * ((↑(2 * i / p) : R) * (i : R) ^ (k - 1)) := by
    have hi : (↑(2 * i % p) : R) = 2 * (i : R) + -(p : R) * (↑(2 * i / p) : R) := by
      have hh := congrArg (fun x : ℕ => (x : R)) (Nat.mod_add_div (2 * i) p)
      push_cast at hh
      linear_combination hh
    have hc : (-(p : R) * (↑(2 * i / p) : R)) ^ 2 = 0 := by
      rw [mul_pow, neg_sq, hz, zero_mul]
    rw [hi, add_comm, ← one_mul ((-(p : R) * (↑(2 * i / p) : R) + 2 * (i : R)) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 2) (by omega) (by simpa only [one_mul] using hc)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add, mul_pow]
    ring
  unfold rangeMoment carryMoment
  conv_lhs => rw [← sum_doubling_mod p hp ho (fun i => (i : R) ^ k)]
  simp only [hterm, sum_sub_distrib, ← mul_sum]

private theorem map_carryMoment {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p k : ℕ) : f (carryMoment R p k) = carryMoment S p k := by
  simp [carryMoment, map_sum]

private theorem carryMoment_exponent_two (p j : ℕ) [Fact p.Prime] :
    carryMoment (ZMod p) p (1 + j * (p - 1)) = carryMoment (ZMod p) p 1 := by
  unfold carryMoment
  apply sum_congr rfl
  intro i hi
  by_cases hz : i = 0
  · subst i
    simp
  · have hin : (i : ZMod p) ≠ 0 := by
      intro hh
      exact hz (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hh) (mem_range.mp hi))
    rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hin, one_pow, mul_one]

private theorem sum_squares_polynomial (p : ℕ) :
    6 * rangeMoment ℤ p 2 = (p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) := by
  induction p with
  | zero => simp [rangeMoment]
  | succ p ih =>
    simp only [rangeMoment, sum_range_succ, Nat.cast_succ] at *
    linear_combination ih

private theorem prime_square_not_dvd_second_moment (p : ℕ) [Fact p.Prime] :
    ¬ (p : ℤ) ^ 2 ∣ rangeMoment ℤ p 2 := by
  intro h
  have hh := dvd_mul_of_dvd_right h (6 : ℤ)
  rw [sum_squares_polynomial, pow_succ' _ 1, pow_one,
    mul_assoc (p : ℤ), mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0)] at hh
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  change Int.castRingHom (ZMod p) _ = 0 at he
  simp only [map_mul, map_sub, map_natCast, map_one, map_ofNat, ZMod.natCast_self,
    mul_zero, zero_sub, neg_mul_neg, one_mul] at he
  exact one_ne_zero he

private theorem prime_dvd_carry_of_square_dvd_moment (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : k ≠ 0) (hkp : ¬ p ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ℤ) ∣ carryMoment ℤ p (k - 1) := by
  let R := ZMod (p ^ 2)
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp0 : (p : ℤ) ≠ 0 := by positivity
  have hz : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hs : rangeMoment R p k = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (rangeMoment ℤ p k) (p ^ 2)).mpr
      (by simpa only [Nat.cast_pow] using hd)
    change Int.castRingHom R (rangeMoment ℤ p k) = 0 at hh
    rwa [map_rangeMoment] at hh
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hunit2 : IsUnit (2 : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hp2
  have hunitk : IsUnit (k : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hkp
  have hpair := doubling_moment p k (by omega) ho hk hz
  rw [hs, mul_zero, zero_sub] at hpair
  have hmul : (k : R) * (2 : R) ^ (k - 1) * ((p : R) * carryMoment R p (k - 1)) = 0 := by
    linear_combination hpair
  have hc := (hunitk.mul (hunit2.pow _)).mul_left_cancel (hmul.trans (mul_zero _).symm)
  have hcast : Int.castRingHom R ((p : ℤ) * carryMoment ℤ p (k - 1)) = 0 := by
    simpa only [map_mul, map_natCast, map_carryMoment] using hc
  have hprod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hcast
  rwa [Nat.cast_pow, pow_succ' _ 1, pow_one, mul_dvd_mul_iff_left hp0] at hprod

/-- An exponent reducing to two modulo p−1 and coprime to p
cannot give a complete residue moment divisible by p². -/
theorem prime_square_not_dvd_moment_exponent_two (p j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hkp : ¬ p ∣ 2 + j * (p - 1)) :
    ¬ (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (2 + j * (p - 1)) := by
  intro hd
  have hc := prime_dvd_carry_of_square_dvd_moment p (2 + j * (p - 1)) hp (by omega) hkp hd
  rw [show 2 + j * (p - 1) - 1 = 1 + j * (p - 1) by omega] at hc
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
  change Int.castRingHom (ZMod p) (carryMoment ℤ p (1 + j * (p - 1))) = 0 at hcast
  rw [map_carryMoment, carryMoment_exponent_two p j, ← map_carryMoment (Int.castRingHom (ZMod p))]
    at hcast
  have hc1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  let R := ZMod (p ^ 2)
  have hz : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨z, hz'⟩ := hc1
  have hcz := congrArg (Int.castRingHom R) hz'
  simp only [map_carryMoment, map_mul, map_natCast] at hcz
  have hcarry : (p : R) * carryMoment R p 1 = 0 := by
    rw [hcz]
    linear_combination (z : R) * hz
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpair := doubling_moment p 2 (by omega) ho (by decide) hz
  have hs : (3 : R) * rangeMoment R p 2 = 0 := by
    linear_combination -hpair + 4 * hcarry
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hu : IsUnit (3 : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hp3
  have hzero := hu.mul_left_cancel (hs.trans (mul_zero _).symm)
  apply prime_square_not_dvd_second_moment p
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ p 2) = 0
  rwa [map_rangeMoment]

/-- Quartic vanishing for the original exponent n−2 forces a complete
prime moment to vanish modulo p³ at every exact factor with p ≥ 5. -/
theorem prime_cube_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  refine prime_cube_dvd_of_quartic_zero_of_nonexceptional n p a t hn ho hp ht hfactor htp ?_ hd
  rintro ⟨j, hj⟩
  have he : n - 3 = 2 + j * (p - 1) := by
    rw [Nat.mul_comm j]
    omega
  have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
  have hpe : ¬ p ∣ 2 + j * (p - 1) := by
    rw [← he]
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - (n - 3) = 3 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have hs := prime_square_dvd_of_quartic_zero n p a t hn ho hp ht hfactor htp hd
  rw [he] at hs
  exact prime_square_not_dvd_moment_exponent_two p j hp hpe hs

private theorem primePow_not_dvd_exceptional_moment (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) (hdiv : p - 1 ∣ k) :
    ¬ (p : ℤ) ^ (a + 1) ∣ rangeMoment ℤ (p ^ (a + 1)) k := by
  intro hh
  have hs := dvd_sub hh (rangeMoment_primePow_congr p a k hp hk)
  rw [sub_sub_cancel, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hs
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
  change Int.castRingHom (ZMod p) (rangeMoment ℤ p k) = 0 at hz
  rw [map_rangeMoment, rangeMoment_prime p k (by omega), if_pos hdiv, neg_eq_zero] at hz
  exact one_ne_zero hz

/-- A positive odd power sum with exceptional even exponent at one
prime divisor fails divisibility already at the square of that factor. -/
theorem not_local_square_dvd_of_exceptional (p a t k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (ht : 0 < t) (hk : 3 ≤ k) (ho : Odd k)
    (htp : t.Coprime p) (hkp : k.Coprime p) (he : p - 1 ∣ k - 1) :
    ¬ (p ^ (a + 1)) ^ 2 ∣ ∑ i ∈ Ico 1 (p ^ (a + 1) * t), i ^ k := by
  intro hd
  let q := p ^ (a + 1)
  let R := ZMod (q ^ 2)
  have hq : 0 < q := pow_pos (by omega) _
  have hn := Nat.mul_pos hq ht
  have hzero : (q : R) ^ 2 = 0 := by
    change (q : ZMod (q ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnzero : (↑(q * t) : R) ^ 2 = 0 := by rw [Nat.cast_mul, mul_pow, hzero, zero_mul]
  have hs := (ZMod.natCast_eq_zero_iff _ (q ^ 2)).mpr hd
  push_cast at hs
  change powerSum R (q * t) k = 0 at hs
  rw [powerSum_eq_rangeMoment hn (by omega : k ≠ 0)] at hs
  have hpair := odd_rangeMoment_linear (q * t) k hn hk ho hnzero
  rw [hs, mul_zero, Nat.cast_mul] at hpair
  have hu₁ : IsUnit (k : R) := (ZMod.isUnit_iff_coprime _ _).mpr ((hkp.pow_right _).pow_right _)
  have hu₂ : IsUnit (t : R) := (ZMod.isUnit_iff_coprime _ _).mpr ((htp.pow_right _).pow_right _)
  have hscaled : (q : R) * rangeMoment R (q * t) (k - 1) = 0 := by
    have hh : ((k : R) * (t : R)) * ((q : R) * rangeMoment R (q * t) (k - 1)) = 0 := by
      linear_combination -hpair
    exact (hu₁.mul hu₂).mul_left_cancel (hh.trans (mul_zero _).symm)
  have hblock := scaled_rangeMoment_blocks q t (k - 1) (q : R) (by omega)
    (by rw [← pow_succ', pow_succ _ 3, pow_succ _ 2, hzero, zero_mul, zero_mul])
  have hblock' : (q : R) * rangeMoment R (q * t) (k - 1) =
      (t : R) * ((q : R) * rangeMoment R q (k - 1)) := by
    linear_combination hblock +
      (↑(k - 1) : R) * rangeMoment R t 1 * rangeMoment R q (k - 1 - 1) * hzero +
      (↑((k - 1).choose 2) : R) * (q : R) * rangeMoment R t 2 *
        rangeMoment R q (k - 1 - 2) * hzero
  have hz := hu₂.mul_left_cancel ((hblock'.symm.trans hscaled).trans (mul_zero _).symm)
  have hc : Int.castRingHom R ((q : ℤ) * rangeMoment ℤ q (k - 1)) = 0 := by
    simpa only [map_mul, map_natCast, map_rangeMoment] using hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp hc
  rw [Nat.cast_pow, pow_succ' _ 1, pow_one, mul_dvd_mul_iff_left (by positivity : (q : ℤ) ≠ 0)] at hdiv
  exact primePow_not_dvd_exceptional_moment p a (k - 1) hp (by omega) he hdiv

private theorem exact_prime_factor_exists (n p : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) (hpn : p ∣ n) :
    ∃ a t : ℕ, n = p ^ (a + 1) * t ∧ 0 < t ∧ t.Coprime p := by
  let hprime : p.Prime := Fact.out
  have ha := hprime.factorization_pos_of_dvd hn hpn
  refine ⟨n.factorization p - 1, ordCompl[p] n, ?_,
    Nat.ordCompl_pos p hn, (Nat.coprime_ordCompl hprime hn).symm⟩
  rw [show n.factorization p - 1 + 1 = n.factorization p by omega]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

/-- At each prime divisor, the class n−3 = 0 modulo p−1 obstructs
quartic vanishing. In particular every odd multiple of 3 is excluded. -/
theorem not_quartic_zero_of_exceptional_prime (n p : ℕ) [Fact p.Prime]
    (hn : 5 ≤ n) (ho : Odd n) (hp : 3 ≤ p) (hpn : p ∣ n)
    (he : p - 1 ∣ n - 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p (by omega) hpn
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hd' : q ^ 2 ∣ ∑ i ∈ Ico 1 (q * t), i ^ (n - 2) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd_of_le hqn (by decide : 2 ≤ 4)).trans hd
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hkp : (n - 2).Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
    intro hh
    have hh' := Nat.dvd_sub hpn hh
    rw [show n - (n - 2) = 2 by omega] at hh'
    have := Nat.le_of_dvd (by decide : 0 < 2) hh'
    omega)).symm
  exact not_local_square_dvd_of_exceptional p a t (n - 2) hp ht (by omega) hodd htp hkp
    (by rwa [show n - 2 - 1 = n - 3 by omega]) hd'

/-- The arithmetic obstruction at 3, including the small endpoint n = 3. -/
theorem three_not_dvd_of_quartic_zero (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : ¬ 3 ∣ n := by
  intro h3
  by_cases hn' : 5 ≤ n
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have he : 3 - 1 ∣ n - 3 := by
      obtain ⟨j, hj⟩ := ho
      exact ⟨j - 1, by omega⟩
    exact not_quartic_zero_of_exceptional_prime n 3 hn' ho (by decide) h3 he hd
  · have hsmall : n = 3 := by
      obtain ⟨j, hj⟩ := ho
      omega
    subst n
    exact (by decide : ¬ 3 ^ 4 ∣ ∑ i ∈ Ico 1 3, i ^ (3 - 2)) hd

/-- Every prime divisor of an odd quartic zero is at least five and
its complete residue moment vanishes modulo its cube. -/
theorem prime_obstructions_of_quartic_zero (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ¬ 3 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  refine ⟨three_not_dvd_of_quartic_zero n hn ho hd, ?_⟩
  have hn' : 7 ≤ n := by
    by_contra! h
    obtain ⟨j, hj⟩ := ho
    have hsmall : n = 3 ∨ n = 5 := by omega
    rcases hsmall with rfl | rfl
    · exact three_not_dvd_of_quartic_zero 3 (by decide) (by decide) hd (dvd_refl 3)
    · exact (by decide : ¬ 5 ^ 4 ∣ ∑ i ∈ Ico 1 5, i ^ (5 - 2)) hd
  intro p hprime hpn
  have hp : 5 ≤ p := by
    have h2 := hprime.two_le
    by_contra! h
    have hsmall : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hsmall with rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := ho
      omega
    · exact three_not_dvd_of_quartic_zero n hn ho hd hpn
    · exact (by decide : ¬ Nat.Prime 4) hprime
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p (by omega) hpn
  exact ⟨hp, prime_cube_dvd_of_quartic_zero n p a t hn' ho hp ht hfactor htp hd⟩

/-- The upper even moment must vanish modulo the cube of each
exact prime-power factor. -/
theorem primePower_cube_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) (n - 3) := by
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpn : p ∣ n := (show p ∣ q by simp [q, pow_succ]).trans hqn
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp hpn
  have hexp : ¬ p - 1 ∣ n - 5 := by
    rintro ⟨j, hj⟩
    have he : n - 3 = 2 + j * (p - 1) := by rw [Nat.mul_comm j]; omega
    have hpe : ¬ p ∣ 2 + j * (p - 1) := by
      rw [← he]
      intro h
      have hh := Nat.dvd_sub hpn h
      rw [show n - (n - 3) = 3 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
    have hs := prime_square_dvd_of_quartic_zero n p a t hn ho hp ht hfactor htp hd
    rw [he] at hs
    exact prime_square_not_dvd_moment_exponent_two p j hp hpe hs
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ (n - 2)) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hres := (local_quartic_dvd_iff_upper_moment p a t (n - 2) (by omega) ht (by omega)
    hodd h24 htp hkp (by rwa [show n - 2 - 3 = n - 5 by omega])).mp hlocal
  rwa [show n - 2 - 1 = n - 3 by omega, Nat.cast_pow] at hres

end OMA.A284760

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1_H1_R1.H1 := by
  intro n hn ho hd
  obtain ⟨h3, hp⟩ := OMA.A284760.prime_obstructions_of_quartic_zero n (by omega) ho hd
  refine ⟨h3, hp, ?_⟩
  intro p a t hprime hfactor ht htp
  have : Fact p.Prime := ⟨hprime⟩
  have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
  exact OMA.A284760.primePower_cube_dvd_of_quartic_zero n p a t hn ho
    (hp p hprime hpn).1 ht hfactor htp hd
