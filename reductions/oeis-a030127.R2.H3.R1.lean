import OMAReductions.R_oeis_a030127_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset

namespace SomosChecks

private def numerator (n i : ℕ) {R : Type*} [Semiring R] (read : ℕ → R) : R :=
  ∑ j ∈ Finset.Icc 1 (n / 2), read (i - j) * read (i - n + j)

private theorem first_terms {n q : ℕ} (hn : 8 ≤ n) {u : ℕ → ZMod q}
    (initial : ∀ i < n, u i = 1)
    (recurrence : ∀ i, n ≤ i → i < 2 * n → u i = numerator n i u) :
    u n = (n / 2 : ℕ) ∧ u (n + 1) = ((2 * (n / 2) - 1 : ℕ) : ZMod q) := by
  let m := n / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn0 : u n = (m : ℕ) := by
    rw [recurrence n le_rfl (by omega), numerator]
    calc
      _ = ∑ _j ∈ Finset.Icc 1 m, (1 : ZMod q) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
        rw [initial (n - j) (by omega), initial (n - n + j) (by omega), mul_one]
      _ = m := by simp [Nat.card_Icc]
  refine ⟨hn0, ?_⟩
  rw [recurrence (n + 1) (by omega) (by omega), numerator]
  change (∑ j ∈ Finset.Icc 1 m, u (n + 1 - j) * u (n + 1 - n + j)) =
    ((2 * m - 1 : ℕ) : ZMod q)
  have hone : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  rw [← Finset.sum_erase_add _ _ hone]
  have hsum : (∑ j ∈ (Finset.Icc 1 m).erase 1, u (n + 1 - j) * u (n + 1 - n + j)) =
      ((m - 1 : ℕ) : ZMod q) := by
    calc
      _ = ∑ _j ∈ (Finset.Icc 1 m).erase 1, (1 : ZMod q) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
        rw [initial (n + 1 - j) (by omega), initial (n + 1 - n + j) (by omega), mul_one]
      _ = _ := by simp
  rw [hsum, show n + 1 - 1 = n by omega, hn0, initial (n + 1 - n + 1) (by omega), mul_one]
  rw [← Nat.cast_add]
  congr 1
  omega

private theorem modular_sequence {n q : ℕ} (hn : 8 ≤ n) {S : ℕ → ℚ}
    (init : ∀ i < n, S i = 1)
    (rec : ∀ i, n ≤ i → S i = numerator n i S / S (i - n))
    (hz : ∀ i ≤ 2 * n + 1, ∃ z : ℤ, S i = z)
    (positive : ∀ i, 0 < S i) :
    ∃ u : ℕ → ZMod q, (∀ i < n, u i = 1) ∧
      ∀ i, n ≤ i → i ≤ 2 * n + 1 → u i * u (i - n) = numerator n i u := by
  classical
  let z (i : ℕ) : ℤ := if hi : i ≤ 2 * n + 1 then (hz i hi).choose else 0
  have hz' (i : ℕ) (hi : i ≤ 2 * n + 1) : S i = (z i : ℚ) := by
    simpa only [z, dif_pos hi] using (hz i hi).choose_spec
  refine ⟨fun i => (z i : ZMod q), ?_, ?_⟩
  · intro i hi
    have hz1 : z i = 1 := by
      exact_mod_cast (hz' i (by omega)).symm.trans (init i hi)
    simp [hz1]
  · intro i hi ht
    have hcross := (eq_div_iff (positive (i - n)).ne').mp (rec i hi)
    have heq : z i * z (i - n) = numerator n i z := by
      apply Int.cast_injective (α := ℚ)
      simp only [numerator, Int.cast_mul, Int.cast_sum]
      rw [← hz' i ht, ← hz' (i - n) (by omega), hcross]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
      rw [← hz' (i - j) (by omega), ← hz' (i - n + j) (by omega)]
    have hm := congrArg (Int.castRingHom (ZMod q)) heq
    simpa only [numerator, map_mul, map_sum, Int.coe_castRingHom] using hm

private def readCertificate (n : ℕ) (data : Array ℕ) (i : ℕ) : ℕ :=
  if i < n then 1 else if i < 2 * n then data[i - n]?.getD 0 else 0

private def checksBlock (n q : ℕ) (data : Array ℕ) : Bool :=
  let read := readCertificate n data
  (List.range n).all (fun t => decide (read (n + t) = numerator n (n + t) read % q))

private theorem checksBlock_spec {n q : ℕ} {data : Array ℕ} {u : ℕ → ZMod q}
    (ok : checksBlock n q data = true) (initial : ∀ i < n, u i = 1)
    (recurrence : ∀ i, n ≤ i → i < 2 * n → u i = numerator n i u)
    (i : ℕ) (hi : i < 2 * n) : (readCertificate n data i : ZMod q) = u i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < n
    · simp [readCertificate, hlt, initial i hlt]
    · have hdelta : i - n ∈ List.range n := List.mem_range.mpr (by omega)
      have hn : n + (i - n) = i := by omega
      have h := of_decide_eq_true (List.all_eq_true.mp ok (i - n) hdelta)
      change readCertificate n data (n + (i - n)) =
        numerator n (n + (i - n)) (readCertificate n data) % q at h
      rw [hn] at h
      rw [h, ZMod.natCast_mod, recurrence i (by omega) hi]
      simp only [numerator, Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
      rw [ih (i - j) (by omega) (by omega), ih (i - n + j) (by omega) (by omega)]

private def checkedNumerator (n i : ℕ) (data : Array ℕ) : ℕ :=
  numerator n i (readCertificate n data)

private theorem checkedNumerator_correct {n q : ℕ} (hn : 8 ≤ n) {data : Array ℕ}
    {u : ℕ → ZMod q} (ok : checksBlock n q data = true) (initial : ∀ i < n, u i = 1)
    (recurrence : ∀ i, n ≤ i → i < 2 * n → u i = numerator n i u) :
    (checkedNumerator n (2 * n) data : ZMod q) = numerator n (2 * n) u := by
  simp only [checkedNumerator, numerator, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
  rw [checksBlock_spec ok initial recurrence _ (by omega),
    checksBlock_spec ok initial recurrence _ (by omega)]

private theorem checkedNext_correct {n q : ℕ} (hn : 8 ≤ n) {data : Array ℕ}
    {u : ℕ → ZMod q} (ok : checksBlock n q data = true) (initial : ∀ i < n, u i = 1)
    (recurrence : ∀ i, n ≤ i → i < 2 * n → u i = numerator n i u) :
    numerator n (2 * n + 1) u = (checkedNumerator n (2 * n + 1) data : ZMod q) + u (2 * n) * u (n + 2) := by
  simp only [checkedNumerator, numerator, Nat.cast_sum, Nat.cast_mul]
  have hone : 1 ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.sum_erase_add _ _ hone, ← Finset.sum_erase_add _ _ hone]
  have hsum : (∑ j ∈ (Finset.Icc 1 (n / 2)).erase 1, u (2 * n + 1 - j) * u (2 * n + 1 - n + j)) =
      ∑ j ∈ (Finset.Icc 1 (n / 2)).erase 1,
        (readCertificate n data (2 * n + 1 - j) : ZMod q) * (readCertificate n data (2 * n + 1 - n + j) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hmem
    rw [checksBlock_spec ok initial recurrence _ (by omega),
      checksBlock_spec ok initial recurrence _ (by omega)]
  rw [hsum, show 2 * n + 1 - 1 = 2 * n by omega,
    show 2 * n + 1 - n + 1 = n + 2 by omega]
  have hz : readCertificate n data (2 * n) = 0 := by simp [readCertificate]; omega
  simp [hz]

private def checksOrder (n : ℕ) (late : Bool) (data : Array ℕ) : Bool :=
  let m := n / 2
  if late then
    let q := m * (2 * m - 1)
    checksBlock n q data &&
      decide (¬ q ∣ m * checkedNumerator n (2 * n + 1) data +
        checkedNumerator n (2 * n) data * readCertificate n data (n + 2))
  else
    checksBlock n m data && decide (¬ m ∣ checkedNumerator n (2 * n) data)

private theorem checked_obstruction {n : ℕ} (hn : 8 ≤ n) {late : Bool} {data : Array ℕ}
    (ok : checksOrder n late data = true) {S : ℕ → ℚ}
    (init : ∀ i < n, S i = 1)
    (rec : ∀ i, n ≤ i → S i = numerator n i S / S (i - n))
    (hz : ∀ i ≤ 2 * n + 1, ∃ z : ℤ, S i = z)
    (positive : ∀ i, 0 < S i) : False := by
  let m := n / 2
  have modular (q : ℕ) : ∃ u : ℕ → ZMod q, (∀ i < n, u i = 1) ∧
      (∀ i, n ≤ i → i < 2 * n → u i = numerator n i u) ∧
      (∀ i, n ≤ i → i ≤ 2 * n + 1 → u i * u (i - n) = numerator n i u) := by
    obtain ⟨u, hu, hfull⟩ := modular_sequence (q := q) hn init rec hz positive
    refine ⟨u, hu, ?_, hfull⟩
    intro i hi hj
    simpa only [hu (i - n) (by omega), mul_one] using hfull i hi (by omega)
  cases late
  · change (checksBlock n m data && decide (¬ m ∣ checkedNumerator n (2 * n) data)) = true at ok
    obtain ⟨hb, hnd⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, hu, hrec, hfull⟩ := modular m
    apply of_decide_eq_true hnd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [checkedNumerator_correct hn hb hu hrec, ← hfull (2 * n) (by omega) (by omega),
      show 2 * n - n = n by omega, (first_terms hn hu hrec).1]
    change u (2 * n) * (m : ZMod m) = 0
    simp
  · let q := m * (2 * m - 1)
    change (checksBlock n q data && decide (¬ q ∣ m * checkedNumerator n (2 * n + 1) data +
      checkedNumerator n (2 * n) data * readCertificate n data (n + 2))) = true at ok
    obtain ⟨hb, hnd⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, hu, hrec, hfull⟩ := modular q
    have hb2 := checksBlock_spec hb hu hrec (n + 2) (by omega)
    have hb0 : u (2 * n) * (m : ZMod q) = (checkedNumerator n (2 * n) data : ZMod q) := by
      rw [checkedNumerator_correct hn hb hu hrec, ← hfull (2 * n) (by omega) (by omega),
        show 2 * n - n = n by omega, (first_terms hn hu hrec).1]
    have hb1 : u (2 * n + 1) * ((2 * m - 1 : ℕ) : ZMod q) =
        (checkedNumerator n (2 * n + 1) data : ZMod q) + u (2 * n) * u (n + 2) := by
      rw [← checkedNext_correct hn hb hu hrec, ← hfull (2 * n + 1) (by omega) (by omega),
        show 2 * n + 1 - n = n + 1 by omega, (first_terms hn hu hrec).2]
    have hq : (m : ZMod q) * ((2 * m - 1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_mul]
      exact ZMod.natCast_self q
    apply of_decide_eq_true hnd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [← hb0, hb2]
    calc
      _ = (m : ZMod q) * ((checkedNumerator n (2 * n + 1) data : ZMod q) + u (2 * n) * u (n + 2)) := by ring
      _ = (m : ZMod q) * (u (2 * n + 1) * ((2 * m - 1 : ℕ) : ZMod q)) := by rw [← hb1]
      _ = 0 := by rw [mul_left_comm, hq, mul_zero]

private def HasCertificate (n : ℕ) : Prop :=
  ∃ (late : Bool) (data : Array ℕ), checksOrder n late data = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_8 : HasCertificate 8 :=
  ⟨true, #[4, 7, 13, 25, 5, 19, 19, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_9 : HasCertificate 9 :=
  ⟨true, #[4, 7, 13, 25, 21, 3, 19, 27, 21], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_10 : HasCertificate 10 :=
  ⟨false, #[0, 4, 2, 3, 0, 4, 3, 3, 3, 0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_11 : HasCertificate 11 :=
  ⟨false, #[0, 4, 2, 3, 0, 4, 4, 1, 1, 0, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_12 : HasCertificate 12 :=
  ⟨false, #[0, 5, 3, 5, 3, 5, 3, 5, 5, 3, 5, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_13 : HasCertificate 13 :=
  ⟨true, #[6, 11, 21, 41, 15, 29, 57, 31, 15, 49, 55, 43, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_14 : HasCertificate 14 :=
  ⟨false, #[0, 6, 4, 0, 6, 4, 0, 6, 3, 1, 2, 5, 4, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_15 : HasCertificate 15 :=
  ⟨false, #[0, 6, 4, 0, 6, 4, 0, 6, 6, 4, 3, 1, 4, 4, 6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_16 : HasCertificate 16 :=
  ⟨true, #[8, 15, 29, 57, 113, 105, 89, 57, 49, 87, 107, 113, 89, 35, 67, 39], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_17 : HasCertificate 17 :=
  ⟨false, #[0, 7, 5, 1, 1, 1, 1, 1, 1, 3, 3, 5, 1, 7, 7, 7, 1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_18 : HasCertificate 18 :=
  ⟨false, #[0, 8, 6, 2, 3, 5, 0, 8, 6, 2, 0, 1, 7, 3, 5, 6, 4, 0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_19 : HasCertificate 19 :=
  ⟨true, #[9, 17, 33, 65, 129, 104, 54, 107, 60, 119, 59, 95, 107, 62, 74, 124, 41, 119, 31], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_20 : HasCertificate 20 :=
  ⟨true, #[10, 19, 37, 73, 145, 99, 7, 13, 25, 49, 187, 189, 25, 23, 31, 179, 151, 39, 3, 185], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_21 : HasCertificate 21 :=
  ⟨false, #[0, 9, 7, 3, 5, 9, 7, 3, 5, 9, 7, 5, 3, 5, 5, 7, 9, 5, 9, 7,
      5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_22 : HasCertificate 22 :=
  ⟨false, #[0, 10, 8, 4, 7, 2, 3, 5, 9, 6, 0, 10, 3, 10, 3, 9, 3, 0, 9, 7,
      5, 8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_23 : HasCertificate 23 :=
  ⟨false, #[0, 10, 8, 4, 7, 2, 3, 5, 9, 6, 0, 10, 10, 0, 2, 1, 3, 9, 6, 2,
      4, 2, 2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_24 : HasCertificate 24 :=
  ⟨false, #[0, 11, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 11, 11, 9, 1, 1, 9, 3,
      7, 9, 7, 1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_25 : HasCertificate 25 :=
  ⟨true, #[12, 23, 45, 89, 177, 77, 153, 29, 57, 113, 225, 173, 69, 103, 243, 229, 9, 253, 177, 203,
      255, 257, 119, 227, 187], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_26 : HasCertificate 26 :=
  ⟨false, #[0, 12, 10, 6, 11, 8, 2, 3, 5, 9, 4, 7, 0, 12, 3, 4, 3, 7, 12, 3,
      12, 1, 2, 10, 5, 0], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_27 : HasCertificate 27 :=
  ⟨true, #[13, 25, 49, 97, 193, 60, 119, 237, 148, 295, 264, 202, 78, 155, 272, 284, 62, 227, 265, 286,
      10, 60, 8, 297, 123, 197, 180], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_28 : HasCertificate 28 :=
  ⟨false, #[0, 13, 11, 7, 13, 11, 7, 13, 11, 7, 13, 11, 7, 13, 11, 13, 7, 7, 7, 3,
      3, 1, 7, 5, 1, 1, 11, 1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_29 : HasCertificate 29 :=
  ⟨false, #[0, 13, 11, 7, 13, 11, 7, 13, 11, 7, 13, 11, 7, 13, 11, 9, 3, 1, 11, 11,
      5, 13, 3, 1, 3, 3, 3, 11, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_30 : HasCertificate 30 :=
  ⟨false, #[0, 14, 12, 8, 0, 14, 12, 8, 0, 14, 12, 8, 0, 14, 12, 8, 6, 4, 1, 12,
      11, 2, 9, 10, 2, 4, 4, 12, 6, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_31 : HasCertificate 31 :=
  ⟨false, #[0, 14, 12, 8, 0, 14, 12, 8, 0, 14, 12, 8, 0, 14, 12, 8, 2, 2, 8, 11,
      14, 5, 5, 14, 4, 8, 4, 11, 6, 2, 8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_32 : HasCertificate 32 :=
  ⟨true, #[16, 31, 61, 121, 241, 481, 465, 433, 369, 241, 481, 465, 433, 369, 241, 481, 209, 23, 147, 33,
      441, 353, 369, 17, 209, 419, 163, 437, 185, 235, 387, 455], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_33 : HasCertificate 33 :=
  ⟨false, #[0, 15, 13, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5,
      9, 1, 1, 1, 1, 15, 15, 13, 9, 3, 3, 3, 9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_34 : HasCertificate 34 :=
  ⟨false, #[0, 16, 14, 10, 2, 3, 5, 9, 0, 16, 14, 10, 2, 3, 5, 9, 0, 16, 3, 9,
      0, 12, 9, 5, 5, 7, 3, 6, 7, 1, 15, 1, 9, 8], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_35 : HasCertificate 35 :=
  ⟨false, #[0, 16, 14, 10, 2, 3, 5, 9, 0, 16, 14, 10, 2, 3, 5, 9, 0, 16, 16, 11,
      16, 5, 0, 3, 11, 5, 6, 0, 5, 5, 10, 15, 3, 6, 11], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_36 : HasCertificate 36 :=
  ⟨false, #[0, 17, 15, 11, 3, 5, 9, 17, 15, 11, 3, 5, 9, 17, 15, 11, 3, 5, 9, 5,
      11, 9, 7, 1, 15, 17, 17, 3, 5, 9, 9, 3, 15, 9, 11, 11], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_37 : HasCertificate 37 :=
  ⟨true, #[18, 35, 69, 137, 273, 545, 459, 287, 573, 515, 399, 167, 333, 35, 69, 137, 273, 545, 459, 235,
      105, 19, 561, 163, 27, 397, 123, 91, 595, 271, 577, 73, 343, 419, 181, 607, 131], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_38 : HasCertificate 38 :=
  ⟨false, #[0, 18, 16, 12, 4, 7, 13, 6, 11, 2, 3, 5, 9, 17, 14, 8, 15, 10, 0, 18,
      3, 5, 4, 16, 15, 10, 2, 5, 3, 15, 4, 12, 1, 12, 1, 15, 15, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_39 : HasCertificate 39 :=
  ⟨false, #[0, 18, 16, 12, 4, 7, 13, 6, 11, 2, 3, 5, 9, 17, 14, 8, 15, 10, 0, 18,
      18, 11, 6, 9, 13, 6, 18, 15, 4, 13, 14, 4, 17, 12, 10, 6, 12, 11, 10], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_40 : HasCertificate 40 :=
  ⟨true, #[20, 39, 77, 153, 305, 609, 437, 93, 185, 369, 737, 693, 605, 429, 77, 153, 305, 609, 437, 93,
      565, 555, 767, 257, 609, 85, 325, 165, 293, 425, 713, 131, 515, 321, 161, 417, 279, 523, 119, 97], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_41 : HasCertificate 41 :=
  ⟨false, #[0, 19, 17, 13, 5, 9, 17, 13, 5, 9, 17, 13, 5, 9, 17, 13, 5, 9, 17, 13,
      5, 11, 15, 9, 13, 13, 13, 1, 1, 5, 1, 11, 7, 13, 1, 1, 19, 11, 5, 15,
      1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_42 : HasCertificate 42 :=
  ⟨false, #[0, 20, 18, 14, 6, 11, 0, 20, 18, 14, 6, 11, 0, 20, 18, 14, 6, 11, 0, 20,
      18, 14, 12, 19, 10, 6, 8, 20, 0, 4, 16, 15, 8, 12, 16, 15, 0, 0, 5, 6,
      1, 6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_43 : HasCertificate 43 :=
  ⟨false, #[0, 20, 18, 14, 6, 11, 0, 20, 18, 14, 6, 11, 0, 20, 18, 14, 6, 11, 0, 20,
      18, 14, 8, 8, 11, 17, 2, 8, 5, 17, 5, 14, 11, 1, 20, 10, 11, 1, 0, 7,
      18, 2, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_44 : HasCertificate 44 :=
  ⟨false, #[0, 21, 19, 15, 7, 13, 3, 5, 9, 17, 11, 21, 19, 15, 7, 13, 3, 5, 9, 17,
      11, 21, 19, 21, 13, 9, 21, 5, 21, 11, 11, 11, 7, 5, 17, 15, 1, 15, 19, 7,
      13, 5, 3, 15], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_45 : HasCertificate 45 :=
  ⟨false, #[0, 21, 19, 15, 7, 13, 3, 5, 9, 17, 11, 21, 19, 15, 7, 13, 3, 5, 9, 17,
      11, 21, 19, 17, 3, 19, 13, 5, 13, 3, 7, 7, 21, 3, 11, 7, 9, 15, 11, 7,
      15, 3, 5, 9, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_46 : HasCertificate 46 :=
  ⟨false, #[0, 22, 20, 16, 8, 15, 6, 11, 21, 18, 12, 0, 22, 20, 16, 8, 15, 6, 11, 21,
      18, 12, 0, 22, 3, 20, 13, 6, 6, 13, 11, 2, 3, 4, 10, 6, 12, 18, 19, 10,
      11, 18, 4, 21, 9, 10], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_47 : HasCertificate 47 :=
  ⟨false, #[0, 22, 20, 16, 8, 15, 6, 11, 21, 18, 12, 0, 22, 20, 16, 8, 15, 6, 11, 21,
      18, 12, 0, 22, 22, 11, 9, 19, 15, 5, 8, 0, 10, 2, 13, 9, 6, 7, 18, 12,
      22, 0, 15, 16, 21, 13, 6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_48 : HasCertificate 48 :=
  ⟨false, #[0, 23, 21, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17,
      9, 17, 9, 17, 9, 23, 11, 9, 1, 1, 9, 17, 17, 9, 1, 1, 9, 3, 19, 21,
      17, 9, 9, 11, 19, 5, 19, 9], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_49 : HasCertificate 49 :=
  ⟨false, #[0, 23, 21, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17, 9, 17,
      9, 17, 9, 17, 9, 19, 3, 13, 9, 1, 9, 1, 9, 1, 9, 1, 9, 23, 15, 5,
      9, 17, 9, 19, 3, 13, 7, 7, 11], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_50 : HasCertificate 50 :=
  ⟨false, #[0, 24, 22, 18, 10, 19, 12, 23, 20, 14, 2, 3, 5, 9, 17, 8, 15, 4, 7, 13,
      0, 24, 22, 18, 10, 19, 18, 23, 24, 13, 23, 16, 17, 7, 23, 4, 20, 1, 12, 3,
      12, 22, 24, 0, 11, 21, 14, 16, 23, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_51 : HasCertificate 51 :=
  ⟨false, #[0, 24, 22, 18, 10, 19, 12, 23, 20, 14, 2, 3, 5, 9, 17, 8, 15, 4, 7, 13,
      0, 24, 22, 18, 10, 19, 14, 16, 11, 12, 21, 19, 18, 10, 23, 2, 20, 13, 20, 18,
      2, 8, 6, 22, 3, 24, 5, 13, 21, 11, 12], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_52 : HasCertificate 52 :=
  ⟨false, #[0, 25, 23, 19, 11, 21, 15, 3, 5, 9, 17, 7, 13, 25, 23, 19, 11, 21, 15, 3,
      5, 9, 17, 7, 13, 25, 23, 25, 9, 13, 1, 13, 5, 9, 1, 7, 13, 23, 9, 7,
      3, 5, 3, 21, 21, 7, 5, 7, 15, 25, 13, 1], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_53 : HasCertificate 53 :=
  ⟨true, #[26, 51, 101, 201, 401, 801, 275, 549, 1097, 867, 407, 813, 299, 597, 1193, 1059, 791, 255, 509, 1017,
      707, 87, 173, 345, 689, 51, 101, 125, 1043, 371, 845, 773, 509, 755, 77, 845, 965, 977, 617, 473,
      1081, 1175, 877, 1163, 529, 563, 31, 843, 457, 111, 509, 585, 859], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_54 : HasCertificate 54 :=
  ⟨false, #[0, 26, 24, 20, 12, 23, 18, 8, 15, 2, 3, 5, 9, 17, 6, 11, 21, 14, 0, 26,
      24, 20, 12, 23, 18, 8, 15, 2, 9, 1, 16, 21, 2, 8, 21, 16, 19, 18, 23, 14,
      6, 25, 20, 19, 13, 16, 12, 16, 4, 4, 6, 26, 5, 6], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_55 : HasCertificate 55 :=
  ⟨false, #[0, 26, 24, 20, 12, 23, 18, 8, 15, 2, 3, 5, 9, 17, 6, 11, 21, 14, 0, 26,
      24, 20, 12, 23, 18, 8, 15, 2, 5, 23, 17, 17, 2, 11, 14, 5, 26, 26, 11, 20,
      23, 14, 13, 17, 4, 11, 4, 23, 13, 7, 13, 16, 5, 25, 15], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_56 : HasCertificate 56 :=
  ⟨false, #[0, 27, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13,
      25, 21, 13, 25, 21, 13, 25, 21, 13, 3, 15, 9, 25, 25, 5, 5, 21, 1, 13, 17,
      25, 21, 13, 15, 7, 1, 17, 13, 17, 17, 27, 23, 25, 19, 23, 11], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_57 : HasCertificate 57 :=
  ⟨false, #[0, 27, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13, 25, 21, 13,
      25, 21, 13, 25, 21, 13, 25, 21, 13, 27, 11, 17, 1, 5, 21, 17, 13, 25, 5, 21,
      1, 21, 1, 3, 15, 25, 13, 17, 1, 25, 11, 23, 13, 13, 23, 19, 7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_58 : HasCertificate 58 :=
  ⟨false, #[0, 28, 26, 22, 14, 27, 24, 18, 6, 11, 21, 12, 23, 16, 2, 3, 5, 9, 17, 4,
      7, 13, 25, 20, 10, 19, 8, 15, 0, 28, 3, 14, 28, 27, 0, 20, 5, 27, 21, 0,
      0, 7, 25, 3, 20, 1, 2, 19, 12, 26, 26, 13, 28, 21, 2, 12, 2, 2], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_59 : HasCertificate 59 :=
  ⟨false, #[0, 28, 26, 22, 14, 27, 24, 18, 6, 11, 21, 12, 23, 16, 2, 3, 5, 9, 17, 4,
      7, 13, 25, 20, 10, 19, 8, 15, 0, 28, 28, 11, 14, 8, 4, 20, 0, 1, 3, 18,
      20, 1, 24, 27, 18, 24, 10, 15, 4, 1, 22, 22, 9, 17, 10, 22, 27, 7, 26], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_60 : HasCertificate 60 :=
  ⟨false, #[0, 29, 27, 23, 15, 29, 27, 23, 15, 29, 27, 23, 15, 29, 27, 23, 15, 29, 27, 23,
      15, 29, 27, 23, 15, 29, 27, 23, 15, 29, 27, 29, 5, 3, 1, 19, 3, 11, 5, 9,
      1, 19, 9, 29, 29, 27, 11, 27, 3, 15, 13, 21, 5, 23, 15, 11, 25, 7, 5, 3], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_61 : HasCertificate 61 :=
  ⟨true, #[30, 59, 117, 233, 465, 929, 87, 173, 345, 689, 1377, 983, 195, 389, 777, 1553, 1335, 899, 27, 53,
      105, 209, 417, 833, 1665, 1559, 1347, 923, 75, 149, 297, 505, 393, 805, 1005, 397, 1101, 367, 603, 1189,
      789, 1519, 1431, 1561, 717, 1231, 1357, 1, 1501, 295, 133, 805, 337, 79, 1655, 475, 1013, 1285, 81, 109,
      1123], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_62 : HasCertificate 62 :=
  ⟨false, #[0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 28, 24, 16,
      0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 3, 12, 10, 12, 4, 28, 29, 5,
      1, 9, 22, 15, 0, 21, 14, 10, 1, 15, 30, 5, 10, 23, 22, 19, 18, 28, 0, 26,
      6, 7], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_63 : HasCertificate 63 :=
  ⟨false, #[0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 28, 24, 16,
      0, 30, 28, 24, 16, 0, 30, 28, 24, 16, 0, 30, 30, 11, 8, 28, 26, 14, 9, 0,
      27, 22, 29, 7, 23, 26, 18, 13, 14, 17, 30, 21, 0, 26, 4, 25, 20, 25, 11, 24,
      24, 24, 5], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem order_64 : HasCertificate 64 :=
  ⟨true, #[32, 63, 125, 249, 497, 993, 1985, 1953, 1889, 1761, 1505, 993, 1985, 1953, 1889, 1761, 1505, 993, 1985, 1953,
      1889, 1761, 1505, 993, 1985, 1953, 1889, 1761, 1505, 993, 1985, 1953, 865, 423, 1043, 497, 1497, 673, 1921, 1185,
      65, 1889, 33, 1921, 961, 1569, 1985, 257, 1601, 1187, 1139, 213, 521, 1105, 161, 353, 577, 619, 67, 653,
      1113, 443, 323, 183], by decide +kernel⟩

private theorem block_8 (n : ℕ) (hl : 8 ≤ n) (hu : n ≤ 23) : HasCertificate n := by
  interval_cases n
  · exact order_8
  · exact order_9
  · exact order_10
  · exact order_11
  · exact order_12
  · exact order_13
  · exact order_14
  · exact order_15
  · exact order_16
  · exact order_17
  · exact order_18
  · exact order_19
  · exact order_20
  · exact order_21
  · exact order_22
  · exact order_23

private theorem block_24 (n : ℕ) (hl : 24 ≤ n) (hu : n ≤ 39) : HasCertificate n := by
  interval_cases n
  · exact order_24
  · exact order_25
  · exact order_26
  · exact order_27
  · exact order_28
  · exact order_29
  · exact order_30
  · exact order_31
  · exact order_32
  · exact order_33
  · exact order_34
  · exact order_35
  · exact order_36
  · exact order_37
  · exact order_38
  · exact order_39

private theorem block_40 (n : ℕ) (hl : 40 ≤ n) (hu : n ≤ 55) : HasCertificate n := by
  interval_cases n
  · exact order_40
  · exact order_41
  · exact order_42
  · exact order_43
  · exact order_44
  · exact order_45
  · exact order_46
  · exact order_47
  · exact order_48
  · exact order_49
  · exact order_50
  · exact order_51
  · exact order_52
  · exact order_53
  · exact order_54
  · exact order_55

private theorem block_56 (n : ℕ) (hl : 56 ≤ n) (hu : n ≤ 64) : HasCertificate n := by
  interval_cases n
  · exact order_56
  · exact order_57
  · exact order_58
  · exact order_59
  · exact order_60
  · exact order_61
  · exact order_62
  · exact order_63
  · exact order_64

private theorem checkedRange (n : ℕ) (hl : 8 ≤ n) (hu : n ≤ 64) : HasCertificate n := by
  by_cases h23 : n ≤ 23
  · exact block_8 n (by omega) h23
  by_cases h39 : n ≤ 39
  · exact block_24 n (by omega) h39
  by_cases h55 : n ≤ 55
  · exact block_40 n (by omega) h55
  exact block_56 n (by omega) hu

end SomosChecks

namespace SomosProgressionWeights

private abbrev F := ZMod 3

private def chi (d : ℕ) : F := (-1) ^ d

private theorem chi_even (d : ℕ) : chi (2*d) = 1 := by
  rw [chi, pow_mul]
  norm_num

private theorem chi_odd (d : ℕ) : chi (2*d+1) = -1 := by
  rw [chi, pow_succ]
  change chi (2*d) * (-1) = -1
  rw [chi_even, one_mul]

private def weight : (d : ℕ) → F
  | 0 => 0
  | 1 => 1
  | d+2 => weight (d+1) + chi ((d+2)/2) * weight ((d+2)/2)
termination_by d => d

private theorem weight_even (d : ℕ) (hd : 1 ≤ d) :
    weight (2*d) = weight (2*d-1) + chi d * weight d := by
  have hd0 : 2*d = (2*d-2)+2 := by omega
  conv_lhs => rw [hd0, weight]
  rw [← hd0, show (2*d-2)+1 = 2*d-1 by omega, show 2*d/2 = d by omega]

private theorem weight_odd (d : ℕ) (hd : 1 ≤ d) :
    weight (2*d+1) = weight (2*d) + chi d * weight d := by
  have hd0 : 2*d+1 = (2*d-1)+2 := by omega
  conv_lhs => rw [hd0, weight]
  rw [← hd0, show (2*d-1)+1 = 2*d by omega, show (2*d+1)/2 = d by omega]

private def alt (d : ℕ) : F := ∑ j ∈ range (d+1), chi j * weight j

private theorem alt_succ (d : ℕ) : alt (d+1) = alt d + chi (d+1)*weight (d+1) := by
  exact sum_range_succ _ _

private theorem alt_even (d : ℕ) : alt (2*d) = alt d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 2*(d+1) = (2*d+1)+1 by omega, alt_succ, alt_succ, ih, alt_succ]
    rw [show 2*d+1+1 = 2*(d+1) by omega, chi_even, chi_odd, one_mul, neg_one_mul]
    rw [weight_even (d+1) (by omega), show 2*(d+1)-1 = 2*d+1 by omega]
    ring

private theorem weight_odd_formula (d : ℕ) : weight (2*d+1) = 1 + 2*alt d := by
  induction d with
  | zero => simp [alt, weight]
  | succ d ih =>
    rw [weight_odd (d+1) (by omega), weight_even (d+1) (by omega),
      show 2*(d+1)-1 = 2*d+1 by omega, ih, alt_succ]
    ring

private theorem alt_odd (d : ℕ) : alt (2*d+1) = -1 - alt d := by
  rw [alt_succ, alt_even, chi_odd, weight_odd_formula]
  ring

private theorem weight_double_double (d : ℕ) (hd : 1 ≤ d) (he : Even d) :
    weight (4*d) = weight d := by
  obtain ⟨k, hk⟩ := he
  have hk' : d = 2*k := by omega
  have hs : chi d = 1 := hk' ▸ chi_even k
  have step (e : ℕ) (he : 1 ≤ e) (hchi : chi e = 1) :
      weight (2*e) = 1 + 2*alt e - weight e := by
    have h := weight_odd e he
    rw [weight_odd_formula, hchi, one_mul] at h
    rw [h]
    ring
  rw [show 4*d = 2*(2*d) by omega, step (2*d) (by omega) (chi_even d),
    alt_even, step d hd hs]
  ring

private theorem weight_twice_odd (t : ℕ) (ht : Odd t) : weight (2*t) = 0 := by
  obtain ⟨r, rfl⟩ := ht
  have h := weight_odd (2*r+1) (by omega)
  rw [weight_odd_formula, chi_odd, neg_one_mul, alt_odd, weight_odd_formula] at h
  linear_combination -h

private theorem weight_scaled_odd (t k : ℕ) (ht : Odd t) : weight (2*4^k*t) = 0 := by
  have htpos : 0 < t := by obtain ⟨j,hj⟩ := ht; omega
  induction k with
  | zero => simpa only [pow_zero, mul_one] using weight_twice_odd t ht
  | succ k ih =>
    rw [pow_succ, show 2*(4^k*4)*t = 4*(2*4^k*t) by ring]
    have hp0 : 0 < 2*4^k*t := by positivity
    have hp : 1 ≤ 2*4^k*t := by omega
    have he : Even (2*4^k*t) := ⟨4^k*t, by ring⟩
    exact (weight_double_double (2*4^k*t) hp he).trans ih

private theorem sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (d : ℕ) :
    (∑ j ∈ range (2*d), f j) = ∑ j ∈ range d, (f (2*j) + f (2*j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1) = (2*d+1)+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, add_assoc]

private theorem odd_pair_sum (d : ℕ) :
    (∑ j ∈ range (2*d), weight (2*j+1)) = 0 := by
  rw [sum_pairs]
  apply sum_eq_zero
  intro j hj
  rw [weight_odd_formula, weight_odd_formula, alt_even, alt_odd]
  ring

private theorem by_parts (a w : ℕ → F) (n : ℕ) :
    (∑ j ∈ range (n+1), a j * (w j - w (j+1))) =
      (∑ j ∈ range (n+1), (if j=0 then a 0*w 0 else (a j-a (j-1))*w j)) - a n*w (n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ (fun j => a j * (w j - w (j+1))) (n+1),
      sum_range_succ (fun j => if j=0 then a 0*w 0 else (a j-a (j-1))*w j) (n+1), ih]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    ring

private theorem adjoint (w : ℕ → F) (m : ℕ) (hm : 1 ≤ m)
    (tail : ∀ d, m < d → w d = 0) :
    (∑ d ∈ range (m+1), weight d *
      (w d-w (d+1)-chi d * (w (2*d)+w (2*d+1)))) = w 1 := by
  let g (j : ℕ) := chi (j/2) * weight (j/2) * w j
  have pair : (∑ j ∈ range (2*(m+1)), g j) =
      ∑ d ∈ range (m+1), weight d * (chi d * (w (2*d)+w (2*d+1))) := by
    rw [sum_pairs]
    apply sum_congr rfl
    intro d hd
    dsimp [g]
    rw [show 2*d/2 = d by omega, show (2*d+1)/2 = d by omega]
    ring
  have restrict : (∑ j ∈ range (2*(m+1)), g j) = ∑ j ∈ range (m+1), g j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hbig hsmall
    have hj : m<j := by simpa [not_lt] using hsmall
    simp [g, tail j hj]
  have diff (j : ℕ) :
      (if j=0 then weight 0*w 0 else (weight j-weight (j-1))*w j) =
        (if j=1 then w 1 else 0)+g j := by
    rcases j with _ | j
    · simp [g, weight]
    · rcases j with _ | j
      · simp [g, weight]
      · rw [if_neg (by omega : j+1+1 ≠ 0), if_neg (by omega : j+1+1 ≠ 1)]
        rw [show j+1+1 = j+2 by omega, show j+2-1 = j+1 by omega]
        conv_lhs => lhs; lhs; rw [weight]
        dsimp [g]
        ring
  have distribute (d : ℕ) :=
    mul_sub (weight d) (w d-w (d+1)) (chi d * (w (2*d)+w (2*d+1)))
  simp_rw [distribute]
  rw [sum_sub_distrib, by_parts, tail (m+1) (by omega), mul_zero, sub_zero, ← pair, restrict]
  simp_rw [diff, sum_add_distrib]
  rw [add_sub_cancel_right]
  rw [sum_ite_eq']
  simp [show m ≠ 0 by omega]

/-- The adjoint reduction for orders whose half is divisible by four. -/
private theorem reverse_result (m : ℕ) (hm : 1 ≤ m) (hm4 : 4 ∣ m) (w : ℕ → F)
    (final : w m = 2) (tail : ∀ d, m < d → w d = 0)
    (recurrence : ∀ d, 1 ≤ d → d < m →
      w d - w (d + 1) = 2 + chi d * (1 + w (2*d) + w (2*d+1))) :
    w 1 = weight m * 2 := by
  have force (d : ℕ) (hd : d ∈ range (m+1)) :
      weight d * (w d-w (d+1)-chi d*(w (2*d)+w (2*d+1))) =
        weight d * (if d=m then 2 else 2+chi d) := by
    by_cases h0 : d=0
    · subst d; simp [weight]
    have hd' : d ≤ m := by simpa using hd
    by_cases he : d=m
    · subst d
      rw [if_pos rfl, final, tail (m+1) (by omega), tail (2*m) (by omega),
        tail (2*m+1) (by omega)]
      ring
    · rw [if_neg he, recurrence d (by omega) (by omega)]
      change weight d*(2+chi d*(1+w (2*d)+w (2*d+1))-chi d*(w (2*d)+w (2*d+1))) = _
      ring
  rw [← adjoint w m hm tail, sum_congr rfl force, sum_range_succ]
  rw [if_pos rfl]
  have crop : (∑ d ∈ range m, weight d * (if d=m then 2 else 2+chi d)) =
      ∑ d ∈ range m, weight d * (2+chi d) := by
    apply sum_congr rfl
    intro d hd
    exact congrArg (weight d * ·) (if_neg ((mem_range.mp hd).ne))
  rw [crop]
  have prefix_zero : (∑ d ∈ range m, weight d * (2+chi d)) = 0 := by
    obtain ⟨j,hj⟩ := hm4
    rw [show m = 2*(2*j) by omega, sum_pairs]
    have term (d : ℕ) : weight (2*d)*(2+chi (2*d))+weight (2*d+1)*(2+chi (2*d+1)) =
        weight (2*d+1) := by
      rw [chi_even, chi_odd]
      have h0 : (2:F)+1 = 0 := by decide
      have h1 : (2:F) + -1 = 1 := by decide
      rw [h0, mul_zero, zero_add, h1, mul_one]
    simp_rw [term]
    exact odd_pair_sum j
  rw [prefix_zero, zero_add]

/-- The reversed normalized Somos first block in characteristic three for every
odd multiple of an order `4^(k+2)`. -/
theorem progression_recurrence_zero (k t : ℕ) (ht : Odd t) (w : ℕ → ZMod 3)
    (final : w (2*4^(k+1)*t) = 2)
    (tail : ∀ d, 2*4^(k+1)*t < d → w d = 0)
    (recurrence : ∀ d, 1 ≤ d → d < 2*4^(k+1)*t →
      w d - w (d + 1) = 2 + (-1 : ZMod 3) ^ d * (1 + w (2*d) + w (2*d+1))) :
    w 1 = 0 := by
  let m := 2*4^(k+1)*t
  have htpos : 0 < t := by obtain ⟨j,hj⟩ := ht; omega
  have hm0 : 0 < m := by dsimp [m]; positivity
  have hm : 1 ≤ m := by omega
  have hm4 : 4 ∣ m := by
    refine ⟨2*4^k*t, ?_⟩
    dsimp [m]
    rw [pow_succ]
    ring
  have hweight : weight m = 0 := weight_scaled_odd t (k+1) ht
  rw [reverse_result m hm hm4 w final tail recurrence, hweight, zero_mul]

end SomosProgressionWeights


open Finset

namespace SomosProgressionBlock

private abbrev F := ZMod 3

private def chi (d : ℕ) : F := (-1)^d

private theorem chi_even (d : ℕ) : chi (2*d) = 1 := by
  rw [chi, pow_mul]
  norm_num

private theorem chi_odd (d : ℕ) : chi (2*d+1) = -1 := by
  rw [chi, pow_succ]
  change chi (2*d) * (-1) = -1
  rw [chi_even, one_mul]

private theorem chi_succ (d : ℕ) : chi (d+1) = - chi d := by
  simp [chi, pow_succ]

private theorem chi_sq (d : ℕ) : chi d * chi d = 1 := by
  rw [← pow_two, chi, ← pow_mul]
  rw [Nat.mul_comm d 2]
  exact chi_even d

private theorem chi_complement {a b : ℕ} (h : a ≤ 2*b) : chi (2*b-a) = chi a := by
  have hprod : chi (2*b-a)*chi a = 1 := by
    rw [← show chi (2*b-a+a) = chi (2*b-a)*chi a by simp [chi, pow_add],
      Nat.sub_add_cancel h, chi_even]
  calc
    chi (2*b-a) = (chi (2*b-a)*chi a)*chi a := by rw [mul_assoc, chi_sq, mul_one]
    _ = chi a := by rw [hprod, one_mul]

private theorem left_sum (c : ℕ → F) (m t : ℕ) :
    (∑ j ∈ Icc 1 m, (if j ≤ t then c (t-j) else 0)) = ∑ i ∈ Ico (t-m) t, c i := by
  let maxJ := min m t
  have crop : (∑ j ∈ Icc 1 m, (if j ≤ t then c (t-j) else 0)) =
      ∑ j ∈ Icc 1 maxJ, (if j ≤ t then c (t-j) else 0) := by
    symm
    apply sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _))
    intro j hj hnot
    have hjm := (mem_Icc.mp hj).2
    have hj1 := (mem_Icc.mp hj).1
    have hr : ¬ j ≤ t := fun h => hnot (mem_Icc.mpr ⟨hj1, le_min hjm h⟩)
    simp [hr]
  rw [crop]
  refine sum_bij (fun j _ => t-j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjm := (le_min_iff.mp (mem_Icc.mp hj).2).1
    have hjt := (le_min_iff.mp (mem_Icc.mp hj).2).2
    exact mem_Ico.mpr (by omega)
  · intro j hj k hk heq
    have hjt := (le_min_iff.mp (mem_Icc.mp hj).2).2
    have hkt := (le_min_iff.mp (mem_Icc.mp hk).2).2
    omega
  · intro i hi
    obtain ⟨il, ih⟩ := mem_Ico.mp hi
    refine ⟨t-i, mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, by omega⟩
  · intro j hj
    exact if_pos (le_min_iff.mp (mem_Icc.mp hj).2).2

private theorem overlap_sum (c : ℕ → F) (m t : ℕ) (hl : m ≤ t) (ht : t < 2*m) :
    (∑ j ∈ Icc 1 m, (1+(if j ≤ t then c (t-j) else 0)) *
      (if 2*m ≤ t+j then c (t+j-2*m) else 0)) =
      ∑ i ∈ range (t-m+1), (1+c (2*(t-m)-i))*c i := by
  let low := 2*m-t
  have low_pos : 1 ≤ low := by dsimp [low]; omega
  have crop : (∑ j ∈ Icc 1 m, (1+(if j ≤ t then c (t-j) else 0)) *
      (if 2*m ≤ t+j then c (t+j-2*m) else 0)) =
      ∑ j ∈ Icc low m, (1+(if j ≤ t then c (t-j) else 0)) *
      (if 2*m ≤ t+j then c (t+j-2*m) else 0) := by
    symm
    apply sum_subset (Icc_subset_Icc low_pos le_rfl)
    intro j hj hnot
    have hjm := (mem_Icc.mp hj).2
    have hr : ¬ 2*m ≤ t+j := by
      intro h
      apply hnot
      exact mem_Icc.mpr ⟨by dsimp [low]; omega, hjm⟩
    simp [hr]
  rw [crop]
  refine sum_bij (fun j _ => t+j-2*m) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro j hj k hk heq
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    obtain ⟨kl, ku⟩ := mem_Icc.mp hk
    dsimp [low] at jl kl
    omega
  · intro i hi
    have h := mem_range.mp hi
    refine ⟨low+i, mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · dsimp [low]; omega
    · dsimp [low]; omega
  · intro j hj
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    dsimp [low] at jl
    rw [if_pos (by omega), if_pos (by omega)]
    rw [show 2*(t-m)-(t+j-2*m) = t-j by omega]

private def extra (c : ℕ → F) (m t : ℕ) : F :=
  if m ≤ t then c (t-m) + ∑ i ∈ range (t-m+1), c i*c (2*(t-m)-i) else 0

private theorem prefix_expansion (u : ℕ → F) (m : ℕ)
    (init : ∀ i < 2*m, u i = 1)
    (recurrence : ∀ i, 2*m ≤ i → i ≤ 4*m+1 → u i*u (i-2*m) =
      ∑ j ∈ Icc 1 m, u (i-j)*u (i-2*m+j))
    (t : ℕ) (ht : t < 2*m) :
    let c (t : ℕ) := u (2*m+t)-1
    c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t := by
  let c (t : ℕ) := u (2*m+t)-1
  change c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t
  have step := recurrence (2*m+t) (by omega) (by omega)
  rw [show 2*m+t-2*m = t by omega, init t ht, mul_one] at step
  have split : (∑ j ∈ Icc 1 m, u (2*m+t-j)*u (t+j)) =
      ∑ j ∈ Icc 1 m, (1+(if j ≤ t then c (t-j) else 0)) *
        (1+(if 2*m ≤ t+j then c (t+j-2*m) else 0)) := by
    apply sum_congr rfl
    intro j hj
    have hjm := (mem_Icc.mp hj).2
    congr 1
    · split_ifs with h
      · dsimp [c]
        rw [show 2*m+t-j = 2*m+(t-j) by omega]
        ring
      · rw [init _ (by omega), add_zero]
    · split_ifs with h
      · dsimp [c]
        rw [show 2*m+(t+j-2*m) = t+j by omega]
        ring
      · rw [init _ (by omega), add_zero]
  rw [split] at step
  simp_rw [mul_add, mul_one, sum_add_distrib, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at step
  rw [left_sum] at step
  have hc : c t = u (2*m+t)-1 := rfl
  rw [hc, step]
  by_cases hl : m ≤ t
  · rw [overlap_sum c m t hl ht, extra, if_pos hl]
    simp_rw [add_mul, one_mul, sum_add_distrib, show ∀ i, c (2*(t-m)-i)*c i = c i*c (2*(t-m)-i) from fun i => mul_comm ..]
    rw [sum_range_succ c (t-m), ← sum_range_add_sum_Ico c (Nat.sub_le t m)]
    ring
  · have zero_term : (∑ j ∈ Icc 1 m,
        (1+(if j ≤ t then c (t-j) else 0))*(if 2*m ≤ t+j then c (t+j-2*m) else 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjm := (mem_Icc.mp hj).2
      simp [show ¬ 2*m ≤ t+j by omega]
    rw [zero_term, extra, if_neg hl, show t-m=0 by omega, Nat.Ico_zero_eq_range]
    ring

private theorem extra_diff (c : ℕ → F) (m s : ℕ) (hs : 1 ≤ s) (hsm : s < m)
    (early : ∀ t < m, c t = chi t) :
    extra c m (m+s) - extra c m (m+(s-1)) =
      -chi s + c (2*s) - c (2*s-1) - 1 := by
  rw [extra, if_pos (by omega), extra, if_pos (by omega), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  have peel : (∑ i ∈ range (s+1), c i*c (2*s-i)) =
      c 0*c (2*s) + c 1*c (2*s-1) + ∑ j ∈ range (s-1), c (j+2)*c (2*s-(j+2)) := by
    have changeSize : s+1 = 2+(s-1) := by omega
    have result := sum_range_add (fun i => c i*c (2*s-i)) 2 (s-1)
    rw [← changeSize, sum_range_succ _ 1, sum_range_one] at result
    simpa [Nat.add_comm] using result
  rw [peel]
  have shift : (∑ j ∈ range (s-1), c (j+2)*c (2*s-(j+2))) =
      ∑ j ∈ range (s-1), c j*c (2*(s-1)-j) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [early (j+2) (by omega), early j (by omega), chi_succ (j+1), chi_succ j, neg_neg]
    rw [show 2*s-(j+2) = 2*(s-1)-j by omega]
  rw [shift, sum_range_succ _ (s-1), show 2*(s-1)-(s-1) = s-1 by omega]
  rw [early 0 (by omega), early 1 (by omega), early s hsm, early (s-1) (by omega)]
  have hchi : chi s = -chi (s-1) := by rw [← chi_succ, Nat.sub_add_cancel hs]
  have hsq := chi_sq (s-1)
  rw [hsq, hchi]
  change -chi (s-1)+(1*c (2*s)+(-1)*c (2*s-1)+_)-_ = _
  have h3 : (3:F) = 0 := by decide
  linear_combination -(chi (s-1))*h3

private theorem extra_values (c : ℕ → F) (m : ℕ) (hm : 8 ≤ m) (early : ∀ t < m, c t = chi t) :
    extra c m m = 2 ∧ extra c m (m+1) = 1 ∧ extra c m (m+2) = 1 := by
  have h0 := early 0 (by omega)
  have h1 := early 1 (by omega)
  have h2 := early 2 (by omega)
  have h3 := early 3 (by omega)
  have h4 := early 4 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [extra, if_pos le_rfl, Nat.sub_self]
    simp [h0, chi]
    decide
  · rw [extra, if_pos (by omega), show m+1-m = 1 by omega]
    simp [sum_range_succ, h0, h1, h2, chi]
  · rw [extra, if_pos (by omega), show m+2-m = 2 by omega]
    simp [sum_range_succ, h0, h1, h2, h3, h4, chi]
    decide

private theorem block_step (c : ℕ → F) (m : ℕ)
    (expansion : ∀ t < 2*m, c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t)
    (t : ℕ) (ht : t+1 < 2*m) :
    c (t+1) = 2*c t + extra c m (t+1)-extra c m t := by
  have eq0 := expansion t (by omega)
  have eq1 := expansion (t+1) ht
  rw [sum_range_succ] at eq1
  linear_combination eq1 - eq0

private theorem early_values (c : ℕ → F) (m : ℕ) (hmF : (m:F)=2) (hm : 1 ≤ m)
    (expansion : ∀ t < 2*m, c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t) :
    ∀ t < m, c t = chi t := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [expansion 0 (by omega), hmF, extra, if_neg (by omega)]
    simp [chi]
    decide
  | succ t ih =>
    intro ht
    rw [block_step c m expansion t (by omega), extra, if_neg (by omega), extra, if_neg (by omega),
      ih (by omega), chi_succ]
    have h3 : (3:F) = 0 := by decide
    linear_combination (chi t)*h3

private theorem near_values (c : ℕ → F) (m : ℕ) (hm : 8 ≤ m) (hmEven : Even m)
    (early : ∀ t < m, c t = chi t)
    (expansion : ∀ t < 2*m, c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t) :
    c m = 0 ∧ c (m+1) = 2 ∧ c (m+2) = 1 := by
  obtain ⟨e0,e1,e2⟩ := extra_values c m hm early
  have b0 := block_step c m expansion (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), e0, extra, if_neg (by omega), early (m-1) (by omega)] at b0
  obtain ⟨t, ht⟩ := hmEven
  have hchi : chi (m-1) = -1 := by
    rw [show m-1=2*(t-1)+1 by omega, chi_odd]
  rw [hchi] at b0
  have c0 : c m = 0 := by norm_num at b0; exact b0
  have b1 := block_step c m expansion m (by omega)
  rw [c0, e0, e1] at b1
  have c1 : c (m+1) = 2 := by
    convert b1 using 1
    decide
  have b2 := block_step c m expansion (m+1) (by omega)
  rw [c1, e1, e2] at b2
  have c2 : c (m+2) = 1 := by
    convert b2 using 1
    decide
  exact ⟨c0,c1,c2⟩

private theorem normalized (c : ℕ → F) (m : ℕ) (hm : 8 ≤ m) (hmEven : Even m)
    (early : ∀ t < m, c t = chi t) (middle : c m = 0)
    (expansion : ∀ t < 2*m, c t = (m:F)-1 + (∑ j ∈ range t, c j) + extra c m t) :
    let w (d : ℕ) := if d ≤ 2*m then chi (2*m-d)*c (2*m-d)-1 else 0
    w m = 2 ∧ (∀ d, m < d → w d = 0) ∧
      (∀ d, 1 ≤ d → d < m → w d - w (d+1) = 2+chi d*(1+w (2*d)+w (2*d+1))) ∧
      w 1 = -c (2*m-1)-1 := by
  let w (d : ℕ) := if d ≤ 2*m then chi (2*m-d)*c (2*m-d)-1 else 0
  change w m = 2 ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [w]
    rw [if_pos (by omega), show 2*m-m=m by omega, middle, mul_zero]
    decide
  · intro d hd
    dsimp [w]
    split_ifs with h
    · rw [early _ (by omega), chi_sq, sub_self]
    · rfl
  · intro d hd hd'
    change w d-w (d+1) = 2+chi d*(1+w (2*d)+w (2*d+1))
    let s := m-d
    have hs : 1 ≤ s := by dsimp [s]; omega
    have hsm : s < m := by dsimp [s]; omega
    let t := 2*m-d
    have ht : t-1+1=t := by dsimp [t]; omega
    have htm : t=m+s := by dsimp [t,s]; omega
    have htm1 : t-1=m+(s-1) := by dsimp [t,s]; omega
    have hsum : c t = 2*c (t-1) + (extra c m t - extra c m (t-1)) := by
      have jump := block_step c m expansion (t-1) (by dsimp [t]; omega)
      rw [ht] at jump
      rw [jump]
      ring
    have eq := extra_diff c m s hs hsm early
    rw [← htm, ← htm1] at eq
    rw [eq] at hsum
    have chi_t : chi t = chi d := chi_complement (by omega)
    obtain ⟨p,hp⟩ := hmEven
    have chi_s : chi s = chi d := by
      have hh : m=2*p := by omega
      dsimp [s]
      rw [hh]
      exact chi_complement (by omega)
    have chi_t1 : chi (t-1) = -chi d := by
      have h := chi_succ (t-1)
      rw [ht, chi_t] at h
      rw [h, neg_neg]
    have near_even : w (2*d) = c (2*s) - 1 := by
      dsimp [w]
      rw [if_pos (by omega), show 2*m-2*d = 2*s by dsimp [s]; omega, chi_even, one_mul]
    have near_odd : w (2*d+1) = -c (2*s-1)-1 := by
      dsimp [w]
      rw [if_pos (by omega), show 2*m-(2*d+1) = 2*(s-1)+1 by dsimp [s]; omega,
        chi_odd, show 2*(s-1)+1 = 2*s-1 by omega, neg_one_mul]
    rw [near_even, near_odd]
    dsimp [w]
    rw [if_pos (by omega), if_pos (by omega), show 2*m-(d+1)=t-1 by dsimp [t]; omega]
    change (chi t*c t-1)-(chi (t-1)*c (t-1)-1) = _
    rw [chi_t, chi_t1, hsum, chi_s]
    have h3 : (3:F)=0 := by decide
    linear_combination -(chi_sq d) + (chi d*c (t-1)-1)*h3
  · dsimp [w]
    rw [if_pos (by omega), chi_complement (by omega), chi, pow_one, neg_one_mul]

private theorem shift_interval (f : ℕ → F) (a b k : ℕ) :
    (∑ j ∈ Icc (a+k) (b+k), f (j-k)) = ∑ j ∈ Icc a b, f j := by
  refine sum_bij (fun j _ => j-k) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj i hi eq
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    omega
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact ⟨i+k, mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
  · intros
    rfl

private theorem midpoint_sums (b : ℕ → F) (m : ℕ) (hm : 8 ≤ m) (hmEven : Even m)
    (early : ∀ t < m, b t = 1+chi t)
    (middle : b m = 1) (middle1 : b (m+1) = 0) (middle2 : b (m+2) = 2)
    (last : b (2*m-1) = ∑ j ∈ Icc 1 m, b (2*m-1-j)*b (j-1)) :
    (∑ j ∈ Icc 1 m, b (2*m-j)*b j) = b (2*m-1)-1 ∧
      (∑ j ∈ Icc 2 m, b (2*m+1-j)*b (j+1)) = b (2*m-1)-1 := by
  obtain ⟨r, hr⟩ := hmEven
  have hEven : b (m-2) = 2 := by
    rw [early _ (by omega), show m-2=2*(r-1) by omega, chi_even]
    decide
  have hOdd : b (m-1) = 0 := by
    rw [early _ (by omega), show m-1=2*(r-1)+1 by omega, chi_odd]
    decide
  have hOne : b 1 = 0 := by rw [early _ (by omega)]; decide
  have later {j : ℕ} (hj : j+2 < m) : b (j+2) = b j := by
    rw [early _ hj, early _ (by omega), chi_succ (j+1), chi_succ j, neg_neg]
  let P (j : ℕ) := b (2*m-j)*b (j-2)
  let Q (j : ℕ) := b (2*m-j)*b j
  let R (j : ℕ) := b (2*m-j)*b (j+2)
  have last_shift : (∑ j ∈ Icc 1 m, b (2*m-1-j)*b (j-1)) = ∑ j ∈ Icc 2 (m+1), P j := by
    rw [← shift_interval (fun j => b (2*m-1-j)*b (j-1)) 1 m 1]
    apply sum_congr rfl
    intro j hj
    have hl := (mem_Icc.mp hj).1
    dsimp [P]
    rw [show 2*m-1-(j-1)=2*m-j by omega, show j-1-1=j-2 by omega]
  have last_crop : (∑ j ∈ Icc 2 (m+1), P j) = ∑ j ∈ Icc 2 m, P j := by
    rw [sum_Icc_succ_top (by omega : 2 ≤ m+1), show P (m+1)=0 by
      dsimp [P]; rw [show 2*m-(m+1)=m-1 by omega, hOdd, zero_mul], add_zero]
  have last_pad : (∑ j ∈ Icc 2 m, P j) =
      ∑ j ∈ Icc 1 m, (if j=1 then 0 else P j) := by
    have h : (∑ j ∈ Icc 2 m, (if j=1 then 0 else P j)) =
        ∑ j ∈ Icc 2 m, P j := by
      apply sum_congr rfl
      intro j hj
      exact if_neg (by have := (mem_Icc.mp hj).1; omega)
    rw [← h]
    apply sum_subset (Icc_subset_Icc (by omega) le_rfl)
    intro j hj hnot
    have h_eq : j=1 := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      by_contra h
      exact hnot (mem_Icc.mpr ⟨by omega, hu⟩)
    simp [h_eq]
  have diff0 (j : ℕ) (hj : j ∈ Icc 1 m) :
      Q j-(if j=1 then 0 else P j) = if j=m then -1 else 0 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    by_cases h1 : j=1
    · subst j
      simp [Q,hOne,show 1≠m by omega]
    · rw [if_neg h1]
      by_cases h2 : j=m
      · subst j
        rw [if_pos rfl]
        dsimp [P,Q]
        rw [show 2*m-m=m by omega,middle,hEven]
        decide
      · rw [if_neg h2]
        dsimp [P,Q]
        rw [← show b j=b (j-2) from by simpa [show j-2+2=j by omega] using later (j:=j-2) (by omega), sub_self]
  have q0 : (∑ j ∈ Icc 1 m, Q j) = b (2*m-1)-1 := by
    have sub := sum_congr rfl diff0
    rw [sum_sub_distrib, ← last_pad, ← last_crop, ← last_shift, ← last,
      sum_ite_eq', if_pos (mem_Icc.mpr ⟨by omega,le_rfl⟩)] at sub
    exact eq_add_of_sub_eq sub ▸ by ring
  refine ⟨q0, ?_⟩
  have shift : (∑ j ∈ Icc 2 m, b (2*m+1-j)*b (j+1)) = ∑ j ∈ Icc 1 (m-1), R j := by
    calc
      _ = ∑ j ∈ Icc (1+1) ((m-1)+1), R (j-1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        apply sum_congr rfl
        intro j hj
        have hl := (mem_Icc.mp hj).1
        dsimp [R]
        rw [show 2*m+1-j=2*m-(j-1) by omega, show j-1+2=j+1 by omega]
      _ = _ := shift_interval R 1 (m-1) 1
  have shifted_pad : (∑ j ∈ Icc 1 (m-1), R j) =
      ∑ j ∈ Icc 1 m, (if j=m then 0 else R j) := by
    have h : (∑ j ∈ Icc 1 (m-1), (if j=m then 0 else R j)) =
        ∑ j ∈ Icc 1 (m-1), R j := by
      apply sum_congr rfl
      intro j hj
      exact if_neg (by have := (mem_Icc.mp hj).2; omega)
    rw [← h]
    apply sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _))
    intro j hj hnot
    have h_eq : j=m := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      by_contra h
      exact hnot (mem_Icc.mpr ⟨hl, by omega⟩)
    simp [h_eq]
  have diff1 (j : ℕ) (hj : j ∈ Icc 1 m) :
      Q j-(if j=m then 0 else R j) = (if j=m then 1 else 0)+(if j=m-2 then 2 else 0) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    by_cases h0 : j=m
    · subst j
      rw [if_pos rfl, if_pos rfl, if_neg (by omega : m ≠ m-2)]
      dsimp [Q]
      rw [show 2*m-m=m by omega,middle]
      decide
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : j=m-1
      · subst j
        rw [if_neg (by omega : m-1 ≠ m-2)]
        dsimp [Q,R]
        rw [show m-1+2=m+1 by omega,middle1,hOdd]
        ring
      · by_cases h2 : j=m-2
        · subst j
          rw [if_pos rfl]
          dsimp [Q,R]
          rw [show 2*m-(m-2)=m+2 by omega, show m-2+2=m by omega,middle2,middle,hEven]
          decide
        · rw [if_neg h2]
          dsimp [Q,R]
          rw [later (by omega), sub_self, zero_add]
  have sub := sum_congr rfl diff1
  rw [sum_sub_distrib, ← shifted_pad, ← shift, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_Icc.mpr ⟨by omega, le_rfl⟩), if_pos (mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩)] at sub
  have h3 : ((1:F)+2)=0 := by decide
  rw [h3, sub_eq_zero] at sub
  exact sub.symm.trans q0

/-- There is no characteristic-three sequence satisfying both critical
Somos equations if the normalized reverse recurrence vanishes at one. -/
theorem modular_impossible (m : ℕ) (hm : 8 ≤ m) (hmEven : Even m) (hmF : (m:F)=2)
    (u : ℕ → ZMod 3)
    (solve : ∀ w : ℕ → ZMod 3,
      w m = 2 → (∀ d, m < d → w d = 0) →
      (∀ d, 1 ≤ d → d < m →
        w d - w (d + 1) = 2 + (-1 : ZMod 3)^d * (1 + w (2*d) + w (2*d+1))) → w 1 = 0)
    (init : ∀ i < 2*m, u i = 1)
    (recurrence : ∀ i, 2*m ≤ i → i ≤ 4*m+1 →
      u i*u (i-2*m) = ∑ j ∈ Icc 1 m, u (i-j)*u (i-2*m+j)) : False := by
  let b (t : ℕ) := u (2*m+t)
  let c (t : ℕ) := b t-1
  let w (d : ℕ) := if d ≤ 2*m then chi (2*m-d)*c (2*m-d)-1 else 0
  have exp : ∀ t < 2*m, c t = (m:F)-1+(∑ j ∈ range t, c j)+extra c m t :=
    fun t ht => prefix_expansion u m init recurrence t ht
  have early := early_values c m hmF (by omega) exp
  obtain ⟨cm,cm1,cm2⟩ := near_values c m hm hmEven early exp
  obtain ⟨base,tail,hrec,atOne⟩ := normalized c m hm hmEven early cm exp
  change w m = 2 at base
  change ∀ d, m < d → w d = 0 at tail
  change ∀ d, 1 ≤ d → d < m → w d-w (d+1) = 2+chi d*(1+w (2*d)+w (2*d+1)) at hrec
  change w 1 = -c (2*m-1)-1 at atOne
  have w0 : w 1 = 0 := solve w base tail hrec
  have blast : b (2*m-1)=0 := by
    rw [w0] at atOne
    dsimp [c] at atOne
    linear_combination atOne
  have earlyB (t : ℕ) (ht : t < m) : b t = 1+chi t := by
    have h := early t ht
    dsimp [c] at h
    linear_combination h
  have midB : b m = 1 := by dsimp [c] at cm; linear_combination cm
  have midB1 : b (m+1)=0 := by
    dsimp [c] at cm1
    have h3 : (3:F)=0 := by decide
    linear_combination cm1 + h3
  have midB2 : b (m+2)=2 := by dsimp [c] at cm2; linear_combination cm2
  have b0 : b 0 = 2 := by rw [earlyB 0 (by omega), chi]; decide
  have b1 : b 1 = 0 := by rw [earlyB 1 (by omega), chi]; decide
  have b2 : b 2 = 2 := by rw [earlyB 2 (by omega), chi]; decide
  change ∀ i, 2*m ≤ i → i ≤ 4*m+1 → u i*u (i-2*m) =
    ∑ j ∈ Icc 1 m, u (i-j)*u (i-2*m+j) at recurrence
  have last : b (2*m-1) = ∑ j ∈ Icc 1 m, b (2*m-1-j)*b (j-1) := by
    have h := recurrence (4*m-1) (by omega) (by omega)
    change ∀ i < 2*m, u i=1 at init
    rw [show 4*m-1-2*m=2*m-1 by omega, init (2*m-1) (by omega), mul_one] at h
    dsimp [b]
    rw [show 2*m+(2*m-1)=4*m-1 by omega, h]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    rw [show 4*m-1-j = 2*m+(2*m-1-j) by omega, show 2*m-1+j=2*m+(j-1) by omega]
  obtain ⟨q0,q1⟩ := midpoint_sums b m hm hmEven earlyB midB midB1 midB2 last
  have minus_one : (0:F)-1=2 := by decide
  rw [blast, minus_one] at q0 q1
  have h0 := recurrence (4*m) (by omega) (by omega)
  have recon0 : (∑ j ∈ Icc 1 m, u (4*m-j)*u (4*m-2*m+j)) = 2 := by
    rw [← q0]
    apply sum_congr rfl
    intro j hj
    have hu := (mem_Icc.mp hj).2
    dsimp [b]
    rw [show 4*m-j=2*m+(2*m-j) by omega, show 4*m-2*m+j=2*m+j by omega]
  have denom0 : u (4*m-2*m)=2 := by rw [show 4*m-2*m=2*m+0 by omega]; exact b0
  rw [denom0, recon0] at h0
  have value0 : u (4*m)=1 := mul_right_cancel₀ (by decide : (2:F) ≠ 0) (h0.trans (one_mul 2).symm)
  have h1 := recurrence (4*m+1) (by omega) le_rfl
  have denom1 : u (4*m+1-2*m) = 0 := by rw [show 4*m+1-2*m=2*m+1 by omega]; exact b1
  rw [denom1, mul_zero] at h1
  let f (j : ℕ) := u (4*m+1-j) * u (4*m+1-2*m+j)
  change (0:F) = ∑ j ∈ Icc 1 m, f j at h1
  have head : insert 1 (Icc 2 m) = Icc 1 m := by
    ext j
    simp only [mem_insert, mem_Icc]
    omega
  rw [← head, sum_insert (by simp : 1 ∉ Icc 2 m)] at h1
  have recon1 : (∑ j ∈ Icc 2 m, f j) = 2 := by
    rw [← q1]
    apply sum_congr rfl
    intro j hj
    have hu := (mem_Icc.mp hj).2
    dsimp [f,b]
    rw [show 4*m+1-j=2*m+(2*m+1-j) by omega,
      show 4*m+1-2*m+j=2*m+(j+1) by omega]
  have oneTerm : f 1 = 2 := by
    dsimp [f]
    rw [show 4*m+1-2*m+1=2*m+2 by omega, value0]
    rw [show u (2*m+2)=2 from b2, one_mul]
  rw [oneTerm, recon1] at h1
  exact (by decide : (0:F) ≠ 2+2) h1

end SomosProgressionBlock

/-- The order `4^(k+2)*t`, for odd `t` congruent to one modulo three,
cannot satisfy both critical Somos equations in characteristic three. -/
theorem somos_progression_modular_impossible (k t : ℕ) (htOdd : Odd t) (htMod : t % 3 = 1)
    (u : ℕ → ZMod 3)
    (init : ∀ i < 2*(2*4^(k+1)*t), u i = 1)
    (recurrence : ∀ i, 2*(2*4^(k+1)*t) ≤ i → i ≤ 4*(2*4^(k+1)*t)+1 →
      u i*u (i-2*(2*4^(k+1)*t)) =
        ∑ j ∈ Finset.Icc 1 (2*4^(k+1)*t), u (i-j)*u (i-2*(2*4^(k+1)*t)+j)) : False := by
  let m := 2*4^(k+1)*t
  have htpos : 0 < t := by obtain ⟨j,hj⟩ := htOdd; omega
  have hpow : 0 < (4:ℕ)^k := by positivity
  have h4 : 4 ≤ (4:ℕ)^(k+1) := by rw [pow_succ]; omega
  have hm : 8 ≤ m := by
    calc
      8 ≤ 2*4^(k+1)*1 := by omega
      _ ≤ m := Nat.mul_le_mul_left _ (by omega)
  have hmEven : Even m := ⟨4^(k+1)*t, by dsimp [m]; ring⟩
  have hmF : (m : ZMod 3) = 2 := by
    dsimp [m]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hf : (4 : ZMod 3) = 1 := by decide
    have ht : (t : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' t 1 3).mpr htMod
    rw [hf, one_pow, mul_one, ht, mul_one]
  exact SomosProgressionBlock.modular_impossible m hm hmEven hmF u
    (SomosProgressionWeights.progression_recurrence_zero k t htOdd) init recurrence

namespace OMA.R_oeis_a030127_R2_H3_R1

private theorem checkedOrder_not_integral {n : ℕ} (hn : 8 ≤ n) {S : ℕ → ℚ}
    (init : ∀ i < n, S i = 1)
    (rec : ∀ i, n ≤ i → S i = (∑ j ∈ Finset.Icc 1 (n / 2), S (i - j) * S (i - n + j)) / S (i - n))
    (cert : SomosChecks.HasCertificate n) :
    ¬ ((∃ z : ℤ, S (2 * n) = z) ∧ (∃ z : ℤ, S (2 * n + 1) = z)) := by
  intro h
  have hz (i : ℕ) (hi : i ≤ 2 * n + 1) : ∃ z : ℤ, S i = z := by
    by_cases hlt : i < 2 * n
    · exact HannaSomos.Common.integral_before hn init rec i hlt
    · have heq : i = 2 * n ∨ i = 2 * n + 1 := by omega
      rcases heq with rfl | rfl
      · exact h.1
      · exact h.2
  obtain ⟨late, data, ok⟩ := cert
  exact SomosChecks.checked_obstruction hn ok init rec hz (HannaSomos.Common.positive hn init rec)

private theorem progression_not_integral (k t : ℕ) (htOdd : Odd t) (htMod : t % 3 = 1)
    {S : ℕ → ℚ} :
    let n := 2 * (2 * 4 ^ (k + 1) * t)
    (∀ i < n, S i = 1) →
    (∀ i, n ≤ i → S i = SomosChecks.numerator n i S / S (i - n)) →
    ¬ ((∃ z : ℤ, S (2 * n) = z) ∧ (∃ z : ℤ, S (2 * n + 1) = z)) := by
  let n := 2 * (2 * 4 ^ (k + 1) * t)
  change (∀ i < n, S i = 1) →
    (∀ i, n ≤ i → S i = SomosChecks.numerator n i S / S (i - n)) →
    ¬ ((∃ z : ℤ, S (2 * n) = z) ∧ (∃ z : ℤ, S (2 * n + 1) = z))
  intro init rec h
  have h4 : 4 ≤ (4 : ℕ) ^ (k + 1) := by
    rw [pow_succ]
    have hp : 0 < (4 : ℕ) ^ k := pow_pos (by decide) _
    omega
  have ht : 1 ≤ t := by obtain ⟨j,hj⟩ := htOdd; omega
  have hmul := Nat.mul_le_mul_left (2 * 4 ^ (k + 1)) ht
  have hn : 8 ≤ n := by dsimp [n]; rw [mul_one] at hmul; omega
  have hz (i : ℕ) (hi : i ≤ 2 * n + 1) : ∃ z : ℤ, S i = z := by
    by_cases hlt : i < 2 * n
    · exact HannaSomos.Common.integral_before hn init rec i hlt
    · have heq : i = 2 * n ∨ i = 2 * n + 1 := by omega
      rcases heq with rfl | rfl
      · exact h.1
      · exact h.2
  obtain ⟨u, hinit, hm⟩ := SomosChecks.modular_sequence (q := 3) hn init rec hz
    (HannaSomos.Common.positive hn init rec)
  apply somos_progression_modular_impossible k t htOdd htMod u hinit
  intro i hi hu
  have hhalf : n / 2 = 2 * 4 ^ (k + 1) * t := by dsimp [n]; omega
  have hun : i ≤ 2 * n + 1 := by dsimp [n]; omega
  simpa only [SomosChecks.numerator, hhalf, n] using hm i hi hun

/-- The remaining even orders, with the verified progression family removed. -/
def H1 : Prop := ∀ n : ℕ, 64 < n → Even n → ¬ 12 ∣ n → n % 6 ≠ 5 →
  (∀ k t : ℕ, Odd t → t % 3 = 1 → n ≠ 2 * (2 * 4 ^ (k + 1) * t)) →
  ∀ S : ℕ → ℚ, (∀ i, i < n → S i = 1) →
    (∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n / 2), S (m - j) * S (m - n + j)) / S (m - n)) →
    ¬ ((∃ z : ℤ, S (2 * n) = z) ∧ (∃ z : ℤ, S (2 * n + 1) = z))

/-- The remaining odd orders. -/
def H2 : Prop := ∀ n : ℕ, 64 < n → Odd n → ¬ 12 ∣ n → n % 6 ≠ 5 →
  ∀ S : ℕ → ℚ, (∀ i, i < n → S i = 1) →
    (∀ m, n ≤ m → S m = (∑ j ∈ Finset.Icc 1 (n / 2), S (m - j) * S (m - n + j)) / S (m - n)) →
    ¬ ((∃ z : ℤ, S (2 * n) = z) ∧ (∃ z : ℤ, S (2 * n + 1) = z))

theorem main : H1 → H2 → OMA.R_oeis_a030127_R2.H3 := by
  intro evenTail oddTail n hn h12 h6 S init rec
  by_cases hbound : n ≤ 64
  · exact checkedOrder_not_integral hn init rec (SomosChecks.checkedRange n hn hbound)
  have hlarge := lt_of_not_ge hbound
  rcases Nat.even_or_odd n with h | h
  · by_cases hfam : ∃ k t : ℕ, Odd t ∧ t % 3 = 1 ∧ n = 2 * (2 * 4 ^ (k + 1) * t)
    · obtain ⟨k, t, ho, hm, rfl⟩ := hfam
      exact progression_not_integral k t ho hm init rec
    · exact evenTail n hlarge h h12 h6 (fun k t ho hm heq => hfam ⟨k, t, ho, hm, heq⟩) S init rec
  · exact oddTail n hlarge h h12 h6 S init rec

end OMA.R_oeis_a030127_R2_H3_R1
