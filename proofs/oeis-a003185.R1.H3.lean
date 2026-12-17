import OMAReductions.R_oeis_a003185_R1

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups
open OnePoint

namespace Gamma0Cusps96

/-!
Left cosets are distinguished by the projective direction of the first
column modulo 96. The q0 are ordered by the 48 directions modulo
32 and the 4 directions modulo 3. Each listed matrix has determinant one.
-/

private structure Entries where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def q0 : Array Entries :=
  #[⟨1, 0, 0, 1⟩, ⟨1, 0, -32, 1⟩, ⟨1, 0, 32, 1⟩,
    ⟨33, -1, -32, 1⟩, ⟨1, 0, 33, 1⟩, ⟨1, -1, 1, 0⟩,
    ⟨1, 0, -31, 1⟩, ⟨33, -1, 1, 0⟩, ⟨1, 0, -30, 1⟩,
    ⟨1, 0, 34, 1⟩, ⟨1, 0, 2, 1⟩, ⟨33, -1, 34, -1⟩,
    ⟨1, 0, 3, 1⟩, ⟨1, 0, -29, 1⟩, ⟨1, 0, 35, 1⟩,
    ⟨33, 8, -29, -7⟩, ⟨1, 0, 36, 1⟩, ⟨1, 0, 4, 1⟩,
    ⟨1, 0, -28, 1⟩, ⟨33, 8, 4, 1⟩, ⟨1, 0, -27, 1⟩,
    ⟨1, 0, 37, 1⟩, ⟨1, 0, 5, 1⟩, ⟨33, 8, 37, 9⟩,
    ⟨1, 0, 6, 1⟩, ⟨1, 0, -26, 1⟩, ⟨1, 0, 38, 1⟩,
    ⟨33, 14, -26, -11⟩, ⟨1, 0, 39, 1⟩, ⟨1, 0, 7, 1⟩,
    ⟨1, 0, -25, 1⟩, ⟨33, 14, 7, 3⟩, ⟨1, 0, -24, 1⟩,
    ⟨1, 0, 40, 1⟩, ⟨1, 0, 8, 1⟩, ⟨33, 14, 40, 17⟩,
    ⟨1, 0, 9, 1⟩, ⟨1, 0, -23, 1⟩, ⟨1, 0, 41, 1⟩,
    ⟨33, -10, -23, 7⟩, ⟨1, 0, 42, 1⟩, ⟨1, 0, 10, 1⟩,
    ⟨1, 0, -22, 1⟩, ⟨33, -10, 10, -3⟩, ⟨1, 0, -21, 1⟩,
    ⟨1, 0, 43, 1⟩, ⟨1, 0, 11, 1⟩, ⟨33, -10, 43, -13⟩,
    ⟨1, 0, 12, 1⟩, ⟨1, 0, -20, 1⟩, ⟨1, 0, 44, 1⟩,
    ⟨33, 5, -20, -3⟩, ⟨1, 0, 45, 1⟩, ⟨1, 0, 13, 1⟩,
    ⟨1, 0, -19, 1⟩, ⟨33, 5, 13, 2⟩, ⟨1, 0, -18, 1⟩,
    ⟨1, 0, 46, 1⟩, ⟨1, 0, 14, 1⟩, ⟨33, 5, 46, 7⟩,
    ⟨1, 0, 15, 1⟩, ⟨1, 0, -17, 1⟩, ⟨1, 0, 47, 1⟩,
    ⟨33, 2, -17, -1⟩, ⟨1, 0, -48, 1⟩, ⟨1, 0, 16, 1⟩,
    ⟨1, 0, -16, 1⟩, ⟨33, 2, 16, 1⟩, ⟨1, 0, -15, 1⟩,
    ⟨1, 0, -47, 1⟩, ⟨1, 0, 17, 1⟩, ⟨33, -7, -47, 10⟩,
    ⟨1, 0, 18, 1⟩, ⟨1, 0, -14, 1⟩, ⟨1, 0, -46, 1⟩,
    ⟨33, -7, -14, 3⟩, ⟨1, 0, -45, 1⟩, ⟨1, 0, 19, 1⟩,
    ⟨1, 0, -13, 1⟩, ⟨33, -7, 19, -4⟩, ⟨1, 0, -12, 1⟩,
    ⟨1, 0, -44, 1⟩, ⟨1, 0, 20, 1⟩, ⟨33, -7, 52, -11⟩,
    ⟨1, 0, 21, 1⟩, ⟨1, 0, -11, 1⟩, ⟨1, 0, -43, 1⟩,
    ⟨-63, 23, -11, 4⟩, ⟨1, 0, -42, 1⟩, ⟨1, 0, 22, 1⟩,
    ⟨1, 0, -10, 1⟩, ⟨-63, 20, 22, -7⟩, ⟨1, 0, -9, 1⟩,
    ⟨1, 0, -41, 1⟩, ⟨1, 0, 23, 1⟩, ⟨33, -4, -41, 5⟩,
    ⟨1, 0, 24, 1⟩, ⟨1, 0, -8, 1⟩, ⟨1, 0, -40, 1⟩,
    ⟨33, -4, -8, 1⟩, ⟨1, 0, -39, 1⟩, ⟨1, 0, 25, 1⟩,
    ⟨1, 0, -7, 1⟩, ⟨33, -4, 25, -3⟩, ⟨1, 0, -6, 1⟩,
    ⟨1, 0, -38, 1⟩, ⟨1, 0, 26, 1⟩, ⟨33, -13, -38, 15⟩,
    ⟨1, 0, 27, 1⟩, ⟨1, 0, -5, 1⟩, ⟨1, 0, -37, 1⟩,
    ⟨33, -13, -5, 2⟩, ⟨1, 0, -36, 1⟩, ⟨1, 0, 28, 1⟩,
    ⟨1, 0, -4, 1⟩, ⟨33, -13, 28, -11⟩, ⟨1, 0, -3, 1⟩,
    ⟨1, 0, -35, 1⟩, ⟨1, 0, 29, 1⟩, ⟨33, -16, -35, 17⟩,
    ⟨1, 0, 30, 1⟩, ⟨1, 1, -2, -1⟩, ⟨1, 0, -34, 1⟩,
    ⟨33, 17, -2, -1⟩, ⟨1, 0, -33, 1⟩, ⟨1, 0, 31, 1⟩,
    ⟨1, 1, -1, 0⟩, ⟨33, -16, 31, -15⟩, ⟨-32, -1, 33, 1⟩,
    ⟨-32, -1, 1, 0⟩, ⟨-32, -1, -31, -1⟩, ⟨0, -1, 1, 0⟩,
    ⟨34, 1, 33, 1⟩, ⟨34, -1, 1, 0⟩, ⟨34, 11, -31, -10⟩,
    ⟨-30, -1, 1, 0⟩, ⟨4, -1, 33, -8⟩, ⟨4, -1, 1, 0⟩,
    ⟨4, -1, -31, 8⟩, ⟨36, -1, 1, 0⟩, ⟨-26, 11, 33, -14⟩,
    ⟨-26, -1, 1, 0⟩, ⟨-26, -5, -31, -6⟩, ⟨6, -1, 1, 0⟩,
    ⟨40, -17, 33, -14⟩, ⟨40, -1, 1, 0⟩, ⟨40, -9, -31, 7⟩,
    ⟨-24, -1, 1, 0⟩, ⟨10, 3, 33, 10⟩, ⟨10, -1, 1, 0⟩,
    ⟨10, 1, -31, -3⟩, ⟨42, -1, 1, 0⟩, ⟨-20, 3, 33, -5⟩,
    ⟨-20, -1, 1, 0⟩, ⟨-20, -9, -31, -14⟩, ⟨12, -1, 1, 0⟩,
    ⟨46, -7, 33, -5⟩, ⟨46, -1, 1, 0⟩, ⟨46, 3, -31, -2⟩,
    ⟨-18, -1, 1, 0⟩, ⟨16, -1, 33, -2⟩, ⟨16, -1, 1, 0⟩,
    ⟨16, -1, -31, 2⟩, ⟨-48, -1, 1, 0⟩, ⟨-14, -3, 33, 7⟩,
    ⟨-14, -1, 1, 0⟩, ⟨-14, 5, -31, 11⟩, ⟨18, -1, 1, 0⟩,
    ⟨52, 11, 33, 7⟩, ⟨-44, -1, 1, 0⟩, ⟨-44, -17, -31, -12⟩,
    ⟨-12, -1, 1, 0⟩, ⟨22, 7, -63, -20⟩, ⟨22, -1, 1, 0⟩,
    ⟨22, 5, -31, -7⟩, ⟨-42, -1, 1, 0⟩, ⟨-8, -1, 33, 4⟩,
    ⟨-8, -1, 1, 0⟩, ⟨-8, -1, -31, -4⟩, ⟨24, -1, 1, 0⟩,
    ⟨-38, -15, 33, 13⟩, ⟨-38, -1, 1, 0⟩, ⟨-38, -11, -31, -9⟩,
    ⟨-6, -1, 1, 0⟩, ⟨28, 11, 33, 13⟩, ⟨28, -1, 1, 0⟩,
    ⟨28, -9, -31, 10⟩, ⟨-36, -1, 1, 0⟩, ⟨-2, -1, 33, 16⟩,
    ⟨-2, -1, 1, 0⟩, ⟨-2, 1, -31, 15⟩, ⟨30, -1, 1, 0⟩]

private def q1 (i : Fin 192) : Entries := q0.getD i.val ⟨1, 0, 0, 1⟩

private def q2 (a c : ℤ) (i : Fin 192) : ZMod 96 :=
  (a : ZMod 96) * ((q1 i).c : ZMod 96) - (c : ZMod 96) * ((q1 i).a : ZMod 96)

private theorem q3 : ∀ i : Fin 192, (q1 i).a * (q1 i).d -
    (q1 i).b * (q1 i).c = 1 := by
  decide +kernel

private def q4 (i : Fin 192) : SL(2, ℤ) :=
  ⟨!![(q1 i).a, (q1 i).b; (q1 i).c, (q1 i).d], by
    simpa [Matrix.det_fin_two] using q3 i⟩

private def q5 (m p j : ℕ) : ℕ × ℕ :=
  if j < m then (1, j) else (p * (j - m), 1)

private def q6 (m p : ℕ) (hm : 0 < m) (a c : Fin m) : Fin (m + m / p) :=
  let j := ((List.range (m + m / p)).find? fun j =>
    let (u, v) := q5 m p j
    (a.val * v) % m == (c.val * u) % m).getD 0
  ⟨j % (m + m / p), Nat.mod_lt _ (hm.trans_le (Nat.le_add_right m (m / p)))⟩

private def q7 (m p : ℕ) (a c : ℤ) (j : ℕ) : ℤ :=
  a * (q5 m p j).2 - c * (q5 m p j).1

private def q8 (i : Fin 192) : Fin 48 := ⟨i.val / 4, by omega⟩
private def q9 (i : Fin 192) : Fin 4 := ⟨i.val % 4, by omega⟩
private def q10 (i : Fin 48) (j : Fin 4) : Fin 192 := ⟨4 * i.val + j.val, by omega⟩

private theorem q11 (i : Fin 48) (j : Fin 4) : q8 (q10 i j) = i := by
  apply Fin.ext
  change (4 * i.val + j.val) / 4 = i.val
  omega

private theorem q12 (i : Fin 48) (j : Fin 4) : q9 (q10 i j) = j := by
  apply Fin.ext
  change (4 * i.val + j.val) % 4 = j.val
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem q13 : ∀ i : Fin 192,
    let r := q5 32 2 (q8 i).val
    let s := q5 3 3 (q9 i).val
    (q1 i).a ≡ (r.1 : ℤ) [ZMOD 32] ∧ (q1 i).c ≡ (r.2 : ℤ) [ZMOD 32] ∧
    (q1 i).a ≡ (s.1 : ℤ) [ZMOD 3] ∧ (q1 i).c ≡ (s.2 : ℤ) [ZMOD 3] := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem q14 : ∀ a c : Fin 32,
    (32 : ℤ) ∣ q7 32 2 a.val c.val (q6 32 2 (by decide) a c).val := by
  decide +kernel

private theorem q15 : ∀ a c : Fin 3,
    (3 : ℤ) ∣ q7 3 3 a.val c.val (q6 3 3 (by decide) a c).val := by
  decide +kernel

private theorem q16 (a c : ℤ) (i : Fin 192) :
    q2 a c i = 0 ↔ (96 : ℤ) ∣ a * (q1 i).c - c * (q1 i).a := by
  have hlevel : ((96 : ℕ) : ℤ) = (96 : ℤ) := by norm_num
  simpa only [q2, Int.cast_sub, Int.cast_mul, hlevel] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a * (q1 i).c - c * (q1 i).a) 96)

private def q17 (m : ℕ) (hm : 0 < m) (a : ℕ) : Fin m :=
  ⟨a % m, Nat.mod_lt _ hm⟩

private theorem q18 (m : ℕ) (hm : 0 < m) (a : ℕ) :
    (a : ℤ) ≡ ((q17 m hm a).val : ℤ) [ZMOD m] := by
  rw [Int.natCast_modEq_iff]
  change a % m = (a % m) % m
  rw [Nat.mod_mod]

set_option maxRecDepth 32768 in
private theorem q19 (a c : Fin 96) : ∃ i : Fin 192, q2 a.val c.val i = 0 := by
  let a32 := q17 32 (by decide) a.val
  let c32 := q17 32 (by decide) c.val
  let a3 := q17 3 (by decide) a.val
  let c3 := q17 3 (by decide) c.val
  let r := q6 32 2 (by decide) a32 c32
  let s := q6 3 3 (by decide) a3 c3
  let i := q10 r s
  refine ⟨i, (q16 _ _ _).mpr ?_⟩
  have hi := q13 i
  dsimp only at hi
  rw [show q8 i = r from q11 r s,
      show q9 i = s from q12 r s] at hi
  have h32 : (32 : ℤ) ∣ (a.val : ℤ) * (q1 i).c - (c.val : ℤ) * (q1 i).a := by
    have h := ((q18 32 (by decide) a.val).mul hi.2.1).sub
      ((q18 32 (by decide) c.val).mul hi.1)
    exact h.dvd_iff.mpr (q14 a32 c32)
  have h3 : (3 : ℤ) ∣ (a.val : ℤ) * (q1 i).c - (c.val : ℤ) * (q1 i).a := by
    have h := ((q18 3 (by decide) a.val).mul hi.2.2.2).sub
      ((q18 3 (by decide) c.val).mul hi.2.2.1)
    exact h.dvd_iff.mpr (q15 a3 c3)
  omega

private lemma q20 (g h : SL(2, ℤ)) :
    (QuotientGroup.mk g : SL(2, ℤ) ⧸ Gamma0 96) = QuotientGroup.mk h ↔
      (g 0 0 : ZMod 96) * (h 1 0 : ZMod 96) - (g 1 0 : ZMod 96) * (h 0 0 : ZMod 96) = 0 := by
  rw [QuotientGroup.eq, Gamma0_mem]
  change ((((g⁻¹).1 * h.1) 1 0 : ℤ) : ZMod 96) = 0 ↔ _
  rw [(Matrix.two_mul_expl (g⁻¹).1 h.1).2.2.1, SL2_inv_expl]
  change (((-(g 1 0) * h 0 0 + g 0 0 * h 1 0 : ℤ) : ZMod 96) = 0) ↔ _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, neg_mul, sub_eq_add_neg, add_comm]

private def q21 (x : ℤ) : Fin 96 := ⟨(x : ZMod 96).val, ZMod.val_lt _⟩

private theorem q22 (x : ℤ) : ((q21 x).val : ZMod 96) = (x : ZMod 96) := by
  exact ZMod.natCast_zmod_val (x : ZMod 96)

private def q23 : Array ℕ := #[0, 1, 4, 5, 8, 9, 16, 17, 32, 33, 48, 49, 64, 65, 96, 97]

private def q24 : Array (ℕ × ℕ) :=
  #[(0, 0), (1, 0), (1, 2), (1, 1), (2, 0), (3, 0), (3, 32), (3, 64),
    (4, 0), (5, 0), (5, 8), (5, 16), (2, 22), (3, 54), (3, 86), (3, 22),
    (6, 0), (7, 0), (7, 2), (7, 4), (2, 20), (3, 84), (3, 20), (3, 52),
    (4, 3), (5, 3), (5, 11), (5, 19), (2, 10), (3, 42), (3, 74), (3, 10),
    (8, 0), (9, 0), (9, 2), (9, 1), (2, 8), (3, 72), (3, 8), (3, 40),
    (4, 2), (5, 18), (5, 2), (5, 10), (2, 30), (3, 30), (3, 62), (3, 94),
    (10, 0), (11, 0), (11, 2), (11, 4), (2, 28), (3, 60), (3, 92), (3, 28),
    (4, 5), (5, 21), (5, 5), (5, 13), (2, 18), (3, 18), (3, 50), (3, 82),
    (12, 0), (13, 0), (13, 2), (13, 1), (2, 16), (3, 48), (3, 80), (3, 16),
    (4, 4), (5, 12), (5, 20), (5, 4), (2, 6), (3, 6), (3, 38), (3, 70),
    (6, 1), (7, 3), (7, 5), (7, 1), (2, 4), (3, 36), (3, 68), (3, 4),
    (4, 7), (5, 15), (5, 23), (5, 7), (2, 26), (3, 90), (3, 26), (3, 58),
    (14, 0), (15, 0), (15, 2), (15, 1), (2, 24), (3, 24), (3, 56), (3, 88),
    (4, 6), (5, 6), (5, 14), (5, 22), (2, 14), (3, 78), (3, 14), (3, 46),
    (10, 1), (11, 3), (11, 5), (11, 1), (2, 12), (3, 12), (3, 44), (3, 76),
    (4, 1), (5, 9), (5, 17), (5, 1), (2, 2), (3, 66), (3, 2), (3, 34),
    (2, 1), (3, 33), (3, 65), (3, 1), (2, 31), (3, 63), (3, 95), (3, 31),
    (2, 29), (3, 93), (3, 29), (3, 61), (2, 27), (3, 27), (3, 59), (3, 91),
    (2, 25), (3, 57), (3, 89), (3, 25), (2, 23), (3, 87), (3, 23), (3, 55),
    (2, 21), (3, 21), (3, 53), (3, 85), (2, 19), (3, 51), (3, 83), (3, 19),
    (2, 17), (3, 81), (3, 17), (3, 49), (2, 15), (3, 15), (3, 47), (3, 79),
    (2, 13), (3, 45), (3, 77), (3, 13), (2, 11), (3, 75), (3, 11), (3, 43),
    (2, 9), (3, 9), (3, 41), (3, 73), (2, 7), (3, 39), (3, 71), (3, 7),
    (2, 5), (3, 69), (3, 5), (3, 37), (2, 3), (3, 3), (3, 35), (3, 67)]

private def q25 (i : Fin 16) : Fin 192 :=
  ⟨q23.getD i.val 0 % 192, by omega⟩

private def q26 (i : Fin 192) : Fin 16 :=
  ⟨(q24.getD i.val (0, 0)).1 % 16, by omega⟩

private def q27 (i : Fin 192) : ℤ := (q24.getD i.val (0, 0)).2

private def q28 (g h : SL(2, ℤ)) (z : ℤ) : ℤ :=
  (g 0 0 + z * g 1 0) * h 1 0 - g 1 0 * h 0 0

-- The conjugate of the q36-q35 action is the elementary shear on columns.
private theorem q29 (g h : SL(2, ℤ)) :
    (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * h 1 0 :=
  (Matrix.two_mul_expl g.1 h.1).1

private theorem q30 (g h : SL(2, ℤ)) :
    (g * h) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 :=
  (Matrix.two_mul_expl g.1 h.1).2.2.1

private theorem q31 (z : ℤ) (g : SL(2, ℤ)) :
    (ModularGroup.T ^ z * g) 0 0 = g 0 0 + z * g 1 0 := by
  rw [q29]
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem q32 (z : ℤ) (g : SL(2, ℤ)) :
    (ModularGroup.T ^ z * g) 1 0 = g 1 0 := by
  rw [q30]
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem q33 (g h : SL(2, ℤ)) :
    g⁻¹ * h ∈ Gamma0 96 ↔ (96 : ℤ) ∣ g 0 0 * h 1 0 - g 1 0 * h 0 0 := by
  rw [← QuotientGroup.eq, q20]
  have hlevel : ((96 : ℕ) : ℤ) = (96 : ℤ) := by norm_num
  simpa only [Int.cast_sub, Int.cast_mul, hlevel] using
    ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 0 * h 1 0 - g 1 0 * h 0 0) 96

private abbrev q34 : Subgroup (GL (Fin 2) ℝ) := Gamma0 96

private noncomputable def q35 (g : SL(2, ℤ)) : cuspsSubMulAction q34 :=
  ⟨mapGL ℝ g⁻¹ • ∞, (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z q34).mpr
    (isCusp_SL2Z_iff'.mpr ⟨g⁻¹, rfl⟩)⟩

private noncomputable def q36 (g : SL(2, ℤ)) : CuspOrbits q34 :=
  Quotient.mk'' (q35 g)

private theorem q37 {g h : SL(2, ℤ)} (H : g⁻¹ * h ∈ Gamma0 96) :
    q36 g = q36 h := by
  apply Quotient.sound'
  let γ : q34 := ⟨mapGL ℝ (g⁻¹ * h), Subgroup.mem_map.mpr ⟨g⁻¹ * h, H, rfl⟩⟩
  change ∃ x : q34, x • q35 h = q35 g
  refine ⟨γ, Subtype.ext ?_⟩
  change mapGL ℝ (g⁻¹ * h) • (mapGL ℝ h⁻¹ • (∞ : OnePoint ℝ)) = mapGL ℝ g⁻¹ • ∞
  rw [← mul_smul, ← map_mul]
  simp

private theorem q38 (g : SL(2, ℤ)) :
    mapGL ℝ g • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
  rw [smul_infty_eq_self_iff]
  change (mapGL ℝ g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ↔ _
  rw [mapGL_coe_matrix]
  change ((g 1 0 : ℤ) : ℝ) = 0 ↔ _
  exact Int.cast_eq_zero

private theorem q39 (z : ℤ) (g : SL(2, ℤ)) :
    q36 (ModularGroup.T ^ z * g) = q36 g := by
  have ht : mapGL ℝ ((ModularGroup.T ^ z)⁻¹) • (∞ : OnePoint ℝ) = ∞ := by
    apply (q38 _).mpr
    rw [← _root_.zpow_neg]
    change (ModularGroup.T ^ (-z)).1 1 0 = 0
    rw [ModularGroup.coe_T_zpow]
    rfl
  have hp : q35 (ModularGroup.T ^ z * g) = q35 g := by
    apply Subtype.ext
    change mapGL ℝ (ModularGroup.T ^ z * g)⁻¹ • (∞ : OnePoint ℝ) =
      mapGL ℝ g⁻¹ • ∞
    rw [_root_.mul_inv_rev, map_mul, mul_smul, ht]
  exact congrArg (fun x : cuspsSubMulAction q34 =>
    (Quotient.mk'' x : CuspOrbits q34)) hp

private theorem q40 {g h : SL(2, ℤ)} {z : ℤ}
    (H : (96 : ℤ) ∣ q28 g h z) : q36 g = q36 h := by
  rw [← q39 z g]
  apply q37
  apply (q33 _ _).mpr
  simpa only [q31, q32, q28] using H

private theorem q41 {g h : SL(2, ℤ)} (H : q36 g = q36 h) :
    ∃ z : ℤ, (96 : ℤ) ∣ q28 g h z := by
  have horbit : ∃ x : q34, x • q35 h = q35 g := Quotient.exact' H
  obtain ⟨x, hx⟩ := horbit
  have hxmem : x.val ∈ (Gamma0 96).map (mapGL ℝ) := x.property
  obtain ⟨γ, hγ, hxγ⟩ := Subgroup.mem_map.mp hxmem
  have haction : mapGL ℝ γ • (mapGL ℝ h⁻¹ • (∞ : OnePoint ℝ)) = mapGL ℝ g⁻¹ • ∞ := by
    rw [hxγ]
    exact congrArg Subtype.val hx
  let u := g * γ * h⁻¹
  have hfix : mapGL ℝ u • (∞ : OnePoint ℝ) = ∞ := by
    change mapGL ℝ (g * γ * h⁻¹) • (∞ : OnePoint ℝ) = ∞
    simp only [map_mul, mul_smul, mul_assoc] at *
    rw [haction, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hu := (q38 u).mp hfix
  have hdiag : u 0 0 * u 1 1 = 1 := by
    have hdet : Matrix.det u.1 = 1 := u.property
    rw [Matrix.det_fin_two] at hdet
    simpa only [hu, mul_zero, sub_zero] using hdet
  have hsub : g⁻¹ * (u * h) ∈ Gamma0 96 := by
    simpa [u, mul_assoc] using hγ
  have hd := (q33 g (u * h)).mp hsub
  rw [q30, q29, hu, zero_mul, zero_add] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine ⟨-u 0 1, ?_⟩
    rw [h00, h11, one_mul, one_mul] at hd
    have heq : q28 g h (-u 0 1) =
        g 0 0 * h 1 0 - g 1 0 * (h 0 0 + u 0 1 * h 1 0) := by
      unfold q28
      ring
    rw [heq]
    exact hd
  · refine ⟨u 0 1, ?_⟩
    rw [h00, h11, neg_one_mul, neg_one_mul] at hd
    have heq : q28 g h (u 0 1) =
        -(g 0 0 * (-h 1 0) - g 1 0 * (-h 0 0 + u 0 1 * h 1 0)) := by
      unfold q28
      ring
    rw [heq]
    exact dvd_neg.mpr hd

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem q42 : ∀ i : Fin 192,
    (96 : ℤ) ∣ q28 (q4 i) (q4 (q25 (q26 i)))
      (q27 i) := by
  decide +kernel

private def q43 (i : Fin 16) : SL(2, ℤ) := q4 (q25 i)

private def q44 (g h : SL(2, ℤ)) : ℤ := Int.gcd (g 1 0 * h 1 0) 96

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem q45 : ∀ i j : Fin 16,
    q44 (q43 i) (q43 j) ∣ q28 (q43 i) (q43 j) 0 →
    i = j := by
  decide +kernel

private theorem q46 {g h : SL(2, ℤ)} {z : ℤ}
    (H : (96 : ℤ) ∣ q28 g h z) : q44 g h ∣ q28 g h 0 := by
  have hmul : q44 g h ∣ z * (g 1 0 * h 1 0) :=
    dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) z
  have hsub := dvd_sub ((Int.gcd_dvd_right (g 1 0 * h 1 0) 96).trans H) hmul
  have heq : q28 g h 0 = q28 g h z - z * (g 1 0 * h 1 0) := by
    unfold q28
    ring
  rw [heq]
  exact hsub

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q47 : Nat.card (CuspOrbits q34) = 16 := by
  let toCusp (i : Fin 16) := q36 (q43 i)
  have hinj : Function.Injective toCusp := by
    intro i j hij
    obtain ⟨z, hz⟩ := q41 hij
    exact q45 i j (q46 hz)
  have hsurj : Function.Surjective toCusp := by
    intro q
    obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
    have hp : IsCusp p.val q34 := p.property
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hp
    obtain ⟨g, hg⟩ := hp
    have heq : q35 g⁻¹ = p := Subtype.ext (by simpa [q35] using hg.symm)
    let g0 := g⁻¹
    let a := q21 (g0 0 0)
    let c := q21 (g0 1 0)
    obtain ⟨i, hi⟩ := q19 a c
    have hc : (QuotientGroup.mk g0 : SL(2, ℤ) ⧸ Gamma0 96) =
        QuotientGroup.mk (q4 i) := by
      apply (q20 g0 (q4 i)).mpr
      simpa [q2, a, c, q22, q4] using hi
    refine ⟨q26 i, ?_⟩
    change q36 (q43 (q26 i)) = Quotient.mk'' p
    rw [← heq]
    exact (q40 (q42 i)).symm.trans
      (q37 (QuotientGroup.eq.mp hc)).symm
  rw [← Nat.card_congr (Equiv.ofBijective toCusp ⟨hinj, hsurj⟩)]
  simp

end Gamma0Cusps96

theorem OMA.solution : OMA.R_oeis_a003185_R1.H3 := Gamma0Cusps96.q47
