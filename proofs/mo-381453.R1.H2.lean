import OMAReductions.R_mo_381453_R1

/-!
Only the first 36 Mertens values are needed for the lower bound.
Use the jumps of the truncated square to write the sum as an
integer linear combination of floors. Check the initial interval
with integer arithmetic, and use linear estimates beyond it.
-/

open OMA.S_mo_381453 ArithmeticFunction Finset
namespace FloorCertificate

private theorem mob1 : moebius 1 = 1 := moebius_apply_one

private theorem mob2 : moebius 2 = -1 := moebius_apply_prime (by decide)

private theorem mob3 : moebius 3 = -1 := moebius_apply_prime (by decide)

private theorem mob4 : moebius 4 = 0 := by
  rw [show 4 = 2^2 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob5 : moebius 5 = -1 := moebius_apply_prime (by decide)

private theorem mob6 : moebius 6 = 1 := by
  rw [show 6 = 2*3 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob3]
  decide

private theorem mob7 : moebius 7 = -1 := moebius_apply_prime (by decide)

private theorem mob8 : moebius 8 = 0 := by
  rw [show 8 = 2^3 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob9 : moebius 9 = 0 := by
  rw [show 9 = 3^2 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob10 : moebius 10 = 1 := by
  rw [show 10 = 2*5 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob5]
  decide

private theorem mob11 : moebius 11 = -1 := moebius_apply_prime (by decide)

private theorem mob12 : moebius 12 = 0 := by
  rw [show 12 = 4*3 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob4,mob3]
  decide

private theorem mob13 : moebius 13 = -1 := moebius_apply_prime (by decide)

private theorem mob14 : moebius 14 = 1 := by
  rw [show 14 = 2*7 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob7]
  decide

private theorem mob15 : moebius 15 = 1 := by
  rw [show 15 = 3*5 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob3,mob5]
  decide

private theorem mob16 : moebius 16 = 0 := by
  rw [show 16 = 2^4 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob17 : moebius 17 = -1 := moebius_apply_prime (by decide)

private theorem mob18 : moebius 18 = 0 := by
  rw [show 18 = 2*9 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob9]
  decide

private theorem mob19 : moebius 19 = -1 := moebius_apply_prime (by decide)

private theorem mob20 : moebius 20 = 0 := by
  rw [show 20 = 4*5 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob4,mob5]
  decide

private theorem mob21 : moebius 21 = 1 := by
  rw [show 21 = 3*7 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob3,mob7]
  decide

private theorem mob22 : moebius 22 = 1 := by
  rw [show 22 = 2*11 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob11]
  decide

private theorem mob23 : moebius 23 = -1 := moebius_apply_prime (by decide)

private theorem mob24 : moebius 24 = 0 := by
  rw [show 24 = 8*3 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob8,mob3]
  decide

private theorem mob25 : moebius 25 = 0 := by
  rw [show 25 = 5^2 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob26 : moebius 26 = 1 := by
  rw [show 26 = 2*13 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob13]
  decide

private theorem mob27 : moebius 27 = 0 := by
  rw [show 27 = 3^3 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob28 : moebius 28 = 0 := by
  rw [show 28 = 4*7 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob4,mob7]
  decide

private theorem mob29 : moebius 29 = -1 := moebius_apply_prime (by decide)

private theorem mob30 : moebius 30 = -1 := by
  rw [show 30 = 2*15 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob15]
  decide

private theorem mob31 : moebius 31 = -1 := moebius_apply_prime (by decide)

private theorem mob32 : moebius 32 = 0 := by
  rw [show 32 = 2^5 by decide,moebius_apply_prime_pow (by decide) (by decide)]
  decide

private theorem mob33 : moebius 33 = 1 := by
  rw [show 33 = 3*11 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob3,mob11]
  decide

private theorem mob34 : moebius 34 = 1 := by
  rw [show 34 = 2*17 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob2,mob17]
  decide

private theorem mob35 : moebius 35 = 1 := by
  rw [show 35 = 5*7 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob5,mob7]
  decide

private theorem mob36 : moebius 36 = 0 := by
  rw [show 36 = 4*9 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide),
    mob4,mob9]
  decide

private theorem Mzero : M 0 = 0 := by simp [M]

private theorem Mstep (n : ℕ) : M (n+1) = M n + moebius (n+1) := by
  exact sum_Icc_succ_top (by omega) moebius

private theorem M1 : M 1 = 1 := by
  have t := Mstep 0
  change M 1 = M 0 + moebius 1 at t
  rw [Mzero,mob1] at t
  exact t.trans (by decide)

private theorem M2 : M 2 = 0 := by
  have t := Mstep 1
  change M 2 = M 1 + moebius 2 at t
  rw [M1,mob2] at t
  exact t.trans (by decide)

private theorem M3 : M 3 = -1 := by
  have t := Mstep 2
  change M 3 = M 2 + moebius 3 at t
  rw [M2,mob3] at t
  exact t.trans (by decide)

private theorem M4 : M 4 = -1 := by
  have t := Mstep 3
  change M 4 = M 3 + moebius 4 at t
  rw [M3,mob4] at t
  exact t.trans (by decide)

private theorem M5 : M 5 = -2 := by
  have t := Mstep 4
  change M 5 = M 4 + moebius 5 at t
  rw [M4,mob5] at t
  exact t.trans (by decide)

private theorem M6 : M 6 = -1 := by
  have t := Mstep 5
  change M 6 = M 5 + moebius 6 at t
  rw [M5,mob6] at t
  exact t.trans (by decide)

private theorem M7 : M 7 = -2 := by
  have t := Mstep 6
  change M 7 = M 6 + moebius 7 at t
  rw [M6,mob7] at t
  exact t.trans (by decide)

private theorem M8 : M 8 = -2 := by
  have t := Mstep 7
  change M 8 = M 7 + moebius 8 at t
  rw [M7,mob8] at t
  exact t.trans (by decide)

private theorem M9 : M 9 = -2 := by
  have t := Mstep 8
  change M 9 = M 8 + moebius 9 at t
  rw [M8,mob9] at t
  exact t.trans (by decide)

private theorem M10 : M 10 = -1 := by
  have t := Mstep 9
  change M 10 = M 9 + moebius 10 at t
  rw [M9,mob10] at t
  exact t.trans (by decide)

private theorem M11 : M 11 = -2 := by
  have t := Mstep 10
  change M 11 = M 10 + moebius 11 at t
  rw [M10,mob11] at t
  exact t.trans (by decide)

private theorem M12 : M 12 = -2 := by
  have t := Mstep 11
  change M 12 = M 11 + moebius 12 at t
  rw [M11,mob12] at t
  exact t.trans (by decide)

private theorem M13 : M 13 = -3 := by
  have t := Mstep 12
  change M 13 = M 12 + moebius 13 at t
  rw [M12,mob13] at t
  exact t.trans (by decide)

private theorem M14 : M 14 = -2 := by
  have t := Mstep 13
  change M 14 = M 13 + moebius 14 at t
  rw [M13,mob14] at t
  exact t.trans (by decide)

private theorem M15 : M 15 = -1 := by
  have t := Mstep 14
  change M 15 = M 14 + moebius 15 at t
  rw [M14,mob15] at t
  exact t.trans (by decide)

private theorem M16 : M 16 = -1 := by
  have t := Mstep 15
  change M 16 = M 15 + moebius 16 at t
  rw [M15,mob16] at t
  exact t.trans (by decide)

private theorem M17 : M 17 = -2 := by
  have t := Mstep 16
  change M 17 = M 16 + moebius 17 at t
  rw [M16,mob17] at t
  exact t.trans (by decide)

private theorem M18 : M 18 = -2 := by
  have t := Mstep 17
  change M 18 = M 17 + moebius 18 at t
  rw [M17,mob18] at t
  exact t.trans (by decide)

private theorem M19 : M 19 = -3 := by
  have t := Mstep 18
  change M 19 = M 18 + moebius 19 at t
  rw [M18,mob19] at t
  exact t.trans (by decide)

private theorem M20 : M 20 = -3 := by
  have t := Mstep 19
  change M 20 = M 19 + moebius 20 at t
  rw [M19,mob20] at t
  exact t.trans (by decide)

private theorem M21 : M 21 = -2 := by
  have t := Mstep 20
  change M 21 = M 20 + moebius 21 at t
  rw [M20,mob21] at t
  exact t.trans (by decide)

private theorem M22 : M 22 = -1 := by
  have t := Mstep 21
  change M 22 = M 21 + moebius 22 at t
  rw [M21,mob22] at t
  exact t.trans (by decide)

private theorem M23 : M 23 = -2 := by
  have t := Mstep 22
  change M 23 = M 22 + moebius 23 at t
  rw [M22,mob23] at t
  exact t.trans (by decide)

private theorem M24 : M 24 = -2 := by
  have t := Mstep 23
  change M 24 = M 23 + moebius 24 at t
  rw [M23,mob24] at t
  exact t.trans (by decide)

private theorem M25 : M 25 = -2 := by
  have t := Mstep 24
  change M 25 = M 24 + moebius 25 at t
  rw [M24,mob25] at t
  exact t.trans (by decide)

private theorem M26 : M 26 = -1 := by
  have t := Mstep 25
  change M 26 = M 25 + moebius 26 at t
  rw [M25,mob26] at t
  exact t.trans (by decide)

private theorem M27 : M 27 = -1 := by
  have t := Mstep 26
  change M 27 = M 26 + moebius 27 at t
  rw [M26,mob27] at t
  exact t.trans (by decide)

private theorem M28 : M 28 = -1 := by
  have t := Mstep 27
  change M 28 = M 27 + moebius 28 at t
  rw [M27,mob28] at t
  exact t.trans (by decide)

private theorem M29 : M 29 = -2 := by
  have t := Mstep 28
  change M 29 = M 28 + moebius 29 at t
  rw [M28,mob29] at t
  exact t.trans (by decide)

private theorem M30 : M 30 = -3 := by
  have t := Mstep 29
  change M 30 = M 29 + moebius 30 at t
  rw [M29,mob30] at t
  exact t.trans (by decide)

private theorem M31 : M 31 = -4 := by
  have t := Mstep 30
  change M 31 = M 30 + moebius 31 at t
  rw [M30,mob31] at t
  exact t.trans (by decide)

private theorem M32 : M 32 = -4 := by
  have t := Mstep 31
  change M 32 = M 31 + moebius 32 at t
  rw [M31,mob32] at t
  exact t.trans (by decide)

private theorem M33 : M 33 = -3 := by
  have t := Mstep 32
  change M 33 = M 32 + moebius 33 at t
  rw [M32,mob33] at t
  exact t.trans (by decide)

private theorem M34 : M 34 = -2 := by
  have t := Mstep 33
  change M 34 = M 33 + moebius 34 at t
  rw [M33,mob34] at t
  exact t.trans (by decide)

private theorem M35 : M 35 = -1 := by
  have t := Mstep 34
  change M 35 = M 34 + moebius 35 at t
  rw [M34,mob35] at t
  exact t.trans (by decide)

private theorem M36 : M 36 = -1 := by
  have t := Mstep 35
  change M 36 = M 35 + moebius 36 at t
  rw [M35,mob36] at t
  exact t.trans (by decide)

private def mass (f : ℕ → ℤ) : ℤ :=
  f 1 - f 2 + f 3 + 3 * f 5 - 3 * f 6 + 
    3 * f 7 - 3 * f 10 + 3 * f 11 + 5 * f 13 - 5 * f 14 - 
    3 * f 15 + 3 * f 17 + 5 * f 19 - 5 * f 21 - 3 * f 22 + 
    3 * f 23 - 3 * f 26 + 3 * f 29 + 5 * f 30 + 7 * f 31 - 
    7 * f 33 - 5 * f 34 - 3 * f 35 - f 37

private def weightBit (d k : ℕ) : ℤ := if d ≤ k then 1 else 0

set_option maxHeartbeats 1500000 in
private theorem table (k : ℕ) :
    (if k ≤ 36 then M k ^ 2 else 0 : ℤ) = mass (fun d => weightBit d k) := by
  by_cases hk : k ≤ 36
  · rw [if_pos hk]
    interval_cases k
    · rw [Mzero]; decide +kernel
    · rw [M1]; decide +kernel
    · rw [M2]; decide +kernel
    · rw [M3]; decide +kernel
    · rw [M4]; decide +kernel
    · rw [M5]; decide +kernel
    · rw [M6]; decide +kernel
    · rw [M7]; decide +kernel
    · rw [M8]; decide +kernel
    · rw [M9]; decide +kernel
    · rw [M10]; decide +kernel
    · rw [M11]; decide +kernel
    · rw [M12]; decide +kernel
    · rw [M13]; decide +kernel
    · rw [M14]; decide +kernel
    · rw [M15]; decide +kernel
    · rw [M16]; decide +kernel
    · rw [M17]; decide +kernel
    · rw [M18]; decide +kernel
    · rw [M19]; decide +kernel
    · rw [M20]; decide +kernel
    · rw [M21]; decide +kernel
    · rw [M22]; decide +kernel
    · rw [M23]; decide +kernel
    · rw [M24]; decide +kernel
    · rw [M25]; decide +kernel
    · rw [M26]; decide +kernel
    · rw [M27]; decide +kernel
    · rw [M28]; decide +kernel
    · rw [M29]; decide +kernel
    · rw [M30]; decide +kernel
    · rw [M31]; decide +kernel
    · rw [M32]; decide +kernel
    · rw [M33]; decide +kernel
    · rw [M34]; decide +kernel
    · rw [M35]; decide +kernel
    · rw [M36]; decide +kernel
  rw [if_neg hk]
  have all : ∀ d : ℕ, d ≤ 37 → weightBit d k = 1 := fun d h => if_pos (by omega)
  unfold mass
  simp only [all 1 (by decide),
    all 2 (by decide),
    all 3 (by decide),
    all 5 (by decide),
    all 6 (by decide),
    all 7 (by decide),
    all 10 (by decide),
    all 11 (by decide),
    all 13 (by decide),
    all 14 (by decide),
    all 15 (by decide),
    all 17 (by decide),
    all 19 (by decide),
    all 21 (by decide),
    all 22 (by decide),
    all 23 (by decide),
    all 26 (by decide),
    all 29 (by decide),
    all 30 (by decide),
    all 31 (by decide),
    all 33 (by decide),
    all 34 (by decide),
    all 35 (by decide),
    all 37 (by decide)]
  decide

private theorem bit_sum (x d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Icc 1 x, weightBit d (x/i)) = (↑(x/d) : ℤ) := by
  have eq : (Icc 1 x).filter (fun i => d ≤ x / i) = Icc 1 (x/d) := by
    ext i
    simp only [mem_filter, mem_Icc]
    by_cases hi : 0 < i
    · rw [Nat.le_div_iff_mul_le hi,Nat.le_div_iff_mul_le hd,mul_comm d i]
      have := Nat.div_le_self x d
      have le : i*d ≤ x → i ≤ x := fun f => ((Nat.le_div_iff_mul_le hd).mpr f).trans this
      omega
    · omega
  unfold weightBit
  rw [← sum_filter,eq]
  simp [Nat.card_Icc]

private def total (x : ℕ) := mass (fun d => (↑(x/d) : ℤ))

set_option maxHeartbeats 900000 in
private theorem identity (x : ℕ) :
    (∑ i ∈ Icc 1 x, if x/i ≤ 36 then M (x/i)^2 else 0 : ℤ) = total x := by
  simp only [table,total,mass,sum_add_distrib,sum_sub_distrib,← mul_sum,
    bit_sum x 1 (by decide),
    bit_sum x 2 (by decide),
    bit_sum x 3 (by decide),
    bit_sum x 5 (by decide),
    bit_sum x 6 (by decide),
    bit_sum x 7 (by decide),
    bit_sum x 10 (by decide),
    bit_sum x 11 (by decide),
    bit_sum x 13 (by decide),
    bit_sum x 14 (by decide),
    bit_sum x 15 (by decide),
    bit_sum x 17 (by decide),
    bit_sum x 19 (by decide),
    bit_sum x 21 (by decide),
    bit_sum x 22 (by decide),
    bit_sum x 23 (by decide),
    bit_sum x 26 (by decide),
    bit_sum x 29 (by decide),
    bit_sum x 30 (by decide),
    bit_sum x 31 (by decide),
    bit_sum x 33 (by decide),
    bit_sum x 34 (by decide),
    bit_sum x 35 (by decide),
    bit_sum x 37 (by decide)]

private def verify : ℕ → Bool
  | 0 => true
  | n+1 => verify n && decide (n+1 ≤ 7 ∨
    (if n+1 ≤ 400 then (27:ℤ) else 31) * (↑(n+1:ℕ):ℤ) < 25 * total (n+1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem initial : verify 1700 = true := by decide +kernel

private theorem ok (m : ℕ) (hm : verify m = true) (x : ℕ) (hx : 7 < x) (le : x ≤ m) :
    (if x ≤ 400 then (27:ℤ) else 31) * x < 25 * total x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at hm
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst x
      exact hm.2.resolve_left (by omega)
    exact ih hm.1 (by omega)

set_option maxHeartbeats 1500000 in
private theorem later (x : ℕ) (hx : 1700 < x) :
    (31:ℤ) * x < 25 * total x := by
  dsimp only [total,mass]
  have z : (1700:ℤ) < x := by exact_mod_cast hx
  have g1 : (x:ℤ) < 1 * (↑(x/1):ℤ) + 1 := by omega
  have g2 : 2 * (↑(x/2):ℤ) ≤ (x:ℤ) := by omega
  have g3 : (x:ℤ) < 3 * (↑(x/3):ℤ) + 3 := by omega
  have g5 : (x:ℤ) < 5 * (↑(x/5):ℤ) + 5 := by omega
  have g6 : 6 * (↑(x/6):ℤ) ≤ (x:ℤ) := by omega
  have g7 : (x:ℤ) < 7 * (↑(x/7):ℤ) + 7 := by omega
  have g10 : 10 * (↑(x/10):ℤ) ≤ (x:ℤ) := by omega
  have g11 : (x:ℤ) < 11 * (↑(x/11):ℤ) + 11 := by omega
  have g13 : (x:ℤ) < 13 * (↑(x/13):ℤ) + 13 := by omega
  have g14 : 14 * (↑(x/14):ℤ) ≤ (x:ℤ) := by omega
  have g15 : 15 * (↑(x/15):ℤ) ≤ (x:ℤ) := by omega
  have g17 : (x:ℤ) < 17 * (↑(x/17):ℤ) + 17 := by omega
  have g19 : (x:ℤ) < 19 * (↑(x/19):ℤ) + 19 := by omega
  have g21 : 21 * (↑(x/21):ℤ) ≤ (x:ℤ) := by omega
  have g22 : 22 * (↑(x/22):ℤ) ≤ (x:ℤ) := by omega
  have g23 : (x:ℤ) < 23 * (↑(x/23):ℤ) + 23 := by omega
  have g26 : 26 * (↑(x/26):ℤ) ≤ (x:ℤ) := by omega
  have g29 : (x:ℤ) < 29 * (↑(x/29):ℤ) + 29 := by omega
  have g30 : (x:ℤ) < 30 * (↑(x/30):ℤ) + 30 := by omega
  have g31 : (x:ℤ) < 31 * (↑(x/31):ℤ) + 31 := by omega
  have g33 : 33 * (↑(x/33):ℤ) ≤ (x:ℤ) := by omega
  have g34 : 34 * (↑(x/34):ℤ) ≤ (x:ℤ) := by omega
  have g35 : 35 * (↑(x/35):ℤ) ≤ (x:ℤ) := by omega
  have g37 : 37 * (↑(x/37):ℤ) ≤ (x:ℤ) := by omega
  linarith only [z,g1,g2,g3,g5,g6,g7,g10,g11,g13,g14,g15,g17,g19,g21,g22,g23,g26,g29,g30,g31,g33,g34,g35,g37]

end FloorCertificate

open FloorCertificate

theorem OMA.solution : OMA.R_mo_381453_R1.H2 := by
  intro x hx
  rw [identity]
  have h : (if x ≤ 400 then (27:ℤ) else 31) * x < 25 * total x := by
    by_cases le : x ≤ 1700
    · exact ok _ initial x hx le
    rw [if_neg (by omega)]
    exact later _ (by omega)
  split_ifs at * with l
  · have g : (27:ℝ) * x < 25 * (total x:ℝ) := by exact_mod_cast h
    linarith
  · have g : (31:ℝ) * x < 25 * (total x:ℝ) := by exact_mod_cast h
    linarith
