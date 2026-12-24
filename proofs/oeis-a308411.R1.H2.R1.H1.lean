import OMAReductions.R_oeis_a308411_R1_H2_R1

-- Evaluate alternating sums of the first 104 primes.

-- Prime rank certificate adapted from @SkylerIreland's
-- proofs/oeis-a246810.R1.H1.lean, via my A246810 interval proof.
namespace PrimeRanks


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 220, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 220) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 220) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

end PrimeRanks

open OMA.S_oeis_a308411


private def val (k : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 k, (-1) ^ (k-m) * (PrimeRanks.primeAt (m-1) : ℤ)

private theorem agrees (k : ℕ) (hk : k ≤ 104) : s k = val k := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_Icc.mp hi
  rw [pr, PrimeRanks.nth_eq _ (by omega)]


private abbrev Row (i : ℕ) : Prop :=
  let i0 := i
  ∃ i j k : ℕ, 0 < k ∧ k ≤ 104 ∧ (i0 : ℤ) = 2 ^ i * 3 ^ j + val k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 235) : Row i := by
  interval_cases i
  · exact ⟨1, 3, 63, by decide +kernel⟩
  · exact ⟨1, 4, 36, by decide +kernel⟩
  · exact ⟨3, 3, 7, by decide +kernel⟩
  · exact ⟨3, 3, 10, by decide +kernel⟩
  · exact ⟨6, 1, 19, by decide +kernel⟩
  · exact ⟨6, 1, 22, by decide +kernel⟩
  · exact ⟨3, 3, 9, by decide +kernel⟩
  · exact ⟨1, 4, 38, by decide +kernel⟩
  · exact ⟨3, 3, 11, by decide +kernel⟩
  · exact ⟨3, 3, 12, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases236 (i : ℕ) (lo : 236 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact ⟨6, 1, 23, by decide +kernel⟩
  · exact ⟨3, 3, 14, by decide +kernel⟩
  · exact ⟨3, 3, 13, by decide +kernel⟩
  · exact ⟨1, 4, 40, by decide +kernel⟩
  · exact ⟨4, 2, 39, by decide +kernel⟩
  · exact ⟨6, 1, 26, by decide +kernel⟩
  · exact ⟨3, 3, 15, by decide +kernel⟩
  · exact ⟨3, 3, 16, by decide +kernel⟩
  · exact ⟨0, 5, 2, by decide +kernel⟩
  · exact ⟨0, 5, 1, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨0, 5, 4, by decide +kernel⟩
  · exact ⟨0, 5, 3, by decide +kernel⟩
  · exact ⟨0, 5, 6, by decide +kernel⟩
  · exact ⟨3, 3, 20, by decide +kernel⟩
  · exact ⟨0, 5, 8, by decide +kernel⟩
  · exact ⟨0, 5, 5, by decide +kernel⟩
  · exact ⟨2, 3, 55, by decide +kernel⟩
  · exact ⟨6, 1, 32, by decide +kernel⟩
  · exact ⟨3, 3, 19, by decide +kernel⟩
  · exact ⟨0, 5, 7, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 265) : Row i := by
  interval_cases i
  · exact ⟨0, 5, 10, by decide +kernel⟩
  · exact ⟨8, 0, 2, by decide +kernel⟩
  · exact ⟨8, 0, 1, by decide +kernel⟩
  · exact ⟨8, 0, 4, by decide +kernel⟩
  · exact ⟨8, 0, 3, by decide +kernel⟩
  · exact ⟨8, 0, 6, by decide +kernel⟩
  · exact ⟨0, 5, 12, by decide +kernel⟩
  · exact ⟨8, 0, 8, by decide +kernel⟩
  · exact ⟨8, 0, 5, by decide +kernel⟩
  · exact ⟨0, 5, 13, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases266 (i : ℕ) (lo : 266 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨7, 0, 53, by decide +kernel⟩
  · exact ⟨7, 0, 64, by decide +kernel⟩
  · exact ⟨8, 0, 7, by decide +kernel⟩
  · exact ⟨8, 0, 10, by decide +kernel⟩
  · exact ⟨0, 5, 16, by decide +kernel⟩
  · exact ⟨6, 1, 42, by decide +kernel⟩
  · exact ⟨8, 0, 9, by decide +kernel⟩
  · exact ⟨3, 3, 30, by decide +kernel⟩
  · exact ⟨8, 0, 11, by decide +kernel⟩
  · exact ⟨8, 0, 12, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨0, 5, 20, by decide +kernel⟩
  · exact ⟨8, 0, 14, by decide +kernel⟩
  · exact ⟨8, 0, 13, by decide +kernel⟩
  · exact ⟨3, 3, 34, by decide +kernel⟩
  · exact ⟨4, 2, 51, by decide +kernel⟩
  · exact ⟨0, 5, 19, by decide +kernel⟩
  · exact ⟨8, 0, 15, by decide +kernel⟩
  · exact ⟨8, 0, 16, by decide +kernel⟩
  · exact ⟨6, 1, 37, by decide +kernel⟩
  · exact ⟨8, 0, 18, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 295) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 31, by decide +kernel⟩
  · exact ⟨0, 5, 23, by decide +kernel⟩
  · exact ⟨8, 0, 17, by decide +kernel⟩
  · exact ⟨5, 2, 2, by decide +kernel⟩
  · exact ⟨5, 2, 1, by decide +kernel⟩
  · exact ⟨5, 2, 4, by decide +kernel⟩
  · exact ⟨5, 2, 3, by decide +kernel⟩
  · exact ⟨5, 2, 6, by decide +kernel⟩
  · exact ⟨8, 0, 19, by decide +kernel⟩
  · exact ⟨5, 2, 8, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases296 (i : ℕ) (lo : 296 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨5, 2, 5, by decide +kernel⟩
  · exact ⟨0, 5, 27, by decide +kernel⟩
  · exact ⟨1, 4, 51, by decide +kernel⟩
  · exact ⟨0, 5, 29, by decide +kernel⟩
  · exact ⟨5, 2, 7, by decide +kernel⟩
  · exact ⟨5, 2, 10, by decide +kernel⟩
  · exact ⟨3, 3, 35, by decide +kernel⟩
  · exact ⟨0, 4, 77, by decide +kernel⟩
  · exact ⟨5, 2, 9, by decide +kernel⟩
  · exact ⟨8, 0, 26, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨5, 2, 11, by decide +kernel⟩
  · exact ⟨5, 2, 12, by decide +kernel⟩
  · exact ⟨8, 0, 25, by decide +kernel⟩
  · exact ⟨5, 2, 14, by decide +kernel⟩
  · exact ⟨5, 2, 13, by decide +kernel⟩
  · exact ⟨3, 3, 48, by decide +kernel⟩
  · exact ⟨8, 0, 29, by decide +kernel⟩
  · exact ⟨8, 0, 30, by decide +kernel⟩
  · exact ⟨5, 2, 15, by decide +kernel⟩
  · exact ⟨5, 2, 16, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 325) : Row i := by
  interval_cases i
  · exact ⟨4, 2, 63, by decide +kernel⟩
  · exact ⟨5, 2, 18, by decide +kernel⟩
  · exact ⟨3, 3, 41, by decide +kernel⟩
  · exact ⟨0, 5, 33, by decide +kernel⟩
  · exact ⟨5, 2, 17, by decide +kernel⟩
  · exact ⟨5, 2, 20, by decide +kernel⟩
  · exact ⟨0, 5, 42, by decide +kernel⟩
  · exact ⟨3, 2, 100, by decide +kernel⟩
  · exact ⟨0, 5, 44, by decide +kernel⟩
  · exact ⟨2, 4, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases326 (i : ℕ) (lo : 326 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 1, by decide +kernel⟩
  · exact ⟨2, 4, 4, by decide +kernel⟩
  · exact ⟨2, 4, 3, by decide +kernel⟩
  · exact ⟨2, 4, 6, by decide +kernel⟩
  · exact ⟨6, 1, 53, by decide +kernel⟩
  · exact ⟨2, 4, 8, by decide +kernel⟩
  · exact ⟨2, 4, 5, by decide +kernel⟩
  · exact ⟨5, 2, 24, by decide +kernel⟩
  · exact ⟨1, 4, 63, by decide +kernel⟩
  · exact ⟨0, 5, 37, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 7, by decide +kernel⟩
  · exact ⟨2, 4, 10, by decide +kernel⟩
  · exact ⟨0, 5, 48, by decide +kernel⟩
  · exact ⟨0, 5, 39, by decide +kernel⟩
  · exact ⟨2, 4, 9, by decide +kernel⟩
  · exact ⟨5, 2, 28, by decide +kernel⟩
  · exact ⟨2, 4, 11, by decide +kernel⟩
  · exact ⟨2, 4, 12, by decide +kernel⟩
  · exact ⟨5, 2, 29, by decide +kernel⟩
  · exact ⟨2, 4, 14, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 355) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 13, by decide +kernel⟩
  · exact ⟨1, 4, 82, by decide +kernel⟩
  · exact ⟨8, 0, 37, by decide +kernel⟩
  · exact ⟨5, 2, 32, by decide +kernel⟩
  · exact ⟨2, 4, 15, by decide +kernel⟩
  · exact ⟨2, 4, 16, by decide +kernel⟩
  · exact ⟨8, 0, 39, by decide +kernel⟩
  · exact ⟨2, 4, 18, by decide +kernel⟩
  · exact ⟨3, 3, 53, by decide +kernel⟩
  · exact ⟨0, 5, 43, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases356 (i : ℕ) (lo : 356 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 17, by decide +kernel⟩
  · exact ⟨2, 4, 20, by decide +kernel⟩
  · exact ⟨5, 2, 31, by decide +kernel⟩
  · exact ⟨5, 2, 38, by decide +kernel⟩
  · exact ⟨3, 3, 55, by decide +kernel⟩
  · exact ⟨1, 4, 88, by decide +kernel⟩
  · exact ⟨2, 4, 19, by decide +kernel⟩
  · exact ⟨2, 4, 22, by decide +kernel⟩
  · exact ⟨2, 4, 21, by decide +kernel⟩
  · exact ⟨5, 2, 40, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 57, by decide +kernel⟩
  · exact ⟨5, 2, 42, by decide +kernel⟩
  · exact ⟨2, 4, 23, by decide +kernel⟩
  · exact ⟨2, 4, 24, by decide +kernel⟩
  · exact ⟨4, 2, 79, by decide +kernel⟩
  · exact ⟨5, 2, 46, by decide +kernel⟩
  · exact ⟨8, 0, 45, by decide +kernel⟩
  · exact ⟨2, 4, 26, by decide +kernel⟩
  · exact ⟨5, 2, 35, by decide +kernel⟩
  · exact ⟨0, 5, 49, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 385) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 25, by decide +kernel⟩
  · exact ⟨2, 4, 28, by decide +kernel⟩
  · exact ⟨2, 4, 27, by decide +kernel⟩
  · exact ⟨0, 5, 51, by decide +kernel⟩
  · exact ⟨2, 4, 29, by decide +kernel⟩
  · exact ⟨2, 4, 30, by decide +kernel⟩
  · exact ⟨0, 5, 64, by decide +kernel⟩
  · exact ⟨5, 2, 48, by decide +kernel⟩
  · exact ⟨5, 2, 39, by decide +kernel⟩
  · exact ⟨7, 1, 2, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases386 (i : ℕ) (lo : 386 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨7, 1, 1, by decide +kernel⟩
  · exact ⟨7, 1, 4, by decide +kernel⟩
  · exact ⟨7, 1, 3, by decide +kernel⟩
  · exact ⟨7, 1, 6, by decide +kernel⟩
  · exact ⟨5, 2, 41, by decide +kernel⟩
  · exact ⟨7, 1, 8, by decide +kernel⟩
  · exact ⟨7, 1, 5, by decide +kernel⟩
  · exact ⟨0, 5, 57, by decide +kernel⟩
  · exact ⟨2, 4, 31, by decide +kernel⟩
  · exact ⟨2, 4, 38, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 405) : Row i := by
  interval_cases i
  · exact ⟨7, 1, 7, by decide +kernel⟩
  · exact ⟨7, 1, 10, by decide +kernel⟩
  · exact ⟨1, 4, 81, by decide +kernel⟩
  · exact ⟨0, 5, 59, by decide +kernel⟩
  · exact ⟨7, 1, 9, by decide +kernel⟩
  · exact ⟨2, 4, 40, by decide +kernel⟩
  · exact ⟨7, 1, 11, by decide +kernel⟩
  · exact ⟨7, 1, 12, by decide +kernel⟩
  · exact ⟨5, 2, 45, by decide +kernel⟩
  · exact ⟨7, 1, 14, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases406 (i : ℕ) (lo : 406 ≤ i) (hi : i ≤ 415) : Row i := by
  interval_cases i
  · exact ⟨7, 1, 13, by decide +kernel⟩
  · exact ⟨2, 4, 46, by decide +kernel⟩
  · exact ⟨6, 1, 75, by decide +kernel⟩
  · exact ⟨5, 2, 58, by decide +kernel⟩
  · exact ⟨7, 1, 15, by decide +kernel⟩
  · exact ⟨7, 1, 16, by decide +kernel⟩
  · exact ⟨8, 0, 59, by decide +kernel⟩
  · exact ⟨7, 1, 18, by decide +kernel⟩
  · exact ⟨8, 0, 61, by decide +kernel⟩
  · exact ⟨0, 5, 63, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases416 (i : ℕ) (lo : 416 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨7, 1, 17, by decide +kernel⟩
  · exact ⟨7, 1, 20, by decide +kernel⟩
  · exact ⟨3, 3, 71, by decide +kernel⟩
  · exact ⟨2, 4, 48, by decide +kernel⟩
  · exact ⟨2, 4, 39, by decide +kernel⟩
  · exact ⟨2, 4, 50, by decide +kernel⟩
  · exact ⟨7, 1, 19, by decide +kernel⟩
  · exact ⟨7, 1, 22, by decide +kernel⟩
  · exact ⟨7, 1, 21, by decide +kernel⟩
  · exact ⟨6, 1, 98, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 41, by decide +kernel⟩
  · exact ⟨2, 4, 52, by decide +kernel⟩
  · exact ⟨7, 1, 23, by decide +kernel⟩
  · exact ⟨7, 1, 24, by decide +kernel⟩
  · exact ⟨8, 0, 65, by decide +kernel⟩
  · exact ⟨5, 2, 66, by decide +kernel⟩
  · exact ⟨5, 2, 55, by decide +kernel⟩
  · exact ⟨4, 3, 2, by decide +kernel⟩
  · exact ⟨4, 3, 1, by decide +kernel⟩
  · exact ⟨4, 3, 4, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 445) : Row i := by
  interval_cases i
  · exact ⟨4, 3, 3, by decide +kernel⟩
  · exact ⟨4, 3, 6, by decide +kernel⟩
  · exact ⟨7, 1, 27, by decide +kernel⟩
  · exact ⟨4, 3, 8, by decide +kernel⟩
  · exact ⟨4, 3, 5, by decide +kernel⟩
  · exact ⟨7, 1, 30, by decide +kernel⟩
  · exact ⟨3, 3, 79, by decide +kernel⟩
  · exact ⟨2, 4, 56, by decide +kernel⟩
  · exact ⟨4, 3, 7, by decide +kernel⟩
  · exact ⟨4, 3, 10, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases446 (i : ℕ) (lo : 446 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨5, 2, 61, by decide +kernel⟩
  · exact ⟨7, 1, 34, by decide +kernel⟩
  · exact ⟨4, 3, 9, by decide +kernel⟩
  · exact ⟨7, 1, 36, by decide +kernel⟩
  · exact ⟨4, 3, 11, by decide +kernel⟩
  · exact ⟨4, 3, 12, by decide +kernel⟩
  · exact ⟨2, 4, 47, by decide +kernel⟩
  · exact ⟨4, 3, 14, by decide +kernel⟩
  · exact ⟨4, 3, 13, by decide +kernel⟩
  · exact ⟨7, 1, 38, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 465) : Row i := by
  interval_cases i
  · exact ⟨2, 4, 49, by decide +kernel⟩
  · exact ⟨8, 0, 90, by decide +kernel⟩
  · exact ⟨4, 3, 15, by decide +kernel⟩
  · exact ⟨4, 3, 16, by decide +kernel⟩
  · exact ⟨7, 1, 33, by decide +kernel⟩
  · exact ⟨4, 3, 18, by decide +kernel⟩
  · exact ⟨2, 4, 53, by decide +kernel⟩
  · exact ⟨7, 1, 42, by decide +kernel⟩
  · exact ⟨4, 3, 17, by decide +kernel⟩
  · exact ⟨4, 3, 20, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases466 (i : ℕ) (lo : 466 ≤ i) (hi : i ≤ 475) : Row i := by
  interval_cases i
  · exact ⟨8, 0, 73, by decide +kernel⟩
  · exact ⟨7, 1, 46, by decide +kernel⟩
  · exact ⟨2, 4, 55, by decide +kernel⟩
  · exact ⟨0, 5, 79, by decide +kernel⟩
  · exact ⟨4, 3, 19, by decide +kernel⟩
  · exact ⟨4, 3, 22, by decide +kernel⟩
  · exact ⟨4, 3, 21, by decide +kernel⟩
  · exact ⟨2, 4, 68, by decide +kernel⟩
  · exact ⟨2, 4, 57, by decide +kernel⟩
  · exact ⟨2, 4, 70, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases476 (i : ℕ) (lo : 476 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨4, 3, 23, by decide +kernel⟩
  · exact ⟨4, 3, 24, by decide +kernel⟩
  · exact ⟨8, 0, 77, by decide +kernel⟩
  · exact ⟨7, 1, 48, by decide +kernel⟩
  · exact ⟨7, 1, 39, by decide +kernel⟩
  · exact ⟨4, 3, 26, by decide +kernel⟩
  · exact ⟨2, 4, 61, by decide +kernel⟩
  · exact ⟨3, 3, 104, by decide +kernel⟩
  · exact ⟨4, 3, 25, by decide +kernel⟩
  · exact ⟨4, 3, 28, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 495) : Row i := by
  interval_cases i
  · exact ⟨4, 3, 27, by decide +kernel⟩
  · exact ⟨1, 5, 2, by decide +kernel⟩
  · exact ⟨1, 5, 1, by decide +kernel⟩
  · exact ⟨1, 5, 4, by decide +kernel⟩
  · exact ⟨1, 5, 3, by decide +kernel⟩
  · exact ⟨1, 5, 6, by decide +kernel⟩
  · exact ⟨8, 0, 81, by decide +kernel⟩
  · exact ⟨1, 5, 8, by decide +kernel⟩
  · exact ⟨1, 5, 5, by decide +kernel⟩
  · exact ⟨4, 3, 34, by decide +kernel⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases496 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨7, 1, 43, by decide +kernel⟩
  · exact ⟨4, 3, 36, by decide +kernel⟩
  · exact ⟨1, 5, 7, by decide +kernel⟩
  · exact ⟨1, 5, 10, by decide +kernel⟩
  · exact ⟨7, 1, 45, by decide +kernel⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 500) : Row i := by
  by_cases hb226 : i ≤ 235
  · exact cases226 i (by omega) hb226
  by_cases hb236 : i ≤ 245
  · exact cases236 i (by omega) hb236
  by_cases hb246 : i ≤ 255
  · exact cases246 i (by omega) hb246
  by_cases hb256 : i ≤ 265
  · exact cases256 i (by omega) hb256
  by_cases hb266 : i ≤ 275
  · exact cases266 i (by omega) hb266
  by_cases hb276 : i ≤ 285
  · exact cases276 i (by omega) hb276
  by_cases hb286 : i ≤ 295
  · exact cases286 i (by omega) hb286
  by_cases hb296 : i ≤ 305
  · exact cases296 i (by omega) hb296
  by_cases hb306 : i ≤ 315
  · exact cases306 i (by omega) hb306
  by_cases hb316 : i ≤ 325
  · exact cases316 i (by omega) hb316
  by_cases hb326 : i ≤ 335
  · exact cases326 i (by omega) hb326
  by_cases hb336 : i ≤ 345
  · exact cases336 i (by omega) hb336
  by_cases hb346 : i ≤ 355
  · exact cases346 i (by omega) hb346
  by_cases hb356 : i ≤ 365
  · exact cases356 i (by omega) hb356
  by_cases hb366 : i ≤ 375
  · exact cases366 i (by omega) hb366
  by_cases hb376 : i ≤ 385
  · exact cases376 i (by omega) hb376
  by_cases hb386 : i ≤ 395
  · exact cases386 i (by omega) hb386
  by_cases hb396 : i ≤ 405
  · exact cases396 i (by omega) hb396
  by_cases hb406 : i ≤ 415
  · exact cases406 i (by omega) hb406
  by_cases hb416 : i ≤ 425
  · exact cases416 i (by omega) hb416
  by_cases hb426 : i ≤ 435
  · exact cases426 i (by omega) hb426
  by_cases hb436 : i ≤ 445
  · exact cases436 i (by omega) hb436
  by_cases hb446 : i ≤ 455
  · exact cases446 i (by omega) hb446
  by_cases hb456 : i ≤ 465
  · exact cases456 i (by omega) hb456
  by_cases hb466 : i ≤ 475
  · exact cases466 i (by omega) hb466
  by_cases hb476 : i ≤ 485
  · exact cases476 i (by omega) hb476
  by_cases hb486 : i ≤ 495
  · exact cases486 i (by omega) hb486
  exact cases496 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a308411_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨i,j,k,hk,hb,h⟩ := allCases n (by omega) hu
  exact ⟨i,j,k,hk,by rw [agrees _ hb]; exact h⟩
