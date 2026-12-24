import OMAReductions.R_oeis_a242976_R2_H2_R1

-- A triangular remainder table.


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

open OMA.S_oeis_a242976

private theorem t1 : T 1 := by
  refine ⟨0, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t2 : T 2 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t4 : T 4 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t5 : T 5 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t6 : T 6 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t7 : T 7 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t8 : T 8 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t12 : T 12 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t14 : T 14 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t19 : T 19 := by
  refine ⟨4, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t21 : T 21 := by
  refine ⟨4, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t31 : T 31 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t32 : T 32 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t34 : T 34 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t41 : T 41 := by
  refine ⟨5, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t46 : T 46 := by
  refine ⟨5, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t62 : T 62 := by
  refine ⟨9, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t63 : T 63 := by
  refine ⟨10, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t64 : T 64 := by
  refine ⟨10, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t74 : T 74 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t76 : T 76 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t79 : T 79 := by
  refine ⟨3, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t94 : T 94 := by
  refine ⟨6, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t99 : T 99 := by
  refine ⟨7, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t125 : T 125 := by
  refine ⟨11, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t166 : T 166 := by
  refine ⟨17, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem t178 : T 178 := by
  refine ⟨18, ?_⟩
  rw [PrimeRanks.nth_eq _ (by decide)]
  decide +kernel

private theorem bounded {s : Set (ℕ × ℕ × ℕ)} (n : ℕ)
    (h : ∀ x ∈ s, x.1 + x.2.1 + x.2.2 = n) : s.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  intro x hx
  have e := h x hx
  exact ⟨show x.1 ≤ n by omega, show x.2.1 ≤ n by omega, show x.2.2 ≤ n by omega⟩

private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ x : ℕ × ℕ × ℕ, 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1 (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 15) : Row i := by
  interval_cases i
  · exact ⟨(1, 1, 1), by decide, by decide, by decide, by decide, t1, t1, t1⟩
  · exact ⟨(1, 2, 2), by decide, by decide, by decide, by decide, t1, t2, t2⟩
  · exact ⟨(1, 2, 4), by decide, by decide, by decide, by decide, t1, t2, t4⟩
  · exact ⟨(1, 4, 4), by decide, by decide, by decide, by decide, t1, t4, t4⟩
  · exact ⟨(1, 5, 5), by decide, by decide, by decide, by decide, t1, t5, t5⟩
  · exact ⟨(4, 4, 5), by decide, by decide, by decide, by decide, t4, t4, t5⟩
  · exact ⟨(5, 5, 5), by decide, by decide, by decide, by decide, t5, t5, t5⟩
  · exact ⟨(5, 6, 6), by decide, by decide, by decide, by decide, t5, t6, t6⟩
  · exact ⟨(5, 7, 7), by decide, by decide, by decide, by decide, t5, t7, t7⟩
  · exact ⟨(7, 7, 7), by decide, by decide, by decide, by decide, t7, t7, t7⟩
  · exact ⟨(7, 8, 8), by decide, by decide, by decide, by decide, t7, t8, t8⟩
  · exact ⟨(1, 12, 12), by decide, by decide, by decide, by decide, t1, t12, t12⟩
  · exact ⟨(7, 8, 12), by decide, by decide, by decide, by decide, t7, t8, t12⟩
  · exact ⟨(5, 12, 12), by decide, by decide, by decide, by decide, t5, t12, t12⟩
  · exact ⟨(7, 12, 12), by decide, by decide, by decide, by decide, t7, t12, t12⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases16 (i : ℕ) (lo : 16 ≤ i) (hi : i ≤ 30) : Row i := by
  interval_cases i
  · exact ⟨(5, 14, 14), by decide, by decide, by decide, by decide, t5, t14, t14⟩
  · exact ⟨(7, 14, 14), by decide, by decide, by decide, by decide, t7, t14, t14⟩
  · exact ⟨(4, 14, 19), by decide, by decide, by decide, by decide, t4, t14, t19⟩
  · exact ⟨(1, 19, 19), by decide, by decide, by decide, by decide, t1, t19, t19⟩
  · exact ⟨(8, 14, 19), by decide, by decide, by decide, by decide, t8, t14, t19⟩
  · exact ⟨(5, 19, 19), by decide, by decide, by decide, by decide, t5, t19, t19⟩
  · exact ⟨(7, 19, 19), by decide, by decide, by decide, by decide, t7, t19, t19⟩
  · exact ⟨(14, 14, 19), by decide, by decide, by decide, by decide, t14, t14, t19⟩
  · exact ⟨(7, 21, 21), by decide, by decide, by decide, by decide, t7, t21, t21⟩
  · exact ⟨(1, 19, 31), by decide, by decide, by decide, by decide, t1, t19, t31⟩
  · exact ⟨(1, 21, 31), by decide, by decide, by decide, by decide, t1, t21, t31⟩
  · exact ⟨(5, 19, 31), by decide, by decide, by decide, by decide, t5, t19, t31⟩
  · exact ⟨(19, 19, 19), by decide, by decide, by decide, by decide, t19, t19, t19⟩
  · exact ⟨(19, 19, 21), by decide, by decide, by decide, by decide, t19, t19, t21⟩
  · exact ⟨(19, 21, 21), by decide, by decide, by decide, by decide, t19, t21, t21⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases31 (i : ℕ) (lo : 31 ≤ i) (hi : i ≤ 45) : Row i := by
  interval_cases i
  · exact ⟨(21, 21, 21), by decide, by decide, by decide, by decide, t21, t21, t21⟩
  · exact ⟨(1, 32, 32), by decide, by decide, by decide, by decide, t1, t32, t32⟩
  · exact ⟨(5, 31, 31), by decide, by decide, by decide, by decide, t5, t31, t31⟩
  · exact ⟨(7, 31, 31), by decide, by decide, by decide, by decide, t7, t31, t31⟩
  · exact ⟨(19, 21, 31), by decide, by decide, by decide, by decide, t19, t21, t31⟩
  · exact ⟨(21, 21, 31), by decide, by decide, by decide, by decide, t21, t21, t31⟩
  · exact ⟨(12, 31, 32), by decide, by decide, by decide, by decide, t12, t31, t32⟩
  · exact ⟨(14, 31, 32), by decide, by decide, by decide, by decide, t14, t31, t32⟩
  · exact ⟨(14, 31, 34), by decide, by decide, by decide, by decide, t14, t31, t34⟩
  · exact ⟨(19, 31, 31), by decide, by decide, by decide, by decide, t19, t31, t31⟩
  · exact ⟨(21, 31, 31), by decide, by decide, by decide, by decide, t21, t31, t31⟩
  · exact ⟨(21, 32, 32), by decide, by decide, by decide, by decide, t21, t32, t32⟩
  · exact ⟨(19, 34, 34), by decide, by decide, by decide, by decide, t19, t34, t34⟩
  · exact ⟨(21, 34, 34), by decide, by decide, by decide, by decide, t21, t34, t34⟩
  · exact ⟨(19, 31, 41), by decide, by decide, by decide, by decide, t19, t31, t41⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases46 (i : ℕ) (lo : 46 ≤ i) (hi : i ≤ 60) : Row i := by
  interval_cases i
  · exact ⟨(31, 31, 31), by decide, by decide, by decide, by decide, t31, t31, t31⟩
  · exact ⟨(31, 32, 32), by decide, by decide, by decide, by decide, t31, t32, t32⟩
  · exact ⟨(31, 32, 34), by decide, by decide, by decide, by decide, t31, t32, t34⟩
  · exact ⟨(31, 34, 34), by decide, by decide, by decide, by decide, t31, t34, t34⟩
  · exact ⟨(19, 41, 41), by decide, by decide, by decide, by decide, t19, t41, t41⟩
  · exact ⟨(21, 41, 41), by decide, by decide, by decide, by decide, t21, t41, t41⟩
  · exact ⟨(32, 32, 41), by decide, by decide, by decide, by decide, t32, t32, t41⟩
  · exact ⟨(32, 34, 41), by decide, by decide, by decide, by decide, t32, t34, t41⟩
  · exact ⟨(34, 34, 41), by decide, by decide, by decide, by decide, t34, t34, t41⟩
  · exact ⟨(19, 46, 46), by decide, by decide, by decide, by decide, t19, t46, t46⟩
  · exact ⟨(31, 41, 41), by decide, by decide, by decide, by decide, t31, t41, t41⟩
  · exact ⟨(7, 46, 62), by decide, by decide, by decide, by decide, t7, t46, t62⟩
  · exact ⟨(14, 41, 62), by decide, by decide, by decide, by decide, t14, t41, t62⟩
  · exact ⟨(32, 41, 46), by decide, by decide, by decide, by decide, t32, t41, t46⟩
  · exact ⟨(34, 41, 46), by decide, by decide, by decide, by decide, t34, t41, t46⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases61 (i : ℕ) (lo : 61 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  · exact ⟨(41, 41, 41), by decide, by decide, by decide, by decide, t41, t41, t41⟩
  · exact ⟨(1, 62, 62), by decide, by decide, by decide, by decide, t1, t62, t62⟩
  · exact ⟨(19, 46, 62), by decide, by decide, by decide, by decide, t19, t46, t62⟩
  · exact ⟨(5, 62, 62), by decide, by decide, by decide, by decide, t5, t62, t62⟩
  · exact ⟨(7, 62, 62), by decide, by decide, by decide, by decide, t7, t62, t62⟩
  · exact ⟨(41, 46, 46), by decide, by decide, by decide, by decide, t41, t46, t46⟩
  · exact ⟨(32, 41, 62), by decide, by decide, by decide, by decide, t32, t41, t62⟩
  · exact ⟨(34, 41, 62), by decide, by decide, by decide, by decide, t34, t41, t62⟩
  · exact ⟨(31, 46, 62), by decide, by decide, by decide, by decide, t31, t46, t62⟩
  · exact ⟨(32, 46, 63), by decide, by decide, by decide, by decide, t32, t46, t63⟩
  · exact ⟨(19, 62, 62), by decide, by decide, by decide, by decide, t19, t62, t62⟩
  · exact ⟨(21, 62, 62), by decide, by decide, by decide, by decide, t21, t62, t62⟩
  · exact ⟨(21, 63, 63), by decide, by decide, by decide, by decide, t21, t63, t63⟩
  · exact ⟨(41, 46, 62), by decide, by decide, by decide, by decide, t41, t46, t62⟩
  · exact ⟨(41, 46, 64), by decide, by decide, by decide, by decide, t41, t46, t64⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨(5, 74, 74), by decide, by decide, by decide, by decide, t5, t74, t74⟩
  · exact ⟨(31, 62, 62), by decide, by decide, by decide, by decide, t31, t62, t62⟩
  · exact ⟨(31, 63, 63), by decide, by decide, by decide, by decide, t31, t63, t63⟩
  · exact ⟨(34, 62, 63), by decide, by decide, by decide, by decide, t34, t62, t63⟩
  · exact ⟨(34, 63, 64), by decide, by decide, by decide, by decide, t34, t63, t64⟩
  · exact ⟨(41, 46, 76), by decide, by decide, by decide, by decide, t41, t46, t76⟩
  · exact ⟨(41, 62, 62), by decide, by decide, by decide, by decide, t41, t62, t62⟩
  · exact ⟨(41, 63, 63), by decide, by decide, by decide, by decide, t41, t63, t63⟩
  · exact ⟨(41, 64, 64), by decide, by decide, by decide, by decide, t41, t64, t64⟩
  · exact ⟨(46, 62, 63), by decide, by decide, by decide, by decide, t46, t62, t63⟩
  · exact ⟨(46, 63, 64), by decide, by decide, by decide, by decide, t46, t63, t64⟩
  · exact ⟨(32, 64, 79), by decide, by decide, by decide, by decide, t32, t64, t79⟩
  · exact ⟨(41, 62, 74), by decide, by decide, by decide, by decide, t41, t62, t74⟩
  · exact ⟨(31, 74, 74), by decide, by decide, by decide, by decide, t31, t74, t74⟩
  · exact ⟨(31, 74, 76), by decide, by decide, by decide, by decide, t31, t74, t76⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨(46, 63, 74), by decide, by decide, by decide, by decide, t46, t63, t74⟩
  · exact ⟨(46, 63, 76), by decide, by decide, by decide, by decide, t46, t63, t76⟩
  · exact ⟨(62, 62, 63), by decide, by decide, by decide, by decide, t62, t62, t63⟩
  · exact ⟨(63, 63, 63), by decide, by decide, by decide, by decide, t63, t63, t63⟩
  · exact ⟨(63, 64, 64), by decide, by decide, by decide, by decide, t63, t64, t64⟩
  · exact ⟨(41, 76, 76), by decide, by decide, by decide, by decide, t41, t76, t76⟩
  · exact ⟨(7, 94, 94), by decide, by decide, by decide, by decide, t7, t94, t94⟩
  · exact ⟨(41, 62, 94), by decide, by decide, by decide, by decide, t41, t62, t94⟩
  · exact ⟨(62, 63, 74), by decide, by decide, by decide, by decide, t62, t63, t74⟩
  · exact ⟨(63, 64, 74), by decide, by decide, by decide, by decide, t63, t64, t74⟩
  · exact ⟨(63, 64, 76), by decide, by decide, by decide, by decide, t63, t64, t76⟩
  · exact ⟨(62, 64, 79), by decide, by decide, by decide, by decide, t62, t64, t79⟩
  · exact ⟨(64, 64, 79), by decide, by decide, by decide, by decide, t64, t64, t79⟩
  · exact ⟨(21, 94, 94), by decide, by decide, by decide, by decide, t21, t94, t94⟩
  · exact ⟨(63, 74, 74), by decide, by decide, by decide, by decide, t63, t74, t74⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨(63, 74, 76), by decide, by decide, by decide, by decide, t63, t74, t76⟩
  · exact ⟨(63, 76, 76), by decide, by decide, by decide, by decide, t63, t76, t76⟩
  · exact ⟨(62, 76, 79), by decide, by decide, by decide, by decide, t62, t76, t79⟩
  · exact ⟨(64, 76, 79), by decide, by decide, by decide, by decide, t64, t76, t79⟩
  · exact ⟨(63, 79, 79), by decide, by decide, by decide, by decide, t63, t79, t79⟩
  · exact ⟨(62, 62, 99), by decide, by decide, by decide, by decide, t62, t62, t99⟩
  · exact ⟨(32, 94, 99), by decide, by decide, by decide, by decide, t32, t94, t99⟩
  · exact ⟨(74, 74, 79), by decide, by decide, by decide, by decide, t74, t74, t79⟩
  · exact ⟨(74, 76, 79), by decide, by decide, by decide, by decide, t74, t76, t79⟩
  · exact ⟨(76, 76, 79), by decide, by decide, by decide, by decide, t76, t76, t79⟩
  · exact ⟨(63, 76, 94), by decide, by decide, by decide, by decide, t63, t76, t94⟩
  · exact ⟨(62, 79, 94), by decide, by decide, by decide, by decide, t62, t79, t94⟩
  · exact ⟨(79, 79, 79), by decide, by decide, by decide, by decide, t79, t79, t79⟩
  · exact ⟨(41, 99, 99), by decide, by decide, by decide, by decide, t41, t99, t99⟩
  · exact ⟨(63, 79, 99), by decide, by decide, by decide, by decide, t63, t79, t99⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) : Row i := by
  interval_cases i
  · exact ⟨(19, 99, 125), by decide, by decide, by decide, by decide, t19, t99, t125⟩
  · exact ⟨(21, 99, 125), by decide, by decide, by decide, by decide, t21, t99, t125⟩
  · exact ⟨(74, 79, 94), by decide, by decide, by decide, by decide, t74, t79, t94⟩
  · exact ⟨(76, 79, 94), by decide, by decide, by decide, by decide, t76, t79, t94⟩
  · exact ⟨(63, 94, 94), by decide, by decide, by decide, by decide, t63, t94, t94⟩
  · exact ⟨(34, 94, 125), by decide, by decide, by decide, by decide, t34, t94, t125⟩
  · exact ⟨(62, 94, 99), by decide, by decide, by decide, by decide, t62, t94, t99⟩
  · exact ⟨(64, 94, 99), by decide, by decide, by decide, by decide, t64, t94, t99⟩
  · exact ⟨(14, 79, 166), by decide, by decide, by decide, by decide, t14, t79, t166⟩
  · exact ⟨(63, 99, 99), by decide, by decide, by decide, by decide, t63, t99, t99⟩
  · exact ⟨(62, 76, 125), by decide, by decide, by decide, by decide, t62, t76, t125⟩
  · exact ⟨(41, 99, 125), by decide, by decide, by decide, by decide, t41, t99, t125⟩
  · exact ⟨(79, 94, 94), by decide, by decide, by decide, by decide, t79, t94, t94⟩
  · exact ⟨(76, 94, 99), by decide, by decide, by decide, by decide, t76, t94, t99⟩
  · exact ⟨(21, 125, 125), by decide, by decide, by decide, by decide, t21, t125, t125⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) : Row i := by
  interval_cases i
  · exact ⟨(74, 74, 125), by decide, by decide, by decide, by decide, t74, t74, t125⟩
  · exact ⟨(74, 76, 125), by decide, by decide, by decide, by decide, t74, t76, t125⟩
  · exact ⟨(79, 99, 99), by decide, by decide, by decide, by decide, t79, t99, t99⟩
  · exact ⟨(14, 99, 166), by decide, by decide, by decide, by decide, t14, t99, t166⟩
  · exact ⟨(31, 125, 125), by decide, by decide, by decide, by decide, t31, t125, t125⟩
  · exact ⟨(64, 94, 125), by decide, by decide, by decide, by decide, t64, t94, t125⟩
  · exact ⟨(8, 99, 178), by decide, by decide, by decide, by decide, t8, t99, t178⟩
  · exact ⟨(94, 94, 99), by decide, by decide, by decide, by decide, t94, t94, t99⟩
  · exact ⟨(12, 99, 178), by decide, by decide, by decide, by decide, t12, t99, t178⟩
  · exact ⟨(41, 125, 125), by decide, by decide, by decide, by decide, t41, t125, t125⟩
  · exact ⟨(74, 94, 125), by decide, by decide, by decide, by decide, t74, t94, t125⟩
  · exact ⟨(76, 94, 125), by decide, by decide, by decide, by decide, t76, t94, t125⟩
  · exact ⟨(99, 99, 99), by decide, by decide, by decide, by decide, t99, t99, t99⟩
  · exact ⟨(8, 125, 166), by decide, by decide, by decide, by decide, t8, t125, t166⟩
  · exact ⟨(41, 94, 166), by decide, by decide, by decide, by decide, t41, t94, t166⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 150) : Row i := by
  by_cases hb1 : i ≤ 15
  · exact cases1 i (by omega) hb1
  by_cases hb16 : i ≤ 30
  · exact cases16 i (by omega) hb16
  by_cases hb31 : i ≤ 45
  · exact cases31 i (by omega) hb31
  by_cases hb46 : i ≤ 60
  · exact cases46 i (by omega) hb46
  by_cases hb61 : i ≤ 75
  · exact cases61 i (by omega) hb61
  by_cases hb76 : i ≤ 90
  · exact cases76 i (by omega) hb76
  by_cases hb91 : i ≤ 105
  · exact cases91 i (by omega) hb91
  by_cases hb106 : i ≤ 120
  · exact cases106 i (by omega) hb106
  by_cases hb121 : i ≤ 135
  · exact cases121 i (by omega) hb121
  exact cases136 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a242976_R2_H2_R1.H1 := by
  intro n hl hu ho
  obtain ⟨i,hi⟩ := ho
  unfold a
  apply (Set.ncard_pos (bounded n (fun _ h => h.2.2.2.1))).2
  subst n
  exact allCases i (by omega) (by omega)
