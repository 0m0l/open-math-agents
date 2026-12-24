import OMAReductions.R_oeis_a233204_R2_H2_R1

-- Ranks adapted from @SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.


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
  | 4 => 0x7c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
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
theorem steps : ∀ i : Fin 300, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 300) :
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

theorem nth_eq (j : ℕ) (hj : j < 300) :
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

private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

private lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

private def small (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 16384) &&
    (List.range 126).all fun i => decide (i+2 < n → ¬ i+2 ∣ n)

private lemma small_ok (n : ℕ) (h : small n = true) : n.Prime := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, fun d hd hs => ?_⟩
  have hlt := Nat.sqrt_lt_self h.1.1
  have hmax : Nat.sqrt n < 128 := Nat.sqrt_lt.mpr (by omega)
  simpa only [Nat.sub_add_cancel hd] using h.2 (d - 2) (by omega) (by omega)

private inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

private def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^40) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 40 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 40 ((n-1)/f.1) % n ≠ 1)

private theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 40 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 40 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private theorem answer (i k p : ℕ) (hk : 0 < k ∧ 2*k < i)
    (he : 2^k * primeAt (i-k-1) + 3 = p) (hp : p.Prime) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = i ∧ (2 ^ k * primeAt (m-1) + 3).Prime := by
  exact ⟨k, i-k, hk.1, by omega, by omega, he.symm ▸ hp⟩

private abbrev Row (i : ℕ) : Prop :=
  primeAt (i-2) % 5 ≠ 1 → ¬ (2 * primeAt (i-2) + 3).Prime →
  ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = i ∧ (2 ^ k * primeAt (m-1) + 3).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4 (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 13) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 10 2 79 (by decide) (by decide +kernel) (check_ok 16 79 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 13 2 127 (by decide) (by decide +kernel) (check_ok 16 127 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases14 (i : ℕ) (lo : 14 ≤ i) (hi : i ≤ 23) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 18 3 379 (by decide) (by decide +kernel) (check_ok 16 379 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 23 3 571 (by decide) (by decide +kernel) (check_ok 16 571 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases24 (i : ℕ) (lo : 24 ≤ i) (hi : i ≤ 33) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 24 3 587 (by decide) (by decide +kernel) (check_ok 16 587 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 28 4 1427 (by decide) (by decide +kernel) (check_ok 16 1427 s (by decide +kernel))
  · exact fun _ _ => answer 29 3 811 (by decide) (by decide +kernel) (check_ok 16 811 s (by decide +kernel))
  · exact fun _ _ => answer 30 2 431 (by decide) (by decide +kernel) (check_ok 16 431 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases34 (i : ℕ) (lo : 34 ≤ i) (hi : i ≤ 43) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 36 4 2099 (by decide) (by decide +kernel) (check_ok 16 2099 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 39 2 631 (by decide) (by decide +kernel) (check_ok 16 631 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 42 12 462851 (by decide) (by decide +kernel) (check_ok 16 462851 (c 2 [(2, 1, s), (5, 2, s), (9257, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases44 (i : ℕ) (lo : 44 ≤ i) (hi : i ≤ 53) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 52 2 919 (by decide) (by decide +kernel) (check_ok 16 919 s (by decide +kernel))
  · exact fun _ _ => answer 53 13 1417219 (by decide) (by decide +kernel) (check_ok 16 1417219 (c 2 [(2, 1, s), (3, 1, s), (11, 1, s), (109, 1, s), (197, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases54 (i : ℕ) (lo : 54 ≤ i) (hi : i ≤ 63) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 56 3 1931 (by decide) (by decide +kernel) (check_ok 16 1931 s (by decide +kernel))
  · exact fun _ _ => answer 57 2 1031 (by decide) (by decide +kernel) (check_ok 16 1031 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 63 3 2251 (by decide) (by decide +kernel) (check_ok 16 2251 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases64 (i : ℕ) (lo : 64 ≤ i) (hi : i ≤ 73) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 66 3 2459 (by decide) (by decide +kernel) (check_ok 16 2459 s (by decide +kernel))
  · exact fun _ _ => answer 67 10 275459 (by decide) (by decide +kernel) (check_ok 16 275459 (c 2 [(2, 1, s), (43, 1, s), (3203, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 70 8 75011 (by decide) (by decide +kernel) (check_ok 16 75011 (c 6 [(2, 1, s), (5, 1, s), (13, 1, s), (577, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 73 6 21187 (by decide) (by decide +kernel) (check_ok 16 21187 (c 2 [(2, 1, s), (3, 2, s), (11, 1, s), (107, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases74 (i : ℕ) (lo : 74 ≤ i) (hi : i ≤ 83) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 74 2 1439 (by decide) (by decide +kernel) (check_ok 16 1439 s (by decide +kernel))
  · exact fun _ _ => answer 75 2 1471 (by decide) (by decide +kernel) (check_ok 16 1471 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 78 11 677891 (by decide) (by decide +kernel) (check_ok 16 677891 (c 6 [(2, 1, s), (5, 1, s), (67789, 1, (c 6 [(2, 2, s), (3, 2, s), (7, 1, s), (269, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 82 5 12451 (by decide) (by decide +kernel) (check_ok 16 12451 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases84 (i : ℕ) (lo : 84 ≤ i) (hi : i ≤ 93) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 85 3 3371 (by decide) (by decide +kernel) (check_ok 16 3371 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 87 2 1759 (by decide) (by decide +kernel) (check_ok 16 1759 s (by decide +kernel))
  · exact fun _ _ => answer 88 6 26947 (by decide) (by decide +kernel) (check_ok 16 26947 (c 2 [(2, 1, s), (3, 3, s), (499, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 89 3 3547 (by decide) (by decide +kernel) (check_ok 16 3547 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 93 2 1871 (by decide) (by decide +kernel) (check_ok 16 1871 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases94 (i : ℕ) (lo : 94 ≤ i) (hi : i ≤ 103) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 96 5 14947 (by decide) (by decide +kernel) (check_ok 16 14947 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases104 (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 113) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 105 8 130307 (by decide) (by decide +kernel) (check_ok 16 130307 (c 2 [(2, 1, s), (11, 1, s), (5923, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 107 2 2287 (by decide) (by decide +kernel) (check_ok 16 2287 s (by decide +kernel))
  · exact fun _ _ => answer 108 2 2311 (by decide) (by decide +kernel) (check_ok 16 2311 s (by decide +kernel))
  · exact fun _ _ => answer 109 2 2351 (by decide) (by decide +kernel) (check_ok 16 2351 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases114 (i : ℕ) (lo : 114 ≤ i) (hi : i ≤ 123) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 115 10 584707 (by decide) (by decide +kernel) (check_ok 16 584707 (c 5 [(2, 1, s), (3, 1, s), (19, 1, s), (23, 1, s), (223, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 120 2 2591 (by decide) (by decide +kernel) (check_ok 16 2591 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 123 2 2647 (by decide) (by decide +kernel) (check_ok 16 2647 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases124 (i : ℕ) (lo : 124 ≤ i) (hi : i ≤ 133) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 124 5 20899 (by decide) (by decide +kernel) (check_ok 16 20899 (c 2 [(2, 1, s), (3, 5, s), (43, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 125 2 2711 (by decide) (by decide +kernel) (check_ok 16 2711 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 128 3 5531 (by decide) (by decide +kernel) (check_ok 16 5531 s (by decide +kernel))
  · exact fun _ _ => answer 129 4 11059 (by decide) (by decide +kernel) (check_ok 16 11059 s (by decide +kernel))
  · exact fun _ _ => answer 130 2 2879 (by decide) (by decide +kernel) (check_ok 16 2879 s (by decide +kernel))
  · exact fun _ _ => answer 131 7 87427 (by decide) (by decide +kernel) (check_ok 16 87427 (c 2 [(2, 1, s), (3, 3, s), (1619, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases134 (i : ℕ) (lo : 134 ≤ i) (hi : i ≤ 143) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 135 4 11827 (by decide) (by decide +kernel) (check_ok 16 11827 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 137 7 93827 (by decide) (by decide +kernel) (check_ok 16 93827 (c 2 [(2, 1, s), (43, 1, s), (1091, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 139 7 95107 (by decide) (by decide +kernel) (check_ok 16 95107 (c 5 [(2, 1, s), (3, 1, s), (11, 2, s), (131, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases144 (i : ℕ) (lo : 144 ≤ i) (hi : i ≤ 153) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 144 3 6491 (by decide) (by decide +kernel) (check_ok 16 6491 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 146 7 102019 (by decide) (by decide +kernel) (check_ok 16 102019 (c 2 [(2, 1, s), (3, 1, s), (7, 2, s), (347, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 147 2 3319 (by decide) (by decide +kernel) (check_ok 16 3319 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 149 4 13267 (by decide) (by decide +kernel) (check_ok 16 13267 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 151 20 774897667 (by decide) (by decide +kernel) (check_ok 16 774897667 (c 2 [(2, 1, s), (3, 1, s), (433, 1, s), (461, 1, s), (647, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 152 5 27299 (by decide) (by decide +kernel) (check_ok 16 27299 (c 2 [(2, 1, s), (13649, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases154 (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 163) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 154 2 3527 (by decide) (by decide +kernel) (check_ok 16 3527 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 156 9 436739 (by decide) (by decide +kernel) (check_ok 16 436739 (c 2 [(2, 1, s), (139, 1, s), (1571, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 158 8 220931 (by decide) (by decide +kernel) (check_ok 16 220931 (c 2 [(2, 1, s), (5, 1, s), (22093, 1, (c 6 [(2, 2, s), (3, 1, s), (7, 1, s), (263, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 162 2 3767 (by decide) (by decide +kernel) (check_ok 16 3767 s (by decide +kernel))
  · exact fun _ _ => answer 163 16 55902211 (by decide) (by decide +kernel) (check_ok 16 55902211 (c 10 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (13, 1, s), (20477, 1, (c 2 [(2, 2, s), (5119, 1, s)]))]) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases164 (i : ℕ) (lo : 164 ≤ i) (hi : i ≤ 173) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 164 25 26742882307 (by decide) (by decide +kernel) (check_ok 16 26742882307 (c 2 [(2, 1, s), (3, 1, s), (7, 1, s), (2203, 1, s), (289031, 1, (c 7 [(2, 1, s), (5, 1, s), (7, 1, s), (4129, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 166 5 30307 (by decide) (by decide +kernel) (check_ok 16 30307 (c 2 [(2, 1, s), (3, 1, s), (5051, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 167 2 3911 (by decide) (by decide +kernel) (check_ok 16 3911 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 170 4 15731 (by decide) (by decide +kernel) (check_ok 16 15731 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 172 8 248579 (by decide) (by decide +kernel) (check_ok 16 248579 (c 2 [(2, 1, s), (11, 1, s), (11299, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases174 (i : ℕ) (lo : 174 ≤ i) (hi : i ≤ 183) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 177 2 4159 (by decide) (by decide +kernel) (check_ok 16 4159 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 182 4 16979 (by decide) (by decide +kernel) (check_ok 16 16979 (c 2 [(2, 1, s), (13, 1, s), (653, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases184 (i : ℕ) (lo : 184 ≤ i) (hi : i ≤ 193) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 184 3 8699 (by decide) (by decide +kernel) (check_ok 16 8699 s (by decide +kernel))
  · exact fun _ _ => answer 185 3 8731 (by decide) (by decide +kernel) (check_ok 16 8731 s (by decide +kernel))
  · exact fun _ _ => answer 186 2 4391 (by decide) (by decide +kernel) (check_ok 16 4391 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 189 5 35107 (by decide) (by decide +kernel) (check_ok 16 35107 (c 2 [(2, 1, s), (3, 1, s), (5851, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 190 4 17747 (by decide) (by decide +kernel) (check_ok 16 17747 (c 2 [(2, 1, s), (19, 1, s), (467, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 193 9 561667 (by decide) (by decide +kernel) (check_ok 16 561667 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (43, 1, s), (311, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases194 (i : ℕ) (lo : 194 ≤ i) (hi : i ≤ 203) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 199 3 9547 (by decide) (by decide +kernel) (check_ok 16 9547 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 201 2 4871 (by decide) (by decide +kernel) (check_ok 16 4871 s (by decide +kernel))
  · exact fun _ _ => answer 202 3 9739 (by decide) (by decide +kernel) (check_ok 16 9739 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases204 (i : ℕ) (lo : 204 ≤ i) (hi : i ≤ 213) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 205 2 4951 (by decide) (by decide +kernel) (check_ok 16 4951 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 208 6 78787 (by decide) (by decide +kernel) (check_ok 16 78787 (c 2 [(2, 1, s), (3, 3, s), (1459, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 209 2 5119 (by decide) (by decide +kernel) (check_ok 16 5119 s (by decide +kernel))
  · exact fun _ _ => answer 210 6 79939 (by decide) (by decide +kernel) (check_ok 16 79939 (c 3 [(2, 1, s), (3, 2, s), (4441, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 212 2 5167 (by decide) (by decide +kernel) (check_ok 16 5167 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases214 (i : ℕ) (lo : 214 ≤ i) (hi : i ≤ 223) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 216 2 5231 (by decide) (by decide +kernel) (check_ok 16 5231 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 220 4 21139 (by decide) (by decide +kernel) (check_ok 16 21139 (c 2 [(2, 1, s), (3, 1, s), (13, 1, s), (271, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases224 (i : ℕ) (lo : 224 ≤ i) (hi : i ≤ 233) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 224 6 87107 (by decide) (by decide +kernel) (check_ok 16 87107 (c 2 [(2, 1, s), (97, 1, s), (449, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 225 2 5639 (by decide) (by decide +kernel) (check_ok 16 5639 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 228 14 21413891 (by decide) (by decide +kernel) (check_ok 16 21413891 (c 6 [(2, 1, s), (5, 1, s), (29, 1, s), (41, 1, s), (1801, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 229 11 2787331 (by decide) (by decide +kernel) (check_ok 16 2787331 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (13, 1, s), (1021, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 233 5 46051 (by decide) (by decide +kernel) (check_ok 16 46051 (c 3 [(2, 1, s), (3, 1, s), (5, 2, s), (307, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases234 (i : ℕ) (lo : 234 ≤ i) (hi : i ≤ 243) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 237 4 23539 (by decide) (by decide +kernel) (check_ok 16 23539 (c 2 [(2, 1, s), (3, 1, s), (3923, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 238 3 11867 (by decide) (by decide +kernel) (check_ok 16 11867 s (by decide +kernel))
  · exact fun _ _ => answer 239 8 371971 (by decide) (by decide +kernel) (check_ok 16 371971 (c 2 [(2, 1, s), (3, 2, s), (5, 1, s), (4133, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases244 (i : ℕ) (lo : 244 ≤ i) (hi : i ≤ 253) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 245 3 12251 (by decide) (by decide +kernel) (check_ok 16 12251 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 250 2 6287 (by decide) (by decide +kernel) (check_ok 16 6287 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 252 5 50147 (by decide) (by decide +kernel) (check_ok 16 50147 (c 2 [(2, 1, s), (25073, 1, (c 3 [(2, 4, s), (1567, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases254 (i : ℕ) (lo : 254 ≤ i) (hi : i ≤ 263) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 257 7 202627 (by decide) (by decide +kernel) (check_ok 16 202627 (c 2 [(2, 1, s), (3, 2, s), (11257, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 260 13 12836867 (by decide) (by decide +kernel) (check_ok 16 12836867 (c 2 [(2, 1, s), (7, 1, s), (59, 1, s), (15541, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 261 2 6551 (by decide) (by decide +kernel) (check_ok 16 6551 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 263 3 13259 (by decide) (by decide +kernel) (check_ok 16 13259 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases264 (i : ℕ) (lo : 264 ≤ i) (hi : i ≤ 273) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 264 5 52387 (by decide) (by decide +kernel) (check_ok 16 52387 (c 2 [(2, 1, s), (3, 1, s), (8731, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 266 16 103743491 (by decide) (by decide +kernel) (check_ok 16 103743491 (c 2 [(2, 1, s), (5, 1, s), (10374349, 1, (c 2 [(2, 2, s), (3, 1, s), (677, 1, s), (1277, 1, s)]))]) (by decide +kernel))
  · exact fun _ _ => answer 267 2 6791 (by decide) (by decide +kernel) (check_ok 16 6791 s (by decide +kernel))
  · exact fun _ _ => answer 268 4 27091 (by decide) (by decide +kernel) (check_ok 16 27091 (c 2 [(2, 1, s), (3, 2, s), (5, 1, s), (7, 1, s), (43, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 273 2 6967 (by decide) (by decide +kernel) (check_ok 16 6967 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases274 (i : ℕ) (lo : 274 ≤ i) (hi : i ≤ 283) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 274 2 6991 (by decide) (by decide +kernel) (check_ok 16 6991 s (by decide +kernel))
  · exact fun _ _ => answer 275 7 220291 (by decide) (by decide +kernel) (check_ok 16 220291 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (1049, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 277 4 28051 (by decide) (by decide +kernel) (check_ok 16 28051 (c 2 [(2, 1, s), (3, 1, s), (5, 2, s), (11, 1, s), (17, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 278 5 56099 (by decide) (by decide +kernel) (check_ok 16 56099 (c 2 [(2, 1, s), (7, 1, s), (4007, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 282 2 7247 (by decide) (by decide +kernel) (check_ok 16 7247 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases284 (i : ℕ) (lo : 284 ≤ i) (hi : i ≤ 293) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 286 3 14779 (by decide) (by decide +kernel) (check_ok 16 14779 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 288 2 7487 (by decide) (by decide +kernel) (check_ok 16 7487 s (by decide +kernel))
  · exact fun _ _ => answer 289 6 118211 (by decide) (by decide +kernel) (check_ok 16 118211 (c 6 [(2, 1, s), (5, 1, s), (11821, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 291 11 3708931 (by decide) (by decide +kernel) (check_ok 16 3708931 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (123631, 1, (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (13, 1, s), (317, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 293 2 7607 (by decide) (by decide +kernel) (check_ok 16 7607 s (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases294 (i : ℕ) (lo : 294 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 294 10 1905667 (by decide) (by decide +kernel) (check_ok 16 1905667 (c 2 [(2, 1, s), (3, 1, s), (7, 1, s), (17, 2, s), (157, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 296 2 7727 (by decide) (by decide +kernel) (check_ok 16 7727 s (by decide +kernel))
  · exact fun _ _ => answer 297 3 15451 (by decide) (by decide +kernel) (check_ok 16 15451 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 299 4 30931 (by decide) (by decide +kernel) (check_ok 16 30931 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (1031, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 300 13 15343619 (by decide) (by decide +kernel) (check_ok 16 15343619 (c 2 [(2, 1, s), (7671809, 1, (c 3 [(2, 12, s), (1873, 1, s)]))]) (by decide +kernel))

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 300) : Row i := by
  by_cases hb4 : i ≤ 13
  · exact cases4 i (by omega) hb4
  by_cases hb14 : i ≤ 23
  · exact cases14 i (by omega) hb14
  by_cases hb24 : i ≤ 33
  · exact cases24 i (by omega) hb24
  by_cases hb34 : i ≤ 43
  · exact cases34 i (by omega) hb34
  by_cases hb44 : i ≤ 53
  · exact cases44 i (by omega) hb44
  by_cases hb54 : i ≤ 63
  · exact cases54 i (by omega) hb54
  by_cases hb64 : i ≤ 73
  · exact cases64 i (by omega) hb64
  by_cases hb74 : i ≤ 83
  · exact cases74 i (by omega) hb74
  by_cases hb84 : i ≤ 93
  · exact cases84 i (by omega) hb84
  by_cases hb94 : i ≤ 103
  · exact cases94 i (by omega) hb94
  by_cases hb104 : i ≤ 113
  · exact cases104 i (by omega) hb104
  by_cases hb114 : i ≤ 123
  · exact cases114 i (by omega) hb114
  by_cases hb124 : i ≤ 133
  · exact cases124 i (by omega) hb124
  by_cases hb134 : i ≤ 143
  · exact cases134 i (by omega) hb134
  by_cases hb144 : i ≤ 153
  · exact cases144 i (by omega) hb144
  by_cases hb154 : i ≤ 163
  · exact cases154 i (by omega) hb154
  by_cases hb164 : i ≤ 173
  · exact cases164 i (by omega) hb164
  by_cases hb174 : i ≤ 183
  · exact cases174 i (by omega) hb174
  by_cases hb184 : i ≤ 193
  · exact cases184 i (by omega) hb184
  by_cases hb194 : i ≤ 203
  · exact cases194 i (by omega) hb194
  by_cases hb204 : i ≤ 213
  · exact cases204 i (by omega) hb204
  by_cases hb214 : i ≤ 223
  · exact cases214 i (by omega) hb214
  by_cases hb224 : i ≤ 233
  · exact cases224 i (by omega) hb224
  by_cases hb234 : i ≤ 243
  · exact cases234 i (by omega) hb234
  by_cases hb244 : i ≤ 253
  · exact cases244 i (by omega) hb244
  by_cases hb254 : i ≤ 263
  · exact cases254 i (by omega) hb254
  by_cases hb264 : i ≤ 273
  · exact cases264 i (by omega) hb264
  by_cases hb274 : i ≤ 283
  · exact cases274 i (by omega) hb274
  by_cases hb284 : i ≤ 293
  · exact cases284 i (by omega) hb284
  exact cases294 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a233204_R2_H2_R1.H1 := by
  intro n hn hi hm hnp
  rw [nth_eq (n-2) (by omega)] at hm hnp
  obtain ⟨k,m,hk,hl,he,hp⟩ := allCases n (by omega) hi hm hnp
  exact ⟨k,m,hk,hl,he,by rw [nth_eq (m-1) (by omega)]; exact hp⟩
