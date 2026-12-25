import OMAReductions.R_oeis_a114785_R1_H2_R1_H2_R1

-- Certify the lower bound and a successful prefix for every remaining prime.
-- Rank checker adapted from @SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
open OMA.S_oeis_a114785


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
  | 1 => 0x1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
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
theorem steps : ∀ i : Fin 101, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 101) :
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

theorem nth_eq (j : ℕ) (hj : j < 101) :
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
    decide (1 < n ∧ n < 2^104) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 104 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 104 ((n-1)/f.1) % n ≠ 1)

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
      · rw [← mpow_eq n a 104 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 104 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private theorem witness (k x q : ℕ) (he : prefixed k x = q) (hp : q.Prime)
    (h : (prefixed k x).minFac < prefixed k x) : False := by
  rw [he, hp.minFac_eq] at h
  exact lt_irrefl _ h

private abbrev Row (i : ℕ) : Prop :=
  i.Prime → (∀ k : ℕ, 0 < k → (prefixed k i).minFac < prefixed k i) → False

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 557) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 547 3547 (by decide +kernel) (check_ok 16 3547 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 557 3557 (by decide +kernel) (check_ok 16 3557 s (by decide +kernel)) (h 1 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases558 (i : ℕ) (lo : 558 ≤ i) (hi : i ≤ 573) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 563 33563 (by decide +kernel) (check_ok 16 33563 (c 2 [(2, 1, s), (97, 1, s), (173, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 569 33569 (by decide +kernel) (check_ok 16 33569 (c 3 [(2, 5, s), (1049, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 571 3571 (by decide +kernel) (check_ok 16 3571 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases574 (i : ℕ) (lo : 574 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 577 33577 (by decide +kernel) (check_ok 16 33577 (c 5 [(2, 3, s), (3, 1, s), (1399, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 587 33587 (by decide +kernel) (check_ok 16 33587 (c 6 [(2, 1, s), (7, 1, s), (2399, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 593 3593 (by decide +kernel) (check_ok 16 3593 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 599 33599 (by decide +kernel) (check_ok 16 33599 (c 11 [(2, 1, s), (107, 1, s), (157, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 601 33601 (by decide +kernel) (check_ok 16 33601 (c 29 [(2, 6, s), (3, 1, s), (5, 2, s), (7, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 621) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 607 3607 (by decide +kernel) (check_ok 16 3607 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 613 3613 (by decide +kernel) (check_ok 16 3613 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 617 3617 (by decide +kernel) (check_ok 16 3617 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 619 33619 (by decide +kernel) (check_ok 16 33619 (c 2 [(2, 1, s), (3, 1, s), (13, 1, s), (431, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases622 (i : ℕ) (lo : 622 ≤ i) (hi : i ≤ 637) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 631 3631 (by decide +kernel) (check_ok 16 3631 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases638 (i : ℕ) (lo : 638 ≤ i) (hi : i ≤ 653) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 641 33641 (by decide +kernel) (check_ok 16 33641 (c 3 [(2, 3, s), (5, 1, s), (29, 2, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 643 3643 (by decide +kernel) (check_ok 16 3643 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 647 33647 (by decide +kernel) (check_ok 16 33647 (c 5 [(2, 1, s), (16823, 1, (c 5 [(2, 1, s), (13, 1, s), (647, 1, s)]))]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 4 653 3333653 (by decide +kernel) (check_ok 16 3333653 (c 2 [(2, 2, s), (7, 1, s), (67, 1, s), (1777, 1, s)]) (by decide +kernel)) (h 4 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases654 (i : ℕ) (lo : 654 ≤ i) (hi : i ≤ 669) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 659 3659 (by decide +kernel) (check_ok 16 3659 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 6 661 333333661 (by decide +kernel) (check_ok 16 333333661 (c 2 [(2, 2, s), (3, 1, s), (5, 1, s), (11, 1, s), (505051, 1, (c 2 [(2, 1, s), (3, 1, s), (5, 2, s), (7, 1, s), (13, 1, s), (37, 1, s)]))]) (by decide +kernel)) (h 6 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases670 (i : ℕ) (lo : 670 ≤ i) (hi : i ≤ 685) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 673 3673 (by decide +kernel) (check_ok 16 3673 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 677 3677 (by decide +kernel) (check_ok 16 3677 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 5 683 33333683 (by decide +kernel) (check_ok 16 33333683 (c 2 [(2, 1, s), (16666841, 1, (c 3 [(2, 3, s), (5, 1, s), (31, 1, s), (13441, 1, s)]))]) (by decide +kernel)) (h 5 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases686 (i : ℕ) (lo : 686 ≤ i) (hi : i ≤ 701) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 691 3691 (by decide +kernel) (check_ok 16 3691 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 701 3701 (by decide +kernel) (check_ok 16 3701 s (by decide +kernel)) (h 1 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases702 (i : ℕ) (lo : 702 ≤ i) (hi : i ≤ 717) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 709 3709 (by decide +kernel) (check_ok 16 3709 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases718 (i : ℕ) (lo : 718 ≤ i) (hi : i ≤ 733) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 719 3719 (by decide +kernel) (check_ok 16 3719 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 727 3727 (by decide +kernel) (check_ok 16 3727 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 733 3733 (by decide +kernel) (check_ok 16 3733 s (by decide +kernel)) (h 1 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases734 (i : ℕ) (lo : 734 ≤ i) (hi : i ≤ 749) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 739 3739 (by decide +kernel) (check_ok 16 3739 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 14 743 33333333333333743 (by decide +kernel) (check_ok 16 33333333333333743 (c 5 [(2, 1, s), (9431, 1, s), (31039, 1, (c 7 [(2, 1, s), (3, 1, s), (7, 1, s), (739, 1, s)])), (56935519, 1, (c 3 [(2, 1, s), (3, 1, s), (47, 1, s), (101, 1, s), (1999, 1, s)]))]) (by decide +kernel)) (h 14 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases750 (i : ℕ) (lo : 750 ≤ i) (hi : i ≤ 765) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 751 33751 (by decide +kernel) (check_ok 16 33751 (c 6 [(2, 1, s), (3, 3, s), (5, 4, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 757 33757 (by decide +kernel) (check_ok 16 33757 (c 2 [(2, 2, s), (3, 1, s), (29, 1, s), (97, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 761 3761 (by decide +kernel) (check_ok 16 3761 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases766 (i : ℕ) (lo : 766 ≤ i) (hi : i ≤ 781) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 769 3769 (by decide +kernel) (check_ok 16 3769 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 773 33773 (by decide +kernel) (check_ok 16 33773 (c 2 [(2, 2, s), (8443, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases782 (i : ℕ) (lo : 782 ≤ i) (hi : i ≤ 797) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 3 787 333787 (by decide +kernel) (check_ok 16 333787 (c 2 [(2, 1, s), (3, 1, s), (55631, 1, (c 7 [(2, 1, s), (5, 1, s), (5563, 1, s)]))]) (by decide +kernel)) (h 3 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 797 3797 (by decide +kernel) (check_ok 16 3797 s (by decide +kernel)) (h 1 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases798 (i : ℕ) (lo : 798 ≤ i) (hi : i ≤ 813) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 809 33809 (by decide +kernel) (check_ok 16 33809 (c 3 [(2, 4, s), (2113, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 811 33811 (by decide +kernel) (check_ok 16 33811 (c 15 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 2, s), (23, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases814 (i : ℕ) (lo : 814 ≤ i) (hi : i ≤ 829) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 821 3821 (by decide +kernel) (check_ok 16 3821 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 823 3823 (by decide +kernel) (check_ok 16 3823 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 827 33827 (by decide +kernel) (check_ok 16 33827 (c 2 [(2, 1, s), (13, 1, s), (1301, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 829 33829 (by decide +kernel) (check_ok 16 33829 (c 2 [(2, 2, s), (3, 1, s), (2819, 1, s)]) (by decide +kernel)) (h 2 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases830 (i : ℕ) (lo : 830 ≤ i) (hi : i ≤ 845) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 6 839 333333839 (by decide +kernel) (check_ok 16 333333839 (c 11 [(2, 1, s), (166666919, 1, (c 17 [(2, 1, s), (11, 1, s), (89, 1, s), (85121, 1, (c 6 [(2, 7, s), (5, 1, s), (7, 1, s), (19, 1, s)]))]))]) (by decide +kernel)) (h 6 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases846 (i : ℕ) (lo : 846 ≤ i) (hi : i ≤ 861) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 853 3853 (by decide +kernel) (check_ok 16 3853 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 857 33857 (by decide +kernel) (check_ok 16 33857 (c 3 [(2, 6, s), (23, 2, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 27 859 333333333333333333333333333859 (by decide +kernel) (check_ok 16 333333333333333333333333333859 (c 2 [(2, 1, s), (3, 1, s), (7, 1, s), (157, 1, s), (50551005965018703872207057, 1, (c 3 [(2, 4, s), (571261, 1, (c 2 [(2, 2, s), (3, 1, s), (5, 1, s), (9521, 1, s)])), (36424589, 1, (c 2 [(2, 2, s), (293, 1, s), (31079, 1, (c 11 [(2, 1, s), (41, 1, s), (379, 1, s)]))])), (151838038229, 1, (c 2 [(2, 2, s), (23, 1, s), (1031, 1, s), (1600789, 1, (c 2 [(2, 2, s), (3, 1, s), (7, 1, s), (17, 1, s), (19, 1, s), (59, 1, s)]))]))]))]) (by decide +kernel)) (h 27 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases862 (i : ℕ) (lo : 862 ≤ i) (hi : i ≤ 877) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 863 3863 (by decide +kernel) (check_ok 16 3863 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 877 3877 (by decide +kernel) (check_ok 16 3877 s (by decide +kernel)) (h 1 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases878 (i : ℕ) (lo : 878 ≤ i) (hi : i ≤ 893) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 881 3881 (by decide +kernel) (check_ok 16 3881 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 8 883 33333333883 (by decide +kernel) (check_ok 16 33333333883 (c 3 [(2, 1, s), (3, 1, s), (17, 1, s), (67, 1, s), (4877573, 1, (c 3 [(2, 2, s), (7, 1, s), (17, 1, s), (10247, 1, s)]))]) (by decide +kernel)) (h 8 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 5 887 33333887 (by decide +kernel) (check_ok 16 33333887 (c 5 [(2, 1, s), (751, 1, s), (22193, 1, (c 3 [(2, 4, s), (19, 1, s), (73, 1, s)]))]) (by decide +kernel)) (h 5 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases894 (i : ℕ) (lo : 894 ≤ i) (hi : i ≤ 909) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 907 3907 (by decide +kernel) (check_ok 16 3907 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases910 (i : ℕ) (lo : 910 ≤ i) (hi : i ≤ 925) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 911 3911 (by decide +kernel) (check_ok 16 3911 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 919 3919 (by decide +kernel) (check_ok 16 3919 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases926 (i : ℕ) (lo : 926 ≤ i) (hi : i ≤ 941) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 929 3929 (by decide +kernel) (check_ok 16 3929 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 937 33937 (by decide +kernel) (check_ok 16 33937 (c 5 [(2, 4, s), (3, 1, s), (7, 1, s), (101, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 941 33941 (by decide +kernel) (check_ok 16 33941 (c 2 [(2, 2, s), (5, 1, s), (1697, 1, s)]) (by decide +kernel)) (h 2 (by decide))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases942 (i : ℕ) (lo : 942 ≤ i) (hi : i ≤ 957) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 947 3947 (by decide +kernel) (check_ok 16 3947 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 9 953 333333333953 (by decide +kernel) (check_ok 16 333333333953 (c 3 [(2, 6, s), (31, 1, s), (168010753, 1, (c 15 [(2, 10, s), (3, 1, s), (7, 1, s), (13, 1, s), (601, 1, s)]))]) (by decide +kernel)) (h 9 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases958 (i : ℕ) (lo : 958 ≤ i) (hi : i ≤ 973) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 1 967 3967 (by decide +kernel) (check_ok 16 3967 s (by decide +kernel)) (h 1 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 4 971 3333971 (by decide +kernel) (check_ok 16 3333971 (c 2 [(2, 1, s), (5, 1, s), (333397, 1, (c 2 [(2, 2, s), (3, 5, s), (7, 3, s)]))]) (by decide +kernel)) (h 4 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases974 (i : ℕ) (lo : 974 ≤ i) (hi : i ≤ 989) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 4 977 3333977 (by decide +kernel) (check_ok 16 3333977 (c 3 [(2, 3, s), (347, 1, s), (1201, 1, s)]) (by decide +kernel)) (h 4 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 26 983 33333333333333333333333333983 (by decide +kernel) (check_ok 16 33333333333333333333333333983 (c 5 [(2, 1, s), (13, 1, s), (61, 1, s), (21017234131988230348886087, 1, (c 5 [(2, 1, s), (7, 1, s), (43, 1, s), (1873, 1, s), (18639801952193728991, 1, (c 11 [(2, 1, s), (5, 1, s), (36807041, 1, (c 3 [(2, 7, s), (5, 1, s), (17, 2, s), (199, 1, s)])), (50641946339, 1, (c 2 [(2, 1, s), (80233, 1, (c 7 [(2, 3, s), (3, 1, s), (3343, 1, s)])), (315593, 1, (c 3 [(2, 3, s), (103, 1, s), (383, 1, s)]))]))]))]))]) (by decide +kernel)) (h 26 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases990 (i : ℕ) (lo : 990 ≤ i) (hi : i ≤ 1000) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 6 991 333333991 (by decide +kernel) (check_ok 16 333333991 (c 3 [(2, 1, s), (3, 2, s), (5, 1, s), (11, 1, s), (109, 1, s), (3089, 1, s)]) (by decide +kernel)) (h 6 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => witness 2 997 33997 (by decide +kernel) (check_ok 16 33997 (c 2 [(2, 2, s), (3, 1, s), (2833, 1, s)]) (by decide +kernel)) (h 2 (by decide))
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 1000) : Row i := by
  by_cases hb542 : i ≤ 557
  · exact cases542 i (by omega) hb542
  by_cases hb558 : i ≤ 573
  · exact cases558 i (by omega) hb558
  by_cases hb574 : i ≤ 589
  · exact cases574 i (by omega) hb574
  by_cases hb590 : i ≤ 605
  · exact cases590 i (by omega) hb590
  by_cases hb606 : i ≤ 621
  · exact cases606 i (by omega) hb606
  by_cases hb622 : i ≤ 637
  · exact cases622 i (by omega) hb622
  by_cases hb638 : i ≤ 653
  · exact cases638 i (by omega) hb638
  by_cases hb654 : i ≤ 669
  · exact cases654 i (by omega) hb654
  by_cases hb670 : i ≤ 685
  · exact cases670 i (by omega) hb670
  by_cases hb686 : i ≤ 701
  · exact cases686 i (by omega) hb686
  by_cases hb702 : i ≤ 717
  · exact cases702 i (by omega) hb702
  by_cases hb718 : i ≤ 733
  · exact cases718 i (by omega) hb718
  by_cases hb734 : i ≤ 749
  · exact cases734 i (by omega) hb734
  by_cases hb750 : i ≤ 765
  · exact cases750 i (by omega) hb750
  by_cases hb766 : i ≤ 781
  · exact cases766 i (by omega) hb766
  by_cases hb782 : i ≤ 797
  · exact cases782 i (by omega) hb782
  by_cases hb798 : i ≤ 813
  · exact cases798 i (by omega) hb798
  by_cases hb814 : i ≤ 829
  · exact cases814 i (by omega) hb814
  by_cases hb830 : i ≤ 845
  · exact cases830 i (by omega) hb830
  by_cases hb846 : i ≤ 861
  · exact cases846 i (by omega) hb846
  by_cases hb862 : i ≤ 877
  · exact cases862 i (by omega) hb862
  by_cases hb878 : i ≤ 893
  · exact cases878 i (by omega) hb878
  by_cases hb894 : i ≤ 909
  · exact cases894 i (by omega) hb894
  by_cases hb910 : i ≤ 925
  · exact cases910 i (by omega) hb910
  by_cases hb926 : i ≤ 941
  · exact cases926 i (by omega) hb926
  by_cases hb942 : i ≤ 957
  · exact cases942 i (by omega) hb942
  by_cases hb958 : i ≤ 973
  · exact cases958 i (by omega) hb958
  by_cases hb974 : i ≤ 989
  · exact cases974 i (by omega) hb974
  exact cases990 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a114785_R1_H2_R1_H2_R1.H1 := by
  intro p hp hl hu h
  have h100 : prime 100 = 541 := by
    unfold prime
    rw [nth_eq _ (by decide)]
    decide +kernel
  rw [h100] at hl
  exact (allCases p (by omega) hu hp h).elim
