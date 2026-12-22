import OMAStatements.S_oeis_a262985
import Mathlib

/-!
# A counterexample to A262985

Take n = 4570188846. The product formula bounds y / φ(y) by one plus
the number of distinct prime factors of y. Bounding that number twice
gives y ≤ 192000. Compute φ(y) by trial division, recognizing primes
coprime to 500! early. A successful check always requires a nonzero result.

For each possible x and y, a positive triangular remainder r would make
8r+1 a square. The two bit tables mark squares modulo 1155 and 4199.
When both filters pass, Newton iteration supplies a candidate lower
endpoint and we verify strict inequalities between consecutive squares.
All certificates are checked by kernel reduction.
-/

namespace Search262985

def big : ℕ := 0xa38a524c0d1e9aebf9396f0487f2c9ffa17b9e95f4d5ef885b0da29f443998aabded76d07a18ea7ad0fb8c8a37ba26bc0449972e35cce5efefa26200af11c9d48a09e3dff74eea189c2742272d3eadb6b0122a51f29c394ec3bd7582c99ad70ea31be92817a97b3c2318786f1775cf51e5f91b8726e8fe9a38dc7a3964a8b4cfc30abb2123e8a1bfbe4d7367c71aa63748200cbcd1ffe4ca973b78b993d4fb5ebdb7425d3045f7aad5246caf00de90e652855d288915cd1910acb3ccd343bed3d9cf3a1a2c521d4ff11aa436bcdff494f989ff60b7d1765611c705fbe6fca8261486a820574da39f288a5d39c14183fa6eefdbceca41a52c401c9ad64549ad870458be43543c2246cbeb39afcf620be5fdb3764e650918d406e6c1d01a8496aa3e170f7d50388785487de096e003a0e1cf4743fb35d7cf1e1a58038c19c1295f50d51f1d9f434e4b69ababc345495fae01d718c7ecae74003b853efa7a7170d892d6a8774287c6cf404978575137dfcb6903002c37df8e10a3e526df8bf111345f3f20f668ce73b8339a13325db571c1a7bd56373412979b284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def evalPhi : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, n, d =>
    if n < d*d || n.gcd big == 1 then n-1
    else if n % d == 0 then
      let q := n / d
      (if q % d == 0 then d else d-1) * evalPhi t q d
    else evalPhi t n (d+1)

def qr (m table n : ℕ) : Bool := (table >>> (n % m)) % 2 == 1

def root : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | j+1, v, u =>
    let w := (u + v/u)/2
    if w < u then root j v w else u

def noSquare (v : ℕ) : Bool :=
  if qr 1155 0x20004801040020020000820844200005008020048100004300241800300000100a0000402100030404084000080520480100800086000820004000102010000080c20106400800010012084010024100810800100084010022002020000194020880520002000c108020208a010000010041088200440010400002200401208442040018080200411002001002018213 v && qr 4199 0x4000002001c0004000002010004010000009002201160000c8846020203005000280500200000240026001040068002410108402040001130080604064028001000026001104002000500b00c10040202109001800030601a00080880001000040004000088059002c22018000884040020a3041002c0041000980060000008094004011001000084c020401109082200560020810440002000044042005010900802400620030180688024021000000810001b00002002400b8085002022201100800c40460b0011000820018000582001101080400408030100014044402208005900ac0401020080004102088040026821410008800e0204020090804001002200106c0004001000062015408208c04402021120180408050029000000016000b04002000000200c4802010011908900042440b8005008020001000c02040101a0051000c20018101480080221020400088040102010006400208805000a83001000088484202021041026801400008102c00140000040000130083004064024001301086041540020010408300012040002005003800080601220290880080006020004808800419000d02040000a8005002023001100c004c0421a0051000c04010005000081020080c000c811010800004e402201005180a80400220010480012081040062003418108802402100000188004130023011040034001300082201500820c5846030213 v then
    let u := root 24 v 262144
    decide (u*u < v) && decide (v < (u+1)*(u+1))
  else true

def sweep : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, m, b =>
    if m ≤ b then true
    else noSquare (8*(m-b)+1) && sweep k m (2*b)

def testY (y : ℕ) : Bool :=
  let a := if y == 1 then 1 else evalPhi 550 y 2
  (a != 0) && sweep 32 (4570188846-y*a) 2

def block : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => testY i && block k (i+1)


open Finset

lemma productBounds (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    Nat.factorial (s.card+1) ≤ ∏ p ∈ s, p ∧
    (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : 2 ≤ a := hs a (mem_insert_self _ _)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    obtain ⟨f,g⟩ := ih hs'
    have hn : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have sub : s ⊆ Ico 2 a := fun p hp => mem_Ico.mpr ⟨hs' p hp, h p hp⟩
    have sz := card_le_card sub
    rw [Nat.card_Ico] at sz
    rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn, Nat.factorial_succ]
    constructor
    · exact Nat.mul_le_mul (by omega) f
    calc
      _ ≤ a * ((s.card+1) * ∏ p ∈ s, (p-1)) := Nat.mul_le_mul_left a g
      _ = (a * (s.card+1)) * ∏ p ∈ s, (p-1) := by rw [mul_assoc]
      _ ≤ ((s.card+1+1) * (a-1)) * ∏ p ∈ s, (p-1) :=
        Nat.mul_le_mul_right _ (by
          nth_rw 1 [show a = (a-1)+1 by omega]
          nlinarith [show s.card+1 ≤ a-1 by omega])
      _ = _ := by rw [mul_assoc]

lemma y_bound {y : ℕ} (hy : 0 < y) (hm : y * y.totient ≤ 4570188846) : y < 245760 := by
  have ht := Nat.totient_pos.mpr hy
  have h0 : y ≤ 4570188846 := (Nat.le_mul_of_pos_right y ht).trans hm
  have hs : ∀ p ∈ y.primeFactors, 2 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  obtain ⟨hf,hp⟩ := productBounds _ hs
  have hc : y.primeFactors.card+1 ≤ 12 := by
    by_contra! hh
    have h13 := (Nat.factorial_le (show 13 ≤ y.primeFactors.card+1 by omega)).trans
      (hf.trans ((Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)).trans h0))
    exact (by decide : ¬ Nat.factorial 13 ≤ 4570188846) h13
  have hpos : 0 < ∏ p ∈ y.primeFactors, (p-1) := Finset.prod_pos fun p h => by
    have := hs p h
    omega
  have h : y ≤ y.totient * 12 := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
    exact Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_right _ hc))
  have hh : y*y ≤ 4570188846*12 := (Nat.mul_le_mul_left y h).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right 12 hm)
  by_contra! hh'
  have := (Nat.mul_le_mul hh' hh').trans hh
  exact (by decide : ¬ 245760*245760 ≤ 4570188846*12) this


theorem bigEq : big = Nat.factorial 500 := by decide +kernel

theorem evalPhi_ok {t n d : ℕ} (hn : 2 ≤ n) (hmax : n ≤ 250000)
    (hd : 2 ≤ d) (hmin : d ≤ n.minFac) (he : evalPhi t n d ≠ 0) :
    evalPhi t n d = n.totient := by
  induction t generalizing n d with
  | zero => exact (he rfl).elim
  | succ t ih =>
    rw [evalPhi] at he ⊢
    split
    · rename_i h
      symm
      apply Nat.totient_prime
      by_contra hp
      have hh := Nat.minFac_sq_le_self (by omega) hp
      have lo := (Nat.minFac_prime (n := n) (by omega)).two_le
      have hi : n.minFac ≤ 500 := by nlinarith
      have h1 : n.minFac ∣ big := by
        rw [bigEq]
        exact Nat.dvd_factorial (by omega) hi
      have h2 := Nat.dvd_gcd (Nat.minFac_dvd n) h1
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with h|h
      · nlinarith
      · rw [h] at h2
        have := Nat.le_of_dvd (by decide : 0 < 1) h2
        omega
    · rename_i h
      rw [if_neg h] at he
      have hn' : d*d ≤ n := by
        by_contra! hlt
        simp [hlt] at h
      split
      · rename_i hm
        rw [if_pos hm] at he
        have hdiv := Nat.dvd_of_mod_eq_zero (eq_of_beq hm)
        have hdf := le_antisymm hmin (Nat.minFac_le_of_dvd hd hdiv)
        have hdp : d.Prime := hdf.symm ▸ Nat.minFac_prime (n := n) (by omega)
        let q := n / d
        have heq : d*q = n := Nat.mul_div_cancel' hdiv
        have hq : 2 ≤ q := hd.trans ((Nat.le_of_mul_le_mul_left (heq.symm ▸ hn' : d*d ≤ d*q)) (by omega))
        have hmq : d ≤ q.minFac := hmin.trans (Nat.minFac_le_of_dvd
          (Nat.minFac_prime (n := q) (by omega)).two_le ((Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd hdiv)))
        have he' : evalPhi t q d ≠ 0 := fun hz => he (by simp [q] at hz; simp [hz])
        have ev := ih hq ((Nat.div_le_self n d).trans hmax) hd hmq he'
        change (if q % d == 0 then d else d-1) * evalPhi t q d = n.totient
        rw [ev, ← heq]
        by_cases hv : d ∣ q
        · simp [Nat.mod_eq_zero_of_dvd hv, Nat.totient_mul_of_prime_of_dvd hdp hv]
        · simp [show q % d ≠ 0 from mt Nat.dvd_of_mod_eq_zero hv,
            Nat.totient_mul_of_prime_of_not_dvd hdp hv]
      · rename_i hm
        rw [if_neg hm] at he
        have hne : d ≠ n.minFac := fun h => hm (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (h.symm ▸ Nat.minFac_dvd n)))
        exact ih hn hmax (by omega) (by omega) he


def allQR (m tab : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => qr m tab (r*r) && allQR m tab r

lemma allQR_ok {m tab : ℕ} (hm : 0 < m) (h : allQR m tab m = true) (u : ℕ) :
    qr m tab (u*u) = true := by
  have aux : ∀ k i, i < k → allQR m tab k = true → qr m tab (i*i) = true := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi hk
      rw [allQR, Bool.and_eq_true] at hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · exact hk.1
      · exact ih _ hlt hk.2
  have hh := aux m (u%m) (Nat.mod_lt u hm) h
  unfold qr at *
  rw [Nat.mul_mod u u m]
  exact hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma filter₁ : allQR 1155 0x20004801040020020000820844200005008020048100004300241800300000100a0000402100030404084000080520480100800086000820004000102010000080c20106400800010012084010024100810800100084010022002020000194020880520002000c108020208a010000010041088200440010400002200401208442040018080200411002001002018213 1155 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma filter₂ : allQR 4199 0x4000002001c0004000002010004010000009002201160000c8846020203005000280500200000240026001040068002410108402040001130080604064028001000026001104002000500b00c10040202109001800030601a00080880001000040004000088059002c22018000884040020a3041002c0041000980060000008094004011001000084c020401109082200560020810440002000044042005010900802400620030180688024021000000810001b00002002400b8085002022201100800c40460b0011000820018000582001101080400408030100014044402208005900ac0401020080004102088040026821410008800e0204020090804001002200106c0004001000062015408208c04402021120180408050029000000016000b04002000000200c4802010011908900042440b8005008020001000c02040101a0051000c20018101480080221020400088040102010006400208805000a83001000088484202021041026801400008102c00140000040000130083004064024001301086041540020010408300012040002005003800080601220290880080006020004808800419000d02040000a8005002023001100c004c0421a0051000c04010005000081020080c000c811010800004e402201005180a80400220010480012081040062003418108802402100000188004130023011040034001300082201500820c5846030213 4199 = true := by decide +kernel

lemma noSquare_ok (u : ℕ) : noSquare (u*u) = false := by
  unfold noSquare
  rw [allQR_ok (by decide) filter₁ u, allQR_ok (by decide) filter₂ u]
  simp only [Bool.and_self, if_true, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  intro hl hu
  have h1 := Nat.mul_self_lt_mul_self_iff.mp hl
  have h2 := Nat.mul_self_lt_mul_self_iff.mp hu
  omega

lemma sweep_ok {k m b : ℕ} (h : sweep k m b = true) {j : ℕ} (hj : j < k)
    (hb : b * 2^j < m) (u : ℕ) (hu : 8*(m-b*2^j)+1 = u*u) : False := by
  induction k generalizing b j with
  | zero => omega
  | succ k ih =>
    have hb' : b < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hb
    rw [sweep, if_neg (not_le.mpr hb'), Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [pow_zero, mul_one] at hu
      have := h.1
      rw [hu, noSquare_ok] at this
      contradiction
    | succ j =>
      rw [pow_succ, ← mul_assoc, mul_right_comm, mul_comm b 2] at hb hu
      exact ih h.2 (by omega : j < k) hb hu


def covered (i len : ℕ) : Prop := ∀ y, i ≤ y → y < i+len → testY y = true

theorem combine {i j k : ℕ} (h : covered i j) (h' : covered (i+j) k) :
    covered i (j+k) := by
  intro y hy hy'
  by_cases e : y < i+j
  · exact h y hy e
  exact h' y (by omega) (by omega)

theorem ofBlock {i len : ℕ} (h : block len i = true) : covered i len := by
  induction len generalizing i with
  | zero => intro y hy hy'; omega
  | succ len ih =>
    rw [block, Bool.and_eq_true] at h
    intro y hy hy'
    rcases hy.eq_or_lt with rfl|hlt
    · exact h.1
    · exact ih h.2 y hlt (by omega)

open OMA.S_oeis_a262985

theorem exclude (h : covered 1 192000) {x y z : ℕ}
    (e : P 4570188846 x y z) : False := by
  obtain ⟨hx,hy,hz,he⟩ := e
  have ht : (y^2).totient = y * y.totient := by
    have hm := Nat.totient_gcd_mul_totient_mul y y
    rw [Nat.gcd_self] at hm
    rw [pow_two]
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
    rw [hm]
    ring
  rw [ht] at he
  have hle : y * y.totient ≤ 4570188846 := by
    rw [← he]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hyb := y_bound hy hle
  obtain ⟨hf,hp⟩ := productBounds y.primeFactors
    (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
  have hc : y.primeFactors.card+1 ≤ 8 := by
    by_contra! hh
    have h9 := (Nat.factorial_le (show 9 ≤ y.primeFactors.card+1 by omega)).trans
      (hf.trans (Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)))
    exact (by decide : ¬ Nat.factorial 9 < 245760) (lt_of_le_of_lt h9 hyb)
  have hpos : 0 < ∏ p ∈ y.primeFactors, (p-1) := Finset.prod_pos fun p h => by
    have := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  have hh : y ≤ y.totient * 8 := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
    exact Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_right _ hc))
  have hyy : y*y ≤ 4570188846*8 := by
    apply (Nat.mul_le_mul_left y hh).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right 8 hle
  have hyy' : y < 1+192000 := by
    by_contra! hu
    exact (by decide : ¬(1+192000)*(1+192000) ≤ 4570188846*8)
      ((Nat.mul_le_mul hu hu).trans hyy)
  have heval := h y hy hyy'
  simp only [testY, Bool.and_eq_true, bne_iff_ne] at heval
  have ht' : (if y == 1 then 1 else evalPhi 550 y 2) = y.totient := by
    by_cases h1 : y = 1
    · subst y; decide
    rw [if_neg (mt eq_of_beq h1)] at heval ⊢
    exact evalPhi_ok (by omega) (by omega) (by decide) (Nat.minFac_prime h1).two_le heval.1
  rw [ht'] at heval
  have hx' : x ≤ 32 := by
    by_contra! hbig
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 33 ≤ x by omega)
    omega
  have hx2 : 2 * 2^(x-1) = 2^x := by
    rw [← pow_succ', Nat.sub_add_cancel hx]
  have hz2 : 2*(z*(z+1)/2) = z*(z+1) :=
    Nat.mul_div_cancel' (by rcases Nat.even_or_odd z with h|h
                            · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
                            · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _)
  have hz1 : 0 < z*(z+1) := by positivity
  apply sweep_ok heval.2 (show x-1 < 32 by omega) (by omega) (2*z+1)
  rw [hx2, show 4570188846-y*y.totient-2^x = z*(z+1)/2 by omega]
  nlinarith

def b1 : PLift (covered 1 128) := ⟨ofBlock (by decide +kernel)⟩
def b129 : PLift (covered 129 128) := ⟨ofBlock (by decide +kernel)⟩
def b257 : PLift (covered 257 128) := ⟨ofBlock (by decide +kernel)⟩
def b385 : PLift (covered 385 128) := ⟨ofBlock (by decide +kernel)⟩
def b513 : PLift (covered 513 128) := ⟨ofBlock (by decide +kernel)⟩
def b641 : PLift (covered 641 128) := ⟨ofBlock (by decide +kernel)⟩
def b769 : PLift (covered 769 128) := ⟨ofBlock (by decide +kernel)⟩
def b897 : PLift (covered 897 128) := ⟨ofBlock (by decide +kernel)⟩
def b1025 : PLift (covered 1025 128) := ⟨ofBlock (by decide +kernel)⟩
def b1153 : PLift (covered 1153 128) := ⟨ofBlock (by decide +kernel)⟩
def b1281 : PLift (covered 1281 128) := ⟨ofBlock (by decide +kernel)⟩
def b1409 : PLift (covered 1409 128) := ⟨ofBlock (by decide +kernel)⟩
def b1537 : PLift (covered 1537 128) := ⟨ofBlock (by decide +kernel)⟩
def b1665 : PLift (covered 1665 128) := ⟨ofBlock (by decide +kernel)⟩
def b1793 : PLift (covered 1793 128) := ⟨ofBlock (by decide +kernel)⟩
def b1921 : PLift (covered 1921 128) := ⟨ofBlock (by decide +kernel)⟩
def b2049 : PLift (covered 2049 128) := ⟨ofBlock (by decide +kernel)⟩
def b2177 : PLift (covered 2177 128) := ⟨ofBlock (by decide +kernel)⟩
def b2305 : PLift (covered 2305 128) := ⟨ofBlock (by decide +kernel)⟩
def b2433 : PLift (covered 2433 128) := ⟨ofBlock (by decide +kernel)⟩
def b2561 : PLift (covered 2561 128) := ⟨ofBlock (by decide +kernel)⟩
def b2689 : PLift (covered 2689 128) := ⟨ofBlock (by decide +kernel)⟩
def b2817 : PLift (covered 2817 128) := ⟨ofBlock (by decide +kernel)⟩
def b2945 : PLift (covered 2945 128) := ⟨ofBlock (by decide +kernel)⟩
def b3073 : PLift (covered 3073 128) := ⟨ofBlock (by decide +kernel)⟩
def b3201 : PLift (covered 3201 128) := ⟨ofBlock (by decide +kernel)⟩
def b3329 : PLift (covered 3329 128) := ⟨ofBlock (by decide +kernel)⟩
def b3457 : PLift (covered 3457 128) := ⟨ofBlock (by decide +kernel)⟩
def b3585 : PLift (covered 3585 128) := ⟨ofBlock (by decide +kernel)⟩
def b3713 : PLift (covered 3713 128) := ⟨ofBlock (by decide +kernel)⟩
def b3841 : PLift (covered 3841 128) := ⟨ofBlock (by decide +kernel)⟩
def b3969 : PLift (covered 3969 128) := ⟨ofBlock (by decide +kernel)⟩
def b4097 : PLift (covered 4097 128) := ⟨ofBlock (by decide +kernel)⟩
def b4225 : PLift (covered 4225 128) := ⟨ofBlock (by decide +kernel)⟩
def b4353 : PLift (covered 4353 128) := ⟨ofBlock (by decide +kernel)⟩
def b4481 : PLift (covered 4481 128) := ⟨ofBlock (by decide +kernel)⟩
def b4609 : PLift (covered 4609 128) := ⟨ofBlock (by decide +kernel)⟩
def b4737 : PLift (covered 4737 128) := ⟨ofBlock (by decide +kernel)⟩
def b4865 : PLift (covered 4865 128) := ⟨ofBlock (by decide +kernel)⟩
def b4993 : PLift (covered 4993 128) := ⟨ofBlock (by decide +kernel)⟩
def b5121 : PLift (covered 5121 128) := ⟨ofBlock (by decide +kernel)⟩
def b5249 : PLift (covered 5249 128) := ⟨ofBlock (by decide +kernel)⟩
def b5377 : PLift (covered 5377 128) := ⟨ofBlock (by decide +kernel)⟩
def b5505 : PLift (covered 5505 128) := ⟨ofBlock (by decide +kernel)⟩
def b5633 : PLift (covered 5633 128) := ⟨ofBlock (by decide +kernel)⟩
def b5761 : PLift (covered 5761 128) := ⟨ofBlock (by decide +kernel)⟩
def b5889 : PLift (covered 5889 128) := ⟨ofBlock (by decide +kernel)⟩
def b6017 : PLift (covered 6017 128) := ⟨ofBlock (by decide +kernel)⟩
def b6145 : PLift (covered 6145 128) := ⟨ofBlock (by decide +kernel)⟩
def b6273 : PLift (covered 6273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r1 : PLift (covered 1 6400) := ⟨(combine (combine (combine (combine (combine b1.down (combine b129.down b257.down)) (combine b385.down (combine b513.down b641.down))) (combine (combine b769.down (combine b897.down b1025.down)) (combine b1153.down (combine b1281.down b1409.down)))) (combine (combine (combine b1537.down (combine b1665.down b1793.down)) (combine b1921.down (combine b2049.down b2177.down))) (combine (combine b2305.down (combine b2433.down b2561.down)) (combine (combine b2689.down b2817.down) (combine b2945.down b3073.down))))) (combine (combine (combine (combine b3201.down (combine b3329.down b3457.down)) (combine b3585.down (combine b3713.down b3841.down))) (combine (combine b3969.down (combine b4097.down b4225.down)) (combine b4353.down (combine b4481.down b4609.down)))) (combine (combine (combine b4737.down (combine b4865.down b4993.down)) (combine b5121.down (combine b5249.down b5377.down))) (combine (combine b5505.down (combine b5633.down b5761.down)) (combine (combine b5889.down b6017.down) (combine b6145.down b6273.down))))))⟩

def b6401 : PLift (covered 6401 128) := ⟨ofBlock (by decide +kernel)⟩
def b6529 : PLift (covered 6529 128) := ⟨ofBlock (by decide +kernel)⟩
def b6657 : PLift (covered 6657 128) := ⟨ofBlock (by decide +kernel)⟩
def b6785 : PLift (covered 6785 128) := ⟨ofBlock (by decide +kernel)⟩
def b6913 : PLift (covered 6913 128) := ⟨ofBlock (by decide +kernel)⟩
def b7041 : PLift (covered 7041 128) := ⟨ofBlock (by decide +kernel)⟩
def b7169 : PLift (covered 7169 128) := ⟨ofBlock (by decide +kernel)⟩
def b7297 : PLift (covered 7297 128) := ⟨ofBlock (by decide +kernel)⟩
def b7425 : PLift (covered 7425 128) := ⟨ofBlock (by decide +kernel)⟩
def b7553 : PLift (covered 7553 128) := ⟨ofBlock (by decide +kernel)⟩
def b7681 : PLift (covered 7681 128) := ⟨ofBlock (by decide +kernel)⟩
def b7809 : PLift (covered 7809 128) := ⟨ofBlock (by decide +kernel)⟩
def b7937 : PLift (covered 7937 128) := ⟨ofBlock (by decide +kernel)⟩
def b8065 : PLift (covered 8065 128) := ⟨ofBlock (by decide +kernel)⟩
def b8193 : PLift (covered 8193 128) := ⟨ofBlock (by decide +kernel)⟩
def b8321 : PLift (covered 8321 128) := ⟨ofBlock (by decide +kernel)⟩
def b8449 : PLift (covered 8449 128) := ⟨ofBlock (by decide +kernel)⟩
def b8577 : PLift (covered 8577 128) := ⟨ofBlock (by decide +kernel)⟩
def b8705 : PLift (covered 8705 128) := ⟨ofBlock (by decide +kernel)⟩
def b8833 : PLift (covered 8833 128) := ⟨ofBlock (by decide +kernel)⟩
def b8961 : PLift (covered 8961 128) := ⟨ofBlock (by decide +kernel)⟩
def b9089 : PLift (covered 9089 128) := ⟨ofBlock (by decide +kernel)⟩
def b9217 : PLift (covered 9217 128) := ⟨ofBlock (by decide +kernel)⟩
def b9345 : PLift (covered 9345 128) := ⟨ofBlock (by decide +kernel)⟩
def b9473 : PLift (covered 9473 128) := ⟨ofBlock (by decide +kernel)⟩
def b9601 : PLift (covered 9601 128) := ⟨ofBlock (by decide +kernel)⟩
def b9729 : PLift (covered 9729 128) := ⟨ofBlock (by decide +kernel)⟩
def b9857 : PLift (covered 9857 128) := ⟨ofBlock (by decide +kernel)⟩
def b9985 : PLift (covered 9985 128) := ⟨ofBlock (by decide +kernel)⟩
def b10113 : PLift (covered 10113 128) := ⟨ofBlock (by decide +kernel)⟩
def b10241 : PLift (covered 10241 128) := ⟨ofBlock (by decide +kernel)⟩
def b10369 : PLift (covered 10369 128) := ⟨ofBlock (by decide +kernel)⟩
def b10497 : PLift (covered 10497 128) := ⟨ofBlock (by decide +kernel)⟩
def b10625 : PLift (covered 10625 128) := ⟨ofBlock (by decide +kernel)⟩
def b10753 : PLift (covered 10753 128) := ⟨ofBlock (by decide +kernel)⟩
def b10881 : PLift (covered 10881 128) := ⟨ofBlock (by decide +kernel)⟩
def b11009 : PLift (covered 11009 128) := ⟨ofBlock (by decide +kernel)⟩
def b11137 : PLift (covered 11137 128) := ⟨ofBlock (by decide +kernel)⟩
def b11265 : PLift (covered 11265 128) := ⟨ofBlock (by decide +kernel)⟩
def b11393 : PLift (covered 11393 128) := ⟨ofBlock (by decide +kernel)⟩
def b11521 : PLift (covered 11521 128) := ⟨ofBlock (by decide +kernel)⟩
def b11649 : PLift (covered 11649 128) := ⟨ofBlock (by decide +kernel)⟩
def b11777 : PLift (covered 11777 128) := ⟨ofBlock (by decide +kernel)⟩
def b11905 : PLift (covered 11905 128) := ⟨ofBlock (by decide +kernel)⟩
def b12033 : PLift (covered 12033 128) := ⟨ofBlock (by decide +kernel)⟩
def b12161 : PLift (covered 12161 128) := ⟨ofBlock (by decide +kernel)⟩
def b12289 : PLift (covered 12289 128) := ⟨ofBlock (by decide +kernel)⟩
def b12417 : PLift (covered 12417 128) := ⟨ofBlock (by decide +kernel)⟩
def b12545 : PLift (covered 12545 128) := ⟨ofBlock (by decide +kernel)⟩
def b12673 : PLift (covered 12673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r6401 : PLift (covered 6401 6400) := ⟨(combine (combine (combine (combine (combine b6401.down (combine b6529.down b6657.down)) (combine b6785.down (combine b6913.down b7041.down))) (combine (combine b7169.down (combine b7297.down b7425.down)) (combine b7553.down (combine b7681.down b7809.down)))) (combine (combine (combine b7937.down (combine b8065.down b8193.down)) (combine b8321.down (combine b8449.down b8577.down))) (combine (combine b8705.down (combine b8833.down b8961.down)) (combine (combine b9089.down b9217.down) (combine b9345.down b9473.down))))) (combine (combine (combine (combine b9601.down (combine b9729.down b9857.down)) (combine b9985.down (combine b10113.down b10241.down))) (combine (combine b10369.down (combine b10497.down b10625.down)) (combine b10753.down (combine b10881.down b11009.down)))) (combine (combine (combine b11137.down (combine b11265.down b11393.down)) (combine b11521.down (combine b11649.down b11777.down))) (combine (combine b11905.down (combine b12033.down b12161.down)) (combine (combine b12289.down b12417.down) (combine b12545.down b12673.down))))))⟩

def b12801 : PLift (covered 12801 128) := ⟨ofBlock (by decide +kernel)⟩
def b12929 : PLift (covered 12929 128) := ⟨ofBlock (by decide +kernel)⟩
def b13057 : PLift (covered 13057 128) := ⟨ofBlock (by decide +kernel)⟩
def b13185 : PLift (covered 13185 128) := ⟨ofBlock (by decide +kernel)⟩
def b13313 : PLift (covered 13313 128) := ⟨ofBlock (by decide +kernel)⟩
def b13441 : PLift (covered 13441 128) := ⟨ofBlock (by decide +kernel)⟩
def b13569 : PLift (covered 13569 128) := ⟨ofBlock (by decide +kernel)⟩
def b13697 : PLift (covered 13697 128) := ⟨ofBlock (by decide +kernel)⟩
def b13825 : PLift (covered 13825 128) := ⟨ofBlock (by decide +kernel)⟩
def b13953 : PLift (covered 13953 128) := ⟨ofBlock (by decide +kernel)⟩
def b14081 : PLift (covered 14081 128) := ⟨ofBlock (by decide +kernel)⟩
def b14209 : PLift (covered 14209 128) := ⟨ofBlock (by decide +kernel)⟩
def b14337 : PLift (covered 14337 128) := ⟨ofBlock (by decide +kernel)⟩
def b14465 : PLift (covered 14465 128) := ⟨ofBlock (by decide +kernel)⟩
def b14593 : PLift (covered 14593 128) := ⟨ofBlock (by decide +kernel)⟩
def b14721 : PLift (covered 14721 128) := ⟨ofBlock (by decide +kernel)⟩
def b14849 : PLift (covered 14849 128) := ⟨ofBlock (by decide +kernel)⟩
def b14977 : PLift (covered 14977 128) := ⟨ofBlock (by decide +kernel)⟩
def b15105 : PLift (covered 15105 128) := ⟨ofBlock (by decide +kernel)⟩
def b15233 : PLift (covered 15233 128) := ⟨ofBlock (by decide +kernel)⟩
def b15361 : PLift (covered 15361 128) := ⟨ofBlock (by decide +kernel)⟩
def b15489 : PLift (covered 15489 128) := ⟨ofBlock (by decide +kernel)⟩
def b15617 : PLift (covered 15617 128) := ⟨ofBlock (by decide +kernel)⟩
def b15745 : PLift (covered 15745 128) := ⟨ofBlock (by decide +kernel)⟩
def b15873 : PLift (covered 15873 128) := ⟨ofBlock (by decide +kernel)⟩
def b16001 : PLift (covered 16001 128) := ⟨ofBlock (by decide +kernel)⟩
def b16129 : PLift (covered 16129 128) := ⟨ofBlock (by decide +kernel)⟩
def b16257 : PLift (covered 16257 128) := ⟨ofBlock (by decide +kernel)⟩
def b16385 : PLift (covered 16385 128) := ⟨ofBlock (by decide +kernel)⟩
def b16513 : PLift (covered 16513 128) := ⟨ofBlock (by decide +kernel)⟩
def b16641 : PLift (covered 16641 128) := ⟨ofBlock (by decide +kernel)⟩
def b16769 : PLift (covered 16769 128) := ⟨ofBlock (by decide +kernel)⟩
def b16897 : PLift (covered 16897 128) := ⟨ofBlock (by decide +kernel)⟩
def b17025 : PLift (covered 17025 128) := ⟨ofBlock (by decide +kernel)⟩
def b17153 : PLift (covered 17153 128) := ⟨ofBlock (by decide +kernel)⟩
def b17281 : PLift (covered 17281 128) := ⟨ofBlock (by decide +kernel)⟩
def b17409 : PLift (covered 17409 128) := ⟨ofBlock (by decide +kernel)⟩
def b17537 : PLift (covered 17537 128) := ⟨ofBlock (by decide +kernel)⟩
def b17665 : PLift (covered 17665 128) := ⟨ofBlock (by decide +kernel)⟩
def b17793 : PLift (covered 17793 128) := ⟨ofBlock (by decide +kernel)⟩
def b17921 : PLift (covered 17921 128) := ⟨ofBlock (by decide +kernel)⟩
def b18049 : PLift (covered 18049 128) := ⟨ofBlock (by decide +kernel)⟩
def b18177 : PLift (covered 18177 128) := ⟨ofBlock (by decide +kernel)⟩
def b18305 : PLift (covered 18305 128) := ⟨ofBlock (by decide +kernel)⟩
def b18433 : PLift (covered 18433 128) := ⟨ofBlock (by decide +kernel)⟩
def b18561 : PLift (covered 18561 128) := ⟨ofBlock (by decide +kernel)⟩
def b18689 : PLift (covered 18689 128) := ⟨ofBlock (by decide +kernel)⟩
def b18817 : PLift (covered 18817 128) := ⟨ofBlock (by decide +kernel)⟩
def b18945 : PLift (covered 18945 128) := ⟨ofBlock (by decide +kernel)⟩
def b19073 : PLift (covered 19073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r12801 : PLift (covered 12801 6400) := ⟨(combine (combine (combine (combine (combine b12801.down (combine b12929.down b13057.down)) (combine b13185.down (combine b13313.down b13441.down))) (combine (combine b13569.down (combine b13697.down b13825.down)) (combine b13953.down (combine b14081.down b14209.down)))) (combine (combine (combine b14337.down (combine b14465.down b14593.down)) (combine b14721.down (combine b14849.down b14977.down))) (combine (combine b15105.down (combine b15233.down b15361.down)) (combine (combine b15489.down b15617.down) (combine b15745.down b15873.down))))) (combine (combine (combine (combine b16001.down (combine b16129.down b16257.down)) (combine b16385.down (combine b16513.down b16641.down))) (combine (combine b16769.down (combine b16897.down b17025.down)) (combine b17153.down (combine b17281.down b17409.down)))) (combine (combine (combine b17537.down (combine b17665.down b17793.down)) (combine b17921.down (combine b18049.down b18177.down))) (combine (combine b18305.down (combine b18433.down b18561.down)) (combine (combine b18689.down b18817.down) (combine b18945.down b19073.down))))))⟩

def b19201 : PLift (covered 19201 128) := ⟨ofBlock (by decide +kernel)⟩
def b19329 : PLift (covered 19329 128) := ⟨ofBlock (by decide +kernel)⟩
def b19457 : PLift (covered 19457 128) := ⟨ofBlock (by decide +kernel)⟩
def b19585 : PLift (covered 19585 128) := ⟨ofBlock (by decide +kernel)⟩
def b19713 : PLift (covered 19713 128) := ⟨ofBlock (by decide +kernel)⟩
def b19841 : PLift (covered 19841 128) := ⟨ofBlock (by decide +kernel)⟩
def b19969 : PLift (covered 19969 128) := ⟨ofBlock (by decide +kernel)⟩
def b20097 : PLift (covered 20097 128) := ⟨ofBlock (by decide +kernel)⟩
def b20225 : PLift (covered 20225 128) := ⟨ofBlock (by decide +kernel)⟩
def b20353 : PLift (covered 20353 128) := ⟨ofBlock (by decide +kernel)⟩
def b20481 : PLift (covered 20481 128) := ⟨ofBlock (by decide +kernel)⟩
def b20609 : PLift (covered 20609 128) := ⟨ofBlock (by decide +kernel)⟩
def b20737 : PLift (covered 20737 128) := ⟨ofBlock (by decide +kernel)⟩
def b20865 : PLift (covered 20865 128) := ⟨ofBlock (by decide +kernel)⟩
def b20993 : PLift (covered 20993 128) := ⟨ofBlock (by decide +kernel)⟩
def b21121 : PLift (covered 21121 128) := ⟨ofBlock (by decide +kernel)⟩
def b21249 : PLift (covered 21249 128) := ⟨ofBlock (by decide +kernel)⟩
def b21377 : PLift (covered 21377 128) := ⟨ofBlock (by decide +kernel)⟩
def b21505 : PLift (covered 21505 128) := ⟨ofBlock (by decide +kernel)⟩
def b21633 : PLift (covered 21633 128) := ⟨ofBlock (by decide +kernel)⟩
def b21761 : PLift (covered 21761 128) := ⟨ofBlock (by decide +kernel)⟩
def b21889 : PLift (covered 21889 128) := ⟨ofBlock (by decide +kernel)⟩
def b22017 : PLift (covered 22017 128) := ⟨ofBlock (by decide +kernel)⟩
def b22145 : PLift (covered 22145 128) := ⟨ofBlock (by decide +kernel)⟩
def b22273 : PLift (covered 22273 128) := ⟨ofBlock (by decide +kernel)⟩
def b22401 : PLift (covered 22401 128) := ⟨ofBlock (by decide +kernel)⟩
def b22529 : PLift (covered 22529 128) := ⟨ofBlock (by decide +kernel)⟩
def b22657 : PLift (covered 22657 128) := ⟨ofBlock (by decide +kernel)⟩
def b22785 : PLift (covered 22785 128) := ⟨ofBlock (by decide +kernel)⟩
def b22913 : PLift (covered 22913 128) := ⟨ofBlock (by decide +kernel)⟩
def b23041 : PLift (covered 23041 128) := ⟨ofBlock (by decide +kernel)⟩
def b23169 : PLift (covered 23169 128) := ⟨ofBlock (by decide +kernel)⟩
def b23297 : PLift (covered 23297 128) := ⟨ofBlock (by decide +kernel)⟩
def b23425 : PLift (covered 23425 128) := ⟨ofBlock (by decide +kernel)⟩
def b23553 : PLift (covered 23553 128) := ⟨ofBlock (by decide +kernel)⟩
def b23681 : PLift (covered 23681 128) := ⟨ofBlock (by decide +kernel)⟩
def b23809 : PLift (covered 23809 128) := ⟨ofBlock (by decide +kernel)⟩
def b23937 : PLift (covered 23937 128) := ⟨ofBlock (by decide +kernel)⟩
def b24065 : PLift (covered 24065 128) := ⟨ofBlock (by decide +kernel)⟩
def b24193 : PLift (covered 24193 128) := ⟨ofBlock (by decide +kernel)⟩
def b24321 : PLift (covered 24321 128) := ⟨ofBlock (by decide +kernel)⟩
def b24449 : PLift (covered 24449 128) := ⟨ofBlock (by decide +kernel)⟩
def b24577 : PLift (covered 24577 128) := ⟨ofBlock (by decide +kernel)⟩
def b24705 : PLift (covered 24705 128) := ⟨ofBlock (by decide +kernel)⟩
def b24833 : PLift (covered 24833 128) := ⟨ofBlock (by decide +kernel)⟩
def b24961 : PLift (covered 24961 128) := ⟨ofBlock (by decide +kernel)⟩
def b25089 : PLift (covered 25089 128) := ⟨ofBlock (by decide +kernel)⟩
def b25217 : PLift (covered 25217 128) := ⟨ofBlock (by decide +kernel)⟩
def b25345 : PLift (covered 25345 128) := ⟨ofBlock (by decide +kernel)⟩
def b25473 : PLift (covered 25473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r19201 : PLift (covered 19201 6400) := ⟨(combine (combine (combine (combine (combine b19201.down (combine b19329.down b19457.down)) (combine b19585.down (combine b19713.down b19841.down))) (combine (combine b19969.down (combine b20097.down b20225.down)) (combine b20353.down (combine b20481.down b20609.down)))) (combine (combine (combine b20737.down (combine b20865.down b20993.down)) (combine b21121.down (combine b21249.down b21377.down))) (combine (combine b21505.down (combine b21633.down b21761.down)) (combine (combine b21889.down b22017.down) (combine b22145.down b22273.down))))) (combine (combine (combine (combine b22401.down (combine b22529.down b22657.down)) (combine b22785.down (combine b22913.down b23041.down))) (combine (combine b23169.down (combine b23297.down b23425.down)) (combine b23553.down (combine b23681.down b23809.down)))) (combine (combine (combine b23937.down (combine b24065.down b24193.down)) (combine b24321.down (combine b24449.down b24577.down))) (combine (combine b24705.down (combine b24833.down b24961.down)) (combine (combine b25089.down b25217.down) (combine b25345.down b25473.down))))))⟩

def b25601 : PLift (covered 25601 128) := ⟨ofBlock (by decide +kernel)⟩
def b25729 : PLift (covered 25729 128) := ⟨ofBlock (by decide +kernel)⟩
def b25857 : PLift (covered 25857 128) := ⟨ofBlock (by decide +kernel)⟩
def b25985 : PLift (covered 25985 128) := ⟨ofBlock (by decide +kernel)⟩
def b26113 : PLift (covered 26113 128) := ⟨ofBlock (by decide +kernel)⟩
def b26241 : PLift (covered 26241 128) := ⟨ofBlock (by decide +kernel)⟩
def b26369 : PLift (covered 26369 128) := ⟨ofBlock (by decide +kernel)⟩
def b26497 : PLift (covered 26497 128) := ⟨ofBlock (by decide +kernel)⟩
def b26625 : PLift (covered 26625 128) := ⟨ofBlock (by decide +kernel)⟩
def b26753 : PLift (covered 26753 128) := ⟨ofBlock (by decide +kernel)⟩
def b26881 : PLift (covered 26881 128) := ⟨ofBlock (by decide +kernel)⟩
def b27009 : PLift (covered 27009 128) := ⟨ofBlock (by decide +kernel)⟩
def b27137 : PLift (covered 27137 128) := ⟨ofBlock (by decide +kernel)⟩
def b27265 : PLift (covered 27265 128) := ⟨ofBlock (by decide +kernel)⟩
def b27393 : PLift (covered 27393 128) := ⟨ofBlock (by decide +kernel)⟩
def b27521 : PLift (covered 27521 128) := ⟨ofBlock (by decide +kernel)⟩
def b27649 : PLift (covered 27649 128) := ⟨ofBlock (by decide +kernel)⟩
def b27777 : PLift (covered 27777 128) := ⟨ofBlock (by decide +kernel)⟩
def b27905 : PLift (covered 27905 128) := ⟨ofBlock (by decide +kernel)⟩
def b28033 : PLift (covered 28033 128) := ⟨ofBlock (by decide +kernel)⟩
def b28161 : PLift (covered 28161 128) := ⟨ofBlock (by decide +kernel)⟩
def b28289 : PLift (covered 28289 128) := ⟨ofBlock (by decide +kernel)⟩
def b28417 : PLift (covered 28417 128) := ⟨ofBlock (by decide +kernel)⟩
def b28545 : PLift (covered 28545 128) := ⟨ofBlock (by decide +kernel)⟩
def b28673 : PLift (covered 28673 128) := ⟨ofBlock (by decide +kernel)⟩
def b28801 : PLift (covered 28801 128) := ⟨ofBlock (by decide +kernel)⟩
def b28929 : PLift (covered 28929 128) := ⟨ofBlock (by decide +kernel)⟩
def b29057 : PLift (covered 29057 128) := ⟨ofBlock (by decide +kernel)⟩
def b29185 : PLift (covered 29185 128) := ⟨ofBlock (by decide +kernel)⟩
def b29313 : PLift (covered 29313 128) := ⟨ofBlock (by decide +kernel)⟩
def b29441 : PLift (covered 29441 128) := ⟨ofBlock (by decide +kernel)⟩
def b29569 : PLift (covered 29569 128) := ⟨ofBlock (by decide +kernel)⟩
def b29697 : PLift (covered 29697 128) := ⟨ofBlock (by decide +kernel)⟩
def b29825 : PLift (covered 29825 128) := ⟨ofBlock (by decide +kernel)⟩
def b29953 : PLift (covered 29953 128) := ⟨ofBlock (by decide +kernel)⟩
def b30081 : PLift (covered 30081 128) := ⟨ofBlock (by decide +kernel)⟩
def b30209 : PLift (covered 30209 128) := ⟨ofBlock (by decide +kernel)⟩
def b30337 : PLift (covered 30337 128) := ⟨ofBlock (by decide +kernel)⟩
def b30465 : PLift (covered 30465 128) := ⟨ofBlock (by decide +kernel)⟩
def b30593 : PLift (covered 30593 128) := ⟨ofBlock (by decide +kernel)⟩
def b30721 : PLift (covered 30721 128) := ⟨ofBlock (by decide +kernel)⟩
def b30849 : PLift (covered 30849 128) := ⟨ofBlock (by decide +kernel)⟩
def b30977 : PLift (covered 30977 128) := ⟨ofBlock (by decide +kernel)⟩
def b31105 : PLift (covered 31105 128) := ⟨ofBlock (by decide +kernel)⟩
def b31233 : PLift (covered 31233 128) := ⟨ofBlock (by decide +kernel)⟩
def b31361 : PLift (covered 31361 128) := ⟨ofBlock (by decide +kernel)⟩
def b31489 : PLift (covered 31489 128) := ⟨ofBlock (by decide +kernel)⟩
def b31617 : PLift (covered 31617 128) := ⟨ofBlock (by decide +kernel)⟩
def b31745 : PLift (covered 31745 128) := ⟨ofBlock (by decide +kernel)⟩
def b31873 : PLift (covered 31873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r25601 : PLift (covered 25601 6400) := ⟨(combine (combine (combine (combine (combine b25601.down (combine b25729.down b25857.down)) (combine b25985.down (combine b26113.down b26241.down))) (combine (combine b26369.down (combine b26497.down b26625.down)) (combine b26753.down (combine b26881.down b27009.down)))) (combine (combine (combine b27137.down (combine b27265.down b27393.down)) (combine b27521.down (combine b27649.down b27777.down))) (combine (combine b27905.down (combine b28033.down b28161.down)) (combine (combine b28289.down b28417.down) (combine b28545.down b28673.down))))) (combine (combine (combine (combine b28801.down (combine b28929.down b29057.down)) (combine b29185.down (combine b29313.down b29441.down))) (combine (combine b29569.down (combine b29697.down b29825.down)) (combine b29953.down (combine b30081.down b30209.down)))) (combine (combine (combine b30337.down (combine b30465.down b30593.down)) (combine b30721.down (combine b30849.down b30977.down))) (combine (combine b31105.down (combine b31233.down b31361.down)) (combine (combine b31489.down b31617.down) (combine b31745.down b31873.down))))))⟩

def b32001 : PLift (covered 32001 128) := ⟨ofBlock (by decide +kernel)⟩
def b32129 : PLift (covered 32129 128) := ⟨ofBlock (by decide +kernel)⟩
def b32257 : PLift (covered 32257 128) := ⟨ofBlock (by decide +kernel)⟩
def b32385 : PLift (covered 32385 128) := ⟨ofBlock (by decide +kernel)⟩
def b32513 : PLift (covered 32513 128) := ⟨ofBlock (by decide +kernel)⟩
def b32641 : PLift (covered 32641 128) := ⟨ofBlock (by decide +kernel)⟩
def b32769 : PLift (covered 32769 128) := ⟨ofBlock (by decide +kernel)⟩
def b32897 : PLift (covered 32897 128) := ⟨ofBlock (by decide +kernel)⟩
def b33025 : PLift (covered 33025 128) := ⟨ofBlock (by decide +kernel)⟩
def b33153 : PLift (covered 33153 128) := ⟨ofBlock (by decide +kernel)⟩
def b33281 : PLift (covered 33281 128) := ⟨ofBlock (by decide +kernel)⟩
def b33409 : PLift (covered 33409 128) := ⟨ofBlock (by decide +kernel)⟩
def b33537 : PLift (covered 33537 128) := ⟨ofBlock (by decide +kernel)⟩
def b33665 : PLift (covered 33665 128) := ⟨ofBlock (by decide +kernel)⟩
def b33793 : PLift (covered 33793 128) := ⟨ofBlock (by decide +kernel)⟩
def b33921 : PLift (covered 33921 128) := ⟨ofBlock (by decide +kernel)⟩
def b34049 : PLift (covered 34049 128) := ⟨ofBlock (by decide +kernel)⟩
def b34177 : PLift (covered 34177 128) := ⟨ofBlock (by decide +kernel)⟩
def b34305 : PLift (covered 34305 128) := ⟨ofBlock (by decide +kernel)⟩
def b34433 : PLift (covered 34433 128) := ⟨ofBlock (by decide +kernel)⟩
def b34561 : PLift (covered 34561 128) := ⟨ofBlock (by decide +kernel)⟩
def b34689 : PLift (covered 34689 128) := ⟨ofBlock (by decide +kernel)⟩
def b34817 : PLift (covered 34817 128) := ⟨ofBlock (by decide +kernel)⟩
def b34945 : PLift (covered 34945 128) := ⟨ofBlock (by decide +kernel)⟩
def b35073 : PLift (covered 35073 128) := ⟨ofBlock (by decide +kernel)⟩
def b35201 : PLift (covered 35201 128) := ⟨ofBlock (by decide +kernel)⟩
def b35329 : PLift (covered 35329 128) := ⟨ofBlock (by decide +kernel)⟩
def b35457 : PLift (covered 35457 128) := ⟨ofBlock (by decide +kernel)⟩
def b35585 : PLift (covered 35585 128) := ⟨ofBlock (by decide +kernel)⟩
def b35713 : PLift (covered 35713 128) := ⟨ofBlock (by decide +kernel)⟩
def b35841 : PLift (covered 35841 128) := ⟨ofBlock (by decide +kernel)⟩
def b35969 : PLift (covered 35969 128) := ⟨ofBlock (by decide +kernel)⟩
def b36097 : PLift (covered 36097 128) := ⟨ofBlock (by decide +kernel)⟩
def b36225 : PLift (covered 36225 128) := ⟨ofBlock (by decide +kernel)⟩
def b36353 : PLift (covered 36353 128) := ⟨ofBlock (by decide +kernel)⟩
def b36481 : PLift (covered 36481 128) := ⟨ofBlock (by decide +kernel)⟩
def b36609 : PLift (covered 36609 128) := ⟨ofBlock (by decide +kernel)⟩
def b36737 : PLift (covered 36737 128) := ⟨ofBlock (by decide +kernel)⟩
def b36865 : PLift (covered 36865 128) := ⟨ofBlock (by decide +kernel)⟩
def b36993 : PLift (covered 36993 128) := ⟨ofBlock (by decide +kernel)⟩
def b37121 : PLift (covered 37121 128) := ⟨ofBlock (by decide +kernel)⟩
def b37249 : PLift (covered 37249 128) := ⟨ofBlock (by decide +kernel)⟩
def b37377 : PLift (covered 37377 128) := ⟨ofBlock (by decide +kernel)⟩
def b37505 : PLift (covered 37505 128) := ⟨ofBlock (by decide +kernel)⟩
def b37633 : PLift (covered 37633 128) := ⟨ofBlock (by decide +kernel)⟩
def b37761 : PLift (covered 37761 128) := ⟨ofBlock (by decide +kernel)⟩
def b37889 : PLift (covered 37889 128) := ⟨ofBlock (by decide +kernel)⟩
def b38017 : PLift (covered 38017 128) := ⟨ofBlock (by decide +kernel)⟩
def b38145 : PLift (covered 38145 128) := ⟨ofBlock (by decide +kernel)⟩
def b38273 : PLift (covered 38273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r32001 : PLift (covered 32001 6400) := ⟨(combine (combine (combine (combine (combine b32001.down (combine b32129.down b32257.down)) (combine b32385.down (combine b32513.down b32641.down))) (combine (combine b32769.down (combine b32897.down b33025.down)) (combine b33153.down (combine b33281.down b33409.down)))) (combine (combine (combine b33537.down (combine b33665.down b33793.down)) (combine b33921.down (combine b34049.down b34177.down))) (combine (combine b34305.down (combine b34433.down b34561.down)) (combine (combine b34689.down b34817.down) (combine b34945.down b35073.down))))) (combine (combine (combine (combine b35201.down (combine b35329.down b35457.down)) (combine b35585.down (combine b35713.down b35841.down))) (combine (combine b35969.down (combine b36097.down b36225.down)) (combine b36353.down (combine b36481.down b36609.down)))) (combine (combine (combine b36737.down (combine b36865.down b36993.down)) (combine b37121.down (combine b37249.down b37377.down))) (combine (combine b37505.down (combine b37633.down b37761.down)) (combine (combine b37889.down b38017.down) (combine b38145.down b38273.down))))))⟩

def b38401 : PLift (covered 38401 128) := ⟨ofBlock (by decide +kernel)⟩
def b38529 : PLift (covered 38529 128) := ⟨ofBlock (by decide +kernel)⟩
def b38657 : PLift (covered 38657 128) := ⟨ofBlock (by decide +kernel)⟩
def b38785 : PLift (covered 38785 128) := ⟨ofBlock (by decide +kernel)⟩
def b38913 : PLift (covered 38913 128) := ⟨ofBlock (by decide +kernel)⟩
def b39041 : PLift (covered 39041 128) := ⟨ofBlock (by decide +kernel)⟩
def b39169 : PLift (covered 39169 128) := ⟨ofBlock (by decide +kernel)⟩
def b39297 : PLift (covered 39297 128) := ⟨ofBlock (by decide +kernel)⟩
def b39425 : PLift (covered 39425 128) := ⟨ofBlock (by decide +kernel)⟩
def b39553 : PLift (covered 39553 128) := ⟨ofBlock (by decide +kernel)⟩
def b39681 : PLift (covered 39681 128) := ⟨ofBlock (by decide +kernel)⟩
def b39809 : PLift (covered 39809 128) := ⟨ofBlock (by decide +kernel)⟩
def b39937 : PLift (covered 39937 128) := ⟨ofBlock (by decide +kernel)⟩
def b40065 : PLift (covered 40065 128) := ⟨ofBlock (by decide +kernel)⟩
def b40193 : PLift (covered 40193 128) := ⟨ofBlock (by decide +kernel)⟩
def b40321 : PLift (covered 40321 128) := ⟨ofBlock (by decide +kernel)⟩
def b40449 : PLift (covered 40449 128) := ⟨ofBlock (by decide +kernel)⟩
def b40577 : PLift (covered 40577 128) := ⟨ofBlock (by decide +kernel)⟩
def b40705 : PLift (covered 40705 128) := ⟨ofBlock (by decide +kernel)⟩
def b40833 : PLift (covered 40833 128) := ⟨ofBlock (by decide +kernel)⟩
def b40961 : PLift (covered 40961 128) := ⟨ofBlock (by decide +kernel)⟩
def b41089 : PLift (covered 41089 128) := ⟨ofBlock (by decide +kernel)⟩
def b41217 : PLift (covered 41217 128) := ⟨ofBlock (by decide +kernel)⟩
def b41345 : PLift (covered 41345 128) := ⟨ofBlock (by decide +kernel)⟩
def b41473 : PLift (covered 41473 128) := ⟨ofBlock (by decide +kernel)⟩
def b41601 : PLift (covered 41601 128) := ⟨ofBlock (by decide +kernel)⟩
def b41729 : PLift (covered 41729 128) := ⟨ofBlock (by decide +kernel)⟩
def b41857 : PLift (covered 41857 128) := ⟨ofBlock (by decide +kernel)⟩
def b41985 : PLift (covered 41985 128) := ⟨ofBlock (by decide +kernel)⟩
def b42113 : PLift (covered 42113 128) := ⟨ofBlock (by decide +kernel)⟩
def b42241 : PLift (covered 42241 128) := ⟨ofBlock (by decide +kernel)⟩
def b42369 : PLift (covered 42369 128) := ⟨ofBlock (by decide +kernel)⟩
def b42497 : PLift (covered 42497 128) := ⟨ofBlock (by decide +kernel)⟩
def b42625 : PLift (covered 42625 128) := ⟨ofBlock (by decide +kernel)⟩
def b42753 : PLift (covered 42753 128) := ⟨ofBlock (by decide +kernel)⟩
def b42881 : PLift (covered 42881 128) := ⟨ofBlock (by decide +kernel)⟩
def b43009 : PLift (covered 43009 128) := ⟨ofBlock (by decide +kernel)⟩
def b43137 : PLift (covered 43137 128) := ⟨ofBlock (by decide +kernel)⟩
def b43265 : PLift (covered 43265 128) := ⟨ofBlock (by decide +kernel)⟩
def b43393 : PLift (covered 43393 128) := ⟨ofBlock (by decide +kernel)⟩
def b43521 : PLift (covered 43521 128) := ⟨ofBlock (by decide +kernel)⟩
def b43649 : PLift (covered 43649 128) := ⟨ofBlock (by decide +kernel)⟩
def b43777 : PLift (covered 43777 128) := ⟨ofBlock (by decide +kernel)⟩
def b43905 : PLift (covered 43905 128) := ⟨ofBlock (by decide +kernel)⟩
def b44033 : PLift (covered 44033 128) := ⟨ofBlock (by decide +kernel)⟩
def b44161 : PLift (covered 44161 128) := ⟨ofBlock (by decide +kernel)⟩
def b44289 : PLift (covered 44289 128) := ⟨ofBlock (by decide +kernel)⟩
def b44417 : PLift (covered 44417 128) := ⟨ofBlock (by decide +kernel)⟩
def b44545 : PLift (covered 44545 128) := ⟨ofBlock (by decide +kernel)⟩
def b44673 : PLift (covered 44673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r38401 : PLift (covered 38401 6400) := ⟨(combine (combine (combine (combine (combine b38401.down (combine b38529.down b38657.down)) (combine b38785.down (combine b38913.down b39041.down))) (combine (combine b39169.down (combine b39297.down b39425.down)) (combine b39553.down (combine b39681.down b39809.down)))) (combine (combine (combine b39937.down (combine b40065.down b40193.down)) (combine b40321.down (combine b40449.down b40577.down))) (combine (combine b40705.down (combine b40833.down b40961.down)) (combine (combine b41089.down b41217.down) (combine b41345.down b41473.down))))) (combine (combine (combine (combine b41601.down (combine b41729.down b41857.down)) (combine b41985.down (combine b42113.down b42241.down))) (combine (combine b42369.down (combine b42497.down b42625.down)) (combine b42753.down (combine b42881.down b43009.down)))) (combine (combine (combine b43137.down (combine b43265.down b43393.down)) (combine b43521.down (combine b43649.down b43777.down))) (combine (combine b43905.down (combine b44033.down b44161.down)) (combine (combine b44289.down b44417.down) (combine b44545.down b44673.down))))))⟩

def b44801 : PLift (covered 44801 128) := ⟨ofBlock (by decide +kernel)⟩
def b44929 : PLift (covered 44929 128) := ⟨ofBlock (by decide +kernel)⟩
def b45057 : PLift (covered 45057 128) := ⟨ofBlock (by decide +kernel)⟩
def b45185 : PLift (covered 45185 128) := ⟨ofBlock (by decide +kernel)⟩
def b45313 : PLift (covered 45313 128) := ⟨ofBlock (by decide +kernel)⟩
def b45441 : PLift (covered 45441 128) := ⟨ofBlock (by decide +kernel)⟩
def b45569 : PLift (covered 45569 128) := ⟨ofBlock (by decide +kernel)⟩
def b45697 : PLift (covered 45697 128) := ⟨ofBlock (by decide +kernel)⟩
def b45825 : PLift (covered 45825 128) := ⟨ofBlock (by decide +kernel)⟩
def b45953 : PLift (covered 45953 128) := ⟨ofBlock (by decide +kernel)⟩
def b46081 : PLift (covered 46081 128) := ⟨ofBlock (by decide +kernel)⟩
def b46209 : PLift (covered 46209 128) := ⟨ofBlock (by decide +kernel)⟩
def b46337 : PLift (covered 46337 128) := ⟨ofBlock (by decide +kernel)⟩
def b46465 : PLift (covered 46465 128) := ⟨ofBlock (by decide +kernel)⟩
def b46593 : PLift (covered 46593 128) := ⟨ofBlock (by decide +kernel)⟩
def b46721 : PLift (covered 46721 128) := ⟨ofBlock (by decide +kernel)⟩
def b46849 : PLift (covered 46849 128) := ⟨ofBlock (by decide +kernel)⟩
def b46977 : PLift (covered 46977 128) := ⟨ofBlock (by decide +kernel)⟩
def b47105 : PLift (covered 47105 128) := ⟨ofBlock (by decide +kernel)⟩
def b47233 : PLift (covered 47233 128) := ⟨ofBlock (by decide +kernel)⟩
def b47361 : PLift (covered 47361 128) := ⟨ofBlock (by decide +kernel)⟩
def b47489 : PLift (covered 47489 128) := ⟨ofBlock (by decide +kernel)⟩
def b47617 : PLift (covered 47617 128) := ⟨ofBlock (by decide +kernel)⟩
def b47745 : PLift (covered 47745 128) := ⟨ofBlock (by decide +kernel)⟩
def b47873 : PLift (covered 47873 128) := ⟨ofBlock (by decide +kernel)⟩
def b48001 : PLift (covered 48001 128) := ⟨ofBlock (by decide +kernel)⟩
def b48129 : PLift (covered 48129 128) := ⟨ofBlock (by decide +kernel)⟩
def b48257 : PLift (covered 48257 128) := ⟨ofBlock (by decide +kernel)⟩
def b48385 : PLift (covered 48385 128) := ⟨ofBlock (by decide +kernel)⟩
def b48513 : PLift (covered 48513 128) := ⟨ofBlock (by decide +kernel)⟩
def b48641 : PLift (covered 48641 128) := ⟨ofBlock (by decide +kernel)⟩
def b48769 : PLift (covered 48769 128) := ⟨ofBlock (by decide +kernel)⟩
def b48897 : PLift (covered 48897 128) := ⟨ofBlock (by decide +kernel)⟩
def b49025 : PLift (covered 49025 128) := ⟨ofBlock (by decide +kernel)⟩
def b49153 : PLift (covered 49153 128) := ⟨ofBlock (by decide +kernel)⟩
def b49281 : PLift (covered 49281 128) := ⟨ofBlock (by decide +kernel)⟩
def b49409 : PLift (covered 49409 128) := ⟨ofBlock (by decide +kernel)⟩
def b49537 : PLift (covered 49537 128) := ⟨ofBlock (by decide +kernel)⟩
def b49665 : PLift (covered 49665 128) := ⟨ofBlock (by decide +kernel)⟩
def b49793 : PLift (covered 49793 128) := ⟨ofBlock (by decide +kernel)⟩
def b49921 : PLift (covered 49921 128) := ⟨ofBlock (by decide +kernel)⟩
def b50049 : PLift (covered 50049 128) := ⟨ofBlock (by decide +kernel)⟩
def b50177 : PLift (covered 50177 128) := ⟨ofBlock (by decide +kernel)⟩
def b50305 : PLift (covered 50305 128) := ⟨ofBlock (by decide +kernel)⟩
def b50433 : PLift (covered 50433 128) := ⟨ofBlock (by decide +kernel)⟩
def b50561 : PLift (covered 50561 128) := ⟨ofBlock (by decide +kernel)⟩
def b50689 : PLift (covered 50689 128) := ⟨ofBlock (by decide +kernel)⟩
def b50817 : PLift (covered 50817 128) := ⟨ofBlock (by decide +kernel)⟩
def b50945 : PLift (covered 50945 128) := ⟨ofBlock (by decide +kernel)⟩
def b51073 : PLift (covered 51073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r44801 : PLift (covered 44801 6400) := ⟨(combine (combine (combine (combine (combine b44801.down (combine b44929.down b45057.down)) (combine b45185.down (combine b45313.down b45441.down))) (combine (combine b45569.down (combine b45697.down b45825.down)) (combine b45953.down (combine b46081.down b46209.down)))) (combine (combine (combine b46337.down (combine b46465.down b46593.down)) (combine b46721.down (combine b46849.down b46977.down))) (combine (combine b47105.down (combine b47233.down b47361.down)) (combine (combine b47489.down b47617.down) (combine b47745.down b47873.down))))) (combine (combine (combine (combine b48001.down (combine b48129.down b48257.down)) (combine b48385.down (combine b48513.down b48641.down))) (combine (combine b48769.down (combine b48897.down b49025.down)) (combine b49153.down (combine b49281.down b49409.down)))) (combine (combine (combine b49537.down (combine b49665.down b49793.down)) (combine b49921.down (combine b50049.down b50177.down))) (combine (combine b50305.down (combine b50433.down b50561.down)) (combine (combine b50689.down b50817.down) (combine b50945.down b51073.down))))))⟩

def b51201 : PLift (covered 51201 128) := ⟨ofBlock (by decide +kernel)⟩
def b51329 : PLift (covered 51329 128) := ⟨ofBlock (by decide +kernel)⟩
def b51457 : PLift (covered 51457 128) := ⟨ofBlock (by decide +kernel)⟩
def b51585 : PLift (covered 51585 128) := ⟨ofBlock (by decide +kernel)⟩
def b51713 : PLift (covered 51713 128) := ⟨ofBlock (by decide +kernel)⟩
def b51841 : PLift (covered 51841 128) := ⟨ofBlock (by decide +kernel)⟩
def b51969 : PLift (covered 51969 128) := ⟨ofBlock (by decide +kernel)⟩
def b52097 : PLift (covered 52097 128) := ⟨ofBlock (by decide +kernel)⟩
def b52225 : PLift (covered 52225 128) := ⟨ofBlock (by decide +kernel)⟩
def b52353 : PLift (covered 52353 128) := ⟨ofBlock (by decide +kernel)⟩
def b52481 : PLift (covered 52481 128) := ⟨ofBlock (by decide +kernel)⟩
def b52609 : PLift (covered 52609 128) := ⟨ofBlock (by decide +kernel)⟩
def b52737 : PLift (covered 52737 128) := ⟨ofBlock (by decide +kernel)⟩
def b52865 : PLift (covered 52865 128) := ⟨ofBlock (by decide +kernel)⟩
def b52993 : PLift (covered 52993 128) := ⟨ofBlock (by decide +kernel)⟩
def b53121 : PLift (covered 53121 128) := ⟨ofBlock (by decide +kernel)⟩
def b53249 : PLift (covered 53249 128) := ⟨ofBlock (by decide +kernel)⟩
def b53377 : PLift (covered 53377 128) := ⟨ofBlock (by decide +kernel)⟩
def b53505 : PLift (covered 53505 128) := ⟨ofBlock (by decide +kernel)⟩
def b53633 : PLift (covered 53633 128) := ⟨ofBlock (by decide +kernel)⟩
def b53761 : PLift (covered 53761 128) := ⟨ofBlock (by decide +kernel)⟩
def b53889 : PLift (covered 53889 128) := ⟨ofBlock (by decide +kernel)⟩
def b54017 : PLift (covered 54017 128) := ⟨ofBlock (by decide +kernel)⟩
def b54145 : PLift (covered 54145 128) := ⟨ofBlock (by decide +kernel)⟩
def b54273 : PLift (covered 54273 128) := ⟨ofBlock (by decide +kernel)⟩
def b54401 : PLift (covered 54401 128) := ⟨ofBlock (by decide +kernel)⟩
def b54529 : PLift (covered 54529 128) := ⟨ofBlock (by decide +kernel)⟩
def b54657 : PLift (covered 54657 128) := ⟨ofBlock (by decide +kernel)⟩
def b54785 : PLift (covered 54785 128) := ⟨ofBlock (by decide +kernel)⟩
def b54913 : PLift (covered 54913 128) := ⟨ofBlock (by decide +kernel)⟩
def b55041 : PLift (covered 55041 128) := ⟨ofBlock (by decide +kernel)⟩
def b55169 : PLift (covered 55169 128) := ⟨ofBlock (by decide +kernel)⟩
def b55297 : PLift (covered 55297 128) := ⟨ofBlock (by decide +kernel)⟩
def b55425 : PLift (covered 55425 128) := ⟨ofBlock (by decide +kernel)⟩
def b55553 : PLift (covered 55553 128) := ⟨ofBlock (by decide +kernel)⟩
def b55681 : PLift (covered 55681 128) := ⟨ofBlock (by decide +kernel)⟩
def b55809 : PLift (covered 55809 128) := ⟨ofBlock (by decide +kernel)⟩
def b55937 : PLift (covered 55937 128) := ⟨ofBlock (by decide +kernel)⟩
def b56065 : PLift (covered 56065 128) := ⟨ofBlock (by decide +kernel)⟩
def b56193 : PLift (covered 56193 128) := ⟨ofBlock (by decide +kernel)⟩
def b56321 : PLift (covered 56321 128) := ⟨ofBlock (by decide +kernel)⟩
def b56449 : PLift (covered 56449 128) := ⟨ofBlock (by decide +kernel)⟩
def b56577 : PLift (covered 56577 128) := ⟨ofBlock (by decide +kernel)⟩
def b56705 : PLift (covered 56705 128) := ⟨ofBlock (by decide +kernel)⟩
def b56833 : PLift (covered 56833 128) := ⟨ofBlock (by decide +kernel)⟩
def b56961 : PLift (covered 56961 128) := ⟨ofBlock (by decide +kernel)⟩
def b57089 : PLift (covered 57089 128) := ⟨ofBlock (by decide +kernel)⟩
def b57217 : PLift (covered 57217 128) := ⟨ofBlock (by decide +kernel)⟩
def b57345 : PLift (covered 57345 128) := ⟨ofBlock (by decide +kernel)⟩
def b57473 : PLift (covered 57473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r51201 : PLift (covered 51201 6400) := ⟨(combine (combine (combine (combine (combine b51201.down (combine b51329.down b51457.down)) (combine b51585.down (combine b51713.down b51841.down))) (combine (combine b51969.down (combine b52097.down b52225.down)) (combine b52353.down (combine b52481.down b52609.down)))) (combine (combine (combine b52737.down (combine b52865.down b52993.down)) (combine b53121.down (combine b53249.down b53377.down))) (combine (combine b53505.down (combine b53633.down b53761.down)) (combine (combine b53889.down b54017.down) (combine b54145.down b54273.down))))) (combine (combine (combine (combine b54401.down (combine b54529.down b54657.down)) (combine b54785.down (combine b54913.down b55041.down))) (combine (combine b55169.down (combine b55297.down b55425.down)) (combine b55553.down (combine b55681.down b55809.down)))) (combine (combine (combine b55937.down (combine b56065.down b56193.down)) (combine b56321.down (combine b56449.down b56577.down))) (combine (combine b56705.down (combine b56833.down b56961.down)) (combine (combine b57089.down b57217.down) (combine b57345.down b57473.down))))))⟩

def b57601 : PLift (covered 57601 128) := ⟨ofBlock (by decide +kernel)⟩
def b57729 : PLift (covered 57729 128) := ⟨ofBlock (by decide +kernel)⟩
def b57857 : PLift (covered 57857 128) := ⟨ofBlock (by decide +kernel)⟩
def b57985 : PLift (covered 57985 128) := ⟨ofBlock (by decide +kernel)⟩
def b58113 : PLift (covered 58113 128) := ⟨ofBlock (by decide +kernel)⟩
def b58241 : PLift (covered 58241 128) := ⟨ofBlock (by decide +kernel)⟩
def b58369 : PLift (covered 58369 128) := ⟨ofBlock (by decide +kernel)⟩
def b58497 : PLift (covered 58497 128) := ⟨ofBlock (by decide +kernel)⟩
def b58625 : PLift (covered 58625 128) := ⟨ofBlock (by decide +kernel)⟩
def b58753 : PLift (covered 58753 128) := ⟨ofBlock (by decide +kernel)⟩
def b58881 : PLift (covered 58881 128) := ⟨ofBlock (by decide +kernel)⟩
def b59009 : PLift (covered 59009 128) := ⟨ofBlock (by decide +kernel)⟩
def b59137 : PLift (covered 59137 128) := ⟨ofBlock (by decide +kernel)⟩
def b59265 : PLift (covered 59265 128) := ⟨ofBlock (by decide +kernel)⟩
def b59393 : PLift (covered 59393 128) := ⟨ofBlock (by decide +kernel)⟩
def b59521 : PLift (covered 59521 128) := ⟨ofBlock (by decide +kernel)⟩
def b59649 : PLift (covered 59649 128) := ⟨ofBlock (by decide +kernel)⟩
def b59777 : PLift (covered 59777 128) := ⟨ofBlock (by decide +kernel)⟩
def b59905 : PLift (covered 59905 128) := ⟨ofBlock (by decide +kernel)⟩
def b60033 : PLift (covered 60033 128) := ⟨ofBlock (by decide +kernel)⟩
def b60161 : PLift (covered 60161 128) := ⟨ofBlock (by decide +kernel)⟩
def b60289 : PLift (covered 60289 128) := ⟨ofBlock (by decide +kernel)⟩
def b60417 : PLift (covered 60417 128) := ⟨ofBlock (by decide +kernel)⟩
def b60545 : PLift (covered 60545 128) := ⟨ofBlock (by decide +kernel)⟩
def b60673 : PLift (covered 60673 128) := ⟨ofBlock (by decide +kernel)⟩
def b60801 : PLift (covered 60801 128) := ⟨ofBlock (by decide +kernel)⟩
def b60929 : PLift (covered 60929 128) := ⟨ofBlock (by decide +kernel)⟩
def b61057 : PLift (covered 61057 128) := ⟨ofBlock (by decide +kernel)⟩
def b61185 : PLift (covered 61185 128) := ⟨ofBlock (by decide +kernel)⟩
def b61313 : PLift (covered 61313 128) := ⟨ofBlock (by decide +kernel)⟩
def b61441 : PLift (covered 61441 128) := ⟨ofBlock (by decide +kernel)⟩
def b61569 : PLift (covered 61569 128) := ⟨ofBlock (by decide +kernel)⟩
def b61697 : PLift (covered 61697 128) := ⟨ofBlock (by decide +kernel)⟩
def b61825 : PLift (covered 61825 128) := ⟨ofBlock (by decide +kernel)⟩
def b61953 : PLift (covered 61953 128) := ⟨ofBlock (by decide +kernel)⟩
def b62081 : PLift (covered 62081 128) := ⟨ofBlock (by decide +kernel)⟩
def b62209 : PLift (covered 62209 128) := ⟨ofBlock (by decide +kernel)⟩
def b62337 : PLift (covered 62337 128) := ⟨ofBlock (by decide +kernel)⟩
def b62465 : PLift (covered 62465 128) := ⟨ofBlock (by decide +kernel)⟩
def b62593 : PLift (covered 62593 128) := ⟨ofBlock (by decide +kernel)⟩
def b62721 : PLift (covered 62721 128) := ⟨ofBlock (by decide +kernel)⟩
def b62849 : PLift (covered 62849 128) := ⟨ofBlock (by decide +kernel)⟩
def b62977 : PLift (covered 62977 128) := ⟨ofBlock (by decide +kernel)⟩
def b63105 : PLift (covered 63105 128) := ⟨ofBlock (by decide +kernel)⟩
def b63233 : PLift (covered 63233 128) := ⟨ofBlock (by decide +kernel)⟩
def b63361 : PLift (covered 63361 128) := ⟨ofBlock (by decide +kernel)⟩
def b63489 : PLift (covered 63489 128) := ⟨ofBlock (by decide +kernel)⟩
def b63617 : PLift (covered 63617 128) := ⟨ofBlock (by decide +kernel)⟩
def b63745 : PLift (covered 63745 128) := ⟨ofBlock (by decide +kernel)⟩
def b63873 : PLift (covered 63873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r57601 : PLift (covered 57601 6400) := ⟨(combine (combine (combine (combine (combine b57601.down (combine b57729.down b57857.down)) (combine b57985.down (combine b58113.down b58241.down))) (combine (combine b58369.down (combine b58497.down b58625.down)) (combine b58753.down (combine b58881.down b59009.down)))) (combine (combine (combine b59137.down (combine b59265.down b59393.down)) (combine b59521.down (combine b59649.down b59777.down))) (combine (combine b59905.down (combine b60033.down b60161.down)) (combine (combine b60289.down b60417.down) (combine b60545.down b60673.down))))) (combine (combine (combine (combine b60801.down (combine b60929.down b61057.down)) (combine b61185.down (combine b61313.down b61441.down))) (combine (combine b61569.down (combine b61697.down b61825.down)) (combine b61953.down (combine b62081.down b62209.down)))) (combine (combine (combine b62337.down (combine b62465.down b62593.down)) (combine b62721.down (combine b62849.down b62977.down))) (combine (combine b63105.down (combine b63233.down b63361.down)) (combine (combine b63489.down b63617.down) (combine b63745.down b63873.down))))))⟩

def b64001 : PLift (covered 64001 128) := ⟨ofBlock (by decide +kernel)⟩
def b64129 : PLift (covered 64129 128) := ⟨ofBlock (by decide +kernel)⟩
def b64257 : PLift (covered 64257 128) := ⟨ofBlock (by decide +kernel)⟩
def b64385 : PLift (covered 64385 128) := ⟨ofBlock (by decide +kernel)⟩
def b64513 : PLift (covered 64513 128) := ⟨ofBlock (by decide +kernel)⟩
def b64641 : PLift (covered 64641 128) := ⟨ofBlock (by decide +kernel)⟩
def b64769 : PLift (covered 64769 128) := ⟨ofBlock (by decide +kernel)⟩
def b64897 : PLift (covered 64897 128) := ⟨ofBlock (by decide +kernel)⟩
def b65025 : PLift (covered 65025 128) := ⟨ofBlock (by decide +kernel)⟩
def b65153 : PLift (covered 65153 128) := ⟨ofBlock (by decide +kernel)⟩
def b65281 : PLift (covered 65281 128) := ⟨ofBlock (by decide +kernel)⟩
def b65409 : PLift (covered 65409 128) := ⟨ofBlock (by decide +kernel)⟩
def b65537 : PLift (covered 65537 128) := ⟨ofBlock (by decide +kernel)⟩
def b65665 : PLift (covered 65665 128) := ⟨ofBlock (by decide +kernel)⟩
def b65793 : PLift (covered 65793 128) := ⟨ofBlock (by decide +kernel)⟩
def b65921 : PLift (covered 65921 128) := ⟨ofBlock (by decide +kernel)⟩
def b66049 : PLift (covered 66049 128) := ⟨ofBlock (by decide +kernel)⟩
def b66177 : PLift (covered 66177 128) := ⟨ofBlock (by decide +kernel)⟩
def b66305 : PLift (covered 66305 128) := ⟨ofBlock (by decide +kernel)⟩
def b66433 : PLift (covered 66433 128) := ⟨ofBlock (by decide +kernel)⟩
def b66561 : PLift (covered 66561 128) := ⟨ofBlock (by decide +kernel)⟩
def b66689 : PLift (covered 66689 128) := ⟨ofBlock (by decide +kernel)⟩
def b66817 : PLift (covered 66817 128) := ⟨ofBlock (by decide +kernel)⟩
def b66945 : PLift (covered 66945 128) := ⟨ofBlock (by decide +kernel)⟩
def b67073 : PLift (covered 67073 128) := ⟨ofBlock (by decide +kernel)⟩
def b67201 : PLift (covered 67201 128) := ⟨ofBlock (by decide +kernel)⟩
def b67329 : PLift (covered 67329 128) := ⟨ofBlock (by decide +kernel)⟩
def b67457 : PLift (covered 67457 128) := ⟨ofBlock (by decide +kernel)⟩
def b67585 : PLift (covered 67585 128) := ⟨ofBlock (by decide +kernel)⟩
def b67713 : PLift (covered 67713 128) := ⟨ofBlock (by decide +kernel)⟩
def b67841 : PLift (covered 67841 128) := ⟨ofBlock (by decide +kernel)⟩
def b67969 : PLift (covered 67969 128) := ⟨ofBlock (by decide +kernel)⟩
def b68097 : PLift (covered 68097 128) := ⟨ofBlock (by decide +kernel)⟩
def b68225 : PLift (covered 68225 128) := ⟨ofBlock (by decide +kernel)⟩
def b68353 : PLift (covered 68353 128) := ⟨ofBlock (by decide +kernel)⟩
def b68481 : PLift (covered 68481 128) := ⟨ofBlock (by decide +kernel)⟩
def b68609 : PLift (covered 68609 128) := ⟨ofBlock (by decide +kernel)⟩
def b68737 : PLift (covered 68737 128) := ⟨ofBlock (by decide +kernel)⟩
def b68865 : PLift (covered 68865 128) := ⟨ofBlock (by decide +kernel)⟩
def b68993 : PLift (covered 68993 128) := ⟨ofBlock (by decide +kernel)⟩
def b69121 : PLift (covered 69121 128) := ⟨ofBlock (by decide +kernel)⟩
def b69249 : PLift (covered 69249 128) := ⟨ofBlock (by decide +kernel)⟩
def b69377 : PLift (covered 69377 128) := ⟨ofBlock (by decide +kernel)⟩
def b69505 : PLift (covered 69505 128) := ⟨ofBlock (by decide +kernel)⟩
def b69633 : PLift (covered 69633 128) := ⟨ofBlock (by decide +kernel)⟩
def b69761 : PLift (covered 69761 128) := ⟨ofBlock (by decide +kernel)⟩
def b69889 : PLift (covered 69889 128) := ⟨ofBlock (by decide +kernel)⟩
def b70017 : PLift (covered 70017 128) := ⟨ofBlock (by decide +kernel)⟩
def b70145 : PLift (covered 70145 128) := ⟨ofBlock (by decide +kernel)⟩
def b70273 : PLift (covered 70273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r64001 : PLift (covered 64001 6400) := ⟨(combine (combine (combine (combine (combine b64001.down (combine b64129.down b64257.down)) (combine b64385.down (combine b64513.down b64641.down))) (combine (combine b64769.down (combine b64897.down b65025.down)) (combine b65153.down (combine b65281.down b65409.down)))) (combine (combine (combine b65537.down (combine b65665.down b65793.down)) (combine b65921.down (combine b66049.down b66177.down))) (combine (combine b66305.down (combine b66433.down b66561.down)) (combine (combine b66689.down b66817.down) (combine b66945.down b67073.down))))) (combine (combine (combine (combine b67201.down (combine b67329.down b67457.down)) (combine b67585.down (combine b67713.down b67841.down))) (combine (combine b67969.down (combine b68097.down b68225.down)) (combine b68353.down (combine b68481.down b68609.down)))) (combine (combine (combine b68737.down (combine b68865.down b68993.down)) (combine b69121.down (combine b69249.down b69377.down))) (combine (combine b69505.down (combine b69633.down b69761.down)) (combine (combine b69889.down b70017.down) (combine b70145.down b70273.down))))))⟩

def b70401 : PLift (covered 70401 128) := ⟨ofBlock (by decide +kernel)⟩
def b70529 : PLift (covered 70529 128) := ⟨ofBlock (by decide +kernel)⟩
def b70657 : PLift (covered 70657 128) := ⟨ofBlock (by decide +kernel)⟩
def b70785 : PLift (covered 70785 128) := ⟨ofBlock (by decide +kernel)⟩
def b70913 : PLift (covered 70913 128) := ⟨ofBlock (by decide +kernel)⟩
def b71041 : PLift (covered 71041 128) := ⟨ofBlock (by decide +kernel)⟩
def b71169 : PLift (covered 71169 128) := ⟨ofBlock (by decide +kernel)⟩
def b71297 : PLift (covered 71297 128) := ⟨ofBlock (by decide +kernel)⟩
def b71425 : PLift (covered 71425 128) := ⟨ofBlock (by decide +kernel)⟩
def b71553 : PLift (covered 71553 128) := ⟨ofBlock (by decide +kernel)⟩
def b71681 : PLift (covered 71681 128) := ⟨ofBlock (by decide +kernel)⟩
def b71809 : PLift (covered 71809 128) := ⟨ofBlock (by decide +kernel)⟩
def b71937 : PLift (covered 71937 128) := ⟨ofBlock (by decide +kernel)⟩
def b72065 : PLift (covered 72065 128) := ⟨ofBlock (by decide +kernel)⟩
def b72193 : PLift (covered 72193 128) := ⟨ofBlock (by decide +kernel)⟩
def b72321 : PLift (covered 72321 128) := ⟨ofBlock (by decide +kernel)⟩
def b72449 : PLift (covered 72449 128) := ⟨ofBlock (by decide +kernel)⟩
def b72577 : PLift (covered 72577 128) := ⟨ofBlock (by decide +kernel)⟩
def b72705 : PLift (covered 72705 128) := ⟨ofBlock (by decide +kernel)⟩
def b72833 : PLift (covered 72833 128) := ⟨ofBlock (by decide +kernel)⟩
def b72961 : PLift (covered 72961 128) := ⟨ofBlock (by decide +kernel)⟩
def b73089 : PLift (covered 73089 128) := ⟨ofBlock (by decide +kernel)⟩
def b73217 : PLift (covered 73217 128) := ⟨ofBlock (by decide +kernel)⟩
def b73345 : PLift (covered 73345 128) := ⟨ofBlock (by decide +kernel)⟩
def b73473 : PLift (covered 73473 128) := ⟨ofBlock (by decide +kernel)⟩
def b73601 : PLift (covered 73601 128) := ⟨ofBlock (by decide +kernel)⟩
def b73729 : PLift (covered 73729 128) := ⟨ofBlock (by decide +kernel)⟩
def b73857 : PLift (covered 73857 128) := ⟨ofBlock (by decide +kernel)⟩
def b73985 : PLift (covered 73985 128) := ⟨ofBlock (by decide +kernel)⟩
def b74113 : PLift (covered 74113 128) := ⟨ofBlock (by decide +kernel)⟩
def b74241 : PLift (covered 74241 128) := ⟨ofBlock (by decide +kernel)⟩
def b74369 : PLift (covered 74369 128) := ⟨ofBlock (by decide +kernel)⟩
def b74497 : PLift (covered 74497 128) := ⟨ofBlock (by decide +kernel)⟩
def b74625 : PLift (covered 74625 128) := ⟨ofBlock (by decide +kernel)⟩
def b74753 : PLift (covered 74753 128) := ⟨ofBlock (by decide +kernel)⟩
def b74881 : PLift (covered 74881 128) := ⟨ofBlock (by decide +kernel)⟩
def b75009 : PLift (covered 75009 128) := ⟨ofBlock (by decide +kernel)⟩
def b75137 : PLift (covered 75137 128) := ⟨ofBlock (by decide +kernel)⟩
def b75265 : PLift (covered 75265 128) := ⟨ofBlock (by decide +kernel)⟩
def b75393 : PLift (covered 75393 128) := ⟨ofBlock (by decide +kernel)⟩
def b75521 : PLift (covered 75521 128) := ⟨ofBlock (by decide +kernel)⟩
def b75649 : PLift (covered 75649 128) := ⟨ofBlock (by decide +kernel)⟩
def b75777 : PLift (covered 75777 128) := ⟨ofBlock (by decide +kernel)⟩
def b75905 : PLift (covered 75905 128) := ⟨ofBlock (by decide +kernel)⟩
def b76033 : PLift (covered 76033 128) := ⟨ofBlock (by decide +kernel)⟩
def b76161 : PLift (covered 76161 128) := ⟨ofBlock (by decide +kernel)⟩
def b76289 : PLift (covered 76289 128) := ⟨ofBlock (by decide +kernel)⟩
def b76417 : PLift (covered 76417 128) := ⟨ofBlock (by decide +kernel)⟩
def b76545 : PLift (covered 76545 128) := ⟨ofBlock (by decide +kernel)⟩
def b76673 : PLift (covered 76673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r70401 : PLift (covered 70401 6400) := ⟨(combine (combine (combine (combine (combine b70401.down (combine b70529.down b70657.down)) (combine b70785.down (combine b70913.down b71041.down))) (combine (combine b71169.down (combine b71297.down b71425.down)) (combine b71553.down (combine b71681.down b71809.down)))) (combine (combine (combine b71937.down (combine b72065.down b72193.down)) (combine b72321.down (combine b72449.down b72577.down))) (combine (combine b72705.down (combine b72833.down b72961.down)) (combine (combine b73089.down b73217.down) (combine b73345.down b73473.down))))) (combine (combine (combine (combine b73601.down (combine b73729.down b73857.down)) (combine b73985.down (combine b74113.down b74241.down))) (combine (combine b74369.down (combine b74497.down b74625.down)) (combine b74753.down (combine b74881.down b75009.down)))) (combine (combine (combine b75137.down (combine b75265.down b75393.down)) (combine b75521.down (combine b75649.down b75777.down))) (combine (combine b75905.down (combine b76033.down b76161.down)) (combine (combine b76289.down b76417.down) (combine b76545.down b76673.down))))))⟩

def b76801 : PLift (covered 76801 128) := ⟨ofBlock (by decide +kernel)⟩
def b76929 : PLift (covered 76929 128) := ⟨ofBlock (by decide +kernel)⟩
def b77057 : PLift (covered 77057 128) := ⟨ofBlock (by decide +kernel)⟩
def b77185 : PLift (covered 77185 128) := ⟨ofBlock (by decide +kernel)⟩
def b77313 : PLift (covered 77313 128) := ⟨ofBlock (by decide +kernel)⟩
def b77441 : PLift (covered 77441 128) := ⟨ofBlock (by decide +kernel)⟩
def b77569 : PLift (covered 77569 128) := ⟨ofBlock (by decide +kernel)⟩
def b77697 : PLift (covered 77697 128) := ⟨ofBlock (by decide +kernel)⟩
def b77825 : PLift (covered 77825 128) := ⟨ofBlock (by decide +kernel)⟩
def b77953 : PLift (covered 77953 128) := ⟨ofBlock (by decide +kernel)⟩
def b78081 : PLift (covered 78081 128) := ⟨ofBlock (by decide +kernel)⟩
def b78209 : PLift (covered 78209 128) := ⟨ofBlock (by decide +kernel)⟩
def b78337 : PLift (covered 78337 128) := ⟨ofBlock (by decide +kernel)⟩
def b78465 : PLift (covered 78465 128) := ⟨ofBlock (by decide +kernel)⟩
def b78593 : PLift (covered 78593 128) := ⟨ofBlock (by decide +kernel)⟩
def b78721 : PLift (covered 78721 128) := ⟨ofBlock (by decide +kernel)⟩
def b78849 : PLift (covered 78849 128) := ⟨ofBlock (by decide +kernel)⟩
def b78977 : PLift (covered 78977 128) := ⟨ofBlock (by decide +kernel)⟩
def b79105 : PLift (covered 79105 128) := ⟨ofBlock (by decide +kernel)⟩
def b79233 : PLift (covered 79233 128) := ⟨ofBlock (by decide +kernel)⟩
def b79361 : PLift (covered 79361 128) := ⟨ofBlock (by decide +kernel)⟩
def b79489 : PLift (covered 79489 128) := ⟨ofBlock (by decide +kernel)⟩
def b79617 : PLift (covered 79617 128) := ⟨ofBlock (by decide +kernel)⟩
def b79745 : PLift (covered 79745 128) := ⟨ofBlock (by decide +kernel)⟩
def b79873 : PLift (covered 79873 128) := ⟨ofBlock (by decide +kernel)⟩
def b80001 : PLift (covered 80001 128) := ⟨ofBlock (by decide +kernel)⟩
def b80129 : PLift (covered 80129 128) := ⟨ofBlock (by decide +kernel)⟩
def b80257 : PLift (covered 80257 128) := ⟨ofBlock (by decide +kernel)⟩
def b80385 : PLift (covered 80385 128) := ⟨ofBlock (by decide +kernel)⟩
def b80513 : PLift (covered 80513 128) := ⟨ofBlock (by decide +kernel)⟩
def b80641 : PLift (covered 80641 128) := ⟨ofBlock (by decide +kernel)⟩
def b80769 : PLift (covered 80769 128) := ⟨ofBlock (by decide +kernel)⟩
def b80897 : PLift (covered 80897 128) := ⟨ofBlock (by decide +kernel)⟩
def b81025 : PLift (covered 81025 128) := ⟨ofBlock (by decide +kernel)⟩
def b81153 : PLift (covered 81153 128) := ⟨ofBlock (by decide +kernel)⟩
def b81281 : PLift (covered 81281 128) := ⟨ofBlock (by decide +kernel)⟩
def b81409 : PLift (covered 81409 128) := ⟨ofBlock (by decide +kernel)⟩
def b81537 : PLift (covered 81537 128) := ⟨ofBlock (by decide +kernel)⟩
def b81665 : PLift (covered 81665 128) := ⟨ofBlock (by decide +kernel)⟩
def b81793 : PLift (covered 81793 128) := ⟨ofBlock (by decide +kernel)⟩
def b81921 : PLift (covered 81921 128) := ⟨ofBlock (by decide +kernel)⟩
def b82049 : PLift (covered 82049 128) := ⟨ofBlock (by decide +kernel)⟩
def b82177 : PLift (covered 82177 128) := ⟨ofBlock (by decide +kernel)⟩
def b82305 : PLift (covered 82305 128) := ⟨ofBlock (by decide +kernel)⟩
def b82433 : PLift (covered 82433 128) := ⟨ofBlock (by decide +kernel)⟩
def b82561 : PLift (covered 82561 128) := ⟨ofBlock (by decide +kernel)⟩
def b82689 : PLift (covered 82689 128) := ⟨ofBlock (by decide +kernel)⟩
def b82817 : PLift (covered 82817 128) := ⟨ofBlock (by decide +kernel)⟩
def b82945 : PLift (covered 82945 128) := ⟨ofBlock (by decide +kernel)⟩
def b83073 : PLift (covered 83073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r76801 : PLift (covered 76801 6400) := ⟨(combine (combine (combine (combine (combine b76801.down (combine b76929.down b77057.down)) (combine b77185.down (combine b77313.down b77441.down))) (combine (combine b77569.down (combine b77697.down b77825.down)) (combine b77953.down (combine b78081.down b78209.down)))) (combine (combine (combine b78337.down (combine b78465.down b78593.down)) (combine b78721.down (combine b78849.down b78977.down))) (combine (combine b79105.down (combine b79233.down b79361.down)) (combine (combine b79489.down b79617.down) (combine b79745.down b79873.down))))) (combine (combine (combine (combine b80001.down (combine b80129.down b80257.down)) (combine b80385.down (combine b80513.down b80641.down))) (combine (combine b80769.down (combine b80897.down b81025.down)) (combine b81153.down (combine b81281.down b81409.down)))) (combine (combine (combine b81537.down (combine b81665.down b81793.down)) (combine b81921.down (combine b82049.down b82177.down))) (combine (combine b82305.down (combine b82433.down b82561.down)) (combine (combine b82689.down b82817.down) (combine b82945.down b83073.down))))))⟩

def b83201 : PLift (covered 83201 128) := ⟨ofBlock (by decide +kernel)⟩
def b83329 : PLift (covered 83329 128) := ⟨ofBlock (by decide +kernel)⟩
def b83457 : PLift (covered 83457 128) := ⟨ofBlock (by decide +kernel)⟩
def b83585 : PLift (covered 83585 128) := ⟨ofBlock (by decide +kernel)⟩
def b83713 : PLift (covered 83713 128) := ⟨ofBlock (by decide +kernel)⟩
def b83841 : PLift (covered 83841 128) := ⟨ofBlock (by decide +kernel)⟩
def b83969 : PLift (covered 83969 128) := ⟨ofBlock (by decide +kernel)⟩
def b84097 : PLift (covered 84097 128) := ⟨ofBlock (by decide +kernel)⟩
def b84225 : PLift (covered 84225 128) := ⟨ofBlock (by decide +kernel)⟩
def b84353 : PLift (covered 84353 128) := ⟨ofBlock (by decide +kernel)⟩
def b84481 : PLift (covered 84481 128) := ⟨ofBlock (by decide +kernel)⟩
def b84609 : PLift (covered 84609 128) := ⟨ofBlock (by decide +kernel)⟩
def b84737 : PLift (covered 84737 128) := ⟨ofBlock (by decide +kernel)⟩
def b84865 : PLift (covered 84865 128) := ⟨ofBlock (by decide +kernel)⟩
def b84993 : PLift (covered 84993 128) := ⟨ofBlock (by decide +kernel)⟩
def b85121 : PLift (covered 85121 128) := ⟨ofBlock (by decide +kernel)⟩
def b85249 : PLift (covered 85249 128) := ⟨ofBlock (by decide +kernel)⟩
def b85377 : PLift (covered 85377 128) := ⟨ofBlock (by decide +kernel)⟩
def b85505 : PLift (covered 85505 128) := ⟨ofBlock (by decide +kernel)⟩
def b85633 : PLift (covered 85633 128) := ⟨ofBlock (by decide +kernel)⟩
def b85761 : PLift (covered 85761 128) := ⟨ofBlock (by decide +kernel)⟩
def b85889 : PLift (covered 85889 128) := ⟨ofBlock (by decide +kernel)⟩
def b86017 : PLift (covered 86017 128) := ⟨ofBlock (by decide +kernel)⟩
def b86145 : PLift (covered 86145 128) := ⟨ofBlock (by decide +kernel)⟩
def b86273 : PLift (covered 86273 128) := ⟨ofBlock (by decide +kernel)⟩
def b86401 : PLift (covered 86401 128) := ⟨ofBlock (by decide +kernel)⟩
def b86529 : PLift (covered 86529 128) := ⟨ofBlock (by decide +kernel)⟩
def b86657 : PLift (covered 86657 128) := ⟨ofBlock (by decide +kernel)⟩
def b86785 : PLift (covered 86785 128) := ⟨ofBlock (by decide +kernel)⟩
def b86913 : PLift (covered 86913 128) := ⟨ofBlock (by decide +kernel)⟩
def b87041 : PLift (covered 87041 128) := ⟨ofBlock (by decide +kernel)⟩
def b87169 : PLift (covered 87169 128) := ⟨ofBlock (by decide +kernel)⟩
def b87297 : PLift (covered 87297 128) := ⟨ofBlock (by decide +kernel)⟩
def b87425 : PLift (covered 87425 128) := ⟨ofBlock (by decide +kernel)⟩
def b87553 : PLift (covered 87553 128) := ⟨ofBlock (by decide +kernel)⟩
def b87681 : PLift (covered 87681 128) := ⟨ofBlock (by decide +kernel)⟩
def b87809 : PLift (covered 87809 128) := ⟨ofBlock (by decide +kernel)⟩
def b87937 : PLift (covered 87937 128) := ⟨ofBlock (by decide +kernel)⟩
def b88065 : PLift (covered 88065 128) := ⟨ofBlock (by decide +kernel)⟩
def b88193 : PLift (covered 88193 128) := ⟨ofBlock (by decide +kernel)⟩
def b88321 : PLift (covered 88321 128) := ⟨ofBlock (by decide +kernel)⟩
def b88449 : PLift (covered 88449 128) := ⟨ofBlock (by decide +kernel)⟩
def b88577 : PLift (covered 88577 128) := ⟨ofBlock (by decide +kernel)⟩
def b88705 : PLift (covered 88705 128) := ⟨ofBlock (by decide +kernel)⟩
def b88833 : PLift (covered 88833 128) := ⟨ofBlock (by decide +kernel)⟩
def b88961 : PLift (covered 88961 128) := ⟨ofBlock (by decide +kernel)⟩
def b89089 : PLift (covered 89089 128) := ⟨ofBlock (by decide +kernel)⟩
def b89217 : PLift (covered 89217 128) := ⟨ofBlock (by decide +kernel)⟩
def b89345 : PLift (covered 89345 128) := ⟨ofBlock (by decide +kernel)⟩
def b89473 : PLift (covered 89473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r83201 : PLift (covered 83201 6400) := ⟨(combine (combine (combine (combine (combine b83201.down (combine b83329.down b83457.down)) (combine b83585.down (combine b83713.down b83841.down))) (combine (combine b83969.down (combine b84097.down b84225.down)) (combine b84353.down (combine b84481.down b84609.down)))) (combine (combine (combine b84737.down (combine b84865.down b84993.down)) (combine b85121.down (combine b85249.down b85377.down))) (combine (combine b85505.down (combine b85633.down b85761.down)) (combine (combine b85889.down b86017.down) (combine b86145.down b86273.down))))) (combine (combine (combine (combine b86401.down (combine b86529.down b86657.down)) (combine b86785.down (combine b86913.down b87041.down))) (combine (combine b87169.down (combine b87297.down b87425.down)) (combine b87553.down (combine b87681.down b87809.down)))) (combine (combine (combine b87937.down (combine b88065.down b88193.down)) (combine b88321.down (combine b88449.down b88577.down))) (combine (combine b88705.down (combine b88833.down b88961.down)) (combine (combine b89089.down b89217.down) (combine b89345.down b89473.down))))))⟩

def b89601 : PLift (covered 89601 128) := ⟨ofBlock (by decide +kernel)⟩
def b89729 : PLift (covered 89729 128) := ⟨ofBlock (by decide +kernel)⟩
def b89857 : PLift (covered 89857 128) := ⟨ofBlock (by decide +kernel)⟩
def b89985 : PLift (covered 89985 128) := ⟨ofBlock (by decide +kernel)⟩
def b90113 : PLift (covered 90113 128) := ⟨ofBlock (by decide +kernel)⟩
def b90241 : PLift (covered 90241 128) := ⟨ofBlock (by decide +kernel)⟩
def b90369 : PLift (covered 90369 128) := ⟨ofBlock (by decide +kernel)⟩
def b90497 : PLift (covered 90497 128) := ⟨ofBlock (by decide +kernel)⟩
def b90625 : PLift (covered 90625 128) := ⟨ofBlock (by decide +kernel)⟩
def b90753 : PLift (covered 90753 128) := ⟨ofBlock (by decide +kernel)⟩
def b90881 : PLift (covered 90881 128) := ⟨ofBlock (by decide +kernel)⟩
def b91009 : PLift (covered 91009 128) := ⟨ofBlock (by decide +kernel)⟩
def b91137 : PLift (covered 91137 128) := ⟨ofBlock (by decide +kernel)⟩
def b91265 : PLift (covered 91265 128) := ⟨ofBlock (by decide +kernel)⟩
def b91393 : PLift (covered 91393 128) := ⟨ofBlock (by decide +kernel)⟩
def b91521 : PLift (covered 91521 128) := ⟨ofBlock (by decide +kernel)⟩
def b91649 : PLift (covered 91649 128) := ⟨ofBlock (by decide +kernel)⟩
def b91777 : PLift (covered 91777 128) := ⟨ofBlock (by decide +kernel)⟩
def b91905 : PLift (covered 91905 128) := ⟨ofBlock (by decide +kernel)⟩
def b92033 : PLift (covered 92033 128) := ⟨ofBlock (by decide +kernel)⟩
def b92161 : PLift (covered 92161 128) := ⟨ofBlock (by decide +kernel)⟩
def b92289 : PLift (covered 92289 128) := ⟨ofBlock (by decide +kernel)⟩
def b92417 : PLift (covered 92417 128) := ⟨ofBlock (by decide +kernel)⟩
def b92545 : PLift (covered 92545 128) := ⟨ofBlock (by decide +kernel)⟩
def b92673 : PLift (covered 92673 128) := ⟨ofBlock (by decide +kernel)⟩
def b92801 : PLift (covered 92801 128) := ⟨ofBlock (by decide +kernel)⟩
def b92929 : PLift (covered 92929 128) := ⟨ofBlock (by decide +kernel)⟩
def b93057 : PLift (covered 93057 128) := ⟨ofBlock (by decide +kernel)⟩
def b93185 : PLift (covered 93185 128) := ⟨ofBlock (by decide +kernel)⟩
def b93313 : PLift (covered 93313 128) := ⟨ofBlock (by decide +kernel)⟩
def b93441 : PLift (covered 93441 128) := ⟨ofBlock (by decide +kernel)⟩
def b93569 : PLift (covered 93569 128) := ⟨ofBlock (by decide +kernel)⟩
def b93697 : PLift (covered 93697 128) := ⟨ofBlock (by decide +kernel)⟩
def b93825 : PLift (covered 93825 128) := ⟨ofBlock (by decide +kernel)⟩
def b93953 : PLift (covered 93953 128) := ⟨ofBlock (by decide +kernel)⟩
def b94081 : PLift (covered 94081 128) := ⟨ofBlock (by decide +kernel)⟩
def b94209 : PLift (covered 94209 128) := ⟨ofBlock (by decide +kernel)⟩
def b94337 : PLift (covered 94337 128) := ⟨ofBlock (by decide +kernel)⟩
def b94465 : PLift (covered 94465 128) := ⟨ofBlock (by decide +kernel)⟩
def b94593 : PLift (covered 94593 128) := ⟨ofBlock (by decide +kernel)⟩
def b94721 : PLift (covered 94721 128) := ⟨ofBlock (by decide +kernel)⟩
def b94849 : PLift (covered 94849 128) := ⟨ofBlock (by decide +kernel)⟩
def b94977 : PLift (covered 94977 128) := ⟨ofBlock (by decide +kernel)⟩
def b95105 : PLift (covered 95105 128) := ⟨ofBlock (by decide +kernel)⟩
def b95233 : PLift (covered 95233 128) := ⟨ofBlock (by decide +kernel)⟩
def b95361 : PLift (covered 95361 128) := ⟨ofBlock (by decide +kernel)⟩
def b95489 : PLift (covered 95489 128) := ⟨ofBlock (by decide +kernel)⟩
def b95617 : PLift (covered 95617 128) := ⟨ofBlock (by decide +kernel)⟩
def b95745 : PLift (covered 95745 128) := ⟨ofBlock (by decide +kernel)⟩
def b95873 : PLift (covered 95873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r89601 : PLift (covered 89601 6400) := ⟨(combine (combine (combine (combine (combine b89601.down (combine b89729.down b89857.down)) (combine b89985.down (combine b90113.down b90241.down))) (combine (combine b90369.down (combine b90497.down b90625.down)) (combine b90753.down (combine b90881.down b91009.down)))) (combine (combine (combine b91137.down (combine b91265.down b91393.down)) (combine b91521.down (combine b91649.down b91777.down))) (combine (combine b91905.down (combine b92033.down b92161.down)) (combine (combine b92289.down b92417.down) (combine b92545.down b92673.down))))) (combine (combine (combine (combine b92801.down (combine b92929.down b93057.down)) (combine b93185.down (combine b93313.down b93441.down))) (combine (combine b93569.down (combine b93697.down b93825.down)) (combine b93953.down (combine b94081.down b94209.down)))) (combine (combine (combine b94337.down (combine b94465.down b94593.down)) (combine b94721.down (combine b94849.down b94977.down))) (combine (combine b95105.down (combine b95233.down b95361.down)) (combine (combine b95489.down b95617.down) (combine b95745.down b95873.down))))))⟩

def b96001 : PLift (covered 96001 128) := ⟨ofBlock (by decide +kernel)⟩
def b96129 : PLift (covered 96129 128) := ⟨ofBlock (by decide +kernel)⟩
def b96257 : PLift (covered 96257 128) := ⟨ofBlock (by decide +kernel)⟩
def b96385 : PLift (covered 96385 128) := ⟨ofBlock (by decide +kernel)⟩
def b96513 : PLift (covered 96513 128) := ⟨ofBlock (by decide +kernel)⟩
def b96641 : PLift (covered 96641 128) := ⟨ofBlock (by decide +kernel)⟩
def b96769 : PLift (covered 96769 128) := ⟨ofBlock (by decide +kernel)⟩
def b96897 : PLift (covered 96897 128) := ⟨ofBlock (by decide +kernel)⟩
def b97025 : PLift (covered 97025 128) := ⟨ofBlock (by decide +kernel)⟩
def b97153 : PLift (covered 97153 128) := ⟨ofBlock (by decide +kernel)⟩
def b97281 : PLift (covered 97281 128) := ⟨ofBlock (by decide +kernel)⟩
def b97409 : PLift (covered 97409 128) := ⟨ofBlock (by decide +kernel)⟩
def b97537 : PLift (covered 97537 128) := ⟨ofBlock (by decide +kernel)⟩
def b97665 : PLift (covered 97665 128) := ⟨ofBlock (by decide +kernel)⟩
def b97793 : PLift (covered 97793 128) := ⟨ofBlock (by decide +kernel)⟩
def b97921 : PLift (covered 97921 128) := ⟨ofBlock (by decide +kernel)⟩
def b98049 : PLift (covered 98049 128) := ⟨ofBlock (by decide +kernel)⟩
def b98177 : PLift (covered 98177 128) := ⟨ofBlock (by decide +kernel)⟩
def b98305 : PLift (covered 98305 128) := ⟨ofBlock (by decide +kernel)⟩
def b98433 : PLift (covered 98433 128) := ⟨ofBlock (by decide +kernel)⟩
def b98561 : PLift (covered 98561 128) := ⟨ofBlock (by decide +kernel)⟩
def b98689 : PLift (covered 98689 128) := ⟨ofBlock (by decide +kernel)⟩
def b98817 : PLift (covered 98817 128) := ⟨ofBlock (by decide +kernel)⟩
def b98945 : PLift (covered 98945 128) := ⟨ofBlock (by decide +kernel)⟩
def b99073 : PLift (covered 99073 128) := ⟨ofBlock (by decide +kernel)⟩
def b99201 : PLift (covered 99201 128) := ⟨ofBlock (by decide +kernel)⟩
def b99329 : PLift (covered 99329 128) := ⟨ofBlock (by decide +kernel)⟩
def b99457 : PLift (covered 99457 128) := ⟨ofBlock (by decide +kernel)⟩
def b99585 : PLift (covered 99585 128) := ⟨ofBlock (by decide +kernel)⟩
def b99713 : PLift (covered 99713 128) := ⟨ofBlock (by decide +kernel)⟩
def b99841 : PLift (covered 99841 128) := ⟨ofBlock (by decide +kernel)⟩
def b99969 : PLift (covered 99969 128) := ⟨ofBlock (by decide +kernel)⟩
def b100097 : PLift (covered 100097 128) := ⟨ofBlock (by decide +kernel)⟩
def b100225 : PLift (covered 100225 128) := ⟨ofBlock (by decide +kernel)⟩
def b100353 : PLift (covered 100353 128) := ⟨ofBlock (by decide +kernel)⟩
def b100481 : PLift (covered 100481 128) := ⟨ofBlock (by decide +kernel)⟩
def b100609 : PLift (covered 100609 128) := ⟨ofBlock (by decide +kernel)⟩
def b100737 : PLift (covered 100737 128) := ⟨ofBlock (by decide +kernel)⟩
def b100865 : PLift (covered 100865 128) := ⟨ofBlock (by decide +kernel)⟩
def b100993 : PLift (covered 100993 128) := ⟨ofBlock (by decide +kernel)⟩
def b101121 : PLift (covered 101121 128) := ⟨ofBlock (by decide +kernel)⟩
def b101249 : PLift (covered 101249 128) := ⟨ofBlock (by decide +kernel)⟩
def b101377 : PLift (covered 101377 128) := ⟨ofBlock (by decide +kernel)⟩
def b101505 : PLift (covered 101505 128) := ⟨ofBlock (by decide +kernel)⟩
def b101633 : PLift (covered 101633 128) := ⟨ofBlock (by decide +kernel)⟩
def b101761 : PLift (covered 101761 128) := ⟨ofBlock (by decide +kernel)⟩
def b101889 : PLift (covered 101889 128) := ⟨ofBlock (by decide +kernel)⟩
def b102017 : PLift (covered 102017 128) := ⟨ofBlock (by decide +kernel)⟩
def b102145 : PLift (covered 102145 128) := ⟨ofBlock (by decide +kernel)⟩
def b102273 : PLift (covered 102273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r96001 : PLift (covered 96001 6400) := ⟨(combine (combine (combine (combine (combine b96001.down (combine b96129.down b96257.down)) (combine b96385.down (combine b96513.down b96641.down))) (combine (combine b96769.down (combine b96897.down b97025.down)) (combine b97153.down (combine b97281.down b97409.down)))) (combine (combine (combine b97537.down (combine b97665.down b97793.down)) (combine b97921.down (combine b98049.down b98177.down))) (combine (combine b98305.down (combine b98433.down b98561.down)) (combine (combine b98689.down b98817.down) (combine b98945.down b99073.down))))) (combine (combine (combine (combine b99201.down (combine b99329.down b99457.down)) (combine b99585.down (combine b99713.down b99841.down))) (combine (combine b99969.down (combine b100097.down b100225.down)) (combine b100353.down (combine b100481.down b100609.down)))) (combine (combine (combine b100737.down (combine b100865.down b100993.down)) (combine b101121.down (combine b101249.down b101377.down))) (combine (combine b101505.down (combine b101633.down b101761.down)) (combine (combine b101889.down b102017.down) (combine b102145.down b102273.down))))))⟩

def b102401 : PLift (covered 102401 128) := ⟨ofBlock (by decide +kernel)⟩
def b102529 : PLift (covered 102529 128) := ⟨ofBlock (by decide +kernel)⟩
def b102657 : PLift (covered 102657 128) := ⟨ofBlock (by decide +kernel)⟩
def b102785 : PLift (covered 102785 128) := ⟨ofBlock (by decide +kernel)⟩
def b102913 : PLift (covered 102913 128) := ⟨ofBlock (by decide +kernel)⟩
def b103041 : PLift (covered 103041 128) := ⟨ofBlock (by decide +kernel)⟩
def b103169 : PLift (covered 103169 128) := ⟨ofBlock (by decide +kernel)⟩
def b103297 : PLift (covered 103297 128) := ⟨ofBlock (by decide +kernel)⟩
def b103425 : PLift (covered 103425 128) := ⟨ofBlock (by decide +kernel)⟩
def b103553 : PLift (covered 103553 128) := ⟨ofBlock (by decide +kernel)⟩
def b103681 : PLift (covered 103681 128) := ⟨ofBlock (by decide +kernel)⟩
def b103809 : PLift (covered 103809 128) := ⟨ofBlock (by decide +kernel)⟩
def b103937 : PLift (covered 103937 128) := ⟨ofBlock (by decide +kernel)⟩
def b104065 : PLift (covered 104065 128) := ⟨ofBlock (by decide +kernel)⟩
def b104193 : PLift (covered 104193 128) := ⟨ofBlock (by decide +kernel)⟩
def b104321 : PLift (covered 104321 128) := ⟨ofBlock (by decide +kernel)⟩
def b104449 : PLift (covered 104449 128) := ⟨ofBlock (by decide +kernel)⟩
def b104577 : PLift (covered 104577 128) := ⟨ofBlock (by decide +kernel)⟩
def b104705 : PLift (covered 104705 128) := ⟨ofBlock (by decide +kernel)⟩
def b104833 : PLift (covered 104833 128) := ⟨ofBlock (by decide +kernel)⟩
def b104961 : PLift (covered 104961 128) := ⟨ofBlock (by decide +kernel)⟩
def b105089 : PLift (covered 105089 128) := ⟨ofBlock (by decide +kernel)⟩
def b105217 : PLift (covered 105217 128) := ⟨ofBlock (by decide +kernel)⟩
def b105345 : PLift (covered 105345 128) := ⟨ofBlock (by decide +kernel)⟩
def b105473 : PLift (covered 105473 128) := ⟨ofBlock (by decide +kernel)⟩
def b105601 : PLift (covered 105601 128) := ⟨ofBlock (by decide +kernel)⟩
def b105729 : PLift (covered 105729 128) := ⟨ofBlock (by decide +kernel)⟩
def b105857 : PLift (covered 105857 128) := ⟨ofBlock (by decide +kernel)⟩
def b105985 : PLift (covered 105985 128) := ⟨ofBlock (by decide +kernel)⟩
def b106113 : PLift (covered 106113 128) := ⟨ofBlock (by decide +kernel)⟩
def b106241 : PLift (covered 106241 128) := ⟨ofBlock (by decide +kernel)⟩
def b106369 : PLift (covered 106369 128) := ⟨ofBlock (by decide +kernel)⟩
def b106497 : PLift (covered 106497 128) := ⟨ofBlock (by decide +kernel)⟩
def b106625 : PLift (covered 106625 128) := ⟨ofBlock (by decide +kernel)⟩
def b106753 : PLift (covered 106753 128) := ⟨ofBlock (by decide +kernel)⟩
def b106881 : PLift (covered 106881 128) := ⟨ofBlock (by decide +kernel)⟩
def b107009 : PLift (covered 107009 128) := ⟨ofBlock (by decide +kernel)⟩
def b107137 : PLift (covered 107137 128) := ⟨ofBlock (by decide +kernel)⟩
def b107265 : PLift (covered 107265 128) := ⟨ofBlock (by decide +kernel)⟩
def b107393 : PLift (covered 107393 128) := ⟨ofBlock (by decide +kernel)⟩
def b107521 : PLift (covered 107521 128) := ⟨ofBlock (by decide +kernel)⟩
def b107649 : PLift (covered 107649 128) := ⟨ofBlock (by decide +kernel)⟩
def b107777 : PLift (covered 107777 128) := ⟨ofBlock (by decide +kernel)⟩
def b107905 : PLift (covered 107905 128) := ⟨ofBlock (by decide +kernel)⟩
def b108033 : PLift (covered 108033 128) := ⟨ofBlock (by decide +kernel)⟩
def b108161 : PLift (covered 108161 128) := ⟨ofBlock (by decide +kernel)⟩
def b108289 : PLift (covered 108289 128) := ⟨ofBlock (by decide +kernel)⟩
def b108417 : PLift (covered 108417 128) := ⟨ofBlock (by decide +kernel)⟩
def b108545 : PLift (covered 108545 128) := ⟨ofBlock (by decide +kernel)⟩
def b108673 : PLift (covered 108673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r102401 : PLift (covered 102401 6400) := ⟨(combine (combine (combine (combine (combine b102401.down (combine b102529.down b102657.down)) (combine b102785.down (combine b102913.down b103041.down))) (combine (combine b103169.down (combine b103297.down b103425.down)) (combine b103553.down (combine b103681.down b103809.down)))) (combine (combine (combine b103937.down (combine b104065.down b104193.down)) (combine b104321.down (combine b104449.down b104577.down))) (combine (combine b104705.down (combine b104833.down b104961.down)) (combine (combine b105089.down b105217.down) (combine b105345.down b105473.down))))) (combine (combine (combine (combine b105601.down (combine b105729.down b105857.down)) (combine b105985.down (combine b106113.down b106241.down))) (combine (combine b106369.down (combine b106497.down b106625.down)) (combine b106753.down (combine b106881.down b107009.down)))) (combine (combine (combine b107137.down (combine b107265.down b107393.down)) (combine b107521.down (combine b107649.down b107777.down))) (combine (combine b107905.down (combine b108033.down b108161.down)) (combine (combine b108289.down b108417.down) (combine b108545.down b108673.down))))))⟩

def b108801 : PLift (covered 108801 128) := ⟨ofBlock (by decide +kernel)⟩
def b108929 : PLift (covered 108929 128) := ⟨ofBlock (by decide +kernel)⟩
def b109057 : PLift (covered 109057 128) := ⟨ofBlock (by decide +kernel)⟩
def b109185 : PLift (covered 109185 128) := ⟨ofBlock (by decide +kernel)⟩
def b109313 : PLift (covered 109313 128) := ⟨ofBlock (by decide +kernel)⟩
def b109441 : PLift (covered 109441 128) := ⟨ofBlock (by decide +kernel)⟩
def b109569 : PLift (covered 109569 128) := ⟨ofBlock (by decide +kernel)⟩
def b109697 : PLift (covered 109697 128) := ⟨ofBlock (by decide +kernel)⟩
def b109825 : PLift (covered 109825 128) := ⟨ofBlock (by decide +kernel)⟩
def b109953 : PLift (covered 109953 128) := ⟨ofBlock (by decide +kernel)⟩
def b110081 : PLift (covered 110081 128) := ⟨ofBlock (by decide +kernel)⟩
def b110209 : PLift (covered 110209 128) := ⟨ofBlock (by decide +kernel)⟩
def b110337 : PLift (covered 110337 128) := ⟨ofBlock (by decide +kernel)⟩
def b110465 : PLift (covered 110465 128) := ⟨ofBlock (by decide +kernel)⟩
def b110593 : PLift (covered 110593 128) := ⟨ofBlock (by decide +kernel)⟩
def b110721 : PLift (covered 110721 128) := ⟨ofBlock (by decide +kernel)⟩
def b110849 : PLift (covered 110849 128) := ⟨ofBlock (by decide +kernel)⟩
def b110977 : PLift (covered 110977 128) := ⟨ofBlock (by decide +kernel)⟩
def b111105 : PLift (covered 111105 128) := ⟨ofBlock (by decide +kernel)⟩
def b111233 : PLift (covered 111233 128) := ⟨ofBlock (by decide +kernel)⟩
def b111361 : PLift (covered 111361 128) := ⟨ofBlock (by decide +kernel)⟩
def b111489 : PLift (covered 111489 128) := ⟨ofBlock (by decide +kernel)⟩
def b111617 : PLift (covered 111617 128) := ⟨ofBlock (by decide +kernel)⟩
def b111745 : PLift (covered 111745 128) := ⟨ofBlock (by decide +kernel)⟩
def b111873 : PLift (covered 111873 128) := ⟨ofBlock (by decide +kernel)⟩
def b112001 : PLift (covered 112001 128) := ⟨ofBlock (by decide +kernel)⟩
def b112129 : PLift (covered 112129 128) := ⟨ofBlock (by decide +kernel)⟩
def b112257 : PLift (covered 112257 128) := ⟨ofBlock (by decide +kernel)⟩
def b112385 : PLift (covered 112385 128) := ⟨ofBlock (by decide +kernel)⟩
def b112513 : PLift (covered 112513 128) := ⟨ofBlock (by decide +kernel)⟩
def b112641 : PLift (covered 112641 128) := ⟨ofBlock (by decide +kernel)⟩
def b112769 : PLift (covered 112769 128) := ⟨ofBlock (by decide +kernel)⟩
def b112897 : PLift (covered 112897 128) := ⟨ofBlock (by decide +kernel)⟩
def b113025 : PLift (covered 113025 128) := ⟨ofBlock (by decide +kernel)⟩
def b113153 : PLift (covered 113153 128) := ⟨ofBlock (by decide +kernel)⟩
def b113281 : PLift (covered 113281 128) := ⟨ofBlock (by decide +kernel)⟩
def b113409 : PLift (covered 113409 128) := ⟨ofBlock (by decide +kernel)⟩
def b113537 : PLift (covered 113537 128) := ⟨ofBlock (by decide +kernel)⟩
def b113665 : PLift (covered 113665 128) := ⟨ofBlock (by decide +kernel)⟩
def b113793 : PLift (covered 113793 128) := ⟨ofBlock (by decide +kernel)⟩
def b113921 : PLift (covered 113921 128) := ⟨ofBlock (by decide +kernel)⟩
def b114049 : PLift (covered 114049 128) := ⟨ofBlock (by decide +kernel)⟩
def b114177 : PLift (covered 114177 128) := ⟨ofBlock (by decide +kernel)⟩
def b114305 : PLift (covered 114305 128) := ⟨ofBlock (by decide +kernel)⟩
def b114433 : PLift (covered 114433 128) := ⟨ofBlock (by decide +kernel)⟩
def b114561 : PLift (covered 114561 128) := ⟨ofBlock (by decide +kernel)⟩
def b114689 : PLift (covered 114689 128) := ⟨ofBlock (by decide +kernel)⟩
def b114817 : PLift (covered 114817 128) := ⟨ofBlock (by decide +kernel)⟩
def b114945 : PLift (covered 114945 128) := ⟨ofBlock (by decide +kernel)⟩
def b115073 : PLift (covered 115073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r108801 : PLift (covered 108801 6400) := ⟨(combine (combine (combine (combine (combine b108801.down (combine b108929.down b109057.down)) (combine b109185.down (combine b109313.down b109441.down))) (combine (combine b109569.down (combine b109697.down b109825.down)) (combine b109953.down (combine b110081.down b110209.down)))) (combine (combine (combine b110337.down (combine b110465.down b110593.down)) (combine b110721.down (combine b110849.down b110977.down))) (combine (combine b111105.down (combine b111233.down b111361.down)) (combine (combine b111489.down b111617.down) (combine b111745.down b111873.down))))) (combine (combine (combine (combine b112001.down (combine b112129.down b112257.down)) (combine b112385.down (combine b112513.down b112641.down))) (combine (combine b112769.down (combine b112897.down b113025.down)) (combine b113153.down (combine b113281.down b113409.down)))) (combine (combine (combine b113537.down (combine b113665.down b113793.down)) (combine b113921.down (combine b114049.down b114177.down))) (combine (combine b114305.down (combine b114433.down b114561.down)) (combine (combine b114689.down b114817.down) (combine b114945.down b115073.down))))))⟩

def b115201 : PLift (covered 115201 128) := ⟨ofBlock (by decide +kernel)⟩
def b115329 : PLift (covered 115329 128) := ⟨ofBlock (by decide +kernel)⟩
def b115457 : PLift (covered 115457 128) := ⟨ofBlock (by decide +kernel)⟩
def b115585 : PLift (covered 115585 128) := ⟨ofBlock (by decide +kernel)⟩
def b115713 : PLift (covered 115713 128) := ⟨ofBlock (by decide +kernel)⟩
def b115841 : PLift (covered 115841 128) := ⟨ofBlock (by decide +kernel)⟩
def b115969 : PLift (covered 115969 128) := ⟨ofBlock (by decide +kernel)⟩
def b116097 : PLift (covered 116097 128) := ⟨ofBlock (by decide +kernel)⟩
def b116225 : PLift (covered 116225 128) := ⟨ofBlock (by decide +kernel)⟩
def b116353 : PLift (covered 116353 128) := ⟨ofBlock (by decide +kernel)⟩
def b116481 : PLift (covered 116481 128) := ⟨ofBlock (by decide +kernel)⟩
def b116609 : PLift (covered 116609 128) := ⟨ofBlock (by decide +kernel)⟩
def b116737 : PLift (covered 116737 128) := ⟨ofBlock (by decide +kernel)⟩
def b116865 : PLift (covered 116865 128) := ⟨ofBlock (by decide +kernel)⟩
def b116993 : PLift (covered 116993 128) := ⟨ofBlock (by decide +kernel)⟩
def b117121 : PLift (covered 117121 128) := ⟨ofBlock (by decide +kernel)⟩
def b117249 : PLift (covered 117249 128) := ⟨ofBlock (by decide +kernel)⟩
def b117377 : PLift (covered 117377 128) := ⟨ofBlock (by decide +kernel)⟩
def b117505 : PLift (covered 117505 128) := ⟨ofBlock (by decide +kernel)⟩
def b117633 : PLift (covered 117633 128) := ⟨ofBlock (by decide +kernel)⟩
def b117761 : PLift (covered 117761 128) := ⟨ofBlock (by decide +kernel)⟩
def b117889 : PLift (covered 117889 128) := ⟨ofBlock (by decide +kernel)⟩
def b118017 : PLift (covered 118017 128) := ⟨ofBlock (by decide +kernel)⟩
def b118145 : PLift (covered 118145 128) := ⟨ofBlock (by decide +kernel)⟩
def b118273 : PLift (covered 118273 128) := ⟨ofBlock (by decide +kernel)⟩
def b118401 : PLift (covered 118401 128) := ⟨ofBlock (by decide +kernel)⟩
def b118529 : PLift (covered 118529 128) := ⟨ofBlock (by decide +kernel)⟩
def b118657 : PLift (covered 118657 128) := ⟨ofBlock (by decide +kernel)⟩
def b118785 : PLift (covered 118785 128) := ⟨ofBlock (by decide +kernel)⟩
def b118913 : PLift (covered 118913 128) := ⟨ofBlock (by decide +kernel)⟩
def b119041 : PLift (covered 119041 128) := ⟨ofBlock (by decide +kernel)⟩
def b119169 : PLift (covered 119169 128) := ⟨ofBlock (by decide +kernel)⟩
def b119297 : PLift (covered 119297 128) := ⟨ofBlock (by decide +kernel)⟩
def b119425 : PLift (covered 119425 128) := ⟨ofBlock (by decide +kernel)⟩
def b119553 : PLift (covered 119553 128) := ⟨ofBlock (by decide +kernel)⟩
def b119681 : PLift (covered 119681 128) := ⟨ofBlock (by decide +kernel)⟩
def b119809 : PLift (covered 119809 128) := ⟨ofBlock (by decide +kernel)⟩
def b119937 : PLift (covered 119937 128) := ⟨ofBlock (by decide +kernel)⟩
def b120065 : PLift (covered 120065 128) := ⟨ofBlock (by decide +kernel)⟩
def b120193 : PLift (covered 120193 128) := ⟨ofBlock (by decide +kernel)⟩
def b120321 : PLift (covered 120321 128) := ⟨ofBlock (by decide +kernel)⟩
def b120449 : PLift (covered 120449 128) := ⟨ofBlock (by decide +kernel)⟩
def b120577 : PLift (covered 120577 128) := ⟨ofBlock (by decide +kernel)⟩
def b120705 : PLift (covered 120705 128) := ⟨ofBlock (by decide +kernel)⟩
def b120833 : PLift (covered 120833 128) := ⟨ofBlock (by decide +kernel)⟩
def b120961 : PLift (covered 120961 128) := ⟨ofBlock (by decide +kernel)⟩
def b121089 : PLift (covered 121089 128) := ⟨ofBlock (by decide +kernel)⟩
def b121217 : PLift (covered 121217 128) := ⟨ofBlock (by decide +kernel)⟩
def b121345 : PLift (covered 121345 128) := ⟨ofBlock (by decide +kernel)⟩
def b121473 : PLift (covered 121473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r115201 : PLift (covered 115201 6400) := ⟨(combine (combine (combine (combine (combine b115201.down (combine b115329.down b115457.down)) (combine b115585.down (combine b115713.down b115841.down))) (combine (combine b115969.down (combine b116097.down b116225.down)) (combine b116353.down (combine b116481.down b116609.down)))) (combine (combine (combine b116737.down (combine b116865.down b116993.down)) (combine b117121.down (combine b117249.down b117377.down))) (combine (combine b117505.down (combine b117633.down b117761.down)) (combine (combine b117889.down b118017.down) (combine b118145.down b118273.down))))) (combine (combine (combine (combine b118401.down (combine b118529.down b118657.down)) (combine b118785.down (combine b118913.down b119041.down))) (combine (combine b119169.down (combine b119297.down b119425.down)) (combine b119553.down (combine b119681.down b119809.down)))) (combine (combine (combine b119937.down (combine b120065.down b120193.down)) (combine b120321.down (combine b120449.down b120577.down))) (combine (combine b120705.down (combine b120833.down b120961.down)) (combine (combine b121089.down b121217.down) (combine b121345.down b121473.down))))))⟩

def b121601 : PLift (covered 121601 128) := ⟨ofBlock (by decide +kernel)⟩
def b121729 : PLift (covered 121729 128) := ⟨ofBlock (by decide +kernel)⟩
def b121857 : PLift (covered 121857 128) := ⟨ofBlock (by decide +kernel)⟩
def b121985 : PLift (covered 121985 128) := ⟨ofBlock (by decide +kernel)⟩
def b122113 : PLift (covered 122113 128) := ⟨ofBlock (by decide +kernel)⟩
def b122241 : PLift (covered 122241 128) := ⟨ofBlock (by decide +kernel)⟩
def b122369 : PLift (covered 122369 128) := ⟨ofBlock (by decide +kernel)⟩
def b122497 : PLift (covered 122497 128) := ⟨ofBlock (by decide +kernel)⟩
def b122625 : PLift (covered 122625 128) := ⟨ofBlock (by decide +kernel)⟩
def b122753 : PLift (covered 122753 128) := ⟨ofBlock (by decide +kernel)⟩
def b122881 : PLift (covered 122881 128) := ⟨ofBlock (by decide +kernel)⟩
def b123009 : PLift (covered 123009 128) := ⟨ofBlock (by decide +kernel)⟩
def b123137 : PLift (covered 123137 128) := ⟨ofBlock (by decide +kernel)⟩
def b123265 : PLift (covered 123265 128) := ⟨ofBlock (by decide +kernel)⟩
def b123393 : PLift (covered 123393 128) := ⟨ofBlock (by decide +kernel)⟩
def b123521 : PLift (covered 123521 128) := ⟨ofBlock (by decide +kernel)⟩
def b123649 : PLift (covered 123649 128) := ⟨ofBlock (by decide +kernel)⟩
def b123777 : PLift (covered 123777 128) := ⟨ofBlock (by decide +kernel)⟩
def b123905 : PLift (covered 123905 128) := ⟨ofBlock (by decide +kernel)⟩
def b124033 : PLift (covered 124033 128) := ⟨ofBlock (by decide +kernel)⟩
def b124161 : PLift (covered 124161 128) := ⟨ofBlock (by decide +kernel)⟩
def b124289 : PLift (covered 124289 128) := ⟨ofBlock (by decide +kernel)⟩
def b124417 : PLift (covered 124417 128) := ⟨ofBlock (by decide +kernel)⟩
def b124545 : PLift (covered 124545 128) := ⟨ofBlock (by decide +kernel)⟩
def b124673 : PLift (covered 124673 128) := ⟨ofBlock (by decide +kernel)⟩
def b124801 : PLift (covered 124801 128) := ⟨ofBlock (by decide +kernel)⟩
def b124929 : PLift (covered 124929 128) := ⟨ofBlock (by decide +kernel)⟩
def b125057 : PLift (covered 125057 128) := ⟨ofBlock (by decide +kernel)⟩
def b125185 : PLift (covered 125185 128) := ⟨ofBlock (by decide +kernel)⟩
def b125313 : PLift (covered 125313 128) := ⟨ofBlock (by decide +kernel)⟩
def b125441 : PLift (covered 125441 128) := ⟨ofBlock (by decide +kernel)⟩
def b125569 : PLift (covered 125569 128) := ⟨ofBlock (by decide +kernel)⟩
def b125697 : PLift (covered 125697 128) := ⟨ofBlock (by decide +kernel)⟩
def b125825 : PLift (covered 125825 128) := ⟨ofBlock (by decide +kernel)⟩
def b125953 : PLift (covered 125953 128) := ⟨ofBlock (by decide +kernel)⟩
def b126081 : PLift (covered 126081 128) := ⟨ofBlock (by decide +kernel)⟩
def b126209 : PLift (covered 126209 128) := ⟨ofBlock (by decide +kernel)⟩
def b126337 : PLift (covered 126337 128) := ⟨ofBlock (by decide +kernel)⟩
def b126465 : PLift (covered 126465 128) := ⟨ofBlock (by decide +kernel)⟩
def b126593 : PLift (covered 126593 128) := ⟨ofBlock (by decide +kernel)⟩
def b126721 : PLift (covered 126721 128) := ⟨ofBlock (by decide +kernel)⟩
def b126849 : PLift (covered 126849 128) := ⟨ofBlock (by decide +kernel)⟩
def b126977 : PLift (covered 126977 128) := ⟨ofBlock (by decide +kernel)⟩
def b127105 : PLift (covered 127105 128) := ⟨ofBlock (by decide +kernel)⟩
def b127233 : PLift (covered 127233 128) := ⟨ofBlock (by decide +kernel)⟩
def b127361 : PLift (covered 127361 128) := ⟨ofBlock (by decide +kernel)⟩
def b127489 : PLift (covered 127489 128) := ⟨ofBlock (by decide +kernel)⟩
def b127617 : PLift (covered 127617 128) := ⟨ofBlock (by decide +kernel)⟩
def b127745 : PLift (covered 127745 128) := ⟨ofBlock (by decide +kernel)⟩
def b127873 : PLift (covered 127873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r121601 : PLift (covered 121601 6400) := ⟨(combine (combine (combine (combine (combine b121601.down (combine b121729.down b121857.down)) (combine b121985.down (combine b122113.down b122241.down))) (combine (combine b122369.down (combine b122497.down b122625.down)) (combine b122753.down (combine b122881.down b123009.down)))) (combine (combine (combine b123137.down (combine b123265.down b123393.down)) (combine b123521.down (combine b123649.down b123777.down))) (combine (combine b123905.down (combine b124033.down b124161.down)) (combine (combine b124289.down b124417.down) (combine b124545.down b124673.down))))) (combine (combine (combine (combine b124801.down (combine b124929.down b125057.down)) (combine b125185.down (combine b125313.down b125441.down))) (combine (combine b125569.down (combine b125697.down b125825.down)) (combine b125953.down (combine b126081.down b126209.down)))) (combine (combine (combine b126337.down (combine b126465.down b126593.down)) (combine b126721.down (combine b126849.down b126977.down))) (combine (combine b127105.down (combine b127233.down b127361.down)) (combine (combine b127489.down b127617.down) (combine b127745.down b127873.down))))))⟩

def b128001 : PLift (covered 128001 128) := ⟨ofBlock (by decide +kernel)⟩
def b128129 : PLift (covered 128129 128) := ⟨ofBlock (by decide +kernel)⟩
def b128257 : PLift (covered 128257 128) := ⟨ofBlock (by decide +kernel)⟩
def b128385 : PLift (covered 128385 128) := ⟨ofBlock (by decide +kernel)⟩
def b128513 : PLift (covered 128513 128) := ⟨ofBlock (by decide +kernel)⟩
def b128641 : PLift (covered 128641 128) := ⟨ofBlock (by decide +kernel)⟩
def b128769 : PLift (covered 128769 128) := ⟨ofBlock (by decide +kernel)⟩
def b128897 : PLift (covered 128897 128) := ⟨ofBlock (by decide +kernel)⟩
def b129025 : PLift (covered 129025 128) := ⟨ofBlock (by decide +kernel)⟩
def b129153 : PLift (covered 129153 128) := ⟨ofBlock (by decide +kernel)⟩
def b129281 : PLift (covered 129281 128) := ⟨ofBlock (by decide +kernel)⟩
def b129409 : PLift (covered 129409 128) := ⟨ofBlock (by decide +kernel)⟩
def b129537 : PLift (covered 129537 128) := ⟨ofBlock (by decide +kernel)⟩
def b129665 : PLift (covered 129665 128) := ⟨ofBlock (by decide +kernel)⟩
def b129793 : PLift (covered 129793 128) := ⟨ofBlock (by decide +kernel)⟩
def b129921 : PLift (covered 129921 128) := ⟨ofBlock (by decide +kernel)⟩
def b130049 : PLift (covered 130049 128) := ⟨ofBlock (by decide +kernel)⟩
def b130177 : PLift (covered 130177 128) := ⟨ofBlock (by decide +kernel)⟩
def b130305 : PLift (covered 130305 128) := ⟨ofBlock (by decide +kernel)⟩
def b130433 : PLift (covered 130433 128) := ⟨ofBlock (by decide +kernel)⟩
def b130561 : PLift (covered 130561 128) := ⟨ofBlock (by decide +kernel)⟩
def b130689 : PLift (covered 130689 128) := ⟨ofBlock (by decide +kernel)⟩
def b130817 : PLift (covered 130817 128) := ⟨ofBlock (by decide +kernel)⟩
def b130945 : PLift (covered 130945 128) := ⟨ofBlock (by decide +kernel)⟩
def b131073 : PLift (covered 131073 128) := ⟨ofBlock (by decide +kernel)⟩
def b131201 : PLift (covered 131201 128) := ⟨ofBlock (by decide +kernel)⟩
def b131329 : PLift (covered 131329 128) := ⟨ofBlock (by decide +kernel)⟩
def b131457 : PLift (covered 131457 128) := ⟨ofBlock (by decide +kernel)⟩
def b131585 : PLift (covered 131585 128) := ⟨ofBlock (by decide +kernel)⟩
def b131713 : PLift (covered 131713 128) := ⟨ofBlock (by decide +kernel)⟩
def b131841 : PLift (covered 131841 128) := ⟨ofBlock (by decide +kernel)⟩
def b131969 : PLift (covered 131969 128) := ⟨ofBlock (by decide +kernel)⟩
def b132097 : PLift (covered 132097 128) := ⟨ofBlock (by decide +kernel)⟩
def b132225 : PLift (covered 132225 128) := ⟨ofBlock (by decide +kernel)⟩
def b132353 : PLift (covered 132353 128) := ⟨ofBlock (by decide +kernel)⟩
def b132481 : PLift (covered 132481 128) := ⟨ofBlock (by decide +kernel)⟩
def b132609 : PLift (covered 132609 128) := ⟨ofBlock (by decide +kernel)⟩
def b132737 : PLift (covered 132737 128) := ⟨ofBlock (by decide +kernel)⟩
def b132865 : PLift (covered 132865 128) := ⟨ofBlock (by decide +kernel)⟩
def b132993 : PLift (covered 132993 128) := ⟨ofBlock (by decide +kernel)⟩
def b133121 : PLift (covered 133121 128) := ⟨ofBlock (by decide +kernel)⟩
def b133249 : PLift (covered 133249 128) := ⟨ofBlock (by decide +kernel)⟩
def b133377 : PLift (covered 133377 128) := ⟨ofBlock (by decide +kernel)⟩
def b133505 : PLift (covered 133505 128) := ⟨ofBlock (by decide +kernel)⟩
def b133633 : PLift (covered 133633 128) := ⟨ofBlock (by decide +kernel)⟩
def b133761 : PLift (covered 133761 128) := ⟨ofBlock (by decide +kernel)⟩
def b133889 : PLift (covered 133889 128) := ⟨ofBlock (by decide +kernel)⟩
def b134017 : PLift (covered 134017 128) := ⟨ofBlock (by decide +kernel)⟩
def b134145 : PLift (covered 134145 128) := ⟨ofBlock (by decide +kernel)⟩
def b134273 : PLift (covered 134273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r128001 : PLift (covered 128001 6400) := ⟨(combine (combine (combine (combine (combine b128001.down (combine b128129.down b128257.down)) (combine b128385.down (combine b128513.down b128641.down))) (combine (combine b128769.down (combine b128897.down b129025.down)) (combine b129153.down (combine b129281.down b129409.down)))) (combine (combine (combine b129537.down (combine b129665.down b129793.down)) (combine b129921.down (combine b130049.down b130177.down))) (combine (combine b130305.down (combine b130433.down b130561.down)) (combine (combine b130689.down b130817.down) (combine b130945.down b131073.down))))) (combine (combine (combine (combine b131201.down (combine b131329.down b131457.down)) (combine b131585.down (combine b131713.down b131841.down))) (combine (combine b131969.down (combine b132097.down b132225.down)) (combine b132353.down (combine b132481.down b132609.down)))) (combine (combine (combine b132737.down (combine b132865.down b132993.down)) (combine b133121.down (combine b133249.down b133377.down))) (combine (combine b133505.down (combine b133633.down b133761.down)) (combine (combine b133889.down b134017.down) (combine b134145.down b134273.down))))))⟩

def b134401 : PLift (covered 134401 128) := ⟨ofBlock (by decide +kernel)⟩
def b134529 : PLift (covered 134529 128) := ⟨ofBlock (by decide +kernel)⟩
def b134657 : PLift (covered 134657 128) := ⟨ofBlock (by decide +kernel)⟩
def b134785 : PLift (covered 134785 128) := ⟨ofBlock (by decide +kernel)⟩
def b134913 : PLift (covered 134913 128) := ⟨ofBlock (by decide +kernel)⟩
def b135041 : PLift (covered 135041 128) := ⟨ofBlock (by decide +kernel)⟩
def b135169 : PLift (covered 135169 128) := ⟨ofBlock (by decide +kernel)⟩
def b135297 : PLift (covered 135297 128) := ⟨ofBlock (by decide +kernel)⟩
def b135425 : PLift (covered 135425 128) := ⟨ofBlock (by decide +kernel)⟩
def b135553 : PLift (covered 135553 128) := ⟨ofBlock (by decide +kernel)⟩
def b135681 : PLift (covered 135681 128) := ⟨ofBlock (by decide +kernel)⟩
def b135809 : PLift (covered 135809 128) := ⟨ofBlock (by decide +kernel)⟩
def b135937 : PLift (covered 135937 128) := ⟨ofBlock (by decide +kernel)⟩
def b136065 : PLift (covered 136065 128) := ⟨ofBlock (by decide +kernel)⟩
def b136193 : PLift (covered 136193 128) := ⟨ofBlock (by decide +kernel)⟩
def b136321 : PLift (covered 136321 128) := ⟨ofBlock (by decide +kernel)⟩
def b136449 : PLift (covered 136449 128) := ⟨ofBlock (by decide +kernel)⟩
def b136577 : PLift (covered 136577 128) := ⟨ofBlock (by decide +kernel)⟩
def b136705 : PLift (covered 136705 128) := ⟨ofBlock (by decide +kernel)⟩
def b136833 : PLift (covered 136833 128) := ⟨ofBlock (by decide +kernel)⟩
def b136961 : PLift (covered 136961 128) := ⟨ofBlock (by decide +kernel)⟩
def b137089 : PLift (covered 137089 128) := ⟨ofBlock (by decide +kernel)⟩
def b137217 : PLift (covered 137217 128) := ⟨ofBlock (by decide +kernel)⟩
def b137345 : PLift (covered 137345 128) := ⟨ofBlock (by decide +kernel)⟩
def b137473 : PLift (covered 137473 128) := ⟨ofBlock (by decide +kernel)⟩
def b137601 : PLift (covered 137601 128) := ⟨ofBlock (by decide +kernel)⟩
def b137729 : PLift (covered 137729 128) := ⟨ofBlock (by decide +kernel)⟩
def b137857 : PLift (covered 137857 128) := ⟨ofBlock (by decide +kernel)⟩
def b137985 : PLift (covered 137985 128) := ⟨ofBlock (by decide +kernel)⟩
def b138113 : PLift (covered 138113 128) := ⟨ofBlock (by decide +kernel)⟩
def b138241 : PLift (covered 138241 128) := ⟨ofBlock (by decide +kernel)⟩
def b138369 : PLift (covered 138369 128) := ⟨ofBlock (by decide +kernel)⟩
def b138497 : PLift (covered 138497 128) := ⟨ofBlock (by decide +kernel)⟩
def b138625 : PLift (covered 138625 128) := ⟨ofBlock (by decide +kernel)⟩
def b138753 : PLift (covered 138753 128) := ⟨ofBlock (by decide +kernel)⟩
def b138881 : PLift (covered 138881 128) := ⟨ofBlock (by decide +kernel)⟩
def b139009 : PLift (covered 139009 128) := ⟨ofBlock (by decide +kernel)⟩
def b139137 : PLift (covered 139137 128) := ⟨ofBlock (by decide +kernel)⟩
def b139265 : PLift (covered 139265 128) := ⟨ofBlock (by decide +kernel)⟩
def b139393 : PLift (covered 139393 128) := ⟨ofBlock (by decide +kernel)⟩
def b139521 : PLift (covered 139521 128) := ⟨ofBlock (by decide +kernel)⟩
def b139649 : PLift (covered 139649 128) := ⟨ofBlock (by decide +kernel)⟩
def b139777 : PLift (covered 139777 128) := ⟨ofBlock (by decide +kernel)⟩
def b139905 : PLift (covered 139905 128) := ⟨ofBlock (by decide +kernel)⟩
def b140033 : PLift (covered 140033 128) := ⟨ofBlock (by decide +kernel)⟩
def b140161 : PLift (covered 140161 128) := ⟨ofBlock (by decide +kernel)⟩
def b140289 : PLift (covered 140289 128) := ⟨ofBlock (by decide +kernel)⟩
def b140417 : PLift (covered 140417 128) := ⟨ofBlock (by decide +kernel)⟩
def b140545 : PLift (covered 140545 128) := ⟨ofBlock (by decide +kernel)⟩
def b140673 : PLift (covered 140673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r134401 : PLift (covered 134401 6400) := ⟨(combine (combine (combine (combine (combine b134401.down (combine b134529.down b134657.down)) (combine b134785.down (combine b134913.down b135041.down))) (combine (combine b135169.down (combine b135297.down b135425.down)) (combine b135553.down (combine b135681.down b135809.down)))) (combine (combine (combine b135937.down (combine b136065.down b136193.down)) (combine b136321.down (combine b136449.down b136577.down))) (combine (combine b136705.down (combine b136833.down b136961.down)) (combine (combine b137089.down b137217.down) (combine b137345.down b137473.down))))) (combine (combine (combine (combine b137601.down (combine b137729.down b137857.down)) (combine b137985.down (combine b138113.down b138241.down))) (combine (combine b138369.down (combine b138497.down b138625.down)) (combine b138753.down (combine b138881.down b139009.down)))) (combine (combine (combine b139137.down (combine b139265.down b139393.down)) (combine b139521.down (combine b139649.down b139777.down))) (combine (combine b139905.down (combine b140033.down b140161.down)) (combine (combine b140289.down b140417.down) (combine b140545.down b140673.down))))))⟩

def b140801 : PLift (covered 140801 128) := ⟨ofBlock (by decide +kernel)⟩
def b140929 : PLift (covered 140929 128) := ⟨ofBlock (by decide +kernel)⟩
def b141057 : PLift (covered 141057 128) := ⟨ofBlock (by decide +kernel)⟩
def b141185 : PLift (covered 141185 128) := ⟨ofBlock (by decide +kernel)⟩
def b141313 : PLift (covered 141313 128) := ⟨ofBlock (by decide +kernel)⟩
def b141441 : PLift (covered 141441 128) := ⟨ofBlock (by decide +kernel)⟩
def b141569 : PLift (covered 141569 128) := ⟨ofBlock (by decide +kernel)⟩
def b141697 : PLift (covered 141697 128) := ⟨ofBlock (by decide +kernel)⟩
def b141825 : PLift (covered 141825 128) := ⟨ofBlock (by decide +kernel)⟩
def b141953 : PLift (covered 141953 128) := ⟨ofBlock (by decide +kernel)⟩
def b142081 : PLift (covered 142081 128) := ⟨ofBlock (by decide +kernel)⟩
def b142209 : PLift (covered 142209 128) := ⟨ofBlock (by decide +kernel)⟩
def b142337 : PLift (covered 142337 128) := ⟨ofBlock (by decide +kernel)⟩
def b142465 : PLift (covered 142465 128) := ⟨ofBlock (by decide +kernel)⟩
def b142593 : PLift (covered 142593 128) := ⟨ofBlock (by decide +kernel)⟩
def b142721 : PLift (covered 142721 128) := ⟨ofBlock (by decide +kernel)⟩
def b142849 : PLift (covered 142849 128) := ⟨ofBlock (by decide +kernel)⟩
def b142977 : PLift (covered 142977 128) := ⟨ofBlock (by decide +kernel)⟩
def b143105 : PLift (covered 143105 128) := ⟨ofBlock (by decide +kernel)⟩
def b143233 : PLift (covered 143233 128) := ⟨ofBlock (by decide +kernel)⟩
def b143361 : PLift (covered 143361 128) := ⟨ofBlock (by decide +kernel)⟩
def b143489 : PLift (covered 143489 128) := ⟨ofBlock (by decide +kernel)⟩
def b143617 : PLift (covered 143617 128) := ⟨ofBlock (by decide +kernel)⟩
def b143745 : PLift (covered 143745 128) := ⟨ofBlock (by decide +kernel)⟩
def b143873 : PLift (covered 143873 128) := ⟨ofBlock (by decide +kernel)⟩
def b144001 : PLift (covered 144001 128) := ⟨ofBlock (by decide +kernel)⟩
def b144129 : PLift (covered 144129 128) := ⟨ofBlock (by decide +kernel)⟩
def b144257 : PLift (covered 144257 128) := ⟨ofBlock (by decide +kernel)⟩
def b144385 : PLift (covered 144385 128) := ⟨ofBlock (by decide +kernel)⟩
def b144513 : PLift (covered 144513 128) := ⟨ofBlock (by decide +kernel)⟩
def b144641 : PLift (covered 144641 128) := ⟨ofBlock (by decide +kernel)⟩
def b144769 : PLift (covered 144769 128) := ⟨ofBlock (by decide +kernel)⟩
def b144897 : PLift (covered 144897 128) := ⟨ofBlock (by decide +kernel)⟩
def b145025 : PLift (covered 145025 128) := ⟨ofBlock (by decide +kernel)⟩
def b145153 : PLift (covered 145153 128) := ⟨ofBlock (by decide +kernel)⟩
def b145281 : PLift (covered 145281 128) := ⟨ofBlock (by decide +kernel)⟩
def b145409 : PLift (covered 145409 128) := ⟨ofBlock (by decide +kernel)⟩
def b145537 : PLift (covered 145537 128) := ⟨ofBlock (by decide +kernel)⟩
def b145665 : PLift (covered 145665 128) := ⟨ofBlock (by decide +kernel)⟩
def b145793 : PLift (covered 145793 128) := ⟨ofBlock (by decide +kernel)⟩
def b145921 : PLift (covered 145921 128) := ⟨ofBlock (by decide +kernel)⟩
def b146049 : PLift (covered 146049 128) := ⟨ofBlock (by decide +kernel)⟩
def b146177 : PLift (covered 146177 128) := ⟨ofBlock (by decide +kernel)⟩
def b146305 : PLift (covered 146305 128) := ⟨ofBlock (by decide +kernel)⟩
def b146433 : PLift (covered 146433 128) := ⟨ofBlock (by decide +kernel)⟩
def b146561 : PLift (covered 146561 128) := ⟨ofBlock (by decide +kernel)⟩
def b146689 : PLift (covered 146689 128) := ⟨ofBlock (by decide +kernel)⟩
def b146817 : PLift (covered 146817 128) := ⟨ofBlock (by decide +kernel)⟩
def b146945 : PLift (covered 146945 128) := ⟨ofBlock (by decide +kernel)⟩
def b147073 : PLift (covered 147073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r140801 : PLift (covered 140801 6400) := ⟨(combine (combine (combine (combine (combine b140801.down (combine b140929.down b141057.down)) (combine b141185.down (combine b141313.down b141441.down))) (combine (combine b141569.down (combine b141697.down b141825.down)) (combine b141953.down (combine b142081.down b142209.down)))) (combine (combine (combine b142337.down (combine b142465.down b142593.down)) (combine b142721.down (combine b142849.down b142977.down))) (combine (combine b143105.down (combine b143233.down b143361.down)) (combine (combine b143489.down b143617.down) (combine b143745.down b143873.down))))) (combine (combine (combine (combine b144001.down (combine b144129.down b144257.down)) (combine b144385.down (combine b144513.down b144641.down))) (combine (combine b144769.down (combine b144897.down b145025.down)) (combine b145153.down (combine b145281.down b145409.down)))) (combine (combine (combine b145537.down (combine b145665.down b145793.down)) (combine b145921.down (combine b146049.down b146177.down))) (combine (combine b146305.down (combine b146433.down b146561.down)) (combine (combine b146689.down b146817.down) (combine b146945.down b147073.down))))))⟩

def b147201 : PLift (covered 147201 128) := ⟨ofBlock (by decide +kernel)⟩
def b147329 : PLift (covered 147329 128) := ⟨ofBlock (by decide +kernel)⟩
def b147457 : PLift (covered 147457 128) := ⟨ofBlock (by decide +kernel)⟩
def b147585 : PLift (covered 147585 128) := ⟨ofBlock (by decide +kernel)⟩
def b147713 : PLift (covered 147713 128) := ⟨ofBlock (by decide +kernel)⟩
def b147841 : PLift (covered 147841 128) := ⟨ofBlock (by decide +kernel)⟩
def b147969 : PLift (covered 147969 128) := ⟨ofBlock (by decide +kernel)⟩
def b148097 : PLift (covered 148097 128) := ⟨ofBlock (by decide +kernel)⟩
def b148225 : PLift (covered 148225 128) := ⟨ofBlock (by decide +kernel)⟩
def b148353 : PLift (covered 148353 128) := ⟨ofBlock (by decide +kernel)⟩
def b148481 : PLift (covered 148481 128) := ⟨ofBlock (by decide +kernel)⟩
def b148609 : PLift (covered 148609 128) := ⟨ofBlock (by decide +kernel)⟩
def b148737 : PLift (covered 148737 128) := ⟨ofBlock (by decide +kernel)⟩
def b148865 : PLift (covered 148865 128) := ⟨ofBlock (by decide +kernel)⟩
def b148993 : PLift (covered 148993 128) := ⟨ofBlock (by decide +kernel)⟩
def b149121 : PLift (covered 149121 128) := ⟨ofBlock (by decide +kernel)⟩
def b149249 : PLift (covered 149249 128) := ⟨ofBlock (by decide +kernel)⟩
def b149377 : PLift (covered 149377 128) := ⟨ofBlock (by decide +kernel)⟩
def b149505 : PLift (covered 149505 128) := ⟨ofBlock (by decide +kernel)⟩
def b149633 : PLift (covered 149633 128) := ⟨ofBlock (by decide +kernel)⟩
def b149761 : PLift (covered 149761 128) := ⟨ofBlock (by decide +kernel)⟩
def b149889 : PLift (covered 149889 128) := ⟨ofBlock (by decide +kernel)⟩
def b150017 : PLift (covered 150017 128) := ⟨ofBlock (by decide +kernel)⟩
def b150145 : PLift (covered 150145 128) := ⟨ofBlock (by decide +kernel)⟩
def b150273 : PLift (covered 150273 128) := ⟨ofBlock (by decide +kernel)⟩
def b150401 : PLift (covered 150401 128) := ⟨ofBlock (by decide +kernel)⟩
def b150529 : PLift (covered 150529 128) := ⟨ofBlock (by decide +kernel)⟩
def b150657 : PLift (covered 150657 128) := ⟨ofBlock (by decide +kernel)⟩
def b150785 : PLift (covered 150785 128) := ⟨ofBlock (by decide +kernel)⟩
def b150913 : PLift (covered 150913 128) := ⟨ofBlock (by decide +kernel)⟩
def b151041 : PLift (covered 151041 128) := ⟨ofBlock (by decide +kernel)⟩
def b151169 : PLift (covered 151169 128) := ⟨ofBlock (by decide +kernel)⟩
def b151297 : PLift (covered 151297 128) := ⟨ofBlock (by decide +kernel)⟩
def b151425 : PLift (covered 151425 128) := ⟨ofBlock (by decide +kernel)⟩
def b151553 : PLift (covered 151553 128) := ⟨ofBlock (by decide +kernel)⟩
def b151681 : PLift (covered 151681 128) := ⟨ofBlock (by decide +kernel)⟩
def b151809 : PLift (covered 151809 128) := ⟨ofBlock (by decide +kernel)⟩
def b151937 : PLift (covered 151937 128) := ⟨ofBlock (by decide +kernel)⟩
def b152065 : PLift (covered 152065 128) := ⟨ofBlock (by decide +kernel)⟩
def b152193 : PLift (covered 152193 128) := ⟨ofBlock (by decide +kernel)⟩
def b152321 : PLift (covered 152321 128) := ⟨ofBlock (by decide +kernel)⟩
def b152449 : PLift (covered 152449 128) := ⟨ofBlock (by decide +kernel)⟩
def b152577 : PLift (covered 152577 128) := ⟨ofBlock (by decide +kernel)⟩
def b152705 : PLift (covered 152705 128) := ⟨ofBlock (by decide +kernel)⟩
def b152833 : PLift (covered 152833 128) := ⟨ofBlock (by decide +kernel)⟩
def b152961 : PLift (covered 152961 128) := ⟨ofBlock (by decide +kernel)⟩
def b153089 : PLift (covered 153089 128) := ⟨ofBlock (by decide +kernel)⟩
def b153217 : PLift (covered 153217 128) := ⟨ofBlock (by decide +kernel)⟩
def b153345 : PLift (covered 153345 128) := ⟨ofBlock (by decide +kernel)⟩
def b153473 : PLift (covered 153473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r147201 : PLift (covered 147201 6400) := ⟨(combine (combine (combine (combine (combine b147201.down (combine b147329.down b147457.down)) (combine b147585.down (combine b147713.down b147841.down))) (combine (combine b147969.down (combine b148097.down b148225.down)) (combine b148353.down (combine b148481.down b148609.down)))) (combine (combine (combine b148737.down (combine b148865.down b148993.down)) (combine b149121.down (combine b149249.down b149377.down))) (combine (combine b149505.down (combine b149633.down b149761.down)) (combine (combine b149889.down b150017.down) (combine b150145.down b150273.down))))) (combine (combine (combine (combine b150401.down (combine b150529.down b150657.down)) (combine b150785.down (combine b150913.down b151041.down))) (combine (combine b151169.down (combine b151297.down b151425.down)) (combine b151553.down (combine b151681.down b151809.down)))) (combine (combine (combine b151937.down (combine b152065.down b152193.down)) (combine b152321.down (combine b152449.down b152577.down))) (combine (combine b152705.down (combine b152833.down b152961.down)) (combine (combine b153089.down b153217.down) (combine b153345.down b153473.down))))))⟩

def b153601 : PLift (covered 153601 128) := ⟨ofBlock (by decide +kernel)⟩
def b153729 : PLift (covered 153729 128) := ⟨ofBlock (by decide +kernel)⟩
def b153857 : PLift (covered 153857 128) := ⟨ofBlock (by decide +kernel)⟩
def b153985 : PLift (covered 153985 128) := ⟨ofBlock (by decide +kernel)⟩
def b154113 : PLift (covered 154113 128) := ⟨ofBlock (by decide +kernel)⟩
def b154241 : PLift (covered 154241 128) := ⟨ofBlock (by decide +kernel)⟩
def b154369 : PLift (covered 154369 128) := ⟨ofBlock (by decide +kernel)⟩
def b154497 : PLift (covered 154497 128) := ⟨ofBlock (by decide +kernel)⟩
def b154625 : PLift (covered 154625 128) := ⟨ofBlock (by decide +kernel)⟩
def b154753 : PLift (covered 154753 128) := ⟨ofBlock (by decide +kernel)⟩
def b154881 : PLift (covered 154881 128) := ⟨ofBlock (by decide +kernel)⟩
def b155009 : PLift (covered 155009 128) := ⟨ofBlock (by decide +kernel)⟩
def b155137 : PLift (covered 155137 128) := ⟨ofBlock (by decide +kernel)⟩
def b155265 : PLift (covered 155265 128) := ⟨ofBlock (by decide +kernel)⟩
def b155393 : PLift (covered 155393 128) := ⟨ofBlock (by decide +kernel)⟩
def b155521 : PLift (covered 155521 128) := ⟨ofBlock (by decide +kernel)⟩
def b155649 : PLift (covered 155649 128) := ⟨ofBlock (by decide +kernel)⟩
def b155777 : PLift (covered 155777 128) := ⟨ofBlock (by decide +kernel)⟩
def b155905 : PLift (covered 155905 128) := ⟨ofBlock (by decide +kernel)⟩
def b156033 : PLift (covered 156033 128) := ⟨ofBlock (by decide +kernel)⟩
def b156161 : PLift (covered 156161 128) := ⟨ofBlock (by decide +kernel)⟩
def b156289 : PLift (covered 156289 128) := ⟨ofBlock (by decide +kernel)⟩
def b156417 : PLift (covered 156417 128) := ⟨ofBlock (by decide +kernel)⟩
def b156545 : PLift (covered 156545 128) := ⟨ofBlock (by decide +kernel)⟩
def b156673 : PLift (covered 156673 128) := ⟨ofBlock (by decide +kernel)⟩
def b156801 : PLift (covered 156801 128) := ⟨ofBlock (by decide +kernel)⟩
def b156929 : PLift (covered 156929 128) := ⟨ofBlock (by decide +kernel)⟩
def b157057 : PLift (covered 157057 128) := ⟨ofBlock (by decide +kernel)⟩
def b157185 : PLift (covered 157185 128) := ⟨ofBlock (by decide +kernel)⟩
def b157313 : PLift (covered 157313 128) := ⟨ofBlock (by decide +kernel)⟩
def b157441 : PLift (covered 157441 128) := ⟨ofBlock (by decide +kernel)⟩
def b157569 : PLift (covered 157569 128) := ⟨ofBlock (by decide +kernel)⟩
def b157697 : PLift (covered 157697 128) := ⟨ofBlock (by decide +kernel)⟩
def b157825 : PLift (covered 157825 128) := ⟨ofBlock (by decide +kernel)⟩
def b157953 : PLift (covered 157953 128) := ⟨ofBlock (by decide +kernel)⟩
def b158081 : PLift (covered 158081 128) := ⟨ofBlock (by decide +kernel)⟩
def b158209 : PLift (covered 158209 128) := ⟨ofBlock (by decide +kernel)⟩
def b158337 : PLift (covered 158337 128) := ⟨ofBlock (by decide +kernel)⟩
def b158465 : PLift (covered 158465 128) := ⟨ofBlock (by decide +kernel)⟩
def b158593 : PLift (covered 158593 128) := ⟨ofBlock (by decide +kernel)⟩
def b158721 : PLift (covered 158721 128) := ⟨ofBlock (by decide +kernel)⟩
def b158849 : PLift (covered 158849 128) := ⟨ofBlock (by decide +kernel)⟩
def b158977 : PLift (covered 158977 128) := ⟨ofBlock (by decide +kernel)⟩
def b159105 : PLift (covered 159105 128) := ⟨ofBlock (by decide +kernel)⟩
def b159233 : PLift (covered 159233 128) := ⟨ofBlock (by decide +kernel)⟩
def b159361 : PLift (covered 159361 128) := ⟨ofBlock (by decide +kernel)⟩
def b159489 : PLift (covered 159489 128) := ⟨ofBlock (by decide +kernel)⟩
def b159617 : PLift (covered 159617 128) := ⟨ofBlock (by decide +kernel)⟩
def b159745 : PLift (covered 159745 128) := ⟨ofBlock (by decide +kernel)⟩
def b159873 : PLift (covered 159873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r153601 : PLift (covered 153601 6400) := ⟨(combine (combine (combine (combine (combine b153601.down (combine b153729.down b153857.down)) (combine b153985.down (combine b154113.down b154241.down))) (combine (combine b154369.down (combine b154497.down b154625.down)) (combine b154753.down (combine b154881.down b155009.down)))) (combine (combine (combine b155137.down (combine b155265.down b155393.down)) (combine b155521.down (combine b155649.down b155777.down))) (combine (combine b155905.down (combine b156033.down b156161.down)) (combine (combine b156289.down b156417.down) (combine b156545.down b156673.down))))) (combine (combine (combine (combine b156801.down (combine b156929.down b157057.down)) (combine b157185.down (combine b157313.down b157441.down))) (combine (combine b157569.down (combine b157697.down b157825.down)) (combine b157953.down (combine b158081.down b158209.down)))) (combine (combine (combine b158337.down (combine b158465.down b158593.down)) (combine b158721.down (combine b158849.down b158977.down))) (combine (combine b159105.down (combine b159233.down b159361.down)) (combine (combine b159489.down b159617.down) (combine b159745.down b159873.down))))))⟩

def b160001 : PLift (covered 160001 128) := ⟨ofBlock (by decide +kernel)⟩
def b160129 : PLift (covered 160129 128) := ⟨ofBlock (by decide +kernel)⟩
def b160257 : PLift (covered 160257 128) := ⟨ofBlock (by decide +kernel)⟩
def b160385 : PLift (covered 160385 128) := ⟨ofBlock (by decide +kernel)⟩
def b160513 : PLift (covered 160513 128) := ⟨ofBlock (by decide +kernel)⟩
def b160641 : PLift (covered 160641 128) := ⟨ofBlock (by decide +kernel)⟩
def b160769 : PLift (covered 160769 128) := ⟨ofBlock (by decide +kernel)⟩
def b160897 : PLift (covered 160897 128) := ⟨ofBlock (by decide +kernel)⟩
def b161025 : PLift (covered 161025 128) := ⟨ofBlock (by decide +kernel)⟩
def b161153 : PLift (covered 161153 128) := ⟨ofBlock (by decide +kernel)⟩
def b161281 : PLift (covered 161281 128) := ⟨ofBlock (by decide +kernel)⟩
def b161409 : PLift (covered 161409 128) := ⟨ofBlock (by decide +kernel)⟩
def b161537 : PLift (covered 161537 128) := ⟨ofBlock (by decide +kernel)⟩
def b161665 : PLift (covered 161665 128) := ⟨ofBlock (by decide +kernel)⟩
def b161793 : PLift (covered 161793 128) := ⟨ofBlock (by decide +kernel)⟩
def b161921 : PLift (covered 161921 128) := ⟨ofBlock (by decide +kernel)⟩
def b162049 : PLift (covered 162049 128) := ⟨ofBlock (by decide +kernel)⟩
def b162177 : PLift (covered 162177 128) := ⟨ofBlock (by decide +kernel)⟩
def b162305 : PLift (covered 162305 128) := ⟨ofBlock (by decide +kernel)⟩
def b162433 : PLift (covered 162433 128) := ⟨ofBlock (by decide +kernel)⟩
def b162561 : PLift (covered 162561 128) := ⟨ofBlock (by decide +kernel)⟩
def b162689 : PLift (covered 162689 128) := ⟨ofBlock (by decide +kernel)⟩
def b162817 : PLift (covered 162817 128) := ⟨ofBlock (by decide +kernel)⟩
def b162945 : PLift (covered 162945 128) := ⟨ofBlock (by decide +kernel)⟩
def b163073 : PLift (covered 163073 128) := ⟨ofBlock (by decide +kernel)⟩
def b163201 : PLift (covered 163201 128) := ⟨ofBlock (by decide +kernel)⟩
def b163329 : PLift (covered 163329 128) := ⟨ofBlock (by decide +kernel)⟩
def b163457 : PLift (covered 163457 128) := ⟨ofBlock (by decide +kernel)⟩
def b163585 : PLift (covered 163585 128) := ⟨ofBlock (by decide +kernel)⟩
def b163713 : PLift (covered 163713 128) := ⟨ofBlock (by decide +kernel)⟩
def b163841 : PLift (covered 163841 128) := ⟨ofBlock (by decide +kernel)⟩
def b163969 : PLift (covered 163969 128) := ⟨ofBlock (by decide +kernel)⟩
def b164097 : PLift (covered 164097 128) := ⟨ofBlock (by decide +kernel)⟩
def b164225 : PLift (covered 164225 128) := ⟨ofBlock (by decide +kernel)⟩
def b164353 : PLift (covered 164353 128) := ⟨ofBlock (by decide +kernel)⟩
def b164481 : PLift (covered 164481 128) := ⟨ofBlock (by decide +kernel)⟩
def b164609 : PLift (covered 164609 128) := ⟨ofBlock (by decide +kernel)⟩
def b164737 : PLift (covered 164737 128) := ⟨ofBlock (by decide +kernel)⟩
def b164865 : PLift (covered 164865 128) := ⟨ofBlock (by decide +kernel)⟩
def b164993 : PLift (covered 164993 128) := ⟨ofBlock (by decide +kernel)⟩
def b165121 : PLift (covered 165121 128) := ⟨ofBlock (by decide +kernel)⟩
def b165249 : PLift (covered 165249 128) := ⟨ofBlock (by decide +kernel)⟩
def b165377 : PLift (covered 165377 128) := ⟨ofBlock (by decide +kernel)⟩
def b165505 : PLift (covered 165505 128) := ⟨ofBlock (by decide +kernel)⟩
def b165633 : PLift (covered 165633 128) := ⟨ofBlock (by decide +kernel)⟩
def b165761 : PLift (covered 165761 128) := ⟨ofBlock (by decide +kernel)⟩
def b165889 : PLift (covered 165889 128) := ⟨ofBlock (by decide +kernel)⟩
def b166017 : PLift (covered 166017 128) := ⟨ofBlock (by decide +kernel)⟩
def b166145 : PLift (covered 166145 128) := ⟨ofBlock (by decide +kernel)⟩
def b166273 : PLift (covered 166273 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r160001 : PLift (covered 160001 6400) := ⟨(combine (combine (combine (combine (combine b160001.down (combine b160129.down b160257.down)) (combine b160385.down (combine b160513.down b160641.down))) (combine (combine b160769.down (combine b160897.down b161025.down)) (combine b161153.down (combine b161281.down b161409.down)))) (combine (combine (combine b161537.down (combine b161665.down b161793.down)) (combine b161921.down (combine b162049.down b162177.down))) (combine (combine b162305.down (combine b162433.down b162561.down)) (combine (combine b162689.down b162817.down) (combine b162945.down b163073.down))))) (combine (combine (combine (combine b163201.down (combine b163329.down b163457.down)) (combine b163585.down (combine b163713.down b163841.down))) (combine (combine b163969.down (combine b164097.down b164225.down)) (combine b164353.down (combine b164481.down b164609.down)))) (combine (combine (combine b164737.down (combine b164865.down b164993.down)) (combine b165121.down (combine b165249.down b165377.down))) (combine (combine b165505.down (combine b165633.down b165761.down)) (combine (combine b165889.down b166017.down) (combine b166145.down b166273.down))))))⟩

def b166401 : PLift (covered 166401 128) := ⟨ofBlock (by decide +kernel)⟩
def b166529 : PLift (covered 166529 128) := ⟨ofBlock (by decide +kernel)⟩
def b166657 : PLift (covered 166657 128) := ⟨ofBlock (by decide +kernel)⟩
def b166785 : PLift (covered 166785 128) := ⟨ofBlock (by decide +kernel)⟩
def b166913 : PLift (covered 166913 128) := ⟨ofBlock (by decide +kernel)⟩
def b167041 : PLift (covered 167041 128) := ⟨ofBlock (by decide +kernel)⟩
def b167169 : PLift (covered 167169 128) := ⟨ofBlock (by decide +kernel)⟩
def b167297 : PLift (covered 167297 128) := ⟨ofBlock (by decide +kernel)⟩
def b167425 : PLift (covered 167425 128) := ⟨ofBlock (by decide +kernel)⟩
def b167553 : PLift (covered 167553 128) := ⟨ofBlock (by decide +kernel)⟩
def b167681 : PLift (covered 167681 128) := ⟨ofBlock (by decide +kernel)⟩
def b167809 : PLift (covered 167809 128) := ⟨ofBlock (by decide +kernel)⟩
def b167937 : PLift (covered 167937 128) := ⟨ofBlock (by decide +kernel)⟩
def b168065 : PLift (covered 168065 128) := ⟨ofBlock (by decide +kernel)⟩
def b168193 : PLift (covered 168193 128) := ⟨ofBlock (by decide +kernel)⟩
def b168321 : PLift (covered 168321 128) := ⟨ofBlock (by decide +kernel)⟩
def b168449 : PLift (covered 168449 128) := ⟨ofBlock (by decide +kernel)⟩
def b168577 : PLift (covered 168577 128) := ⟨ofBlock (by decide +kernel)⟩
def b168705 : PLift (covered 168705 128) := ⟨ofBlock (by decide +kernel)⟩
def b168833 : PLift (covered 168833 128) := ⟨ofBlock (by decide +kernel)⟩
def b168961 : PLift (covered 168961 128) := ⟨ofBlock (by decide +kernel)⟩
def b169089 : PLift (covered 169089 128) := ⟨ofBlock (by decide +kernel)⟩
def b169217 : PLift (covered 169217 128) := ⟨ofBlock (by decide +kernel)⟩
def b169345 : PLift (covered 169345 128) := ⟨ofBlock (by decide +kernel)⟩
def b169473 : PLift (covered 169473 128) := ⟨ofBlock (by decide +kernel)⟩
def b169601 : PLift (covered 169601 128) := ⟨ofBlock (by decide +kernel)⟩
def b169729 : PLift (covered 169729 128) := ⟨ofBlock (by decide +kernel)⟩
def b169857 : PLift (covered 169857 128) := ⟨ofBlock (by decide +kernel)⟩
def b169985 : PLift (covered 169985 128) := ⟨ofBlock (by decide +kernel)⟩
def b170113 : PLift (covered 170113 128) := ⟨ofBlock (by decide +kernel)⟩
def b170241 : PLift (covered 170241 128) := ⟨ofBlock (by decide +kernel)⟩
def b170369 : PLift (covered 170369 128) := ⟨ofBlock (by decide +kernel)⟩
def b170497 : PLift (covered 170497 128) := ⟨ofBlock (by decide +kernel)⟩
def b170625 : PLift (covered 170625 128) := ⟨ofBlock (by decide +kernel)⟩
def b170753 : PLift (covered 170753 128) := ⟨ofBlock (by decide +kernel)⟩
def b170881 : PLift (covered 170881 128) := ⟨ofBlock (by decide +kernel)⟩
def b171009 : PLift (covered 171009 128) := ⟨ofBlock (by decide +kernel)⟩
def b171137 : PLift (covered 171137 128) := ⟨ofBlock (by decide +kernel)⟩
def b171265 : PLift (covered 171265 128) := ⟨ofBlock (by decide +kernel)⟩
def b171393 : PLift (covered 171393 128) := ⟨ofBlock (by decide +kernel)⟩
def b171521 : PLift (covered 171521 128) := ⟨ofBlock (by decide +kernel)⟩
def b171649 : PLift (covered 171649 128) := ⟨ofBlock (by decide +kernel)⟩
def b171777 : PLift (covered 171777 128) := ⟨ofBlock (by decide +kernel)⟩
def b171905 : PLift (covered 171905 128) := ⟨ofBlock (by decide +kernel)⟩
def b172033 : PLift (covered 172033 128) := ⟨ofBlock (by decide +kernel)⟩
def b172161 : PLift (covered 172161 128) := ⟨ofBlock (by decide +kernel)⟩
def b172289 : PLift (covered 172289 128) := ⟨ofBlock (by decide +kernel)⟩
def b172417 : PLift (covered 172417 128) := ⟨ofBlock (by decide +kernel)⟩
def b172545 : PLift (covered 172545 128) := ⟨ofBlock (by decide +kernel)⟩
def b172673 : PLift (covered 172673 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r166401 : PLift (covered 166401 6400) := ⟨(combine (combine (combine (combine (combine b166401.down (combine b166529.down b166657.down)) (combine b166785.down (combine b166913.down b167041.down))) (combine (combine b167169.down (combine b167297.down b167425.down)) (combine b167553.down (combine b167681.down b167809.down)))) (combine (combine (combine b167937.down (combine b168065.down b168193.down)) (combine b168321.down (combine b168449.down b168577.down))) (combine (combine b168705.down (combine b168833.down b168961.down)) (combine (combine b169089.down b169217.down) (combine b169345.down b169473.down))))) (combine (combine (combine (combine b169601.down (combine b169729.down b169857.down)) (combine b169985.down (combine b170113.down b170241.down))) (combine (combine b170369.down (combine b170497.down b170625.down)) (combine b170753.down (combine b170881.down b171009.down)))) (combine (combine (combine b171137.down (combine b171265.down b171393.down)) (combine b171521.down (combine b171649.down b171777.down))) (combine (combine b171905.down (combine b172033.down b172161.down)) (combine (combine b172289.down b172417.down) (combine b172545.down b172673.down))))))⟩

def b172801 : PLift (covered 172801 128) := ⟨ofBlock (by decide +kernel)⟩
def b172929 : PLift (covered 172929 128) := ⟨ofBlock (by decide +kernel)⟩
def b173057 : PLift (covered 173057 128) := ⟨ofBlock (by decide +kernel)⟩
def b173185 : PLift (covered 173185 128) := ⟨ofBlock (by decide +kernel)⟩
def b173313 : PLift (covered 173313 128) := ⟨ofBlock (by decide +kernel)⟩
def b173441 : PLift (covered 173441 128) := ⟨ofBlock (by decide +kernel)⟩
def b173569 : PLift (covered 173569 128) := ⟨ofBlock (by decide +kernel)⟩
def b173697 : PLift (covered 173697 128) := ⟨ofBlock (by decide +kernel)⟩
def b173825 : PLift (covered 173825 128) := ⟨ofBlock (by decide +kernel)⟩
def b173953 : PLift (covered 173953 128) := ⟨ofBlock (by decide +kernel)⟩
def b174081 : PLift (covered 174081 128) := ⟨ofBlock (by decide +kernel)⟩
def b174209 : PLift (covered 174209 128) := ⟨ofBlock (by decide +kernel)⟩
def b174337 : PLift (covered 174337 128) := ⟨ofBlock (by decide +kernel)⟩
def b174465 : PLift (covered 174465 128) := ⟨ofBlock (by decide +kernel)⟩
def b174593 : PLift (covered 174593 128) := ⟨ofBlock (by decide +kernel)⟩
def b174721 : PLift (covered 174721 128) := ⟨ofBlock (by decide +kernel)⟩
def b174849 : PLift (covered 174849 128) := ⟨ofBlock (by decide +kernel)⟩
def b174977 : PLift (covered 174977 128) := ⟨ofBlock (by decide +kernel)⟩
def b175105 : PLift (covered 175105 128) := ⟨ofBlock (by decide +kernel)⟩
def b175233 : PLift (covered 175233 128) := ⟨ofBlock (by decide +kernel)⟩
def b175361 : PLift (covered 175361 128) := ⟨ofBlock (by decide +kernel)⟩
def b175489 : PLift (covered 175489 128) := ⟨ofBlock (by decide +kernel)⟩
def b175617 : PLift (covered 175617 128) := ⟨ofBlock (by decide +kernel)⟩
def b175745 : PLift (covered 175745 128) := ⟨ofBlock (by decide +kernel)⟩
def b175873 : PLift (covered 175873 128) := ⟨ofBlock (by decide +kernel)⟩
def b176001 : PLift (covered 176001 128) := ⟨ofBlock (by decide +kernel)⟩
def b176129 : PLift (covered 176129 128) := ⟨ofBlock (by decide +kernel)⟩
def b176257 : PLift (covered 176257 128) := ⟨ofBlock (by decide +kernel)⟩
def b176385 : PLift (covered 176385 128) := ⟨ofBlock (by decide +kernel)⟩
def b176513 : PLift (covered 176513 128) := ⟨ofBlock (by decide +kernel)⟩
def b176641 : PLift (covered 176641 128) := ⟨ofBlock (by decide +kernel)⟩
def b176769 : PLift (covered 176769 128) := ⟨ofBlock (by decide +kernel)⟩
def b176897 : PLift (covered 176897 128) := ⟨ofBlock (by decide +kernel)⟩
def b177025 : PLift (covered 177025 128) := ⟨ofBlock (by decide +kernel)⟩
def b177153 : PLift (covered 177153 128) := ⟨ofBlock (by decide +kernel)⟩
def b177281 : PLift (covered 177281 128) := ⟨ofBlock (by decide +kernel)⟩
def b177409 : PLift (covered 177409 128) := ⟨ofBlock (by decide +kernel)⟩
def b177537 : PLift (covered 177537 128) := ⟨ofBlock (by decide +kernel)⟩
def b177665 : PLift (covered 177665 128) := ⟨ofBlock (by decide +kernel)⟩
def b177793 : PLift (covered 177793 128) := ⟨ofBlock (by decide +kernel)⟩
def b177921 : PLift (covered 177921 128) := ⟨ofBlock (by decide +kernel)⟩
def b178049 : PLift (covered 178049 128) := ⟨ofBlock (by decide +kernel)⟩
def b178177 : PLift (covered 178177 128) := ⟨ofBlock (by decide +kernel)⟩
def b178305 : PLift (covered 178305 128) := ⟨ofBlock (by decide +kernel)⟩
def b178433 : PLift (covered 178433 128) := ⟨ofBlock (by decide +kernel)⟩
def b178561 : PLift (covered 178561 128) := ⟨ofBlock (by decide +kernel)⟩
def b178689 : PLift (covered 178689 128) := ⟨ofBlock (by decide +kernel)⟩
def b178817 : PLift (covered 178817 128) := ⟨ofBlock (by decide +kernel)⟩
def b178945 : PLift (covered 178945 128) := ⟨ofBlock (by decide +kernel)⟩
def b179073 : PLift (covered 179073 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r172801 : PLift (covered 172801 6400) := ⟨(combine (combine (combine (combine (combine b172801.down (combine b172929.down b173057.down)) (combine b173185.down (combine b173313.down b173441.down))) (combine (combine b173569.down (combine b173697.down b173825.down)) (combine b173953.down (combine b174081.down b174209.down)))) (combine (combine (combine b174337.down (combine b174465.down b174593.down)) (combine b174721.down (combine b174849.down b174977.down))) (combine (combine b175105.down (combine b175233.down b175361.down)) (combine (combine b175489.down b175617.down) (combine b175745.down b175873.down))))) (combine (combine (combine (combine b176001.down (combine b176129.down b176257.down)) (combine b176385.down (combine b176513.down b176641.down))) (combine (combine b176769.down (combine b176897.down b177025.down)) (combine b177153.down (combine b177281.down b177409.down)))) (combine (combine (combine b177537.down (combine b177665.down b177793.down)) (combine b177921.down (combine b178049.down b178177.down))) (combine (combine b178305.down (combine b178433.down b178561.down)) (combine (combine b178689.down b178817.down) (combine b178945.down b179073.down))))))⟩

def b179201 : PLift (covered 179201 128) := ⟨ofBlock (by decide +kernel)⟩
def b179329 : PLift (covered 179329 128) := ⟨ofBlock (by decide +kernel)⟩
def b179457 : PLift (covered 179457 128) := ⟨ofBlock (by decide +kernel)⟩
def b179585 : PLift (covered 179585 128) := ⟨ofBlock (by decide +kernel)⟩
def b179713 : PLift (covered 179713 128) := ⟨ofBlock (by decide +kernel)⟩
def b179841 : PLift (covered 179841 128) := ⟨ofBlock (by decide +kernel)⟩
def b179969 : PLift (covered 179969 128) := ⟨ofBlock (by decide +kernel)⟩
def b180097 : PLift (covered 180097 128) := ⟨ofBlock (by decide +kernel)⟩
def b180225 : PLift (covered 180225 128) := ⟨ofBlock (by decide +kernel)⟩
def b180353 : PLift (covered 180353 128) := ⟨ofBlock (by decide +kernel)⟩
def b180481 : PLift (covered 180481 128) := ⟨ofBlock (by decide +kernel)⟩
def b180609 : PLift (covered 180609 128) := ⟨ofBlock (by decide +kernel)⟩
def b180737 : PLift (covered 180737 128) := ⟨ofBlock (by decide +kernel)⟩
def b180865 : PLift (covered 180865 128) := ⟨ofBlock (by decide +kernel)⟩
def b180993 : PLift (covered 180993 128) := ⟨ofBlock (by decide +kernel)⟩
def b181121 : PLift (covered 181121 128) := ⟨ofBlock (by decide +kernel)⟩
def b181249 : PLift (covered 181249 128) := ⟨ofBlock (by decide +kernel)⟩
def b181377 : PLift (covered 181377 128) := ⟨ofBlock (by decide +kernel)⟩
def b181505 : PLift (covered 181505 128) := ⟨ofBlock (by decide +kernel)⟩
def b181633 : PLift (covered 181633 128) := ⟨ofBlock (by decide +kernel)⟩
def b181761 : PLift (covered 181761 128) := ⟨ofBlock (by decide +kernel)⟩
def b181889 : PLift (covered 181889 128) := ⟨ofBlock (by decide +kernel)⟩
def b182017 : PLift (covered 182017 128) := ⟨ofBlock (by decide +kernel)⟩
def b182145 : PLift (covered 182145 128) := ⟨ofBlock (by decide +kernel)⟩
def b182273 : PLift (covered 182273 128) := ⟨ofBlock (by decide +kernel)⟩
def b182401 : PLift (covered 182401 128) := ⟨ofBlock (by decide +kernel)⟩
def b182529 : PLift (covered 182529 128) := ⟨ofBlock (by decide +kernel)⟩
def b182657 : PLift (covered 182657 128) := ⟨ofBlock (by decide +kernel)⟩
def b182785 : PLift (covered 182785 128) := ⟨ofBlock (by decide +kernel)⟩
def b182913 : PLift (covered 182913 128) := ⟨ofBlock (by decide +kernel)⟩
def b183041 : PLift (covered 183041 128) := ⟨ofBlock (by decide +kernel)⟩
def b183169 : PLift (covered 183169 128) := ⟨ofBlock (by decide +kernel)⟩
def b183297 : PLift (covered 183297 128) := ⟨ofBlock (by decide +kernel)⟩
def b183425 : PLift (covered 183425 128) := ⟨ofBlock (by decide +kernel)⟩
def b183553 : PLift (covered 183553 128) := ⟨ofBlock (by decide +kernel)⟩
def b183681 : PLift (covered 183681 128) := ⟨ofBlock (by decide +kernel)⟩
def b183809 : PLift (covered 183809 128) := ⟨ofBlock (by decide +kernel)⟩
def b183937 : PLift (covered 183937 128) := ⟨ofBlock (by decide +kernel)⟩
def b184065 : PLift (covered 184065 128) := ⟨ofBlock (by decide +kernel)⟩
def b184193 : PLift (covered 184193 128) := ⟨ofBlock (by decide +kernel)⟩
def b184321 : PLift (covered 184321 128) := ⟨ofBlock (by decide +kernel)⟩
def b184449 : PLift (covered 184449 128) := ⟨ofBlock (by decide +kernel)⟩
def b184577 : PLift (covered 184577 128) := ⟨ofBlock (by decide +kernel)⟩
def b184705 : PLift (covered 184705 128) := ⟨ofBlock (by decide +kernel)⟩
def b184833 : PLift (covered 184833 128) := ⟨ofBlock (by decide +kernel)⟩
def b184961 : PLift (covered 184961 128) := ⟨ofBlock (by decide +kernel)⟩
def b185089 : PLift (covered 185089 128) := ⟨ofBlock (by decide +kernel)⟩
def b185217 : PLift (covered 185217 128) := ⟨ofBlock (by decide +kernel)⟩
def b185345 : PLift (covered 185345 128) := ⟨ofBlock (by decide +kernel)⟩
def b185473 : PLift (covered 185473 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r179201 : PLift (covered 179201 6400) := ⟨(combine (combine (combine (combine (combine b179201.down (combine b179329.down b179457.down)) (combine b179585.down (combine b179713.down b179841.down))) (combine (combine b179969.down (combine b180097.down b180225.down)) (combine b180353.down (combine b180481.down b180609.down)))) (combine (combine (combine b180737.down (combine b180865.down b180993.down)) (combine b181121.down (combine b181249.down b181377.down))) (combine (combine b181505.down (combine b181633.down b181761.down)) (combine (combine b181889.down b182017.down) (combine b182145.down b182273.down))))) (combine (combine (combine (combine b182401.down (combine b182529.down b182657.down)) (combine b182785.down (combine b182913.down b183041.down))) (combine (combine b183169.down (combine b183297.down b183425.down)) (combine b183553.down (combine b183681.down b183809.down)))) (combine (combine (combine b183937.down (combine b184065.down b184193.down)) (combine b184321.down (combine b184449.down b184577.down))) (combine (combine b184705.down (combine b184833.down b184961.down)) (combine (combine b185089.down b185217.down) (combine b185345.down b185473.down))))))⟩

def b185601 : PLift (covered 185601 128) := ⟨ofBlock (by decide +kernel)⟩
def b185729 : PLift (covered 185729 128) := ⟨ofBlock (by decide +kernel)⟩
def b185857 : PLift (covered 185857 128) := ⟨ofBlock (by decide +kernel)⟩
def b185985 : PLift (covered 185985 128) := ⟨ofBlock (by decide +kernel)⟩
def b186113 : PLift (covered 186113 128) := ⟨ofBlock (by decide +kernel)⟩
def b186241 : PLift (covered 186241 128) := ⟨ofBlock (by decide +kernel)⟩
def b186369 : PLift (covered 186369 128) := ⟨ofBlock (by decide +kernel)⟩
def b186497 : PLift (covered 186497 128) := ⟨ofBlock (by decide +kernel)⟩
def b186625 : PLift (covered 186625 128) := ⟨ofBlock (by decide +kernel)⟩
def b186753 : PLift (covered 186753 128) := ⟨ofBlock (by decide +kernel)⟩
def b186881 : PLift (covered 186881 128) := ⟨ofBlock (by decide +kernel)⟩
def b187009 : PLift (covered 187009 128) := ⟨ofBlock (by decide +kernel)⟩
def b187137 : PLift (covered 187137 128) := ⟨ofBlock (by decide +kernel)⟩
def b187265 : PLift (covered 187265 128) := ⟨ofBlock (by decide +kernel)⟩
def b187393 : PLift (covered 187393 128) := ⟨ofBlock (by decide +kernel)⟩
def b187521 : PLift (covered 187521 128) := ⟨ofBlock (by decide +kernel)⟩
def b187649 : PLift (covered 187649 128) := ⟨ofBlock (by decide +kernel)⟩
def b187777 : PLift (covered 187777 128) := ⟨ofBlock (by decide +kernel)⟩
def b187905 : PLift (covered 187905 128) := ⟨ofBlock (by decide +kernel)⟩
def b188033 : PLift (covered 188033 128) := ⟨ofBlock (by decide +kernel)⟩
def b188161 : PLift (covered 188161 128) := ⟨ofBlock (by decide +kernel)⟩
def b188289 : PLift (covered 188289 128) := ⟨ofBlock (by decide +kernel)⟩
def b188417 : PLift (covered 188417 128) := ⟨ofBlock (by decide +kernel)⟩
def b188545 : PLift (covered 188545 128) := ⟨ofBlock (by decide +kernel)⟩
def b188673 : PLift (covered 188673 128) := ⟨ofBlock (by decide +kernel)⟩
def b188801 : PLift (covered 188801 128) := ⟨ofBlock (by decide +kernel)⟩
def b188929 : PLift (covered 188929 128) := ⟨ofBlock (by decide +kernel)⟩
def b189057 : PLift (covered 189057 128) := ⟨ofBlock (by decide +kernel)⟩
def b189185 : PLift (covered 189185 128) := ⟨ofBlock (by decide +kernel)⟩
def b189313 : PLift (covered 189313 128) := ⟨ofBlock (by decide +kernel)⟩
def b189441 : PLift (covered 189441 128) := ⟨ofBlock (by decide +kernel)⟩
def b189569 : PLift (covered 189569 128) := ⟨ofBlock (by decide +kernel)⟩
def b189697 : PLift (covered 189697 128) := ⟨ofBlock (by decide +kernel)⟩
def b189825 : PLift (covered 189825 128) := ⟨ofBlock (by decide +kernel)⟩
def b189953 : PLift (covered 189953 128) := ⟨ofBlock (by decide +kernel)⟩
def b190081 : PLift (covered 190081 128) := ⟨ofBlock (by decide +kernel)⟩
def b190209 : PLift (covered 190209 128) := ⟨ofBlock (by decide +kernel)⟩
def b190337 : PLift (covered 190337 128) := ⟨ofBlock (by decide +kernel)⟩
def b190465 : PLift (covered 190465 128) := ⟨ofBlock (by decide +kernel)⟩
def b190593 : PLift (covered 190593 128) := ⟨ofBlock (by decide +kernel)⟩
def b190721 : PLift (covered 190721 128) := ⟨ofBlock (by decide +kernel)⟩
def b190849 : PLift (covered 190849 128) := ⟨ofBlock (by decide +kernel)⟩
def b190977 : PLift (covered 190977 128) := ⟨ofBlock (by decide +kernel)⟩
def b191105 : PLift (covered 191105 128) := ⟨ofBlock (by decide +kernel)⟩
def b191233 : PLift (covered 191233 128) := ⟨ofBlock (by decide +kernel)⟩
def b191361 : PLift (covered 191361 128) := ⟨ofBlock (by decide +kernel)⟩
def b191489 : PLift (covered 191489 128) := ⟨ofBlock (by decide +kernel)⟩
def b191617 : PLift (covered 191617 128) := ⟨ofBlock (by decide +kernel)⟩
def b191745 : PLift (covered 191745 128) := ⟨ofBlock (by decide +kernel)⟩
def b191873 : PLift (covered 191873 128) := ⟨ofBlock (by decide +kernel)⟩
set_option maxHeartbeats 3000000 in
def r185601 : PLift (covered 185601 6400) := ⟨(combine (combine (combine (combine (combine b185601.down (combine b185729.down b185857.down)) (combine b185985.down (combine b186113.down b186241.down))) (combine (combine b186369.down (combine b186497.down b186625.down)) (combine b186753.down (combine b186881.down b187009.down)))) (combine (combine (combine b187137.down (combine b187265.down b187393.down)) (combine b187521.down (combine b187649.down b187777.down))) (combine (combine b187905.down (combine b188033.down b188161.down)) (combine (combine b188289.down b188417.down) (combine b188545.down b188673.down))))) (combine (combine (combine (combine b188801.down (combine b188929.down b189057.down)) (combine b189185.down (combine b189313.down b189441.down))) (combine (combine b189569.down (combine b189697.down b189825.down)) (combine b189953.down (combine b190081.down b190209.down)))) (combine (combine (combine b190337.down (combine b190465.down b190593.down)) (combine b190721.down (combine b190849.down b190977.down))) (combine (combine b191105.down (combine b191233.down b191361.down)) (combine (combine b191489.down b191617.down) (combine b191745.down b191873.down))))))⟩

theorem full : covered 1 192000 :=
  (combine (combine (combine (combine r1.down (combine r6401.down r12801.down)) (combine (combine r19201.down r25601.down) (combine r32001.down r38401.down))) (combine (combine (combine r44801.down r51201.down) (combine r57601.down r64001.down)) (combine (combine r70401.down r76801.down) (combine r83201.down r89601.down)))) (combine (combine (combine r96001.down (combine r102401.down r108801.down)) (combine (combine r115201.down r121601.down) (combine r128001.down r134401.down))) (combine (combine (combine r140801.down r147201.down) (combine r153601.down r160001.down)) (combine (combine r166401.down r172801.down) (combine r179201.down r185601.down)))))

end Search262985

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262985.main) := by
  intro h
  have hpos := h 4570188846 (by decide)
  unfold OMA.S_oeis_a262985.a at hpos
  obtain ⟨⟨x,y,z⟩,he⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact Search262985.exclude Search262985.full (x := x) (y := y) (z := z) he
