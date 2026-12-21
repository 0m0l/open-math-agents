import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-
Quadratic factors of the reciprocal binomial-square truncations.
The certificate uses an analytic exclusion disk plus two Horner residues
for the finite prefixes. All computations below use kernel reduction.
-/
open Polynomial

namespace BinomialDisk

noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), C ((Nat.centralBinom (n-i) : ℤ)^2) * X^i

def bin (n : ℕ) : ℕ :=
  Nat.rec 1 (fun i b => 4 * (2*i+1)^2 * b / (i+1)^2) n

-- Scaling by 16^n keeps the disk certificate integral.
def mass (n : ℕ) : ℕ := 16^n * bin n

-- Upper bound for 16 times the norm of the scaled error on |z| ≤ t / 16.
def err (t n : ℕ) : ℕ :=
  Nat.rec t (fun k e => t * (e + (256 * mass k - mass (k+1)))) n

-- Choose t with 256*c ≤ t² and a starting degree for the corresponding disk.
def radius (c : ℕ) : ℕ :=
  if c ≤ 64 then 128 else if c ≤ 144 then 192 else if c ≤ 196 then 224
  else if c ≤ 225 then 240 else if c ≤ 240 then 248
  else if c ≤ 248 then 252 else if c ≤ 252 then 254 else 255

def cutoff (c : ℕ) : ℕ :=
  if c ≤ 64 then 6 else if c ≤ 144 then 18 else if c ≤ 196 then 45
  else if c ≤ 225 then 105 else if c ≤ 240 then 238
  else if c ≤ 248 then 527 else if c ≤ 252 then 1155 else 2507

-- Primality of this modulus is unnecessary. The factor is monic.
def modulus : ℕ := 2305843009213693951

def residue (b : ℤ) : ℕ := ((-b) % modulus).toNat

-- Remainder u + v X modulo X² - a X - c, and a flag accumulating nonvanishing
-- from degree three onward. Both u and v are reduced after every update.
def scan (a c n : ℕ) : ℕ × ℕ × Bool :=
  Nat.rec (1, 0, true) (fun k s =>
    let u := (bin (k+1) % modulus + c*s.2.1) % modulus
    let v := (s.1 + a*s.2.1) % modulus
    (u,v,s.2.2 && (decide (k < 2) || u != 0 || v != 0))) n

-- The rectangular grid parametrizes the two even coefficients.
def test (i j : ℕ) : Bool :=
  let b := (i:ℤ) * 2 - 30
  let c := (j:ℤ) * 2 - 254
  (scan (residue b) (residue c) (cutoff c.natAbs)).2.2

def segment (i j cnt : ℕ) : Bool :=
  Nat.rec true (fun k ok => ok && test i (j+k)) cnt

lemma bin_step (n : ℕ) : bin (n+1) = 4 * (2*n+1)^2 * bin n / (n+1)^2 := rfl

lemma bin_eq (n : ℕ) : bin n = n.centralBinom ^ 2 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [bin_step, h]
    symm
    apply Nat.eq_div_of_mul_eq_left (by positivity)
    have e := congrArg (fun x : ℕ => x ^ 2) (Nat.succ_mul_centralBinom_succ n)
    nlinarith only [e]

lemma mass_step (n : ℕ) :
    (n+1)^2 * mass (n+1) = 64 * (2*n+1)^2 * mass n := by
  unfold mass
  rw [bin_eq, bin_eq]
  calc
    _ = 16^(n+1) * ((n+1) * (n+1).centralBinom)^2 := by ring
    _ = _ := by rw [Nat.succ_mul_centralBinom_succ]; ring

lemma mass_pos (n : ℕ) : 0 < mass n := by
  have h := Nat.centralBinom_pos n
  rw [mass, bin_eq]
  positivity

lemma mass_le (n : ℕ) : mass (n+1) ≤ 256 * mass n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
  rw [mass_step, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le n])

lemma err_step (t n : ℕ) :
    err t (n+1) = t * (err t n + (256 * mass n - mass (n+1))) := rfl

-- Once the error is smaller than the main term, the coefficient ratio
-- keeps the bound strict at all subsequent degrees.
set_option maxHeartbeats 2000000 in
lemma propagate (t n : ℕ) (ht : t < 256) (h : 2*t ≤ (256-t)*n)
    (he : err t n < 256 * mass n) : err t (n+1) < 256 * mass (n+1) := by
  have hmul : 512 * t * mass n < (256+t)*mass (n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (n+1)^2)
    rw [← mul_assoc, mul_left_comm ((n+1)^2) (256+t), mass_step, ← mul_assoc (256+t)]
    apply Nat.mul_lt_mul_of_pos_right _ (mass_pos n)
    have h1 : (n+2)*t ≤ 256*n := by
      have h' := Nat.sub_add_cancel ht.le
      nlinarith [congrArg (fun x : ℕ => x*n) h']
    nlinarith only [Nat.mul_le_mul_right (n+1) h1, Nat.zero_le t]
  rw [err_step]
  have e := Nat.sub_add_cancel (mass_le n)
  nlinarith only [hmul, Nat.mul_le_mul_left t he.le, congrArg (fun x : ℕ => t*x) e]

lemma beyond (t N n : ℕ) (ht : t < 256) (h : 2*t ≤ (256-t)*N)
    (he : err t N < 256 * mass N) (hn : N ≤ n) :
    err t n < 256 * mass n := by
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n hi ih => exact propagate t n ht (h.trans (Nat.mul_le_mul_left _ hi)) ih

lemma F_step (i : ℕ) : F (i+1) = X * F i + C ((bin (i+1) : ℤ)) := by
  unfold F
  rw [Finset.sum_range_succ', Finset.mul_sum, bin_eq]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  · simp

-- The weight difference 256 * mass n - mass (n+1) is nonnegative.
-- Passing from n to n+1 thus costs a single triangle inequality.
noncomputable def errorAt (n : ℕ) (z : ℂ) : ℂ :=
  (16-z) * 16^n * aeval z (F n) - 16 * mass n

set_option maxHeartbeats 2000000 in
lemma error_step (n : ℕ) (z : ℂ) :
    errorAt (n+1) z =
      z * (16 * errorAt n z + ((256 * mass n - mass (n+1) : ℕ) : ℂ)) := by
  rw [Nat.cast_sub (mass_le n)]
  simp only [errorAt, F_step, map_add, map_mul, aeval_X, map_natCast, mass, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, pow_succ]
  ring

set_option maxHeartbeats 2000000 in
lemma error_norm (n t : ℕ) (z : ℂ) (hz : 16 * ‖z‖ ≤ t) :
    16 * ‖errorAt n z‖ ≤ err t n := by
  induction n with
  | zero =>
    have h : errorAt 0 z = -z := by
      simp [errorAt, F, show mass 0 = 1 by rfl]
    rw [h, norm_neg]
    exact hz
  | succ n ih =>
    let d := 256 * mass n - mass (n+1)
    have h : ‖16 * errorAt n z + (d:ℂ)‖ ≤ (err t n:ℝ) + d := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, show ‖(16:ℂ)‖ = 16 by norm_num]
      exact add_le_add_left ih _
    rw [error_step, norm_mul, ← mul_assoc, err_step, Nat.cast_mul, Nat.cast_add]
    exact mul_le_mul hz h (norm_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 2000000 in
lemma escape (n c : ℕ) (hc : c ≤ 254) (hn : cutoff c ≤ n) (z : ℂ)
    (hz : ‖z‖ ^ 2 ≤ (c:ℝ)) (hseed : err (radius c) (cutoff c) < 256 * mass (cutoff c)) :
    aeval z (F n) ≠ 0 := by
  have limits : radius c < 256 ∧ 2 * radius c ≤ (256 - radius c) * cutoff c ∧
      256 * c ≤ (radius c)^2 := by
    unfold radius cutoff
    split_ifs <;> norm_num <;> omega
  have hsize : 16 * ‖z‖ ≤ (radius c:ℝ) := by
    have hr : 256 * (c:ℝ) ≤ (radius c:ℝ) ^ 2 := by exact_mod_cast limits.2.2
    nlinarith [Nat.cast_nonneg (α := ℝ) (radius c)]
  have he : (err (radius c) n : ℝ) < 256 * (mass n:ℝ) := by
    exact_mod_cast beyond (radius c) (cutoff c) n limits.1 limits.2.1 hseed hn
  have bad := (error_norm n _ z hsize).trans_lt he
  intro h
  rw [errorAt, h, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_natCast] at bad
  norm_num at bad
  linarith

lemma segment_ok (i j l : ℕ) (h : segment i 0 l = true) (hj : j < l) : test i j = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    change (segment i 0 l && test i (0+l)) = true at h
    rw [Bool.and_eq_true, zero_add] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact h.2
    · exact ih h.1 hlt

lemma scan_step (a c k : ℕ) :
    scan a c (k+1) =
    let s := scan a c k
    let u := (bin (k+1) % modulus + c*s.2.1) % modulus
    let v := (s.1 + a*s.2.1) % modulus
    (u,v,s.2.2 && (decide (k < 2) || u != 0 || v != 0)) := rfl

lemma scan_ok (a c n l : ℕ) (h : (scan a c l).2.2 = true) (hn : 3 ≤ n) (hl : n ≤ l) :
    (scan a c n).1 ≠ 0 ∨ (scan a c n).2.1 ≠ 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [scan_step] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le hl with he | hlt
    · subst n
      rw [scan_step]
      rcases h.2 with (ha | ha) | ha
      · omega
      · exact .inl ha
      · exact .inr ha
    · exact ih h.1 (by omega)

lemma scan_range (a c n : ℕ) :
    (scan a c n).1 < modulus ∧ (scan a c n).2.1 < modulus := by
  cases n with
  | zero => exact ⟨by change 1 < modulus; decide, by change 0 < modulus; decide⟩
  | succ n =>
    rw [scan_step]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

lemma residue_cast (a : ℤ) : (residue a : ZMod modulus) = -(a : ZMod modulus) := by
  have h : (0:ℤ) ≤ -a % (modulus:ℤ) := Int.emod_nonneg _ (by decide)
  unfold residue
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod, Int.cast_neg]

set_option maxHeartbeats 2000000 in
lemma shape {A : ℤ[X]} (ha : A.Monic) (hd : A.natDegree = 2) :
    A = X^2 + C (A.coeff 1) * X + C (A.coeff 0) := by
  have h2 := ha.coeff_natDegree
  rw [hd] at h2
  have e := A.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2, pow_zero, pow_one,
    map_one, one_mul, mul_one, zero_add] at e
  exact e.trans (by ring)

abbrev Z := ZMod modulus

set_option maxHeartbeats 2000000 in
lemma horner_residue (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2)
    (a c : ℕ) (ha' : a = residue (A.coeff 1)) (hc' : c = residue (A.coeff 0)) (n : ℕ) :
    A.map (Int.castRingHom Z) ∣ (F n).map (Int.castRingHom Z) -
      (C ((scan a c n).1 : Z) + C ((scan a c n).2.1 : Z) * X) := by
  let f := Int.castRingHom Z
  have he : A.map f = X^2 - C (a:Z)*X - C (c:Z) := by
    have e := congrArg (fun p : ℤ[X] => p.map f) (shape ha hd)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] at e
    rw [ha', hc', residue_cast, residue_cast]
    simpa [sub_eq_add_neg, f, neg_mul] using e
  induction n with
  | zero =>
    change A.map f ∣ (F 0).map f - (C (↑(1:ℕ) : Z) + C (↑(0:ℕ) : Z) * X)
    simp [F]
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    let u := (scan a c n).1
    let v := (scan a c n).2.1
    refine ⟨X*Q+C (v:Z), ?_⟩
    have hh : (F n).map f = A.map f * Q + (C (u : Z) + C (v : Z)*X) :=
      sub_eq_iff_eq_add.mp hQ
    rw [scan_step, F_step]
    change (X*F n + C (bin (n+1):ℤ)).map f -
      (C (↑((bin (n+1) % modulus + c*v) % modulus) : Z) +
        C (↑((u+a*v) % modulus) : Z)*X) = A.map f * _
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, hh, he]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, map_natCast, map_add, map_mul]
    ring

set_option maxHeartbeats 2000000 in
lemma scan_excludes (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2)
    (n : ℕ) (h : A ∣ F n) :
    let s := scan (residue (A.coeff 1)) (residue (A.coeff 0)) n
    s.1 = 0 ∧ s.2.1 = 0 := by
  let _ : Fact (1 < modulus) := ⟨by decide⟩
  let a := residue (A.coeff 1)
  let c := residue (A.coeff 0)
  let u := (scan a c n).1
  let v := (scan a c n).2.1
  let f := Int.castRingHom Z
  have h1 : A.map f ∣ (F n).map f := by
    obtain ⟨Q,hQ⟩ := h
    exact ⟨Q.map f, by rw [hQ, Polynomial.map_mul]⟩
  have h2 : A.map f ∣ C (u:Z) + C (v:Z)*X := by
    simpa only [f, sub_sub_cancel] using dvd_sub h1 (horner_residue A ha hd a c rfl rfl n)
  let P : Z[X] := C (u:Z) + C (v:Z)*X
  have deg : P.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hz : P = 0 := by
    obtain ⟨Q,hQ⟩ := h2
    change P = A.map f * Q at hQ
    by_cases hq : Q = 0
    · rw [hQ, hq, mul_zero]
    rw [hQ, (ha.map f).natDegree_mul' hq, ha.natDegree_map, hd] at deg
    omega
  have cast0 : (u:Z) = 0 := by
    simpa [P] using congrArg (fun p : Z[X] => p.coeff 0) hz
  have cast1 : (v:Z) = 0 := by
    simpa [P, coeff_C_mul] using congrArg (fun p : Z[X] => p.coeff 1) hz
  have lt := scan_range a c n
  have eqzero (i : ℕ) (hi : i < modulus) (e : (i:Z) = 0) : i = 0 := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] using
      congrArg ZMod.val e
  exact ⟨eqzero u lt.1 cast0, eqzero v lt.2 cast1⟩

-- Source: @shayan621993, Left to Solve team note #2438551 on OeisA115257.conjecture.R1.H1.R1.H1.R1.H1.
-- uses note #2438551
theorem exists_prime_not_map_dvd_of_not_dvd {A F : ℤ[X]} (hA : A.Monic)
    (hn : ¬ A ∣ F) :
    ∃ p : ℕ, p.Prime ∧
      ¬ A.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)) := by
  have hrem : F %ₘ A ≠ 0 := fun h => hn ((modByMonic_eq_zero_iff_dvd hA).mp h)
  obtain ⟨i, hi⟩ : ∃ i, (F %ₘ A).coeff i ≠ 0 := by
    by_contra! hz
    exact hrem (Polynomial.ext fun i => by simp [hz i])
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes ((F %ₘ A).coeff i).natAbs.succ
  let f := Int.castRingHom (ZMod p)
  refine ⟨p, hp, ?_⟩
  change ¬ A.map f ∣ F.map f
  intro hd
  have zero : (F %ₘ A).map f = 0 := by
    rw [map_modByMonic f hA, modByMonic_eq_zero_iff_dvd (hA.map f)]
    exact hd
  have castZero : (((F %ₘ A).coeff i : ℤ) : ZMod p) = 0 := by
    simpa [f] using congrArg (fun P : (ZMod p)[X] => P.coeff i) zero
  have dvdInt := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castZero
  have dvdNat := Int.natAbs_dvd_natAbs.mpr dvdInt
  simp only [Int.natAbs_natCast] at dvdNat
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) dvdNat
  omega


-- The product identity includes the case of a repeated complex root.
set_option maxHeartbeats 2000000 in
lemma small_root (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2) :
    ∃ z : ℂ, aeval z A = 0 ∧ ‖z‖^2 ≤ ((A.coeff 0).natAbs : ℝ) := by
  let P := A.map (algebraMap ℤ ℂ)
  have hs := IsAlgClosed.splits P
  have hc : P.roots.card = 2 := hs.natDegree_eq_card_roots.symm.trans
    ((ha.natDegree_map _).trans hd)
  obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp hc
  have hp : P = (X - C u) * (X - C v) := by
    simpa [huv] using hs.eq_prod_roots_of_monic (ha.map (algebraMap ℤ ℂ))
  have hz (z : ℂ) (h : z = u ∨ z = v) : aeval z A = 0 := by
    rw [← eval_map_algebraMap]
    change P.eval z = 0
    rw [hp]
    rcases h with rfl | rfl <;> simp
  have h0 : (A.coeff 0 : ℂ) = u * v := by
    simpa [P] using congrArg (fun p : ℂ[X] => p.coeff 0) hp
  have hprod : ((A.coeff 0).natAbs : ℝ) = ‖u‖ * ‖v‖ := by
    rw [← norm_mul, ← h0, Complex.norm_intCast]
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hprod]
  rcases le_total ‖u‖ ‖v‖ with h|h
  · exact ⟨u,hz u (.inl rfl), by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)⟩
  · exact ⟨v,hz v (.inr rfl), by rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)⟩

lemma both_even (A : ℤ[X]) (h : A.map (Int.castRingHom (ZMod 2)) = X ^ 2) :
    (2 : ℤ) ∣ A.coeff 1 ∧ (2 : ℤ) ∣ A.coeff 0 := by
  have aux (k : ℕ) (hk : k ≠ 2) : (2 : ℤ) ∣ A.coeff k := by
    have hcast : (A.coeff k : ZMod 2) = 0 := by
      simpa [coeff_map, coeff_X_pow, hk] using congrArg (fun p : (ZMod 2)[X] => p.coeff k) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
  exact ⟨aux 1 (by decide), aux 0 (by decide)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row0 : segment 0 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row1 : segment 1 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row2 : segment 2 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row3 : segment 3 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row4 : segment 4 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row5 : segment 5 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row6 : segment 6 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row7 : segment 7 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row8 : segment 8 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row9 : segment 9 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row10 : segment 10 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row11 : segment 11 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row12 : segment 12 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row13 : segment 13 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row14 : segment 14 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row15 : segment 15 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row16 : segment 16 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row17 : segment 17 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row18 : segment 18 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row19 : segment 19 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row20 : segment 20 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row21 : segment 21 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row22 : segment 22 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row23 : segment 23 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row24 : segment 24 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row25 : segment 25 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row26 : segment 26 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row27 : segment 27 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row28 : segment 28 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row29 : segment 29 0 255 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
private theorem row30 : segment 30 0 255 = true := by decide +kernel

theorem rectangular (i : ℕ) (hi : i < 31) : segment i 0 255 = true := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region128 : err 128 6 < 256 * mass 6 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region192 : err 192 18 < 256 * mass 18 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region224 : err 224 45 < 256 * mass 45 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region240 : err 240 105 < 256 * mass 105 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region248 : err 248 238 < 256 * mass 238 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region252 : err 252 527 < 256 * mass 527 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region254 : err 254 1155 < 256 * mass 1155 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region255 : err 255 2507 < 256 * mass 2507 := by decide +kernel

theorem start (c : ℕ) : err (radius c) (cutoff c) < 256 * mass (cutoff c) := by
  unfold radius cutoff
  split_ifs
  · exact region128
  · exact region192
  · exact region224
  · exact region240
  · exact region248
  · exact region252
  · exact region254
  · exact region255

end BinomialDisk

open BinomialDisk in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro n hn _ A ha hd hmod hb hc
  change ∃ p : ℕ, p.Prime ∧ ¬ A.map (Int.castRingHom (ZMod p)) ∣
    (F n).map (Int.castRingHom (ZMod p))
  apply exists_prime_not_map_dvd_of_not_dvd ha
  intro hdiv
  obtain ⟨he,he'⟩ := both_even A hmod
  rw [abs_lt] at hb hc
  have bound : (A.coeff 0).natAbs ≤ 254 := by omega
  by_cases h : cutoff (A.coeff 0).natAbs ≤ n
  · obtain ⟨z,hz,hle⟩ := small_root A ha hd
    have hv := aeval_dvd z hdiv
    rw [hz, zero_dvd_iff] at hv
    exact escape n _ bound h z hle (start _) hv
  · obtain ⟨i,hi,hb'⟩ : ∃ i : ℕ, i < 31 ∧ (i:ℤ)*2 - 30 = A.coeff 1 := by
      refine ⟨((A.coeff 1 + 30)/2).toNat, ?_, ?_⟩ <;> omega
    obtain ⟨j,hj,hc'⟩ : ∃ j : ℕ, j < 255 ∧ (j:ℤ)*2 - 254 = A.coeff 0 := by
      refine ⟨((A.coeff 0 + 254)/2).toNat, ?_, ?_⟩ <;> omega
    have ht := segment_ok i j 255 (rectangular i hi) hj
    simp only [test, hb', hc'] at ht
    have heq := scan_excludes A ha hd n hdiv
    exact (scan_ok _ _ n _ ht hn (le_of_not_ge h)).elim
      (fun e => e heq.1) (fun e => e heq.2)
