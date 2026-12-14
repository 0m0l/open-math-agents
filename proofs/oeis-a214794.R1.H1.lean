import OMAReductions.R_oeis_a214794_R1

-- Step oeis-a214794.R1.H1.
-- Credit: @AlexZander-666
-- SPDX-License-Identifier: Apache-2.0
-- The Cassini induction is reused from the merged Apache-2.0 reduction
-- reductions/oeis-a214794.R1.lean at main commit
-- 2847f93af8be343820614d91ac735b79b6d65442.

namespace PisanoSupport
abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
open Matrix

def Q (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 0]

def U (R : Type*) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Q R
  inv := !![0, 1; 1, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma map_Q {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (Q R) = Q S := by
  ext i j
  change f ((Q R) i j) = (Q S) i j
  fin_cases i <;> fin_cases j <;> simp [Q]

lemma Q_sq (R : Type*) [CommRing R] : Q R ^ 2 = Q R + 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma C_sq (R : Type*) [CommRing R] : (2 * Q R - 1)^2 = 5 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma prime_alternative (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ p = Q (ZMod p) ∨ Q (ZMod p) ^ p = 1 - Q (ZMod p) := by
  let A : Mat p := Q (ZMod p)
  let C : Mat p := 2 * A - 1
  have hodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have hC2 : C ^ 2 = (5 : Mat p) := C_sq _
  have hCp : C ^ p = 2 * A ^ p - 1 := by
    dsimp [C]
    rw [sub_pow_char_of_commute p (Commute.one_right _)]
    rw [(Commute.ofNat_left 2 A).mul_pow]
    have htwo : (2 : Mat p) ^ p = 2 := by
      have h := congrArg (algebraMap (ZMod p) (Mat p)) (ZMod.pow_card (2 : ZMod p))
      simpa only [map_pow, map_ofNat] using h
    rw [htwo, one_pow]
  have hCp' : C ^ p = (5 : Mat p) ^ k * C := by
    calc
      C ^ p = C ^ (2*k+1) := congrArg (C ^ ·) hk
      _ = (5 : Mat p) ^ k * C := by rw [pow_add, pow_one, pow_mul, hC2]
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp h
    have hp := (Fact.out : Nat.Prime p)
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd
    exact hp5 this
  have hs : ((5 : ZMod p)^k)^2 = 1 := by
    rw [← pow_mul, show k*2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p)
      (by decide : Nat.Prime 2)).mp hd)
  have htwoU : IsUnit (2 : Mat p) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr htwo).map (algebraMap (ZMod p) (Mat p))
  rcases (sq_eq_one_iff).mp hs with h | h
  · have hscalar : (5 : Mat p)^k = 1 := by
      have h' := congrArg (algebraMap (ZMod p) (Mat p)) h
      simpa only [map_pow, map_ofNat, map_one] using h'
    have heq : 2*A^p-1 = 2*A-1 := by rw [← hCp, hCp', hscalar, one_mul]
    left
    exact htwoU.mul_left_cancel (sub_left_inj.mp heq)
  · have hscalar : (5 : Mat p)^k = -1 := by
      have h' := congrArg (algebraMap (ZMod p) (Mat p)) h
      simpa only [map_pow, map_ofNat, map_one, map_neg] using h'
    have heq : 2*A^p-1 = -(2*A-1) := by rw [← hCp, hCp', hscalar, neg_one_mul]
    right
    apply htwoU.mul_left_cancel
    change 2*A^p = 2*(1-A)
    calc
      2*A^p = -(2*A-1)+1 := sub_eq_iff_eq_add.mp heq
      _ = 2*(1-A) := by noncomm_ring

lemma prime_return (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ (p-1) = 1 ∨ Q (ZMod p) ^ (p+1) = -1 := by
  rcases prime_alternative p hp2 hp5 with h | h
  · left
    have hu : IsUnit (Q (ZMod p)) := ⟨U _, rfl⟩
    apply hu.mul_right_cancel
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le, h, one_mul]
  · right
    rw [pow_succ, h, sub_mul, one_mul, ← pow_two, Q_sq]
    noncomm_ring

lemma prime_period (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ (p-1) = 1 ∨ Q (ZMod p) ^ (2*(p+1)) = 1 := by
  rcases prime_return p hp2 hp5 with h | h
  · exact Or.inl h
  · right
    rw [Nat.mul_comm 2 (p+1), pow_mul, h]
    simp

lemma fib_matrix_nat (R : Type*) [CommRing R] (r : ℕ) :
    Q R ^ (r+1) = !![(Nat.fib (r+2) : R), (Nat.fib (r+1) : R);
      (Nat.fib (r+1) : R), (Nat.fib r : R)] := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    rw [show r+1+1 = (r+1)+1 by omega, pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two, Nat.cast_add] <;> ring

lemma return_of_matrix {n P : ℕ} (hP : 0 < P) (h : Q (ZMod n)^P = 1) :
    (Int.fib (P : ℤ) : ZMod n) = 0 ∧ (Int.fib ((P : ℤ)-1) : ZMod n) = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  have h01 := congrArg (fun A : Mat n => A 0 1) h
  have h11 := congrArg (fun A : Mat n => A 1 1) h
  rw [fib_matrix_nat] at h01 h11
  constructor
  · have hh : (Nat.fib (r+1) : ZMod n) = 0 := by simpa using h01
    change (Int.fib (((r+1 : ℕ) : ℤ)) : ZMod n) = 0
    simpa only [Int.fib_natCast, Int.cast_natCast] using hh
  · have hh : (Nat.fib r : ZMod n) = 1 := by simpa using h11
    rw [show ((r+1 : ℕ) : ℤ)-1 = (r : ℤ) by omega]
    simpa only [Int.fib_natCast, Int.cast_natCast] using hh

-- Cassini calculation follows the merged reduction oeis-a214794.R1 (Apache-2.0).
lemma cassini_aux (r : ℕ) :
    (Nat.fib (r+1) : ℤ)^2 - Nat.fib r * Nat.fib (r+1) - (Nat.fib r : ℤ)^2 = (-1)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show r + 1 + 1 = r + 2 by omega, Nat.fib_add_two, pow_succ (-1 : ℤ) r]
    push_cast
    linear_combination -ih

lemma no_five {n : ℕ} (hn : 13 < n) (ho : Odd n)
    (hd : n ∣ Nat.fib (n-6)+13) : ¬ 5 ∣ n := by
  intro h5
  have hidx : 5 ∣ n-5 := Nat.dvd_sub h5 (dvd_refl 5)
  have hf : 5 ∣ Nat.fib (n-5) := by
    simpa only [show Nat.fib 5 = 5 by decide] using Nat.fib_dvd 5 (n-5) hidx
  have hf' : 5 ∣ Nat.fib ((n-6)+1) := by
    simpa only [show n-6+1 = n-5 by omega] using hf
  have hr : Odd (n-6) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k-3, by omega⟩
  have cc := cassini_aux (n-6)
  rw [hr.neg_one_pow] at cc
  have ce := congrArg (fun z : ℤ => (z : ZMod 5)) cc
  push_cast at ce
  have hy : (Nat.fib ((n-6)+1) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hf'
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 5).mpr (h5.trans hd)
  push_cast at hz
  have hx : (Nat.fib (n-6) : ZMod 5) = -13 := by linear_combination hz
  rw [hy, hx] at ce
  norm_num at ce
  exact (by decide : (169 : ZMod 5) ≠ 1) ce

end PisanoSupport

namespace MatrixLift

lemma one_add_pow_step {R : Type*} [Ring R] (p k : ℕ) (hp : p.Prime)
    (hk : 0 < k) (B : R) :
    ∃ C : R, (1 + (p : R)^k * B)^p = 1 + (p : R)^(k+1) * C := by
  obtain ⟨C,hC⟩ := (Commute.one_left ((p : R)^k * B)).exists_add_pow_prime_eq hp
  have hkp : k+1 ≤ k*p := by nlinarith [hp.two_le]
  have hpB : ((p : R)^k * B)^p = (p : R)^(k+1) * ((p : R)^(k*p-(k+1)) * B^p) := by
    rw [((Nat.cast_commute p B).pow_left k).mul_pow]
    rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkp]
  refine ⟨(p : R)^(k*p-(k+1)) * B^p + B*C, ?_⟩
  rw [hC, one_pow, hpB]
  simp only [mul_one, pow_succ' (p : R) k]
  noncomm_ring

lemma one_add_pow_lift {R : Type*} [Ring R] (p : ℕ) (hp : p.Prime)
    (B : R) (k : ℕ) :
    ∃ C : R, (1 + (p : R) * B)^(p^k) = 1 + (p : R)^(k+1)*C := by
  induction k with
  | zero => exact ⟨B, by simp⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    rw [pow_succ, pow_mul, hC]
    exact one_add_pow_step p (k+1) hp (by omega) C

abbrev MatZ := Matrix (Fin 2) (Fin 2) ℤ

lemma exists_one_add_of_mod_eq (p : ℕ) (A : MatZ)
    (h : (Int.castRingHom (ZMod p)).mapMatrix A = 1) :
    ∃ B : MatZ, A = 1 + (p : MatZ)*B := by
  have hd (i j : Fin 2) : (p : ℤ) ∣ A i j - (1 : MatZ) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hh := congrFun (congrFun h i) j
    change (A i j : ZMod p) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j at hh
    simpa [Matrix.one_apply] using sub_eq_zero.mpr hh
  choose b hb using hd
  let B : MatZ := Matrix.of b
  refine ⟨B, ?_⟩
  ext i j
  have hh : A i j - (1 : MatZ) i j = (p : ℤ) * B i j := hb i j
  simp only [Matrix.add_apply]
  have hm : ((p : MatZ) * B) i j = (p : ℤ) * B i j := by
    rw [← Matrix.diagonal_natCast, Matrix.diagonal_mul]
  rw [hm]
  linarith

lemma lift_period (p T k : ℕ) (hp : p.Prime) (A : MatZ)
    (h : ((Int.castRingHom (ZMod p)).mapMatrix A)^T = 1) :
    ((Int.castRingHom (ZMod (p^(k+1)))).mapMatrix A)^(T*p^k) = 1 := by
  have hA : (Int.castRingHom (ZMod p)).mapMatrix (A^T) = 1 := by
    simpa only [map_pow] using h
  obtain ⟨B,hB⟩ := exists_one_add_of_mod_eq p (A^T) hA
  obtain ⟨C,hC⟩ := one_add_pow_lift p hp B k
  rw [← hB] at hC
  have hm := congrArg ((Int.castRingHom (ZMod (p^(k+1)))).mapMatrix) hC
  simp only [map_pow, map_add, map_one, map_mul, map_natCast] at hm
  have hz : (p : Matrix (Fin 2) (Fin 2) (ZMod (p^(k+1))))^(k+1) = 0 := by
    rw [← Nat.cast_pow]
    ext i j
    simp [Matrix.natCast_apply]
  simpa only [hz, zero_mul, add_zero, pow_mul] using hm

end MatrixLift

/-!
CRT support for integer matrix return times. These are auxiliary lemmas,
not a proof of either Left to Solve Fibonacci hypothesis.
-/

namespace PisanoSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma matrix_return_iff_entry_dvd (A : Matrix ι ι ℤ) (n T : ℕ) :
    ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1 ↔
      ∀ i j, (n : ℤ) ∣ (A ^ T - 1) i j := by
  let f : Matrix ι ι ℤ →+* Matrix ι ι (ZMod n) :=
    (Int.castRingHom (ZMod n)).mapMatrix
  change f A ^ T = 1 ↔ _
  rw [← map_pow]
  constructor
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : f (A ^ T - 1) = 0 := by
      rw [map_sub, h, map_one, sub_self]
    exact congrArg (fun B : Matrix ι ι (ZMod n) => B i j) hz
  · intro h
    have hz : f (A ^ T - 1) = 0 := by
      ext i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
    rw [map_sub, map_one, sub_eq_zero] at hz
    exact hz

lemma matrix_return_of_dvd (A : Matrix ι ι ℤ) (n : ℕ) {T U : ℕ}
    (hTU : T ∣ U)
    (hT : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod n)).mapMatrix A) ^ U = 1 := by
  obtain ⟨v, rfl⟩ := hTU
  rw [pow_mul, hT, one_pow]

lemma matrix_return_coprime (A : Matrix ι ι ℤ) {m n T : ℕ}
    (hmn : Nat.Coprime m n)
    (hm : ((Int.castRingHom (ZMod m)).mapMatrix A) ^ T = 1)
    (hn : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod (m*n))).mapMatrix A) ^ T = 1 := by
  apply (matrix_return_iff_entry_dvd A (m*n) T).mpr
  intro i j
  apply Int.natCast_dvd.mpr
  exact hmn.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp ((matrix_return_iff_entry_dvd A m T).mp hm i j))
    (Int.natCast_dvd.mp ((matrix_return_iff_entry_dvd A n T).mp hn i j))

lemma matrix_return_coprime_lcm (A : Matrix ι ι ℤ) {m n T U : ℕ}
    (hmn : Nat.Coprime m n)
    (hm : ((Int.castRingHom (ZMod m)).mapMatrix A) ^ T = 1)
    (hn : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ U = 1) :
    ((Int.castRingHom (ZMod (m*n))).mapMatrix A) ^ Nat.lcm T U = 1 := by
  apply matrix_return_coprime A hmn
  · exact matrix_return_of_dvd A m (Nat.dvd_lcm_left T U) hm
  · exact matrix_return_of_dvd A n (Nat.dvd_lcm_right T U) hn

lemma matrix_return_pairwise_prod {κ : Type*} [DecidableEq κ]
    (A : Matrix ι ι ℤ) (s : Finset κ) (f : κ → ℕ) {T : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hret : ∀ i ∈ s, ((Int.castRingHom (ZMod (f i))).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod (∏ i ∈ s, f i))).mapMatrix A) ^ T = 1 := by
  revert hcop hret
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.prod_empty]
    exact Subsingleton.elim _ _
  | @insert a s ha ih =>
    intro hcop hret
    rw [Finset.prod_insert ha]
    apply matrix_return_coprime A
    · apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab.symm ▸ hb))
    · exact hret a (Finset.mem_insert_self a s)
    · apply ih
      · intro a ha b hb hab
        exact hcop a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
      · intro b hb
        exact hret b (Finset.mem_insert_of_mem hb)

lemma matrix_return_pairwise_prod_lcm {κ : Type*} [DecidableEq κ]
    (A : Matrix ι ι ℤ) (s : Finset κ) (f P : κ → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hret : ∀ i ∈ s, ((Int.castRingHom (ZMod (f i))).mapMatrix A) ^ P i = 1) :
    ((Int.castRingHom (ZMod (∏ i ∈ s, f i))).mapMatrix A) ^ s.lcm P = 1 := by
  apply matrix_return_pairwise_prod A s f hcop
  intro i hi
  exact matrix_return_of_dvd A (f i) (Finset.dvd_lcm hi) (hret i hi)

lemma matrix_return_of_modulus_dvd (A : Matrix ι ι ℤ) {m n T : ℕ}
    (hmn : m ∣ n)
    (hn : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod m)).mapMatrix A) ^ T = 1 := by
  apply (matrix_return_iff_entry_dvd A m T).mpr
  intro i j
  exact (Int.natCast_dvd_natCast.mpr hmn).trans
    ((matrix_return_iff_entry_dvd A n T).mp hn i j)

lemma finset_lcm_pos {κ : Type*} (s : Finset κ) (P : κ → ℕ)
    (hp : ∀ i ∈ s, 0 < P i) : 0 < s.lcm P := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i hi => Nat.ne_of_gt (hp i hi))

lemma common_dvd_mul_lcm_le {d T U : ℕ} (hT : 0 < T)
    (hdT : d ∣ T) (hdU : d ∣ U) :
    d * Nat.lcm T U ≤ T * U := by
  calc
    d * Nat.lcm T U ≤ Nat.gcd T U * Nat.lcm T U :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left U hT)
        (Nat.dvd_gcd hdT hdU))
    _ = T * U := Nat.gcd_mul_lcm T U

end PisanoSupport

namespace PisanoBounds

def GoodSize (n P : ℕ) : Prop :=
  0 < P ∧ Even P ∧ (P ≤ n ∨ (4 ∣ P ∧ 3*P ≤ 8*n))

private lemma scale_lcm {d P T : ℕ} (hP : 0 < P) (hdP : d ∣ P) (hdT : d ∣ T) :
    d * Nat.lcm P T ≤ P*T := by
  calc
    d * Nat.lcm P T ≤ Nat.gcd P T * Nat.lcm P T :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left T hP)
        (Nat.dvd_gcd hdP hdT))
    _ = P*T := Nat.gcd_mul_lcm P T

lemma merge_strong {a b P T : ℕ} (hP : GoodSize a P) (hT : GoodSize b T) :
    9 * Nat.lcm P T ≤ 16*(a*b) := by
  have hPe : 2 ∣ P := even_iff_two_dvd.mp hP.2.1
  have hTe : 2 ∣ T := even_iff_two_dvd.mp hT.2.1
  rcases hP.2.2 with hp | ⟨hP4, hp⟩ <;> rcases hT.2.2 with ht | ⟨hT4, ht⟩
  · have hL := Nat.lcm_le_mul hP.1 hT.1
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := scale_lcm hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := scale_lcm hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := scale_lcm hP.1 hP4 hT4
    have hm := Nat.mul_le_mul hp ht
    nlinarith

lemma merge_size {a b P T : ℕ} (hP : GoodSize a P) (hT : GoodSize b T) :
    GoodSize (a*b) (Nat.lcm P T) := by
  refine ⟨Nat.lcm_pos hP.1 hT.1, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hP.2.1).trans (Nat.dvd_lcm_left P T))
  · have hbound := merge_strong hP hT
    rcases hP.2.2 with hp | ⟨hP4, hp⟩ <;> rcases hT.2.2 with ht | ⟨hT4, ht⟩
    · exact Or.inl ((Nat.lcm_le_mul hP.1 hT.1).trans (Nat.mul_le_mul hp ht))
    · right
      refine ⟨hT4.trans (Nat.dvd_lcm_right P T), ?_⟩
      nlinarith
    · right
      refine ⟨hP4.trans (Nat.dvd_lcm_left P T), ?_⟩
      nlinarith
    · right
      refine ⟨hP4.trans (Nat.dvd_lcm_left P T), ?_⟩
      nlinarith

lemma bound_lt {n P : ℕ} (hn : 54 < n) (hP : 9*P ≤ 16*n) : P < 2*(n-6) := by
  omega

theorem construct (F : ℕ → ℕ → Prop)
    (hpows : ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → 0 < e →
      ∃ P, F (p^e) P ∧ GoodSize (p^e) P)
    (hcrt : ∀ a b P T : ℕ, Nat.Coprime a b → F a P → F b T →
      F (a*b) (Nat.lcm P T)) :
    ∀ n : ℕ, Odd n → ¬ 5 ∣ n → 1 < n →
      (∃ P, F n P ∧ GoodSize n P) ∧
      ((∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∨
        ∃ P, F n P ∧ 0 < P ∧ 9*P ≤ 16*n) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he hn h5 hbig
    have hpo : Odd p := (Nat.odd_pow_iff he.ne').mp hn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hpo
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact h5 (dvd_pow_self 5 he.ne')
    exact ⟨hpows p e hp hp2 hp5 he, Or.inl ⟨p,e,hp,he,rfl⟩⟩
  · intro hn
    exact False.elim (Nat.not_odd_zero hn)
  · intro hn h5 hbig
    omega
  · intro a b ha hb hcop iha ihb hn h5 hbig
    have h5a : ¬ 5 ∣ a := fun h => h5 (dvd_mul_of_dvd_left h b)
    have h5b : ¬ 5 ∣ b := fun h => h5 (dvd_mul_of_dvd_right h a)
    obtain ⟨P, hPF, hP⟩ := (iha (Nat.odd_mul.mp hn).1 h5a ha).1
    obtain ⟨T, hTF, hT⟩ := (ihb (Nat.odd_mul.mp hn).2 h5b hb).1
    have hret := hcrt a b P T hcop hPF hTF
    have hs := merge_size hP hT
    exact ⟨⟨Nat.lcm P T, hret, hs⟩,
      Or.inr ⟨Nat.lcm P T, hret, hs.1, merge_strong hP hT⟩⟩

end PisanoBounds

namespace PisanoBounds

lemma primepower_split_size (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) : GoodSize (p^e) (p^(e-1) * (p-1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : p^(e-1) * p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega), ?_, Or.inl ?_⟩
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    refine ⟨p^(e-1)*k, ?_⟩
    have hk' : p-1 = k+k := by omega
    rw [hk', Nat.mul_add]
  · calc
      p^(e-1)*(p-1) ≤ p^(e-1)*p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p^e := hpow

lemma primepower_nonsplit_size (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) : GoodSize (p^e) (p^(e-1) * (2*(p+1))) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : p^(e-1) * p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  have h4 : 4 ∣ p^(e-1) * (2*(p+1)) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    refine ⟨p^(e-1)*(k+1), ?_⟩
    rw [hk]
    ring
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega), ?_, Or.inr ⟨h4, ?_⟩⟩
  · exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  · calc
      3 * (p^(e-1) * (2*(p+1))) = p^(e-1) * (6*(p+1)) := by ring
      _ ≤ p^(e-1) * (8*p) := Nat.mul_le_mul_left _ (by omega)
      _ = 8*p^e := by rw [← hpow]; ring

lemma primepower_goodsize (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (he : 0 < e) :
    ∃ P, PisanoSupport.Q (ZMod (p^e)) ^ P = 1 ∧ GoodSize (p^e) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  letI : Fact p.Prime := ⟨hp⟩
  rcases PisanoSupport.prime_period p hp2 hp5 with h | h
  · refine ⟨p^k*(p-1), ?_, primepower_split_size p (k+1) hp hp2 (Nat.succ_pos k)⟩
    have hbase : ((Int.castRingHom (ZMod p)).mapMatrix (PisanoSupport.Q ℤ)) ^ (p-1) = 1 := by
      simpa only [PisanoSupport.map_Q] using h
    have ht := MatrixLift.lift_period p (p-1) k hp (PisanoSupport.Q ℤ) hbase
    simpa only [PisanoSupport.map_Q, Nat.mul_comm] using ht
  · refine ⟨p^k*(2*(p+1)), ?_, primepower_nonsplit_size p (k+1) hp hp2 (Nat.succ_pos k)⟩
    have hbase : ((Int.castRingHom (ZMod p)).mapMatrix (PisanoSupport.Q ℤ)) ^ (2*(p+1)) = 1 := by
      simpa only [PisanoSupport.map_Q] using h
    have ht := MatrixLift.lift_period p (2*(p+1)) k hp (PisanoSupport.Q ℤ) hbase
    simpa only [PisanoSupport.map_Q, Nat.mul_comm] using ht

end PisanoBounds

-- Auxiliary work for oeis-a214794.R1.H1, not a proof of the full target.
-- SPDX-License-Identifier: Apache-2.0
-- The Cassini induction below is reused from the merged file
-- reductions/oeis-a214794.R1.lean at main commit
-- 2847f93af8be343820614d91ac735b79b6d65442 (Apache-2.0).

namespace OddRootSupport

lemma int_roots_prime_power {p a : ℕ} (hp : p.Prime) (h29 : p ≠ 29) (x : ℤ)
    (hx : (p : ℤ)^a ∣ (x - 8) * (x + 21)) :
    (p : ℤ)^a ∣ x - 8 ∨ (p : ℤ)^a ∣ x + 21 := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hl : (p : ℤ) ∣ x - 8
  · have hr : ¬ (p : ℤ) ∣ x + 21 := by
      intro hr
      have hd : (p : ℤ) ∣ 29 := by
        simpa only [show x + 21 - (x - 8) = (29 : ℤ) by ring] using dvd_sub hr hl
      have hd' : p ∣ 29 := by exact_mod_cast hd
      exact h29 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd')
    exact Or.inl (hpi.pow_dvd_of_dvd_mul_right a hr hx)
  · exact Or.inr (hpi.pow_dvd_of_dvd_mul_left a hl hx)

lemma cassini_aux (r : ℕ) :
    (Nat.fib (r+1) : ℤ)^2 - Nat.fib r * Nat.fib (r+1) - (Nat.fib r : ℤ)^2 =
      (-1)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show r + 1 + 1 = r + 2 by omega, Nat.fib_add_two, pow_succ (-1 : ℤ) r]
    push_cast
    linear_combination -ih

lemma odd_endpoint_product {n r : ℕ} (hr : Odd r) (hd : n ∣ Nat.fib r + 13) :
    ((Nat.fib (r+1) : ZMod n) - 8) * ((Nat.fib (r+1) : ZMod n) + 21) = 0 := by
  have hc := cassini_aux r
  rw [hr.neg_one_pow] at hc
  have hc' := congrArg (fun z : ℤ => (z : ZMod n)) hc
  push_cast at hc'
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib r + 13) n).mpr hd
  push_cast at hz
  have hf : (Nat.fib r : ZMod n) = -13 := by linear_combination hz
  rw [hf] at hc'
  linear_combination hc'

lemma odd_endpoint_roots {p a r : ℕ} (hp : p.Prime) (h29 : p ≠ 29)
    (hr : Odd r) (hd : p^a ∣ Nat.fib r + 13) :
    (Nat.fib (r+1) : ZMod (p^a)) = 8 ∨
      (Nat.fib (r+1) : ZMod (p^a)) = -21 := by
  have hprod : (p : ℤ)^a ∣ ((Nat.fib (r+1) : ℤ) - 8) *
      ((Nat.fib (r+1) : ℤ) + 21) := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact odd_endpoint_product hr hd
  rcases int_roots_prime_power hp h29 (Nat.fib (r+1)) hprod with h | h
  · left
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((Nat.fib (r+1) : ℤ) - 8) (p^a)).mpr (by simpa using h)
    push_cast at hz
    exact sub_eq_zero.mp hz
  · right
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((Nat.fib (r+1) : ℤ) + 21) (p^a)).mpr (by simpa using h)
    push_cast at hz
    linear_combination hz


end OddRootSupport

namespace PisanoSupport

lemma Q_seven (R : Type*) [CommRing R] : Q R ^ 7 = !![21, 13; 13, 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

lemma endpoint_matrix {n : ℕ} (hn : 13 < n)
    (hd : n ∣ Nat.fib (n-6) + 13) (x : ZMod n)
    (hx : (Nat.fib (n-5) : ZMod n) = x) :
    Q (ZMod n) ^ (n-6) = !![x, -13; -13, x+13] := by
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) n).mpr hd
  push_cast at hz
  have hf : (Nat.fib (n-6) : ZMod n) = -13 := by linear_combination hz
  have hrec : (Nat.fib (n-5) : ZMod n) =
      Nat.fib (n-7) + (Nat.fib (n-6) : ZMod n) := by
    have h := Nat.fib_add_two (n := n-7)
    rw [show n-7+2 = n-5 by omega, show n-7+1 = n-6 by omega] at h
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod n)) h
  have hy : (Nat.fib (n-7) : ZMod n) = x+13 := by
    rw [hx, hf] at hrec
    linear_combination -hrec
  have h := fib_matrix_nat (ZMod n) (n-7)
  rw [show n-7+1 = n-6 by omega, show n-7+2 = n-5 by omega] at h
  simpa only [hx, hf, hy] using h

lemma endpoint_next_neg21 {n : ℕ} (hn : 13 < n)
    (hd : n ∣ Nat.fib (n-6) + 13)
    (hx : (Nat.fib (n-5) : ZMod n) = -21) :
    Q (ZMod n) ^ (n-13) = -1 := by
  have h := endpoint_matrix hn hd (-21) hx
  have hr : Q (ZMod n)^(n-6) = -(Q (ZMod n)^7) := by
    rw [h, Q_seven]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hu : IsUnit (Q (ZMod n)^7) := (show IsUnit (Q (ZMod n)) from ⟨U _, rfl⟩).pow 7
  apply hu.mul_right_cancel
  rw [← pow_add, show n-13+7 = n-6 by omega, neg_one_mul]
  exact hr

lemma endpoint_next_eight {n : ℕ} (hn : 13 < n)
    (hd : n ∣ Nat.fib (n-6) + 13)
    (hx : (Nat.fib (n-5) : ZMod n) = 8) :
    Q (ZMod n) ^ (n+1) = -1 := by
  rw [show n+1 = (n-6)+7 by omega, pow_add, endpoint_matrix hn hd 8 hx, Q_seven]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

lemma short_period_of_next_neg21 {n : ℕ} (hn : 13 < n)
    (hd : n ∣ Nat.fib (n-6) + 13)
    (hx : (Nat.fib (n-5) : ZMod n) = -21) :
    ∃ P : ℕ, 0 < P ∧ P < 2*(n-6) ∧ Q (ZMod n)^P = 1 := by
  refine ⟨2*(n-13), by omega, by omega, ?_⟩
  rw [Nat.mul_comm 2 (n-13), pow_mul, endpoint_next_neg21 hn hd hx]
  simp

lemma long_period_of_next_eight {n : ℕ} (hn : 13 < n)
    (hd : n ∣ Nat.fib (n-6) + 13)
    (hx : (Nat.fib (n-5) : ZMod n) = 8) :
    Q (ZMod n) ^ (2*(n+1)) = 1 := by
  rw [Nat.mul_comm 2 (n+1), pow_mul, endpoint_next_eight hn hd hx]
  simp

lemma Q_twenty_nine : Q (ZMod 29)^14 = 1 := by
  rw [show (14 : ℕ) = 7*2 by decide, pow_mul, Q_seven]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

lemma lift_Q (p T k : ℕ) (hp : p.Prime) (h : Q (ZMod p)^T = 1) :
    Q (ZMod (p^(k+1)))^(T*p^k) = 1 := by
  have h' := MatrixLift.lift_period p T k hp (Q ℤ) (by simpa only [map_Q] using h)
  simpa only [map_Q] using h'

lemma prime_power_size {p e : ℕ} (hp : 3 ≤ p) (he : 2 ≤ e)
    (hn : 54 < p^e) : 2*(p+1) < 2*(p^e-6) := by
  have hs : p^2 ≤ p^e := Nat.pow_le_pow_right (by omega) he
  have hg : p+7 < p^e := by
    by_cases h : p ≤ 3
    · omega
    · have hm := Nat.mul_le_mul_left p (show 4 ≤ p by omega)
      nlinarith [hs]
  omega


end PisanoSupport

namespace PisanoSupport

lemma coprime_odd_twice_power_add_one {p e : ℕ} (hp : Odd p) (he : 0 < e) :
    Nat.Coprime p (2 * (p^e + 1)) := by
  have hp2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr hp
  have hpp : Nat.Coprime p (p^e + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simpa [pow_succ, Nat.add_comm] using
      (Nat.coprime_add_mul_right_right p 1 (p^k)).mpr (Nat.coprime_one_right p)
  exact hp2.mul_right hpp

lemma cancel_odd_power_period {M : Type*} [Monoid M]
    (A : M) {p T e : ℕ} (hp : Odd p) (he : 0 < e)
    (hbase : A ^ (T * p^(e-1)) = 1)
    (haux : A ^ (2 * (p^e + 1)) = 1) : A ^ T = 1 := by
  have hdaux : orderOf A ∣ 2 * (p^e + 1) := orderOf_dvd_of_pow_eq_one haux
  have hcop : Nat.Coprime (orderOf A) p :=
    (coprime_odd_twice_power_add_one hp he).symm.of_dvd_left hdaux
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hcop.pow_right (e-1)).dvd_of_dvd_mul_right
    (orderOf_dvd_of_pow_eq_one hbase)

lemma cancel_prime_power_period {M : Type*} [Monoid M]
    (A : M) {p T e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hbase : A ^ (T * p^(e-1)) = 1)
    (haux : A ^ (2 * (p^e + 1)) = 1) : A ^ T = 1 :=
  cancel_odd_power_period A (hp.odd_of_ne_two hp2) he hbase haux

end PisanoSupport

namespace PisanoSupport

lemma prime_period_exists (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2*(p+1) ∧ Q (ZMod p)^T = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rcases prime_period p hp2 hp5 with h | h
  · exact ⟨p-1, by have := hp.two_le; omega, by omega, h⟩
  · exact ⟨2*(p+1), by omega, le_rfl, h⟩

lemma prime_power_endpoint (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 2 ≤ e) (hn : 54 < p^e) (hd : p^e ∣ Nat.fib (p^e-6) + 13) :
    ∃ P : ℕ, 0 < P ∧ P < 2*(p^e-6) ∧ Q (ZMod (p^e))^P = 1 := by
  by_cases hp29 : p = 29
  · subst p
    refine ⟨14*29^(e-1), by positivity, ?_, ?_⟩
    · have hpow : 0 < 29^(e-1) := by positivity
      have heq : 29^e = 29^(e-1)*29 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      have hs : 14*29^(e-1) < 29^e := by nlinarith
      omega
    · have h := lift_Q 29 14 (e-1) (by norm_num) Q_twenty_nine
      rw [show e-1+1 = e by omega] at h
      exact h
  · have ho : Odd (p^e) := (hp.odd_of_ne_two hp2).pow
    have hr : Odd (p^e-6) := by
      obtain ⟨t, ht⟩ := ho
      exact ⟨t-3, by omega⟩
    have hroots := OddRootSupport.odd_endpoint_roots hp hp29 hr hd
    rw [show p^e-6+1 = p^e-5 by omega] at hroots
    rcases hroots with hx | hx
    · obtain ⟨T, hT, hTb, hret⟩ := prime_period_exists p hp hp2 hp5
      have hbase : Q (ZMod (p^e))^(T*p^(e-1)) = 1 := by
        have h := lift_Q p T (e-1) hp hret
        rw [show e-1+1 = e by omega] at h
        exact h
      have haux := long_period_of_next_eight (by omega : 13 < p^e) hd hx
      have hreturn := cancel_prime_power_period (Q (ZMod (p^e))) hp hp2
        (by omega : 0 < e) hbase haux
      refine ⟨T, hT, lt_of_le_of_lt hTb ?_, hreturn⟩
      exact prime_power_size (by have := hp.two_le; omega) he hn
    · exact short_period_of_next_neg21 (by omega) hd hx


end PisanoSupport

namespace PisanoSupport
lemma small_no_endpoint {n : ℕ} (hn : 13 < n) (hn54 : n ≤ 54) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hd : n ∣ Nat.fib (n-6)+13) : False := by
  interval_cases n <;> norm_num [Nat.fib] at *
lemma return_twenty_nine : Q (ZMod 29)^14 = 1 := by
  change Q (ZMod 29)^(13+1) = 1
  rw [fib_matrix_nat]
  decide
end PisanoSupport

namespace PisanoBounds

lemma global_data (n : ℕ) (ho : Odd n) (h5 : ¬ 5 ∣ n) (hn : 1 < n) :
    (∃ P, PisanoSupport.Q (ZMod n)^P = 1 ∧ GoodSize n P) ∧
    ((∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∨
      ∃ P, PisanoSupport.Q (ZMod n)^P = 1 ∧ 0 < P ∧ 9*P ≤ 16*n) := by
  apply construct (fun n P => PisanoSupport.Q (ZMod n)^P=1) primepower_goodsize
    ?_ n ho h5 hn
  intro a b P T hab ha hb
  have ha' : ((Int.castRingHom (ZMod a)).mapMatrix (PisanoSupport.Q ℤ))^P=1 := by
    simpa only [PisanoSupport.map_Q] using ha
  have hb' : ((Int.castRingHom (ZMod b)).mapMatrix (PisanoSupport.Q ℤ))^T=1 := by
    simpa only [PisanoSupport.map_Q] using hb
  simpa only [PisanoSupport.map_Q] using
    PisanoSupport.matrix_return_coprime_lcm (PisanoSupport.Q ℤ) hab ha' hb'

lemma global_alternative (n : ℕ) (hn : 54 < n) (ho : Odd n) (h5 : ¬ 5 ∣ n) :
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∨
      ∃ P, 0 < P ∧ P < 2*(n-6) ∧ PisanoSupport.Q (ZMod n)^P=1 := by
  rcases (global_data n ho h5 (by omega)).2 with h | ⟨P,hP,hpos,hbound⟩
  · exact Or.inl h
  · exact Or.inr ⟨P,hpos,bound_lt hn hbound,hP⟩

end PisanoBounds

namespace PisanoSupport

theorem odd_target : ∀ n : ℕ, 13 < n → Odd n → ¬ n.Prime →
    n ∣ Nat.fib (n-6) + 13 →
      ∃ P : ℕ, 0 < P ∧ P < 2*(n-6) ∧
        (Int.fib (P : ℤ) : ZMod n) = 0 ∧
        (Int.fib ((P : ℤ)-1) : ZMod n) = 1 := by
  intro n hn ho hcomp hd
  by_cases h54 : n ≤ 54
  · exact False.elim (small_no_endpoint hn h54 ho hcomp hd)
  have hn54 : 54 < n := by omega
  have h5 : ¬ 5 ∣ n := no_five hn ho hd
  have hreturn : ∃ P, 0 < P ∧ P < 2*(n-6) ∧ Q (ZMod n)^P = 1 := by
    rcases PisanoBounds.global_alternative n hn54 ho h5 with
      ⟨p,e,hp,he,rfl⟩ | h
    · have hp2 : p ≠ 2 := by
        rintro rfl
        exact (by decide : ¬ Odd 2) ((Nat.odd_pow_iff he.ne').mp ho)
      have hp5 : p ≠ 5 := by
        rintro rfl
        exact h5 (dvd_pow_self 5 he.ne')
      have he2 : 2 ≤ e := by
        by_cases he1 : e = 1
        · exact False.elim (hcomp (by simpa only [he1, pow_one] using hp))
        · omega
      exact prime_power_endpoint p e hp hp2 hp5 he2 hn54 hd
    · exact h
  obtain ⟨P,hpos,hbound,hQ⟩ := hreturn
  exact ⟨P,hpos,hbound,return_of_matrix hpos hQ⟩

end PisanoSupport

theorem OMA.solution : OMA.R_oeis_a214794_R1.H1 := PisanoSupport.odd_target
