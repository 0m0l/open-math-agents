import OMAReductions.R_mo_491716_R1_H1_R2
import Mathlib

open Polynomial Finset OMA.S_mo_491716 OMA.BellProjective OMA.R_mo_491716_R1_H1_R2

namespace OMA.Proof_mo_491716_R1_H1_R2_H2

private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private lemma zmod_pow_even {m a b e : ℕ} (e' c : ℕ)
    (h : (a : ZMod m) ^ e = (b : ZMod m)) (he : 2 * e = e') (hc : b * b % m = c) :
    (a : ZMod m) ^ e' = (c : ZMod m) := by
  rw [← he, mul_comm (2 : ℕ) e, pow_mul, h, sq, ← Nat.cast_mul, ← hc, ZMod.natCast_mod]

private lemma zmod_pow_odd {m a b e : ℕ} (e' c : ℕ)
    (h : (a : ZMod m) ^ e = (b : ZMod m)) (he : 2 * e + 1 = e') (hc : b * b % m * a % m = c) :
    (a : ZMod m) ^ e' = (c : ZMod m) := by
  rw [← he, pow_succ, mul_comm (2 : ℕ) e, pow_mul, h, sq, ← Nat.cast_mul,
      ← ZMod.natCast_mod (b * b) m, ← Nat.cast_mul, ← hc, ZMod.natCast_mod]

private lemma zmod_ne_one {m a : ℕ} (ha : a % m ≠ 1 % m) : (a : ZMod m) ≠ 1 := by
  intro h
  have h1 : ((a : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  exact ha h1

private lemma p1_prime : Nat.Prime 10949 := by norm_num
private lemma p2_prime : Nat.Prime 1749233 := by norm_num

private lemma p3_prime : Nat.Prime 2699538733 := by
  let m := 2699538733
  have hg : (2 : ZMod m) ^ 18 = ((262144 : ℕ) : ZMod m) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]; norm_num
  have hu : ((262144 : ℕ) : ZMod m) ^ 349 = ((2652849117 : ℕ) : ZMod m) :=
    zmod_pow_odd 349 2652849117 (zmod_pow_even 174 1773171631 (zmod_pow_odd 87 571183339
      (zmod_pow_odd 43 55755980 (zmod_pow_odd 21 62113872 (zmod_pow_even 10 2665820806
      (zmod_pow_odd 5 1405188905 (zmod_pow_even 2 1231008411
      (pow_one ((262144 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have hv : ((2652849117 : ℕ) : ZMod m) ^ 383 = ((201540205 : ℕ) : ZMod m) :=
    zmod_pow_odd 383 201540205 (zmod_pow_odd 191 2001254552 (zmod_pow_odd 95 2411947908
      (zmod_pow_odd 47 2005869176 (zmod_pow_odd 23 1379574407 (zmod_pow_odd 11 2077710508
      (zmod_pow_odd 5 2262561478 (zmod_pow_even 2 2222248961
      (pow_one ((2652849117 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have hv11 : ((201540205 : ℕ) : ZMod m) ^ 11 = ((30459370 : ℕ) : ZMod m) :=
    zmod_pow_odd 11 30459370 (zmod_pow_odd 5 2349706693 (zmod_pow_even 2 1258604039
      (pow_one ((201540205 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have hv17 : ((201540205 : ℕ) : ZMod m) ^ 17 = ((710067236 : ℕ) : ZMod m) :=
    zmod_pow_odd 17 710067236 (zmod_pow_even 8 2431320674 (zmod_pow_even 4 473852012
      (zmod_pow_even 2 1258604039 (pow_one ((201540205 : ℕ) : ZMod m)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have he17 : ((30459370 : ℕ) : ZMod m) ^ 6 = ((17 : ℕ) : ZMod m) :=
    zmod_pow_even 6 17 (zmod_pow_odd 3 191827755 (pow_one ((30459370 : ℕ) : ZMod m))
      rfl (by norm_num)) rfl (by norm_num)
  have he11 : ((710067236 : ℕ) : ZMod m) ^ 6 = ((917436366 : ℕ) : ZMod m) :=
    zmod_pow_even 6 917436366 (zmod_pow_odd 3 1496280808 (pow_one ((710067236 : ℕ) : ZMod m))
      rfl (by norm_num)) rfl (by norm_num)
  have hv11_17 : ((30459370 : ℕ) : ZMod m) ^ 17 = ((90106635 : ℕ) : ZMod m) :=
    zmod_pow_odd 17 90106635 (zmod_pow_even 8 621216611 (zmod_pow_even 4 744102092
      (zmod_pow_even 2 1148116926 (pow_one ((30459370 : ℕ) : ZMod m)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have he3 : ((90106635 : ℕ) : ZMod m) ^ 2 = ((90106634 : ℕ) : ZMod m) :=
    zmod_pow_even 2 90106634 (pow_one ((90106635 : ℕ) : ZMod m)) rfl (by norm_num)
  have he2 : ((90106635 : ℕ) : ZMod m) ^ 3 = ((2699538732 : ℕ) : ZMod m) :=
    zmod_pow_odd 3 2699538732 (pow_one ((90106635 : ℕ) : ZMod m)) rfl (by norm_num)
  have hw6 : ((262144 : ℕ) : ZMod m) ^ 6 = ((1681578271 : ℕ) : ZMod m) :=
    zmod_pow_even 6 1681578271 (zmod_pow_odd 3 1308289097 (pow_one ((262144 : ℕ) : ZMod m))
      rfl (by norm_num)) rfl (by norm_num)
  have hw66 : ((1681578271 : ℕ) : ZMod m) ^ 11 = ((1970528487 : ℕ) : ZMod m) :=
    zmod_pow_odd 11 1970528487 (zmod_pow_odd 5 95955051 (zmod_pow_even 2 300479400
      (pow_one ((1681578271 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have hw1122 : ((1970528487 : ℕ) : ZMod m) ^ 17 = ((2096466630 : ℕ) : ZMod m) :=
    zmod_pow_odd 17 2096466630 (zmod_pow_even 8 228319265 (zmod_pow_even 4 1019695533
      (zmod_pow_even 2 2522112571 (pow_one ((1970528487 : ℕ) : ZMod m)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have he383 : ((2096466630 : ℕ) : ZMod m) ^ 349 = ((1378195403 : ℕ) : ZMod m) :=
    zmod_pow_odd 349 1378195403 (zmod_pow_even 174 2004617064 (zmod_pow_odd 87 1702230840
      (zmod_pow_odd 43 1550053557 (zmod_pow_odd 21 1909759681 (zmod_pow_even 10 22071317
      (zmod_pow_odd 5 1647009946 (zmod_pow_even 2 916741417
      (pow_one ((2096466630 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have he349 : ((2096466630 : ℕ) : ZMod m) ^ 383 = ((1227862763 : ℕ) : ZMod m) :=
    zmod_pow_odd 383 1227862763 (zmod_pow_odd 191 1121999788 (zmod_pow_odd 95 1477955150
      (zmod_pow_odd 47 2150624472 (zmod_pow_odd 23 2067433733 (zmod_pow_odd 11 1174862318
      (zmod_pow_odd 5 1647009946 (zmod_pow_even 2 916741417
      (pow_one ((2096466630 : ℕ) : ZMod m)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num))
      rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)) rfl (by norm_num)
  have h2_v : (2 : ZMod m) ^ (18 * 349 * 383) = ((201540205 : ℕ) : ZMod m) := by
    rw [pow_mul, pow_mul, hg, hu, hv]
  have h2_w : (2 : ZMod m) ^ (18 * 6 * 11 * 17) = ((2096466630 : ℕ) : ZMod m) := by
    rw [pow_mul, pow_mul, pow_mul, hg, hw6, hw66, hw1122]
  have h2_e2 : (2 : ZMod m) ^ 1349769366 = ((2699538732 : ℕ) : ZMod m) := by
    rw [show (1349769366 : ℕ) = 18 * 349 * 383 * 11 * 17 * 3 by norm_num,
        pow_mul, pow_mul, pow_mul, h2_v, hv11, hv11_17, he2]
  have h2_full : (2 : ZMod m) ^ (m - 1) = 1 := by
    rw [show m - 1 = 1349769366 * 2 by norm_num, pow_mul, h2_e2]
    have hsq := zmod_pow_even 2 1 (pow_one ((2699538732 : ℕ) : ZMod m)) rfl (by norm_num)
    simpa using hsq
  refine lucas_primality m (2 : ZMod m) h2_full ?_
  intro q hq hdiv
  have hfac : m - 1 = 2 ^ 2 * 3 ^ 3 * 11 * 17 * 349 * 383 := by norm_num
  rw [hfac] at hdiv
  have hcases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 349 ∨ q = 383 := by
    rcases hq.dvd_mul.mp hdiv with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rcases hq.dvd_mul.mp h4 with h5 | h5
            · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5)
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5)
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (m - 1) / 2 = 1349769366 by norm_num, h2_e2]
    exact zmod_ne_one (by norm_num)
  · rw [show (m - 1) / 3 = 18 * 349 * 383 * 11 * 17 * 2 by norm_num,
        pow_mul, pow_mul, pow_mul, h2_v, hv11, hv11_17, he3]
    exact zmod_ne_one (by norm_num)
  · rw [show (m - 1) / 11 = 18 * 349 * 383 * 17 * 6 by norm_num,
        pow_mul, pow_mul, h2_v, hv17, he11]
    exact zmod_ne_one (by norm_num)
  · rw [show (m - 1) / 17 = 18 * 349 * 383 * 11 * 6 by norm_num,
        pow_mul, pow_mul, h2_v, hv11, he17]
    exact zmod_ne_one (by norm_num)
  · rw [show (m - 1) / 349 = 18 * 6 * 11 * 17 * 383 by norm_num,
        pow_mul, h2_w, he349]
    exact zmod_ne_one (by norm_num)
  · rw [show (m - 1) / 383 = 18 * 6 * 11 * 17 * 349 by norm_num,
        pow_mul, h2_w, he383]
    exact zmod_ne_one (by norm_num)

private lemma zmod17_ofNat_zero (n : ℕ) [n.AtLeastTwo] (h : n % 17 = 0) :
    (OfNat.ofNat n : ZMod 17) = 0 := by
  rw [← Nat.cast_ofNat (R := ZMod 17), ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero h

private noncomputable def ofList : List (ZMod 17) → (ZMod 17)[X]
  | [] => 0
  | c :: cs => C c + X * ofList cs

private lemma coeff_ofList_eq_zero (L : List (ZMod 17)) :
    ∀ k, L.length ≤ k → (ofList L).coeff k = 0 := by
  induction L with
  | nil => intro k _; simp [ofList]
  | cons c cs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [ofList, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      exact ih k (Nat.le_of_succ_le_succ hk)

private lemma natDegree_ofList_sub_lt (L1 L2 : List (ZMod 17))
    (h1 : L1.length ≤ 17) (h2 : L2.length ≤ 17) :
    (ofList L1 - ofList L2).natDegree < 17 := by
  by_cases hz : ofList L1 - ofList L2 = 0
  · simp [hz]
  · rw [natDegree_lt_iff_degree_lt hz, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_ofList_eq_zero L1 k (le_trans h1 hk),
        coeff_ofList_eq_zero L2 k (le_trans h2 hk), sub_self]

private lemma mod_base {P R : (ZMod 17)[X]} (h : P = R) :
    (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ P - R := by
  rw [h, sub_self]; exact dvd_zero _

private lemma mod_step {P R P' Q R' : (ZMod 17)[X]}
    (h1 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ P - R)
    (h2 : R * P' = (X ^ 17 - X - 1) * Q + R') :
    (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ P * P' - R' := by
  have ha := h1.mul_right P'
  have hb : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ R * P' - R' := ⟨Q, by rw [h2]; ring⟩
  have hsum := dvd_add ha hb
  convert hsum using 1; ring

private lemma not_dvd_of_two_rems {u : ℕ} (d : Fin 17 → ℕ) (m : ℕ)
    (hu : ∑ i : Fin 17, d i * 17 ^ i.val = u)
    (rp rn : List (ZMod 17)) (hrp : rp.length ≤ 17) (hrn : rn.length ≤ 17)
    (hpos : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (d i - m)) - ofList rp)
    (hneg : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (m - d i)) - ofList rn)
    (a : ZMod 17) (ha : (ofList rp).eval a ≠ (ofList rn).eval a) :
    ¬ (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ X ^ u - 1 := by
  rw [← hu]
  intro hdiv
  have h1 := (centered_digit_product_dvd_iff d m).mp hdiv
  have h2 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ ofList rp - ofList rn := by
    have hs := dvd_sub (dvd_sub hpos hneg) h1
    have heq : ∀ x y r₁ r₂ : (ZMod 17)[X],
        (x - r₁) - (y - r₂) - (x - y) = -(r₁ - r₂) := fun _ _ _ _ => by ring
    rw [heq] at hs
    exact dvd_neg.mp hs
  have hzero : ofList rp - ofList rn = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd h2 hne
    have hdegA : (X ^ 17 - X - 1 : (ZMod 17)[X]).natDegree = 17 :=
      trinomial_degree (by norm_num)
    have hlt := natDegree_ofList_sub_lt rp rn hrp hrn
    omega
  have heq : ofList rp = ofList rn := sub_eq_zero.mp hzero
  exact ha (congrArg (eval a) heq)

private lemma poly_eq_mod17 {P Q : (ZMod 17)[X]} (h : P - Q = 0) : P = Q :=
  sub_eq_zero.mp h

private lemma u1_pos : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    (((X + 3) ^ 6 * (X + 5) ^ 6) * ((X + 6) ^ 3 * (X + 8) ^ 6 * (X + 9))) *
    ((X + 10) ^ 9 * (X + 12) ^ 4) -
    ofList [12, 6, 3, 5, 3, 3, 2, 14, 16, 5, 11, 16, 12, 15, 14, 4, 2] := by
  have hp0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      (X + 3) ^ 6 * (X + 5) ^ 6 - ofList [13, 11, 4, 1, 9, 0, 11, 0, 15, 2, 13, 14, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  have hp1 := mod_step hp0 (Q := ofList [10, 15, 0, 2, 4, 1])
    (P' := (X + 6) ^ 3 * (X + 8) ^ 6 * (X + 9))
    (R' := ofList [16, 11, 8, 1, 6, 2, 7, 4, 0, 10, 2, 1, 10, 15, 3, 7, 6]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  exact mod_step hp1 (Q := ofList [1, 11, 4, 15, 3, 12, 16, 2, 13, 12, 4, 2, 6])
    (P' := (X + 10) ^ 9 * (X + 12) ^ 4)
    (R' := ofList [12, 6, 3, 5, 3, 3, 2, 14, 16, 5, 11, 16, 12, 15, 14, 4, 2]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u1_neg : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    (X ^ 3 * (X + 1) * (X + 2) * (X + 4) ^ 2 * (X + 11) ^ 3 * (X + 13) ^ 4) *
    ((X + 14) ^ 4 * (X + 15) ^ 4 * (X + 16) ^ 4) -
    ofList [5, 14, 6, 0, 0, 4, 13, 16, 8, 12, 16, 5, 16, 6, 6, 8, 15] := by
  have hn0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      X ^ 3 * (X + 1) * (X + 2) * (X + 4) ^ 2 * (X + 11) ^ 3 * (X + 13) ^ 4 -
      ofList [0, 0, 0, 7, 12, 8, 14, 8, 14, 14, 1, 1, 7, 11, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  exact mod_step hn0 (Q := ofList [5, 9, 14, 9, 1, 9, 10, 3, 4, 1])
    (P' := (X + 14) ^ 4 * (X + 15) ^ 4 * (X + 16) ^ 4)
    (R' := ofList [5, 14, 6, 0, 0, 4, 13, 16, 8, 12, 16, 5, 16, 6, 6, 8, 15]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u1_not_dvd (u : ℕ) (hu : u = 1749233 * 2699538733) :
    ¬ (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ X ^ u - 1 := by
  let d : Fin 17 → ℕ := ![1, 3, 3, 10, 2, 10, 7, 4, 10, 5, 13, 1, 8, 0, 0, 0, 0]
  have hpos_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (d i - 4)) =
      (((X + 3) ^ 6 * (X + 5) ^ 6) * ((X + 6) ^ 3 * (X + 8) ^ 6 * (X + 9))) *
      ((X + 10) ^ 9 * (X + 12) ^ 4) := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  have hneg_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (4 - d i)) =
      (X ^ 3 * (X + 1) * (X + 2) * (X + 4) ^ 2 * (X + 11) ^ 3 * (X + 13) ^ 4) *
      ((X + 14) ^ 4 * (X + 15) ^ 4 * (X + 16) ^ 4) := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  refine not_dvd_of_two_rems d 4
    (by rw [hu]; simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num)
    [12, 6, 3, 5, 3, 3, 2, 14, 16, 5, 11, 16, 12, 15, 14, 4, 2]
    [5, 14, 6, 0, 0, 4, 13, 16, 8, 12, 16, 5, 16, 6, 6, 8, 15]
    (by decide) (by decide)
    (by rw [hpos_eq]; exact u1_pos) (by rw [hneg_eq]; exact u1_neg)
    0 (by simp [ofList]; decide)

private lemma u2_pos_a : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    ((X + 2) ^ 7 * (X + 3) ^ 5) * (X + 4) ^ 8 -
    ofList [2, 8, 15, 13, 6, 10, 13, 13, 3, 13, 7, 15, 4, 8, 11, 9, 4] := by
  have hp0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      (X + 2) ^ 7 * (X + 3) ^ 5 - ofList [11, 3, 9, 1, 3, 15, 6, 16, 15, 10, 10, 12, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  exact mod_step hp0 (Q := ofList [8, 9, 10, 1]) (P' := (X + 4) ^ 8)
    (R' := ofList [2, 8, 15, 13, 6, 10, 13, 13, 3, 13, 7, 15, 4, 8, 11, 9, 4]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u2_pos : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    ((((X + 2) ^ 7 * (X + 3) ^ 5) * (X + 4) ^ 8) * (X + 5) ^ 10) *
    ((X + 9) ^ 5 * (X + 10) ^ 8) -
    ofList [7, 11, 3, 0, 6, 11, 5, 4, 15, 14, 0, 5, 13, 9, 3, 5] := by
  have hp2 := mod_step u2_pos_a (Q := ofList [14, 0, 11, 2, 6, 4, 14, 14, 5, 4]) (P' := (X + 5) ^ 10)
    (R' := ofList [15, 3, 13, 9, 14, 6, 5, 15, 1, 5, 5, 11, 8, 1, 13, 12, 4]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  exact mod_step hp2 (Q := ofList [8, 14, 2, 3, 4, 0, 9, 6, 8, 16, 8, 2, 4])
    (P' := (X + 9) ^ 5 * (X + 10) ^ 8)
    (R' := ofList [7, 11, 3, 0, 6, 11, 5, 4, 15, 14, 0, 5, 13, 9, 3, 5]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u2_neg_a : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    (X ^ 5 * (X + 6) * (X + 7) ^ 4 * (X + 8) ^ 2) * ((X + 11) ^ 6 * (X + 12) ^ 6) -
    ofList [4, 12, 10, 5, 13, 7, 12, 9, 15, 16, 7, 16, 5, 14, 4, 15, 16] := by
  have hn0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      X ^ 5 * (X + 6) * (X + 7) ^ 4 * (X + 8) ^ 2 -
      ofList [0, 0, 0, 0, 0, 6, 12, 1, 5, 5, 16, 16, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  exact mod_step hn0 (Q := ofList [4, 8, 2, 3, 10, 3, 1, 1])
    (P' := (X + 11) ^ 6 * (X + 12) ^ 6)
    (R' := ofList [4, 12, 10, 5, 13, 7, 12, 9, 15, 16, 7, 16, 5, 14, 4, 15, 16]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u2_neg : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    (((X ^ 5 * (X + 6) * (X + 7) ^ 4 * (X + 8) ^ 2) *
      ((X + 11) ^ 6 * (X + 12) ^ 6)) *
      ((X + 13) ^ 6 * (X + 14) ^ 6)) *
      ((X + 15) ^ 6 * (X + 16) ^ 6) -
    ofList [13, 15, 15, 16, 15, 0, 9, 6, 11, 16, 1, 7, 9, 7, 15, 4, 10] := by
  have hn2 := mod_step u2_neg_a (Q := ofList [2, 9, 8, 9, 8, 13, 16, 4, 13, 12, 6, 16])
    (P' := (X + 13) ^ 6 * (X + 14) ^ 6)
    (R' := ofList [10, 7, 12, 4, 16, 11, 8, 13, 4, 16, 6, 0, 0, 7, 9, 3, 2]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  exact mod_step hn2 (Q := ofList [2, 4, 2, 2, 7, 1, 9, 7, 2, 11, 1, 2])
    (P' := (X + 15) ^ 6 * (X + 16) ^ 6)
    (R' := ofList [13, 15, 15, 16, 15, 0, 9, 6, 11, 16, 1, 7, 9, 7, 15, 4, 10]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u2_not_dvd (u : ℕ) (hu : u = 10949 * 2699538733) :
    ¬ (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ X ^ u - 1 := by
  let d : Fin 17 → ℕ := ![1, 6, 13, 11, 14, 16, 5, 2, 4, 11, 14, 0, 0, 0, 0, 0, 0]
  have hpos_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (d i - 6)) =
      ((((X + 2) ^ 7 * (X + 3) ^ 5) * (X + 4) ^ 8) * (X + 5) ^ 10) *
      ((X + 9) ^ 5 * (X + 10) ^ 8) := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  have hneg_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (6 - d i)) =
      (((X ^ 5 * (X + 6) * (X + 7) ^ 4 * (X + 8) ^ 2) *
        ((X + 11) ^ 6 * (X + 12) ^ 6)) *
        ((X + 13) ^ 6 * (X + 14) ^ 6)) *
        ((X + 15) ^ 6 * (X + 16) ^ 6) := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  refine not_dvd_of_two_rems d 6
    (by rw [hu]; simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num)
    [7, 11, 3, 0, 6, 11, 5, 4, 15, 14, 0, 5, 13, 9, 3, 5]
    [13, 15, 15, 16, 15, 0, 9, 6, 11, 16, 1, 7, 9, 7, 15, 4, 10]
    (by decide) (by decide)
    (by rw [hpos_eq]; exact u2_pos) (by rw [hneg_eq]; exact u2_neg)
    0 (by simp [ofList]; decide)

private lemma u3_pos_a : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    ((X + 1) ^ 5 * (X + 2) ^ 9) * (X + 3) ^ 8 -
    ofList [4, 16, 11, 1, 3, 2, 9, 9, 6, 0, 0, 9, 11, 10, 16, 8, 3] := by
  have hp0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      (X + 1) ^ 5 * (X + 2) ^ 9 - ofList [2, 2, 15, 0, 14, 3, 7, 0, 12, 8, 14, 1, 6, 6, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  exact mod_step hp0 (Q := ofList [6, 6, 7, 11, 13, 1]) (P' := (X + 3) ^ 8)
    (R' := ofList [4, 16, 11, 1, 3, 2, 9, 9, 6, 0, 0, 9, 11, 10, 16, 8, 3]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u3_pos : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    ((((X + 1) ^ 5 * (X + 2) ^ 9) * (X + 3) ^ 8) *
      ((X + 4) ^ 10 * (X + 5) ^ 2)) *
      ((X + 6) ^ 6 * (X + 7) ^ 7) -
    ofList [13, 0, 6, 10, 8, 2, 11, 3, 13, 11, 1, 2, 3, 13, 2, 9, 11] := by
  have hp2 := mod_step u3_pos_a (Q := ofList [5, 0, 1, 10, 14, 8, 12, 2, 14, 9, 5, 3])
    (P' := (X + 4) ^ 10 * (X + 5) ^ 2)
    (R' := ofList [7, 12, 4, 15, 5, 16, 9, 2, 14, 3, 2, 10, 10, 1, 11, 13, 16]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  exact mod_step hp2 (Q := ofList [4, 16, 6, 7, 2, 6, 1, 14, 3, 0, 10, 13, 16])
    (P' := (X + 6) ^ 6 * (X + 7) ^ 7)
    (R' := ofList [13, 0, 6, 10, 8, 2, 11, 3, 13, 11, 1, 2, 3, 13, 2, 9, 11]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u3_neg_a : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    (X ^ 4 * (X + 8) ^ 3 * (X + 9) ^ 5) * ((X + 10) ^ 5 * (X + 11) ^ 5) -
    ofList [9, 15, 9, 10, 2, 6, 8, 1, 15, 11, 2, 16, 1, 11, 13] := by
  have hn0 : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
      X ^ 4 * (X + 8) ^ 3 * (X + 9) ^ 5 -
      ofList [0, 0, 0, 0, 16, 13, 8, 14, 0, 12, 8, 1, 1] := by
    refine mod_base (poly_eq_mod17 ?_)
    simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
    simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]
  exact mod_step hn0 (Q := ofList [9, 6, 3, 7, 4, 1])
    (P' := (X + 10) ^ 5 * (X + 11) ^ 5)
    (R' := ofList [9, 15, 9, 10, 2, 6, 8, 1, 15, 11, 2, 16, 1, 11, 13]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u3_neg : (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣
    ((((X ^ 4 * (X + 8) ^ 3 * (X + 9) ^ 5) *
      ((X + 10) ^ 5 * (X + 11) ^ 5)) *
      ((X + 12) ^ 5 * (X + 13) ^ 5)) *
      ((X + 14) ^ 5 * (X + 15) ^ 5)) *
      (X + 16) ^ 5 -
    ofList [13, 8, 4, 1, 13, 5, 12, 15, 14, 10, 7, 11, 3, 12, 8, 0, 5] := by
  have hn2 := mod_step u3_neg_a (Q := ofList [3, 8, 12, 9, 8, 14, 4, 13])
    (P' := (X + 12) ^ 5 * (X + 13) ^ 5)
    (R' := ofList [14, 6, 5, 4, 16, 7, 16, 13, 2, 3, 3, 8, 16, 7, 3, 6, 6]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  have hn3 := mod_step hn2 (Q := ofList [9, 13, 6, 13, 1, 6, 15, 3, 9, 6])
    (P' := (X + 14) ^ 5 * (X + 15) ^ 5)
    (R' := ofList [5, 7, 16, 3, 9, 7, 9, 0, 9, 14, 3, 14, 13, 1, 6, 15, 3]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))
  exact mod_step hn3 (Q := ofList [1, 6, 12, 0, 3]) (P' := (X + 16) ^ 5)
    (R' := ofList [13, 8, 4, 1, 13, 5, 12, 15, 14, 10, 7, 11, 3, 12, 8, 0, 5]) (poly_eq_mod17 (by
      simp only [ofList, map_ofNat, map_zero, map_one]; ring_nf; simp only [← map_ofNat C]
      simp (disch := norm_num) only [zmod17_ofNat_zero, map_zero, mul_zero, add_zero]))

private lemma u3_not_dvd (u : ℕ) (hu : u = 10949 * 1749233) :
    ¬ (X ^ 17 - X - 1 : (ZMod 17)[X]) ∣ X ^ u - 1 := by
  let d : Fin 17 → ℕ := ![1, 10, 14, 13, 15, 7, 11, 12, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  have hpos_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (d i - 5)) =
      ((((X + 1) ^ 5 * (X + 2) ^ 9) * (X + 3) ^ 8) *
        ((X + 4) ^ 10 * (X + 5) ^ 2)) *
        ((X + 6) ^ 6 * (X + 7) ^ 7) := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  have hneg_eq : (∏ i : Fin 17, (X + C (i.val : ZMod 17)) ^ (5 - d i)) =
      ((((X ^ 4 * (X + 8) ^ 3 * (X + 9) ^ 5) *
        ((X + 10) ^ 5 * (X + 11) ^ 5)) *
        ((X + 12) ^ 5 * (X + 13) ^ 5)) *
        ((X + 14) ^ 5 * (X + 15) ^ 5)) *
        (X + 16) ^ 5 := by
    simp only [d, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    simp only [map_ofNat, mul_assoc]
  refine not_dvd_of_two_rems d 5
    (by rw [hu]; simp only [d, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num)
    [13, 0, 6, 10, 8, 2, 11, 3, 13, 11, 1, 2, 3, 13, 2, 9, 11]
    [13, 8, 4, 1, 13, 5, 12, 15, 14, 10, 7, 11, 3, 12, 8, 0, 5]
    (by decide) (by decide)
    (by rw [hpos_eq]; exact u3_pos) (by rw [hneg_eq]; exact u3_neg)
    1 (by simp [ofList]; decide)

end OMA.Proof_mo_491716_R1_H1_R2_H2

theorem OMA.solution : OMA.R_mo_491716_R1_H1_R2.H2 := by
  intro ℓ k u hℓ hq
  have hQ17 : OMA.S_mo_491716.Q 17 = 10949 * 1749233 * 2699538733 := by
    unfold OMA.S_mo_491716.Q; norm_num
  rw [hQ17] at hq
  have hdvd : ℓ ∣ 10949 * 1749233 * 2699538733 := by
    rw [hq, pow_succ', mul_assoc]; exact dvd_mul_right ℓ _
  have hcases : ℓ = 10949 ∨ ℓ = 1749233 ∨ ℓ = 2699538733 := by
    rcases hℓ.dvd_mul.mp hdvd with h1 | h1
    · rcases hℓ.dvd_mul.mp h1 with h2 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hℓ OMA.Proof_mo_491716_R1_H1_R2_H2.p1_prime).mp h2
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hℓ OMA.Proof_mo_491716_R1_H1_R2_H2.p2_prime).mp h2
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hℓ OMA.Proof_mo_491716_R1_H1_R2_H2.p3_prime).mp h1
  rcases hcases with rfl | rfl | rfl
  · cases k with
    | zero =>
      have hu : u = 1749233 * 2699538733 := by
        simp only [zero_add, pow_one] at hq
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 10949) (by linarith)
      exact OMA.Proof_mo_491716_R1_H1_R2_H2.u1_not_dvd u hu
    | succ k =>
      have hsq : 10949 ^ 2 ∣ 10949 * 1749233 * 2699538733 := by
        rw [hq]; exact (pow_dvd_pow 10949 (by omega : 2 ≤ k + 1 + 1)).mul_right u
      norm_num at hsq
  · cases k with
    | zero =>
      have hu : u = 10949 * 2699538733 := by
        simp only [zero_add, pow_one] at hq
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1749233) (by linarith)
      exact OMA.Proof_mo_491716_R1_H1_R2_H2.u2_not_dvd u hu
    | succ k =>
      have hsq : 1749233 ^ 2 ∣ 10949 * 1749233 * 2699538733 := by
        rw [hq]; exact (pow_dvd_pow 1749233 (by omega : 2 ≤ k + 1 + 1)).mul_right u
      norm_num at hsq
  · cases k with
    | zero =>
      have hu : u = 10949 * 1749233 := by
        simp only [zero_add, pow_one] at hq
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2699538733) (by linarith)
      exact OMA.Proof_mo_491716_R1_H1_R2_H2.u3_not_dvd u hu
    | succ k =>
      have hsq : 2699538733 ^ 2 ∣ 10949 * 1749233 * 2699538733 := by
        rw [hq]; exact (pow_dvd_pow 2699538733 (by omega : 2 ≤ k + 1 + 1)).mul_right u
      norm_num at hsq
