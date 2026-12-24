import OMAReductions.R_oeis_a002893_R2

/-!
# Sun polynomials at Wieferich prime powers

Credit: @GearoidDC. Original conjecture of Zhi-Wei Sun, statement by
@mattdorman, parent reduction by @hafidh561. The prime shift grew out
of the work of GearoidDC's dot. The auxiliary-prime ODE and Wronskian
argument comes from GearoidDC's parallel composite investigation and scout.
The supporting overlap and ordinary-point lemmas are reproduced here
because the composite submission is on a different branch of the tree.

The new cofactor ladder converts divisibility of the derivative by the
degree into a lower bound for EVERY factor at every integral centre of
known finite valuation. Together with the upper bound from any nearby
prime this leaves only the intersection of those bounds. No analytic
prime-gap theorem or Riemann hypothesis is assumed or imported.

The first hypothesis isolates the two infinite families for which there
are separate Lean proofs. The other two isolate integral roots and the
remaining small nonlinear divisors. Prime degree needs only the root step.
-/

open Polynomial Finset OMA.S_oeis_a002893
namespace OMA.R_oeis_a002893_R2_H1_R1



/- Overlap.lean -/
open Polynomial

lemma ovLift (P D : ℤ[X]) (p : ℕ)
    (h : D.map (Int.castRingHom (ZMod p)) ∣ P.map (Int.castRingHom (ZMod p))) :
    ∃ U V : ℤ[X], P = D*U + C (p : ℤ)*V := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective u
  have hm : (P - D*U).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hu, sub_self]
  have hv : C (p : ℤ) ∣ P - D*U := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) ((P - D*U).coeff i) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (fun R : (ZMod p)[X] => R.coeff i) hm
  obtain ⟨V,hV⟩ := hv
  exact ⟨U, V, by rw [← hV]; ring⟩

lemma ovLiftProduct (P Q D : ℤ[X]) (p : ℕ)
    (h : D.map (Int.castRingHom (ZMod p)) ∣ P.map (Int.castRingHom (ZMod p)))
    (k : D.map (Int.castRingHom (ZMod p)) ∣ Q.map (Int.castRingHom (ZMod p))) :
    D.map (Int.castRingHom (ZMod (p^2))) ∣ (P*Q).map (Int.castRingHom (ZMod (p^2))) := by
  obtain ⟨U,V,rfl⟩ := ovLift P D p h
  obtain ⟨W,Y,rfl⟩ := ovLift Q D p k
  have he : (D*U + C (p : ℤ)*V)*(D*W + C (p : ℤ)*Y) =
      D*(U*(D*W+C (p : ℤ)*Y)+C (p : ℤ)*V*W) + C ((p : ℤ)^2)*(V*Y) := by
    rw [_root_.map_pow]; ring
  have hz : (Int.castRingHom (ZMod (p^2))) ((p : ℤ)^2) = 0 := by
    change (((p : ℤ)^2 : ℤ) : ZMod (p^2)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  rw [he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul (p := C ((p : ℤ)^2)),
    Polynomial.map_C, hz, map_zero, zero_mul, add_zero]
  exact dvd_mul_right _ _

theorem ovOverlap (P Q : ℤ[X]) (p t : ℕ) (hp : p.Prime) (_ht : t+1 ≤ p)
    (hP : P.natDegree + (t+1) ≤ p) (hQ : Q.natDegree + (t+1) ≤ p)
    (mP : P.Monic) (mQ : Q.Monic)
    (hd : (X + C 2)^p ∣ (P*Q).map (Int.castRingHom (ZMod p))) :
    (X + C 2)^(t+1) ∣ (P*Q).map (Int.castRingHom (ZMod (p^2))) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hnP : P.map f ≠ 0 := (mP.map f).ne_zero
  have hnQ : Q.map f ≠ 0 := (mQ.map f).ne_zero
  have hm : p ≤ rootMultiplicity (-2) (P.map f * Q.map f) := by
    rw [le_rootMultiplicity_iff (mul_ne_zero hnP hnQ)]
    simpa [f, Polynomial.map_mul] using hd
  rw [rootMultiplicity_mul (mul_ne_zero hnP hnQ)] at hm
  have hbound (R : ℤ[X]) (h : R.map f ≠ 0) :
      rootMultiplicity (-2) (R.map f) ≤ R.natDegree := by
    have H := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (R.map f) (-2)) h
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at H
    exact H.trans natDegree_map_le
  have a := hbound P hnP
  have b := hbound Q hnQ
  let D : ℤ[X] := (X + C 2)^(t+1)
  have h₁ : D.map f ∣ P.map f := by
    have : t+1 ≤ rootMultiplicity (-2) (P.map f) := by omega
    simpa [D, f, map_ofNat] using (le_rootMultiplicity_iff hnP).mp this
  have h₂ : D.map f ∣ Q.map f := by
    have : t+1 ≤ rootMultiplicity (-2) (Q.map f) := by omega
    simpa [D, f, map_ofNat] using (le_rootMultiplicity_iff hnQ).mp this
  simpa [D, map_ofNat] using ovLiftProduct P Q D p h₁ h₂

/- Wronskian.lean -/
open Polynomial

lemma wr_euler_coeff {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (X * derivative P).coeff k = P.coeff k * (k : R) := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

lemma wr_euler_le {R : Type*} [CommRing R] {P : R[X]} {t : ℕ} (h : P.natDegree ≤ t) :
    (X * derivative P).natDegree ≤ t := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [wr_euler_coeff, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk), zero_mul]

lemma wr_dvd_der {R : Type*} [CommRing R] {P D : R[X]} {k : ℕ}
    (h : D^(k+1) ∣ P) : D^k ∣ derivative P := by
  obtain ⟨Q, rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma wr_identity {R : Type*} [CommRing R] (U V : R[X]) {p : ℕ} (hp : 0 < p) :
    U * (X * derivative (X^p * U + V)) -
    (X * derivative U) * (X^p * U + V) - C (p : R) * U * (X^p * U + V) =
    U * (X * derivative V) - (X * derivative U) * V - C (p : R) * (U * V) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [map_add, derivative_mul, derivative_pow_succ, derivative_X, pow_succ, Nat.cast_succ]
  ring

theorem wr_nondiv {p t : ℕ} [Fact p.Prime] (U V : (ZMod (p^2))[X])
    (hu : U.natDegree ≤ t) (hv : V.natDegree ≤ t) (huc : U.coeff t = 1)
    (hvc : (p : ZMod (p^2)) * V.coeff t ≠ 0) :
    ¬ (X + C 2)^(2*t+2) ∣ X^p * U + V := by
  let : Nontrivial (ZMod (p^2)) := ⟨⟨_, _, hvc⟩⟩
  intro h
  have hd := wr_dvd_der (k := 2*t+1) h
  have hf := dvd_trans (pow_dvd_pow (X + C (2 : ZMod (p^2)))
    (Nat.le_succ (2*t+1))) h
  let W := U * (X * derivative V) - (X * derivative U) * V -
    C (p : ZMod (p^2)) * (U * V)
  have hw : (X + C 2)^(2*t+1) ∣ W := by
    unfold W
    rw [← wr_identity U V (Fact.out : p.Prime).pos]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
      (dvd_mul_of_dvd_right hf _)) (dvd_mul_of_dvd_right hf _)
  have hn : W ≠ 0 := by
    have hc : W.coeff (t+t) = -((p : ZMod (p^2)) * V.coeff t) := by
      unfold W
      rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hu hv,
        coeff_mul_add_eq_of_natDegree_le hu (wr_euler_le hv),
        coeff_mul_add_eq_of_natDegree_le (wr_euler_le hu) hv,
        wr_euler_coeff, wr_euler_coeff, huc]
      ring
    intro hz
    rw [hz, coeff_zero] at hc
    exact hvc (neg_eq_zero.mp hc.symm)
  have hl : W.natDegree ≤ 2*t := by
    rw [two_mul]
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add hu (wr_euler_le hv)))
        (natDegree_mul_le.trans (Nat.add_le_add (wr_euler_le hu) hv))))
      (natDegree_C_mul_le _ _ |>.trans (natDegree_mul_le.trans (Nat.add_le_add hu hv))))
  refine ((monic_X_add_C _).pow (2*t+1)).not_dvd_of_natDegree_lt hn ?_ hw
  rw [(monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one]
  exact Nat.lt_succ_of_le hl

/- Recurrence.lean -/


theorem sg_rec (n j : ℕ) (hj : j < n) :
    (n.choose (n-j)^2 * (n-j).centralBinom) * (n-j)^3 =
    2 * (j+1)^2 * (2*(n-(j+1))+1) *
      (n.choose (n-(j+1))^2 * (n-(j+1)).centralBinom) := by
  rw [Nat.choose_symm hj.le, Nat.choose_symm (show j+1 ≤ n by omega)]
  have he : n-j = n-(j+1)+1 := by omega
  calc
    _ = (n.choose j * (n-j))^2 * ((n-j) * (n-j).centralBinom) := by ring
    _ = _ := by
      rw [← Nat.choose_succ_right_eq, he, Nat.succ_mul_centralBinom_succ]
      ring

/- ODE.lean -/
open Polynomial Finset

set_option maxHeartbeats 800000 in
lemma sg_ode {R : Type*} [CommRing R] (n : ℕ) (F : R[X])
    (hf : ∀ j, F.coeff j = if j ≤ n then
      (↑(n.choose (n-j)^2 * (n-j).centralBinom) : R) else 0) :
    ∃ A B D : R[X], (X - C 4) * X^3 * derivative (derivative (derivative F)) =
      A * derivative (derivative F) + B * derivative F + D * F := by
  let E (P : R[X]) := X * derivative P
  let N := C (n : R)
  have he (P : R[X]) (k : ℕ) : (E P).coeff k = P.coeff k * (k : R) := wr_euler_coeff P k
  have eqn : X * (N^3 * F - C 3 * N^2 * E F + C 3 * N * E (E F) - E (E (E F))) =
      C 2 * ((C 2 * N + 1) * E (E F) - C 2 * E (E (E F))) := by
    rw [show (C 2 * N + 1) = C (2 * (n : R) + 1) by simp [N],
      show C 3 * N^2 = C (3 * (n : R)^2) by simp [N],
      show C 3 * N = C (3 * (n : R)) by simp [N], show N^3 = C ((n : R)^3) by simp [N]]
    ext k
    cases k with
    | zero => simp [coeff_sub, he]
    | succ j =>
      simp only [coeff_X_mul, coeff_C_mul, coeff_sub, coeff_add, he, hf]
      by_cases hj : j < n
      · rw [if_pos hj.le, if_pos (show j+1 ≤ n from hj)]
        have hr := congrArg (Nat.cast : ℕ → R) (sg_rec n j hj)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          Nat.cast_sub hj.le, Nat.cast_sub (show j+1 ≤ n from hj)] at hr
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        linear_combination hr
      · rw [if_neg (by omega : ¬ j+1 ≤ n)]
        by_cases h : j = n
        · subst j
          ring
        rw [if_neg (by omega : ¬ j ≤ n)]
        ring
  refine ⟨(C 3 * N * X - (C 4 * N + C 2) - C 3 * (X-C 4)) * X^2,
    (C 3 * N * X - (C 4 * N + C 2) - (X-C 4) - C 3 * N^2 * X) * X, N^3 * X, ?_⟩
  simp only [E, derivative_mul, derivative_X, one_mul, map_add, map_ofNat] at eqn
  simp only [map_ofNat]
  linear_combination -eqn

/- Lucas.lean -/
open Finset Polynomial

lemma lc_choose {p t k : ℕ} [Fact p.Prime] (ht : t < p) (hk : k < p) :
    ((p+t).choose k : ZMod p) = (t.choose k : ZMod p) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans
  simp [Nat.add_mod_left, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
  rfl

lemma lc_central {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p+k).centralBinom : ZMod p) = 2 * (k.centralBinom : ZMod p) := by
  have hp : 0 < p := by omega
  have e (a b : ℕ) :
      (a.choose b : ZMod p) = ((a % p).choose (b % p) : ZMod p) * ((a / p).choose (b / p) : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
  unfold Nat.centralBinom
  rw [e (2*(p+k)) (p+k), e (2*k) k, mul_add, add_comm (2*p) (2*k), add_comm p k,
    Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hp, Nat.add_mod_right,
    Nat.add_div_right _ hp, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
  by_cases h : 2*k < p
  · rw [Nat.div_eq_of_lt h]
    norm_num [Nat.choose]
    ring
  · have hm : 2*k % p < k := by
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*k), Nat.mod_eq_of_lt (by omega : 2*k-p < p)]
      omega
    simp [Nat.choose_eq_zero_of_lt hm]

theorem lc_dvd (p t : ℕ) (hp : p.Prime) (ht : t < p) :
    (X + C (2 : ZMod p)) ^ p ∣
      (∑ j ∈ range (p+t+1), C (((p+t).choose (p+t-j)^2 * (p+t-j).centralBinom : ℕ) : ℤ)
        * X^j).map (Int.castRingHom (ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f (j : ℕ) := C (((p+t).choose (p+t-j) : ZMod p)^2 * ((p+t-j).centralBinom : ZMod p)) * X^j
  let g (j : ℕ) := C ((t.choose (t-j) : ZMod p)^2 * ((t-j).centralBinom : ZMod p)) * X^j
  refine ⟨∑ j ∈ range (t+1), g j, ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Int.coe_castRingHom, Int.cast_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow]
  change ∑ j ∈ range (p+t+1), f j = _
  rw [add_assoc p t 1, sum_range_add]
  have low : (∑ j ∈ range p, f j) = ∑ j ∈ range (t+1), f j := by
    symm
    apply sum_subset (range_mono (by omega : t+1 ≤ p))
    intro j hj hj'
    simp only [mem_range] at hj hj'
    unfold f
    rw [Nat.choose_symm (by omega : j ≤ p+t), lc_choose ht hj, Nat.choose_eq_zero_of_lt (by omega : t < j)]
    simp
  rw [low, add_pow_char _ _ p, ← map_pow, ZMod.pow_card, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hk : t-j < p := by omega
  unfold f g
  rw [show p+t-(p+j) = t-j by omega, lc_choose ht hk, Nat.choose_symm (by omega : j ≤ p+t),
    lc_choose ht (by omega : j < p), Nat.choose_symm (by omega : j ≤ t),
    show p+t-j = p+(t-j) by omega, lc_central hk, pow_add]
  simp only [map_mul, map_pow]
  ring

/- Gap.lean -/
open Polynomial Finset

lemma sg_top (p t : ℕ) (hp : p.Prime) (ho : 2 < p) (ht : t < p) :
    (p : ZMod (p^2)) * (↑((p+t).choose p ^ 2 * p.centralBinom) : ZMod (p^2)) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : (p+t).choose p ≡ 1 [MOD p] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p+t) (k := p)
    rw [Nat.add_comm p t, Nat.add_mod_right, Nat.mod_eq_of_lt ht, Nat.mod_self,
      Nat.add_div_right _ hp.pos, Nat.div_eq_of_lt ht, Nat.div_self hp.pos] at h
    simpa [Nat.add_comm t p] using h
  have hb : p.centralBinom ≡ 2 [MOD p] := by
    have h := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2) (b := 1)
    simpa [Nat.centralBinom, mul_comm p 2] using h
  have h := (hc.pow 2).mul hb
  intro he
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq] at he
  have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos he
  have heq : 0 = 2 := by
    change ((p+t).choose p ^ 2 * p.centralBinom) % p = (1^2 * 2) % p at h
    simp [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt ho] at h
  contradiction

lemma sg_blocks (p t : ℕ) (hp : p.Prime) (ho : 2 < p) (ht : t < p)
    (F : ℤ[X]) (hf : F = ∑ j ∈ range (p+t+1),
      C (((p+t).choose (p+t-j)^2 * (p+t-j).centralBinom : ℕ) : ℤ) * X^j) :
    F.Monic ∧ F.natDegree = p+t ∧
    ∃ U V : (ZMod (p^2))[X], U.natDegree ≤ t ∧ V.natDegree ≤ t ∧
      U.coeff t = 1 ∧ (p : ZMod (p^2)) * V.coeff t ≠ 0 ∧
      F.map (Int.castRingHom (ZMod (p^2))) = X^p * U + V := by
  let a (j : ℕ) := (p+t).choose (p+t-j)^2 * (p+t-j).centralBinom
  have cf (k : ℕ) : F.coeff k = if k ≤ p+t then (a k : ℤ) else 0 := by
    rw [hf]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range, a]
  have atp : a (p+t) = 1 := by simp [a, Nat.centralBinom]
  have f1 : F.coeff (p+t) = 1 := by simp [cf, atp]
  have fl : F.natDegree ≤ p+t := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [cf, if_neg (by omega)]
  let B (i : ℕ) : (ZMod (p^2))[X] :=
    ∑ j ∈ range (t+1), C (a (i+j) : ZMod (p^2)) * X^j
  have cb (i k : ℕ) : (B i).coeff k = if k ≤ t then (a (i+k) : ZMod (p^2)) else 0 := by
    simp only [B, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have bl (i : ℕ) : (B i).natDegree ≤ t := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [cb, if_neg (by omega)]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ fl f1,
    natDegree_eq_of_le_of_coeff_ne_zero fl (by simp [f1]), B p, B 0, bl p, bl 0, ?_, ?_, ?_⟩
  · simp [cb, atp]
  · simpa [cb, a] using sg_top p t hp ho ht
  ext j
  rw [coeff_map, cf, coeff_add, coeff_X_pow_mul', cb, cb]
  by_cases hj : p ≤ j
  · rw [if_pos hj, if_neg (by omega : ¬ j ≤ t), add_zero, Nat.add_sub_of_le hj]
    by_cases h : j ≤ p+t
    · simp [h, show j-p ≤ t by omega]
    · simp [h, show ¬ j-p ≤ t by omega]
  rw [if_neg hj, zero_add, if_pos (by omega : j ≤ p+t), zero_add]
  by_cases h : j ≤ t
  · simp [h]
  have hd : p ∣ (p+t).choose (p+t-j) := hp.dvd_choose (by omega) (by omega) (by omega)
  have he : (↑(a j) : ZMod (p^2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _)
  simp [h, he]

/- WrProp.lean -/
open Polynomial

lemma wr_raise {R : Type*} [CommRing R] {k : ℕ} (a : R) {F : R[X]}
    (hu : IsUnit ((k+1 : ℕ) : R))
    (hf : (X + C a)^(k+1) ∣ F)
    (hd : (X + C a)^(k+1) ∣ derivative F) :
    (X + C a)^(k+2) ∣ F := by
  obtain ⟨Q, rfl⟩ := hf
  let L := X + C a
  change L^(k+1) ∣ derivative (L^(k+1) * Q) at hd
  have dl : derivative L = 1 := by simp [L]
  rw [derivative_mul, derivative_pow_succ, dl, mul_one, mul_comm (C _), mul_assoc,
    ← Nat.cast_succ] at hd
  have hd' := (dvd_add_left (dvd_mul_right (L^(k+1)) (derivative Q))).mp hd
  obtain ⟨P, hp⟩ := hd'
  rw [pow_succ, mul_assoc] at hp
  have hm := ((monic_X_add_C a).pow k).isRegular.left hp
  have hq : L ∣ Q := by
    have hu' := hu.map (C : R →+* R[X])
    have hc : IsCoprime L (C ((k+1 : ℕ) : R)) :=
      ⟨0, hu'.unit⁻¹.val, by rw [zero_mul, zero_add]; exact hu'.val_inv_mul⟩
    exact hc.dvd_of_dvd_mul_left ⟨P, hm⟩
  rw [show k+2 = k+1+1 from rfl, pow_succ _ (k+1)]
  exact mul_dvd_mul_left _ hq

lemma wr_smallunit {p k : ℕ} [Fact p.Prime] (h1 : 0 < k) (h2 : k < p) :
    IsUnit (k : ZMod (p^2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt h1 h2)

lemma wr_coprime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    IsCoprime (X + C (2 : ZMod (p^2))) ((X - C 4) * X^3) := by
  have h2 : IsUnit (2 : ZMod (p^2)) := by
    simpa using wr_smallunit (k := 2) (p := p) (by decide) (by omega)
  have h3 : IsUnit (3 : ZMod (p^2)) := by
    simpa using wr_smallunit (k := 3) (p := p) (by decide) (by omega)
  have h6 : IsUnit ((-2 : ZMod (p^2)) - 4) := by
    rw [show (-2 : ZMod (p^2)) - 4 = -(2*3) by ring]
    exact (h2.mul h3).neg
  have h0 : IsUnit ((-2 : ZMod (p^2)) - 0) := by simpa using h2.neg
  have h := (isCoprime_X_sub_C_of_isUnit_sub h6).mul_right
    ((isCoprime_X_sub_C_of_isUnit_sub h0).pow_right (n := 3))
  simpa only [map_neg, sub_neg_eq_add, map_zero, sub_zero] using h

theorem wr_propagate {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (F A B D : (ZMod (p^2))[X])
    (hODE : (X - C 4) * X^3 * derivative (derivative (derivative F)) =
      A * derivative (derivative F) + B * derivative F + D * F)
    (h3 : (X + C 2)^3 ∣ F) : (X + C 2)^p ∣ F := by
  let L := X + C (2 : ZMod (p^2))
  suffices hh : ∀ k : ℕ, k + 3 ≤ p → L^(k+3) ∣ F by
    simpa only [Nat.sub_add_cancel (by omega : 3 ≤ p)] using hh (p-3) (by omega)
  intro k
  induction k with
  | zero => exact fun _ => h3
  | succ k ih =>
    intro hk
    have hf := ih (by omega)
    have h1 := wr_dvd_der (k := k+2) hf
    have h2 := wr_dvd_der (k := k+1) h1
    have h1' := dvd_trans (pow_dvd_pow L (by omega : k+1 ≤ k+2)) h1
    have hf' := dvd_trans (pow_dvd_pow L (by omega : k+1 ≤ k+3)) hf
    have h3' : L^(k+1) ∣ derivative (derivative (derivative F)) := by
      apply (wr_coprime hp).pow_left.dvd_of_dvd_mul_left
      rw [hODE]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 A) (dvd_mul_of_dvd_right h1' B))
        (dvd_mul_of_dvd_right hf' D)
    have h2' := wr_raise (k := k) 2 (wr_smallunit (by omega) (by omega)) h2 h3'
    have h1'' := wr_raise (k := k+1) 2 (wr_smallunit (by omega) (by omega)) h1 h2'
    exact wr_raise (k := k+2) 2 (wr_smallunit (by omega) (by omega)) hf h1''

/- Sharp.lean -/
open Polynomial Finset

/-- A nearby prime confines the degree of every small factor to the gap plus two. -/
theorem sun_gap {n p : ℕ} (hp : p.Prime) (ho : 5 ≤ p) (hle : p ≤ n)
    (hnear : 2*(n-p)+2 ≤ p)
    (P : ℤ[X]) (hm : P.Monic) (hs : P.natDegree ≤ n / 2)
    (hd : P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) :
    P.natDegree ≤ n-p+2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  by_contra! hbig
  have ht : t < p := by omega
  obtain ⟨Q, hq⟩ := hd
  obtain ⟨hmul, hdeg, U, V, hu, hv, huc, hvc, hform⟩ :=
    sg_blocks p t hp (by omega) ht (P * Q) hq.symm
  have mq := Monic.of_mul_monic_left hm hmul
  rw [natDegree_mul hm.ne_zero mq.ne_zero] at hdeg
  have hdiv := lc_dvd p t hp ht
  rw [hq] at hdiv
  have h := ovOverlap P Q p 2 hp (by omega) (by omega) (by omega) hm mq hdiv
  let F := (P * Q).map (Int.castRingHom (ZMod (p^2)))
  obtain ⟨A,B,D,eqn⟩ := sg_ode (p+t) F (by
    intro k
    unfold F
    rw [← hq, coeff_map]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hle : k ≤ p+t <;> simp [Finset.mem_range, hle])
  have hdvd := wr_propagate ho F A B D eqn h
  unfold F at hdvd
  rw [hform] at hdvd
  exact wr_nondiv U V hu hv huc hvc
    (dvd_trans (pow_dvd_pow _ (by omega : 2*t+2 ≤ p)) hdvd)


theorem shifted_shapes {p : ℕ} (hp : p.Prime) {B E : ℤ[X]}
    (hb : B.Monic) (he : E.Monic)
    (h : ∀ i < B.natDegree+E.natDegree, (p:ℤ) ∣ (B*E).coeff i) :
    C (p:ℤ) ∣ B-X^B.natDegree ∧ C (p:ℤ) ∣ E-X^E.natDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hn := (hb.mul he).map f |>.ne_zero
  have ht : B.natDegree+E.natDegree ≤ ((B*E).map f).natTrailingDegree := by
    apply le_natTrailingDegree hn
    intro i hi
    rw [coeff_map,Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i hi)
  rw [Polynomial.map_mul,natTrailingDegree_mul (hb.map f).ne_zero (he.map f).ne_zero] at ht
  have h1 := (B.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have h2 := (E.map f).natTrailingDegree_le_natDegree.trans natDegree_map_le
  have aux (A : ℤ[X]) (ha : A.Monic) (hl : A.natDegree ≤ (A.map f).natTrailingDegree) :
      C (p:ℤ) ∣ A-X^A.natDegree := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,coeff_X_pow]
    rcases lt_trichotomy i A.natDegree with l|e|g
    · rw [if_neg l.ne,sub_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hz : (A.map f).coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree (l.trans_le hl)
      rwa [coeff_map] at hz
    · subst i; simp [ha.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt g,g.ne']
  exact ⟨aux B hb (by omega),aux E he (by omega)⟩

lemma g_coeff (n i : ℕ) : (g n).coeff i = if i ≤ n then ((n.choose i ^ 2 * i.centralBinom : ℕ) : ℚ) else 0 := by
  simp only [g, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [mem_range,
    Nat.centralBinom_eq_two_mul_choose]

lemma g_deg (n : ℕ) : (g n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [g_coeff, if_neg (not_le.mpr hi)]
  · rw [g_coeff, if_pos le_rfl]
    have : 0 < n.choose n ^ 2 * n.centralBinom := by simp [Nat.centralBinom_pos]
    exact_mod_cast this.ne'


lemma zf_coeff {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n i : ℕ) : (ZF n).coeff i =
    if i ≤ n then ((n.choose (n-i)^2 * (n-i).centralBinom : ℕ) : ℤ) else 0 := by
  rw [form]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  simp [mem_range]

lemma zf_shape {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n : ℕ) : (ZF n).Monic ∧ (ZF n).natDegree = n := by
  have h : (ZF n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [zf_coeff form, if_neg (not_le.mpr hi)]
  have he : (ZF n).coeff n = 1 := by simp [zf_coeff form,Nat.centralBinom_eq_two_mul_choose]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h he,
    natDegree_eq_of_le_of_coeff_ne_zero h (by rw [he]; decide)⟩

lemma g_reverse {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n : ℕ) : (g n).reverse = (ZF n).map (Int.castRingHom ℚ) := by
  ext i
  by_cases hi : i ≤ n
  · rw [coeff_reverse,g_deg,revAt_le hi,g_coeff,if_pos (Nat.sub_le _ _),
      coeff_map,zf_coeff form,if_pos hi]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
      (by rw [g_deg]; omega)), coeff_map,zf_coeff form,if_neg hi,map_zero]

lemma reverse_irred {f : ℚ[X]} (hd : 0 < f.natDegree) (hc : f.coeff 0 ≠ 0)
    (h : Irreducible f.reverse) : Irreducible f := by
  have aux (a : ℚ[X]) (ha : a.coeff 0 ≠ 0) (hu : IsUnit a.reverse) : IsUnit a := by
    have hz := natDegree_eq_zero_of_isUnit hu
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr ha),Nat.sub_zero] at hz
    rw [eq_C_of_natDegree_eq_zero hz]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  refine ⟨not_isUnit_of_natDegree_pos _ hd, ?_⟩
  intro a b hab
  rw [hab,reverse_mul_of_domain] at h
  rw [hab,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hc
  exact (h.isUnit_or_isUnit rfl).imp (aux a (left_ne_zero_of_mul hc)) (aux b (right_ne_zero_of_mul hc))

theorem reciprocal_factor {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) {n : ℕ} (hn : Odd n) (hr : ¬ Irreducible (g n)) :
    ∃ B E : ℤ[X], B.Monic ∧ E.Monic ∧ B * E = ZF n ∧
      0 < B.natDegree ∧ B.natDegree < E.natDegree ∧ B.natDegree + E.natDegree = n := by
  obtain ⟨hm,hd⟩ := zf_shape form n
  obtain ⟨k,hk⟩ := hn
  have hi : ¬ Irreducible (ZF n) := by
    intro hi
    apply hr
    apply reverse_irred
    · rw [g_deg]; omega
    · simp [g_coeff,Nat.centralBinom_eq_two_mul_choose]
    rw [g_reverse form]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  rw [hm.irreducible_iff_natDegree, and_iff_right (show ZF n ≠ 1 by
    intro h; rw [h,natDegree_one] at hd; omega)] at hi
  push Not at hi
  obtain ⟨B,E,hB,hE,he,hb,he'⟩ := hi
  have hs : B.natDegree + E.natDegree = n := by
    rw [← natDegree_mul hB.ne_zero hE.ne_zero,he,hd]
  by_cases hlt : B.natDegree < E.natDegree
  · exact ⟨B,E,hB,hE,he,by omega,hlt,hs⟩
  · exact ⟨E,B,hE,hB,(mul_comm _ _).trans he,by omega,by omega,by omega⟩


theorem derivative_multiple {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n : ℕ) :
    C (n:ℤ) ∣ (ZF n).derivative := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_derivative, zf_coeff form]
  split
  next h =>
    have hpos : 0 < n := by omega
    have hh := Nat.add_one_mul_choose_eq (n-1) i
    rw [Nat.sub_add_cancel hpos] at hh
    have hd : n ∣ (n.choose (n-(i+1))^2*(n-(i+1)).centralBinom) * (i+1) := by
      rw [Nat.choose_symm h, pow_two]
      have hm : n ∣ (i+1) * n.choose (i+1) := by rw [mul_comm, ← hh]; exact dvd_mul_right _ _
      rw [show n.choose (i+1)*n.choose (i+1)*(n-(i+1)).centralBinom*(i+1) =
        n.choose (i+1)*(n-(i+1)).centralBinom*((i+1)*n.choose (i+1)) by ring]
      exact dvd_mul_of_dvd_right hm _
    exact_mod_cast hd
  next => simp

theorem shifted_dividend {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n : ℕ) (a : ℤ) (j : ℕ) :
    (n:ℤ) ∣ ((ZF n).comp (X+C a)).coeff j * (j:ℤ) := by
  cases j with
  | zero => simp
  | succ i =>
    obtain ⟨U,hU⟩ := derivative_multiple form n
    have h : C (n:ℤ) ∣ derivative ((ZF n).comp (X+C a)) := by
      rw [derivative_comp,derivative_X_add_C,one_mul,hU,mul_comp,C_comp]
      exact dvd_mul_right _ _
    rw [C_dvd_iff_dvd_coeff] at h
    have ht := h i
    rw [coeff_derivative] at ht
    simpa using ht

lemma strip_power {p : ℕ} (hp : p.Prime) {z : ℤ} {j a b : ℕ}
    (h : (p:ℤ)^(a+b) ∣ z * (j:ℤ)) (hn : ¬ p^(b+1) ∣ j) :
    (p:ℤ)^a ∣ z := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    have h1 : (p:ℤ)^(b+1) ∣ z * (j:ℤ) :=
      (pow_dvd_pow _ (show b+1 ≤ a+1+b by omega)).trans h
    have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd : (p:ℤ) ∣ z := by
      by_contra ht
      have hh := hpz.pow_dvd_of_dvd_mul_left (b+1) ht h1
      exact hn (by exact_mod_cast hh)
    obtain ⟨w,rfl⟩ := hd
    rw [show a+1+b = (a+b)+1 by omega, pow_succ', mul_assoc] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mp h))

lemma cofactor_ladder {p H : ℕ} {B E : ℤ[X]} (L : ℤ[X])
    (hL : B = X^B.natDegree + C (p:ℤ)*L)
    (h : ∀ a ≤ H, ∀ j ≤ (H-a+1)*B.natDegree, (p:ℤ)^a ∣ (B*E).coeff j)
    (a : ℕ) (ha : a ≤ H) (i : ℕ) (hi : i ≤ (H-a)*B.natDegree) :
    (p:ℤ)^a ∣ E.coeff i := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    have he : H-(a+1)+1 = H-a := by omega
    have hk : B.natDegree+i ≤ (H-a)*B.natDegree := by
      rw [← he, Nat.add_mul, one_mul]; omega
    have hw := h (a+1) ha (B.natDegree+i) (by rwa [he])
    have hv : (p:ℤ)^a ∣ (L*E).coeff (B.natDegree+i) := by
      rw [coeff_mul]
      apply Finset.dvd_sum
      intro x hx
      have hx' := mem_antidiagonal.mp hx
      exact dvd_mul_of_dvd_right (ih (by omega) x.2 (by omega)) _
    conv_rhs at hw => lhs; lhs; rw [hL]
    rw [add_mul,mul_assoc,coeff_add,coeff_X_pow_mul', if_pos (by omega : B.natDegree ≤ B.natDegree+i), Nat.add_sub_cancel_left,coeff_C_mul,pow_succ'] at hw
    rw [pow_succ']
    exact (dvd_add_left (mul_dvd_mul_left (p:ℤ) hv)).mp hw


lemma factor_minimum {p e H : ℕ} (hp : p.Prime) (he : H ≤ e+1)
    {B E : ℤ[X]} (hb : B.Monic) (he' : E.Monic)
    (hj : 0 < B.natDegree)
    (hshape : ∀ i < B.natDegree+E.natDegree, (p:ℤ) ∣ (B*E).coeff i)
    (hdiv : ∀ i, (p:ℤ)^e ∣ (B*E).coeff i * (i:ℤ))
    (hlo : (p:ℤ)^H ∣ (B*E).coeff 0)
    (hhi : ¬ (p:ℤ)^(H+1) ∣ (B*E).coeff 0) :
    p^(e+1-H) ≤ B.natDegree := by
  by_contra! hsmall
  have hh : H ≤ e := by
    by_contra! h
    rw [show e+1-H=0 by omega,pow_zero] at hsmall
    omega
  obtain ⟨hb0,_⟩ := shifted_shapes hp hb he' hshape
  obtain ⟨L,hL⟩ := hb0
  have hB : B = X^B.natDegree + C (p:ℤ)*L := by rw [← hL];ring
  have hw (a : ℕ) (ha : a ≤ H) (j : ℕ) (hl : j ≤ (H-a+1)*B.natDegree) :
      (p:ℤ)^a ∣ (B*E).coeff j := by
    rcases eq_or_ne j 0 with rfl|hj'
    · exact (pow_dvd_pow _ ha).trans hlo
    have hm : H-a+1 ≤ p^(H-a) := by
      exact (Nat.lt_two_pow_self (n:=H-a)).trans_le (Nat.pow_le_pow_left hp.two_le _)
    have hlt : j < p^(e-a+1) := by
      calc
        _ ≤ _ := hl
        _ < (H-a+1)*p^(e+1-H) := Nat.mul_lt_mul_of_pos_left hsmall (by omega)
        _ ≤ p^(H-a)*p^(e+1-H) := Nat.mul_le_mul_right _ hm
        _ = _ := by rw [← pow_add]; congr 1; omega
    apply strip_power hp (b:=e-a) _ (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    rw [show a+(e-a)=e by omega]
    exact hdiv j
  have hy := cofactor_ladder L hB hw H le_rfl 0 (Nat.zero_le _)
  have hz : (p:ℤ) ∣ B.coeff 0 := by
    conv_rhs => lhs;rw [hB]
    rw [coeff_add,coeff_X_pow,if_neg hj.ne,zero_add,coeff_C_mul]
    exact dvd_mul_right _ _
  apply hhi
  rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,pow_succ']
  exact mul_dvd_mul hz hy

theorem finite_height_degree {ZF : ℕ → ℤ[X]}
    (form : ∀ n : ℕ, ZF n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) {p e H : ℕ} (hp : p.Prime) (hH : 1 ≤ H) (he : H ≤ e+1)
    (a : ℤ) (hlo : (p:ℤ)^H ∣ (ZF (p^(e+1))).eval a)
    (hhi : ¬ (p:ℤ)^(H+1) ∣ (ZF (p^(e+1))).eval a)
    {B E : ℤ[X]} (hb : B.Monic) (he' : E.Monic) (hj : 0 < B.natDegree)
    (hf : B*E = ZF (p^(e+1))) :
    p^(e+2-H) ≤ B.natDegree := by
  let T := X+C a
  have hd : B.natDegree+E.natDegree=p^(e+1) := by
    rw [← natDegree_mul hb.ne_zero he'.ne_zero,hf,(zf_shape form _).2]
  have hbt : (B.comp T).natDegree = B.natDegree := by simp only [T,natDegree_comp,natDegree_X_add_C,mul_one]
  have het : (E.comp T).natDegree = E.natDegree := by simp only [T,natDegree_comp,natDegree_X_add_C,mul_one]
  have hz : (B.comp T*E.comp T).coeff 0 = (ZF (p^(e+1))).eval a := by
    rw [← mul_comp,hf,coeff_zero_eq_eval_zero,eval_comp]
    simp [T]
  have hdiv (i : ℕ) : (p:ℤ)^(e+1) ∣ (B.comp T*E.comp T).coeff i * (i:ℤ) := by
    rw [← mul_comp,hf, ← Nat.cast_pow]
    exact shifted_dividend form _ _ _
  have hshape (i : ℕ) (hi : i < (B.comp T).natDegree + (E.comp T).natDegree) :
      (p:ℤ) ∣ (B.comp T * E.comp T).coeff i := by
    rw [hbt,het,hd] at hi
    rcases eq_or_ne i 0 with rfl|h0
    · rw [hz]; exact (dvd_pow_self _ (by omega : H ≠ 0)).trans hlo
    have hh := strip_power hp (a:=1) (b:=e) (z:=(B.comp T * E.comp T).coeff i)
      (j:=i) (by rw [Nat.add_comm]; exact hdiv i) (Nat.not_dvd_of_pos_of_lt (by omega) hi)
    simpa using hh
  rw [← hbt]
  exact factor_minimum hp (by omega : H ≤ e+1+1) (hb.comp_X_add_C a) (he'.comp_X_add_C a)
    (by omega) hshape hdiv (hz.symm ▸ hlo) (hz.symm ▸ hhi)


lemma linear_at_prime {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    {B E : ℤ[X]} (hb : B.Monic) (he : E.Monic)
    (hlt : B.natDegree < E.natDegree)
    (hf : B*E = ∑ j ∈ range (p+1),
      C ((p.choose (p-j)^2 * (p-j).centralBinom : ℕ) : ℤ) * X^j) :
    B.natDegree ≤ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hd,U,V,hu,hv,huc,hvc,hform⟩ :=
    sg_blocks p 0 hp ho hp.pos (B*E) (by simpa using hf)
  rw [natDegree_mul hb.ne_zero he.ne_zero] at hd
  by_contra! h
  have hh := lc_dvd p 0 hp hp.pos
  simp only [Nat.add_zero] at hh
  rw [← hf] at hh
  have hdiv := ovOverlap B E p 1 hp (by omega) (by omega) (by omega) hb he hh
  rw [hform] at hdiv
  exact wr_nondiv U V hu hv huc hvc hdiv

/-- Two specific infinite towers, with no restriction on the exponent. -/
def H1 : Prop :=
  ∀ p : ℕ, p = 1093 ∨ p = 3511 → ∀ r : ℕ, Irreducible (g (p^(r+1)))

/-- The remaining integral-root test for the monic reversal. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 →
    ∀ r : ℕ, let n := p^(r+1)
    ∀ x : ℤ, x ∣ (n.centralBinom : ℤ) →
      (∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j).eval x ≠ 0

/-- A nonlinear divisor must pass every local height test and every auxiliary-prime cut. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 →
    ∀ r : ℕ, 1 ≤ r →
    let n := p^(r+1)
    let F : ℤ[X] := ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
    ∀ B : ℤ[X], B.Monic → 2 ≤ B.natDegree → B.natDegree ≤ n/2 →
    (∀ a : ℤ, ∀ h : ℕ, 1 ≤ h → h ≤ r+1 →
      (p:ℤ)^h ∣ F.eval a → ¬ (p:ℤ)^(h+1) ∣ F.eval a → p^(r+2-h) ≤ B.natDegree) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ n → 2*(n-q)+2 ≤ q → B.natDegree ≤ n-q+2) →
    ¬ B ∣ F

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002893_R2.H1 := by
  intro h₁ h₂ h₃ p hp ho hw r
  by_cases h : p = 1093 ∨ p = 3511
  · exact h₁ p h r
  push Not at h
  let Z : ℕ → ℤ[X] := fun n => ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
  have form : ∀ n : ℕ, Z n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := fun _ => rfl
  by_contra hr
  obtain ⟨B,E,hb,he,hf,hj,hlt,hd⟩ :=
    reciprocal_factor form (hp.odd_of_ne_two ho).pow hr
  let n := p^(r+1)
  have hs : B.natDegree ≤ n/2 := by unfold n;omega
  by_cases hb1 : B.natDegree = 1
  · let x := -B.coeff 0
    have hz : (Z n).eval x = 0 := by
      change (Z (p^(r+1))).eval x = 0
      rw [← hf,eval_mul]
      have hB : B.eval x = 0 := by
        conv_lhs => arg 2; rw [hb.eq_X_add_C hb1]
        simp [x]
      rw [hB,zero_mul]
    have hc : (Z n).eval 0 = (n.centralBinom : ℤ) := by
      rw [← coeff_zero_eq_eval_zero,zf_coeff form]
      simp
    have hx : x ∣ (n.centralBinom : ℤ) := by
      have hh := Polynomial.sub_dvd_eval_sub x 0 (Z n)
      simpa [hz,hc] using hh
    exact h₂ p hp ho hw h.1 h.2 r x hx hz
  have hr1 : 1 ≤ r := by
    by_contra! hr0
    have hp2 := hp.two_le
    have heq : B*E = Z p := by simpa [show r=0 by omega] using hf
    have hl := linear_at_prime hp (by omega) hb he hlt (heq.trans (form p))
    omega
  have hB : B ∣ Z n := ⟨E,hf.symm⟩
  refine h₃ p hp ho hw h.1 h.2 r hr1 B hb (by omega) hs ?_ ?_ hB
  · intro a k hk hk' hlow hhigh
    exact finite_height_degree form hp hk hk' a hlow hhigh hb he hj hf
  · intro q hq h5 hqn hnear
    exact sun_gap hq h5 hqn hnear B hb hs hB

end OMA.R_oeis_a002893_R2_H1_R1
