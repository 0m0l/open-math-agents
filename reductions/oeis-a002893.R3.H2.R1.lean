import OMAReductions.R_oeis_a002893_R3

/-!
# Ordinary points and the degrees of factors of Sun's polynomials

Credit: @GearoidDC
The independent research scout for GearoidDC proposed the extension from
one to b leading blocks, including the 7 modulo 40 family. We use the
coefficient propagation argument from the follow-up scout discussion.
Uses @teamwong111's integral reciprocal and binary lower bound (R3)
and @mattdorman's statement. The brief credits @k-irona for the binary polygon.

For n=b*p+t suppose F_b is irreducible modulo p and coprime to X³(X-4).
Working with powers of F_b avoids adjoining its roots. The differential
equation propagates order three to order p modulo p². Crossing the next
three indices while retaining a factor p forces order p+3 modulo p.
This contradicts Lucas and the ordinary point bound for F_t.

The same scout proposed the whole-cluster trace obstruction for 3 times
powers of 13. We use coprime lifting on Euler derivatives, a finite
half-plane argument, and a polynomial identity modulo 169 to implement it.
-/

open Polynomial Finset

namespace OMA.R_oeis_a002893_R3_H2_R1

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

lemma wr_euler_coeff {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (X * derivative P).coeff k = P.coeff k * (k : R) := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

lemma wr_dvd_der {R : Type*} [CommRing R] {P D : R[X]} {k : ℕ}
    (h : D^(k+1) ∣ P) : D^k ∣ derivative P := by
  obtain ⟨Q, rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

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

lemma wr_raise_weighted {R : Type*} [CommRing R] {k : ℕ} {D F : R[X]}
    (hm : D.Monic) (hd : IsCoprime D (derivative D))
    (hf : D^(k+1) ∣ F) (h1 : D^(k+1) ∣ derivative F) :
    D^(k+2) ∣ C ((k+1 : ℕ) : R) * F := by
  obtain ⟨Q, rfl⟩ := hf
  rw [derivative_mul, derivative_pow_succ, ← Nat.cast_succ] at h1
  have h2 := (dvd_add_left (dvd_mul_right (D^(k+1)) (derivative Q))).mp h1
  obtain ⟨P, hp⟩ := h2
  rw [pow_succ, mul_assoc (D^k), show C ((k+1 : ℕ) : R) * D^k * derivative D * Q =
    D^k * (derivative D * (C ((k+1 : ℕ) : R) * Q)) by ring] at hp
  have hx := (hm.pow k).isRegular.left hp
  have hq : D ∣ C ((k+1 : ℕ) : R) * Q := hd.dvd_of_dvd_mul_left ⟨P, hx⟩
  rw [pow_succ D (k+1), mul_left_comm (C _) (D^(k+1))]
  exact mul_dvd_mul_left _ hq

lemma wr_raise_unit {R : Type*} [CommRing R] {k : ℕ} {D F : R[X]}
    (hm : D.Monic) (hd : IsCoprime D (derivative D)) (hu : IsUnit ((k+1 : ℕ) : R))
    (hf : D^(k+1) ∣ F) (h1 : D^(k+1) ∣ derivative F) :
    D^(k+2) ∣ F := by
  have hu' := hu.map (C : R →+* R[X])
  have hc : IsCoprime (D^(k+2)) (C ((k+1 : ℕ) : R)) :=
    ⟨0, hu'.unit⁻¹.val, by rw [zero_mul, zero_add]; exact hu'.val_inv_mul⟩
  exact hc.dvd_of_dvd_mul_left (wr_raise_weighted hm hd hf h1)

theorem wr_to_p {R : Type*} [CommRing R] {p : ℕ} (hp : 3 ≤ p)
    (hu : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : R)) (F A B C₁ E D : R[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative F)) =
      B * derivative (derivative F) + C₁ * derivative F + E * F)
    (h3 : D^3 ∣ F) : D^p ∣ F := by
  suffices hh : ∀ k : ℕ, k + 3 ≤ p → D^(k+3) ∣ F by
    simpa only [Nat.sub_add_cancel hp] using hh (p-3) (by omega)
  intro k
  induction k with
  | zero => exact fun _ => h3
  | succ k ih =>
    intro hk
    have hf := ih (by omega)
    have h1 := wr_dvd_der (k := k+2) hf
    have h2 := wr_dvd_der (k := k+1) h1
    have h1' := dvd_trans (pow_dvd_pow D (by omega : k+1 ≤ k+2)) h1
    have hf' := dvd_trans (pow_dvd_pow D (by omega : k+1 ≤ k+3)) hf
    have h3' : D^(k+1) ∣ derivative (derivative (derivative F)) := by
      apply hc.pow_left.dvd_of_dvd_mul_left
      rw [ho]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 B) (dvd_mul_of_dvd_right h1' C₁))
        (dvd_mul_of_dvd_right hf' E)
    have h2' := wr_raise_unit (k := k) hm hd (hu _ (by omega) (by omega)) h2 h3'
    have h1'' := wr_raise_unit (k := k+1) hm hd (hu _ (by omega) (by omega)) h1 h2'
    exact wr_raise_unit (k := k+2) hm hd (hu _ (by omega) (by omega)) hf h1''

/-- At the final three exponents the falling factorial contains exactly one p.
We keep it as a multiplier instead of cancelling it. -/
lemma wr_cross_p {R : Type*} [CommRing R] {p : ℕ} (hp : 3 ≤ p)
    (hu : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : R))
    (hup : IsUnit ((p+1 : ℕ) : R)) (hupp : IsUnit ((p+2 : ℕ) : R))
    (F A B C₁ E D : R[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative F)) =
      B * derivative (derivative F) + C₁ * derivative F + E * F)
    (hf : D^p ∣ F) : D^(p+3) ∣ C (p : R) * F := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k+3 := ⟨p-3, by omega⟩
  have hode (i : ℕ) (g0 : D^i ∣ F) (g1 : D^i ∣ derivative F)
      (g2 : D^i ∣ derivative (derivative F)) :
      D^i ∣ derivative (derivative (derivative F)) := by
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [ho]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right g2 B) (dvd_mul_of_dvd_right g1 C₁))
      (dvd_mul_of_dvd_right g0 E)
  have f1 := wr_dvd_der (k := k+2) hf
  have f2 := wr_dvd_der (k := k+1) f1
  have f3 := hode (k+1) ((pow_dvd_pow D (by omega : k+1 ≤ k+3)).trans hf)
    ((pow_dvd_pow D (by omega : k+1 ≤ k+2)).trans f1) f2
  have g2 := wr_raise_unit (k := k) hm hd (hu _ (by omega) (by omega)) f2 f3
  have g1 := wr_raise_unit (k := k+1) hm hd (hu _ (by omega) (by omega)) f1 g2
  have g3 := hode (k+2) ((pow_dvd_pow D (by omega : k+2 ≤ k+3)).trans hf) f1 g2
  have h2 := wr_raise_unit (k := k+1) hm hd (hu _ (by omega) (by omega)) g2 g3
  have h3 := hode (k+3) hf g1 h2
  have j0 := wr_raise_weighted (k := k+2) hm hd hf g1
  have j1 := wr_raise_weighted (k := k+2) hm hd g1 h2
  have j2 := wr_raise_weighted (k := k+2) hm hd h2 h3
  have i0 := wr_raise_unit (k := k+3) hm hd hup j0
    (by simpa only [derivative_mul, derivative_C, zero_mul, zero_add] using j1)
  have i1 := wr_raise_unit (k := k+3) hm hd hup j1
    (by simpa only [derivative_mul, derivative_C, zero_mul, zero_add] using j2)
  exact wr_raise_unit (k := k+4) hm hd hupp i0
    (by simpa only [derivative_mul, derivative_C, zero_mul, zero_add] using i1)

lemma wr_annihilator {p : ℕ} [Fact p.Prime] {P : (ZMod (p^2))[X]}
    (h : C (p : ZMod (p^2)) * P = 0) : C (p : ZMod (p^2)) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun Q : (ZMod (p^2))[X] => Q.coeff i) h
  simp only [coeff_C_mul, coeff_zero] at he
  rw [← ZMod.natCast_zmod_val (P.coeff i), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at he
  conv_lhs at he => rw [sq]
  have hd := Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos he
  obtain ⟨v,hv⟩ := hd
  refine ⟨(v : ZMod (p^2)), ?_⟩
  rw [← Nat.cast_mul, ← hv, ZMod.natCast_zmod_val]

lemma wr_unscale {p : ℕ} [Fact p.Prime] {F G : (ZMod (p^2))[X]}
    (hm : G.Monic) (h : G ∣ C (p : ZMod (p^2)) * F) :
    G.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ∣
    F.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) := by
  let c := C (p : ZMod (p^2))
  have hz : c*c = 0 := by
    unfold c
    rw [← map_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self, map_zero]
  obtain ⟨P,hP⟩ := h
  have h0 : c * P = 0 := by
    apply hm.mul_right_eq_zero_iff.mp
    rw [mul_left_comm, ← hP]
    change c * (c * F) = 0
    rw [← mul_assoc, hz, zero_mul]
  obtain ⟨Q,hQ⟩ := wr_annihilator h0
  have h1 : c * (F - G * Q) = 0 := by
    rw [mul_sub, mul_left_comm c G]
    unfold c
    rw [hP, hQ, sub_self]
  obtain ⟨T,hT⟩ := wr_annihilator h1
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  refine ⟨Q.map f, ?_⟩
  rw [sub_eq_iff_eq_add.mp hT, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    map_natCast, ZMod.natCast_self, map_zero, zero_mul, zero_add, Polynomial.map_mul]

theorem wr_general {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (F A B C₁ E D : (ZMod (p^2))[X])
    (hm : D.Monic) (hc : IsCoprime D A) (hd : IsCoprime D (derivative D))
    (ho : A * derivative (derivative (derivative F)) =
      B * derivative (derivative F) + C₁ * derivative F + E * F)
    (h3 : D^3 ∣ F) :
    D.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ^ (p+3) ∣
    F.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) := by
  have hu : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : ZMod (p^2)) :=
    fun _ h h' => wr_smallunit h h'
  have hu' (i : ℕ) (hi : 0 < i) (hi' : i < p) : IsUnit ((p+i : ℕ) : ZMod (p^2)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2),
      Nat.dvd_add_right (dvd_refl p)]
    exact Nat.not_dvd_of_pos_of_lt hi hi'
  have hf := wr_to_p (by omega : 3 ≤ p) hu F A B C₁ E D hm hc hd ho h3
  have g := wr_cross_p (by omega : 3 ≤ p) hu (hu' 1 (by decide) (by omega))
    (hu' 2 (by decide) (by omega)) F A B C₁ E D hm hc hd ho hf
  rw [← Polynomial.map_pow]
  exact wr_unscale (hm.pow _) g

lemma gl_choose {p t j : ℕ} [Fact p.Prime] (b i : ℕ) (ht : t < p) (hj : j < p) :
    ((b*p+t).choose (i*p+j) : ZMod p) = (b.choose i : ZMod p) * (t.choose j : ZMod p) := by
  have hp : 0 < p := by omega
  rw [mul_comm (b.choose i : ZMod p), ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans
  rw [add_comm (b*p), add_comm (i*p), Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hp, Nat.add_mul_div_right _ _ hp, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hj, zero_add, zero_add]

lemma gl_central {p j : ℕ} [Fact p.Prime] (i : ℕ) (hj : j < p) :
    ((i*p+j).centralBinom : ZMod p) = (i.centralBinom : ZMod p) * (j.centralBinom : ZMod p) := by
  have hp : 0 < p := by omega
  have e (a b : ℕ) :
      (a.choose b : ZMod p) = ((a % p).choose (b % p) : ZMod p) * ((a / p).choose (b / p) : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
  unfold Nat.centralBinom
  rw [mul_add, ← mul_assoc, e (2*i*p+2*j) (i*p+j), e (2*j) j,
      add_comm (2*i*p) (2*j), add_comm (i*p) j,
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hp, Nat.add_mul_div_right _ _ hp,
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, zero_add]
  by_cases h : 2*j < p
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_comm]
  · have hm : 2*j % p < j := by
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*j), Nat.mod_eq_of_lt (by omega : 2*j-p < p)]
      omega
    simp [Nat.choose_eq_zero_of_lt hm]

lemma gl_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (b p : ℕ) :
    ∑ j ∈ range (b*p), f j = ∑ i ∈ range b, ∑ j ∈ range p, f (i*p+j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

set_option maxHeartbeats 800000 in
theorem gl_lucas (p b t : ℕ) (hp : p.Prime) (ht : t < p) (F : ℕ → ℤ[X])
    (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) :
    (F (b*p+t)).map (Int.castRingHom (ZMod p)) =
    (F b).map (Int.castRingHom (ZMod p)) ^ p * (F t).map (Int.castRingHom (ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n j : ℕ) := C ((n.choose j : ZMod p)^2 * ((n-j).centralBinom : ZMod p)) * X^j
  have expr (n k : ℕ) (hk : n < k) :
      (F n).map (Int.castRingHom (ZMod p)) = ∑ j ∈ range k, f n j := by
    rw [hf]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Int.coe_castRingHom, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_pow]
    trans ∑ j ∈ range (n+1), f n j
    · apply sum_congr rfl
      intro j hj
      rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj))]
    apply sum_subset (range_mono (by omega : n+1 ≤ k))
    intro j _ hj
    rw [mem_range] at hj
    simp [f, Nat.choose_eq_zero_of_lt (by omega : n < j)]
  rw [expr (b*p+t) ((b+1)*p) (by rw [add_mul, one_mul]; omega), gl_blocks,
    expr b (b+1) (by omega), expr t p ht, sum_pow_char, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  unfold f
  rw [gl_choose b i ht hj]
  by_cases hjt : j ≤ t
  · have hsub : b*p+t-(i*p+j) = (b-i)*p+(t-j) := by
      rw [Nat.sub_mul]
      have hle : i*p ≤ b*p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [hsub, gl_central _ (by omega : t-j < p), mul_pow (C _) (X^i) p,
      ← map_pow, ZMod.pow_card, ← pow_mul, pow_add]
    simp only [map_mul, map_pow]
    ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : t < j)]

theorem gl_two (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) :
    F 2 = X^2 + C 8 * X + C 6 := by
  rw [hf]
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  ring

lemma gm_lift {p : ℕ} (U V : ℤ[X]) (h : IsCoprime (U.map (Int.castRingHom (ZMod p)))
    (V.map (Int.castRingHom (ZMod p)))) :
    IsCoprime (U.map (Int.castRingHom (ZMod (p^2)))) (V.map (Int.castRingHom (ZMod (p^2)))) := by
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^2))
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨R,rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective A
  obtain ⟨S,rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective B
  let T := 1 - (R*U+S*V)
  have he : T.map f = 0 := by
    change R.map f * U.map f + S.map f * V.map f = 1 at hAB
    simp only [T,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,hAB,sub_self]
  have hz : T.map g * T.map g = 0 := by
    have h0 : (0 : ℤ[X]).map f ∣ T.map f := by rw [he]; exact dvd_zero _
    have h1 := ovLiftProduct T T 0 p h0 h0
    simpa [g,Polynomial.map_mul] using h1
  refine ⟨(1+T.map g)*R.map g,(1+T.map g)*S.map g,?_⟩
  change _ * U.map g + _ * V.map g = 1
  simp only [T,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] at hz ⊢
  linear_combination -hz

lemma gm_share {K : Type*} [Field K] {D U V : K[X]} (hi : Irreducible D)
    {p : ℕ} (hp : 3 ≤ p) (h : D^p ∣ U*V) (hn : ¬ D^3 ∣ U) : D^(p-2) ∣ V := by
  have pr := hi.prime
  by_cases hu : D ∣ U
  · obtain ⟨R,rfl⟩ := hu
    have h1 : D^(p-1) ∣ R*V := by
      rw [mul_assoc, show p = (p-1)+1 by omega, pow_succ'] at h
      exact (mul_dvd_mul_iff_left pr.ne_zero).mp h
    by_cases hr : D ∣ R
    · obtain ⟨S,rfl⟩ := hr
      have ns : ¬ D ∣ S := fun hs => hn (by rw [show (3:ℕ) = 1+1+1 by rfl, pow_succ', pow_succ',pow_one]; exact mul_dvd_mul_left _ (mul_dvd_mul_left _ hs))
      rw [mul_assoc,show p-1 = p-2+1 by omega, pow_succ'] at h1
      exact pr.pow_dvd_of_dvd_mul_left _ ns ((mul_dvd_mul_iff_left pr.ne_zero).mp h1)
    exact dvd_trans (pow_dvd_pow _ (by omega : p-2 ≤ p-1)) (pr.pow_dvd_of_dvd_mul_left _ hr h1)
  exact dvd_trans (pow_dvd_pow _ (by omega : p-2 ≤ p)) (pr.pow_dvd_of_dvd_mul_left _ hu h)

lemma gm_degree {p b t : ℕ} (hp : p.Prime) (ho : 5 ≤ p)
    (P Q D : ℤ[X]) (hm : P.Monic) (mq : Q.Monic)
    (he : P.natDegree + Q.natDegree = b*p+t) (hsmall : P.natDegree ≤ Q.natDegree)
    (hi : Irreducible (D.map (Int.castRingHom (ZMod p))))
    (hd : (D.map (Int.castRingHom (ZMod p))).natDegree = b)
    (hdiv : (D.map (Int.castRingHom (ZMod p)))^p ∣ (P*Q).map (Int.castRingHom (ZMod p)))
    (hn : ¬ (D.map (Int.castRingHom (ZMod (p^2))))^3 ∣
      (P*Q).map (Int.castRingHom (ZMod (p^2)))) : P.natDegree ≤ t+2*b := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  rw [Polynomial.map_mul] at hdiv
  have hb (R : ℤ[X]) (hr : R.Monic) (h : (D.map f)^(p-2) ∣ R.map f) :
      b*p ≤ R.natDegree + 2*b := by
    have hw := natDegree_le_of_dvd h (hr.map f).ne_zero
    rw [hr.natDegree_map, natDegree_pow, hd] at hw
    rw [show b*p = (p-2)*b + 2*b by rw [← add_mul, Nat.sub_add_cancel (by omega), mul_comm]]
    omega
  by_contra! hbig
  have hP : (D^3).map f ∣ P.map f := by
    rw [Polynomial.map_pow]
    by_contra h
    have := hb Q mq (gm_share hi (by omega) hdiv h)
    omega
  have hQ : (D^3).map f ∣ Q.map f := by
    rw [Polynomial.map_pow]
    by_contra h
    rw [mul_comm] at hdiv
    have := hb P hm (gm_share hi (by omega) hdiv h)
    omega
  apply hn
  rw [← Polynomial.map_pow]
  exact ovLiftProduct P Q (D^3) p hP hQ

lemma gm_sun (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n : ℕ) :
    (F n).Monic ∧ (F n).natDegree = n ∧
    ∀ m : ℕ, ∃ A B E : (ZMod m)[X],
      (X - C 4) * X^3 * derivative (derivative (derivative ((F n).map (Int.castRingHom (ZMod m))))) =
      A * derivative (derivative ((F n).map (Int.castRingHom (ZMod m)))) +
      B * derivative ((F n).map (Int.castRingHom (ZMod m))) + E * ((F n).map (Int.castRingHom (ZMod m))) := by
  have hc (j : ℕ) : (F n).coeff j = if j ≤ n then
      (((n.choose (n-j)^2 * (n-j).centralBinom : ℕ)) : ℤ) else 0 := by
    rw [hf]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hl : (F n).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [hc, if_neg (by omega)]
  have he : (F n).coeff n = 1 := by simp [hc,Nat.centralBinom]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hl he,
    natDegree_eq_of_le_of_coeff_ne_zero hl (by simp [he]), fun m => sg_ode n _ ?_⟩
  intro j
  rw [coeff_map,hc]
  split <;> simp

theorem sun_general_bound (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hi : Irreducible ((F b).map (Int.castRingHom (ZMod p))))
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 4)*X^3))
    (P : ℤ[X]) (hm : P.Monic) (hs : P.natDegree ≤ (b*p+t)/2) (hdiv : P ∣ F (b*p+t)) :
    P.natDegree ≤ t+2*b := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^2))
  obtain ⟨Q,hq⟩ := hdiv
  obtain ⟨mn,dn,on'⟩ := gm_sun F hf (b*p+t)
  obtain ⟨mb,db,_⟩ := gm_sun F hf b
  obtain ⟨mt,dt,ot⟩ := gm_sun F hf t
  rw [hq] at mn dn
  have mq := Monic.of_mul_monic_left hm mn
  rw [natDegree_mul hm.ne_zero mq.ne_zero] at dn
  have hL := gl_lucas p b t hp ht F hf
  have hd : ((F b).map f).natDegree = b := (mb.natDegree_map f).trans db
  refine gm_degree hp ho P Q (F b) hm mq dn (by omega) hi hd
    (by rw [← hq, hL]; exact dvd_mul_right _ _) ?_
  intro h3
  rw [← hq] at h3
  have hs' : IsCoprime ((F b).map f) (derivative ((F b).map f)) :=
    PerfectField.separable_of_irreducible hi
  have hd' : IsCoprime ((F b).map g) (derivative ((F b).map g)) := by
    rw [derivative_map] at hs' ⊢
    exact gm_lift _ _ hs'
  have hc' : IsCoprime ((F b).map g) ((X-C 4)*X^3) := by
    have H := gm_lift (p := p) (F b) ((X-C 4)*X^3) (by simpa [map_ofNat] using hc)
    simpa [g,map_ofNat] using H
  obtain ⟨A,B,E,H⟩ := on' (p^2)
  have he := wr_general ho _ _ A B E _ (mb.map g) hc' hd' H h3
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have red (R : ℤ[X]) : (R.map g).map π = R.map f := by
    rw [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  change ((F b).map g |>.map π) ^ (p+3) ∣ ((F (b*p+t)).map g).map π at he
  rw [red,red, pow_add] at he
  change (F (b*p+t)).map f = ((F b).map f)^p * (F t).map f at hL
  rw [hL] at he
  have hft := (mul_dvd_mul_iff_left (pow_ne_zero p (mb.map f).ne_zero)).mp he
  obtain ⟨A',B',E',H'⟩ := ot p
  have hu (i : ℕ) (h : 0 < i) (h' : i < p) : IsUnit (i : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h h')).symm
  have htp := wr_to_p (by omega : 3 ≤ p) hu _ _ A' B' E' _ (mb.map f) hc hs' H' hft
  have hdeg := natDegree_le_of_dvd htp (mt.map f).ne_zero
  have hb : 0 < ((F b).map f).natDegree := (mb.map f).natDegree_pos_of_not_isUnit hi.not_isUnit
  rw [natDegree_pow,mt.natDegree_map,dt] at hdeg
  exact ht.not_ge (le_trans (Nat.le_mul_of_pos_right _ hb) hdeg)

theorem seven_ten (p : ℕ) (hp : p.Prime) (hr : p % 40 = 7) :
    ¬ IsSquare (10 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : p ≠ 2 := by omega
  have ht := (ZMod.exists_sq_eq_two_iff he).mpr (Or.inr (by omega))
  have hs : ¬ IsSquare (5 : ZMod p) := by
    have H := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) he
    have hc : (p : ZMod 5) = (2 : ℕ) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    rw [hc, Nat.cast_ofNat, Nat.cast_ofNat] at H
    rw [← H, ZMod.exists_sq_eq_two_iff (by decide : 5 ≠ 2)]
    decide
  intro h
  apply hs
  have hz : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [show (10 : ZMod p) = 5 * 2 by ring] at h
  simpa only [mul_div_cancel_right₀ _ hz] using h.div ht

theorem seven (p : ℕ) (hp : p.Prime) (hr : p % 40 = 7)
    (D : (ZMod p)[X]) (he : D = X^2 + C 8 * X + C 6) :
    D.Monic ∧ D.natDegree = 2 ∧ Irreducible D ∧ IsCoprime D ((X - C 4)*X^3) := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : D.natDegree = 2 := by
    rw [he]
    simpa using natDegree_quadratic (a := (1 : ZMod p)) (b := 8) (c := 6) one_ne_zero
  have hm : D.Monic := by
    rw [Monic, leadingCoeff, hd, he]
    simp [coeff_X_pow]
  have hi : Irreducible D := by
    by_contra hn
    obtain ⟨a,b,hc,hl⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hn
    simp [he, coeff_X_pow, coeff_C] at hc hl
    apply seven_ten p hp hr
    refine ⟨a-4, ?_⟩
    linear_combination -hc + a * hl
  refine ⟨hm,hd,hi, IsCoprime.mul_right ?_ (IsCoprime.pow_right ?_)⟩
  · apply hi.coprime_iff_not_dvd.mpr
    intro h
    have := natDegree_le_of_dvd h (X_sub_C_ne_zero 4)
    simp [hd] at this
  · apply hi.coprime_iff_not_dvd.mpr
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    simp [hd] at this

theorem ovComposite (t : ℕ) (ht : Odd t) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ N < p ∧ 2*t+2 ≤ p ∧ t+2 < 2^(padicValNat 2 (p+t)) ∧
      (∀ q r : ℕ, q.Prime → p+t ≠ q^(r+1)) := by
  let k := t+2
  have hk : t+2 < 2^k := Nat.lt_two_pow_self
  have h2 : 2 ∣ 2^k := dvd_pow_self 2 (by unfold k; omega)
  have ho : Odd (2^k-t) := by
    obtain ⟨i,hi⟩ := h2
    obtain ⟨j,hj⟩ := ht
    exact ⟨i-j-1, by omega⟩
  have hu : (2^k-t).Coprime (2^(k+1)) := ho.coprime_two_right.pow_right _
  obtain ⟨p,hpn,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (N+2^k+2*t+5) (by positivity) hu
  have he' : p+t ≡ 2^k [MOD 2^(k+1)] := by
    simpa only [Nat.sub_add_cancel (by omega : t ≤ 2^k)] using he.add_right t
  have hd : 2^k ∣ p+t := (he'.dvd_iff (pow_dvd_pow 2 (Nat.le_succ k))).mpr dvd_rfl
  have hn : ¬2^(k+1) ∣ p+t := by
    intro hh
    have H := Nat.le_of_dvd (by positivity : 0 < 2^k) ((he'.dvd_iff dvd_rfl).mp hh)
    rw [pow_succ] at H
    omega
  have hv : padicValNat 2 (p+t) = k := by
    rw [Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (by omega : p+t ≠ 0)] at hd hn
    omega
  refine ⟨p,hp,by omega,by omega,by omega,by rw [hv]; exact hk,?_⟩
  intro q r hq heq
  have hq' : 2 ∣ q^(r+1) := heq ▸ dvd_trans h2 hd
  have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
    (Nat.prime_two.dvd_of_dvd_pow hq')
  subst q
  rw [heq,padicValNat.prime_pow] at hv
  rw [hv] at heq
  omega

open OMA.S_oeis_a002893

theorem sun_general_irreducible (p b t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (hi : Irreducible ((F b).map (Int.castRingHom (ZMod p))))
    (hc : IsCoprime ((F b).map (Int.castRingHom (ZMod p))) ((X-C 4)*X^3))
    (hbin : t+2*b < 2^(padicValNat 2 (b*p+t))) : Irreducible (g (b*p+t)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : 0 < b := by
    obtain ⟨mb,db,_⟩ := gm_sun F hf b
    have H := (mb.map (Int.castRingHom (ZMod p))).natDegree_pos_of_not_isUnit hi.not_isUnit
    rwa [mb.natDegree_map,db] at H
  have hdeg := OMA.R_oeis_a002893_R3.g_natDegree (b*p+t)
  have hpos : 0 < (g (b*p+t)).natDegree := by rw [hdeg]; positivity
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hpos)
    (not_isUnit_of_natDegree_pos _ hpos)).mpr
  intro q _ hr hd
  rw [mem_Ioc, hdeg] at hr
  obtain ⟨P, hm, he, hmod, hdiv⟩ := OMA.SunBinary.reverse_factor (b*p+t) hd
  rw [← he] at hr hmod
  have hsmall := sun_general_bound F hf p b t hp ho ht hi hc P hm hr.2 (by rw [hf]; exact hdiv)
  exact OMA.SunBinary.small_degree_not_dvd (pow_padicValNat_dvd (p := 2) (n := b*p+t))
    hr.1 (lt_of_le_of_lt hsmall hbin) hm rfl hmod hdiv

theorem sun_seven (p : ℕ) (hp : p.Prime) (hr : p % 40 = 7) :
    Irreducible (g (2*p+2)) := by
  let F (n : ℕ) := ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
  have he := gl_two F (fun _ => rfl)
  obtain ⟨_,_,hi,hc⟩ := seven p hp hr ((F 2).map (Int.castRingHom (ZMod p)))
    (by rw [he]; simp [map_ofNat])
  apply sun_general_irreducible p 2 2 hp (by omega) (by omega) F (fun _ => rfl) hi hc
  have hv : 4 ≤ padicValNat 2 (2*p+2) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (by omega : 2*p+2 ≠ 0)).mp (by norm_num; omega)
  exact lt_of_lt_of_le (by decide : 2+2*2 < 2^4) (Nat.pow_le_pow_right (by decide) hv)

theorem sun_near_prime (p t : ℕ) (hp : p.Prime) (ho : 5 ≤ p) (ht : t < p)
    (hbin : t+2 < 2^(padicValNat 2 (p+t))) : Irreducible (g (p+t)) := by
  let : Fact p.Prime := ⟨hp⟩
  let F (n : ℕ) := ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
  have he : (F 1).map (Int.castRingHom (ZMod p)) = X + C 2 := by
    norm_num [F,Finset.sum_range_succ,Nat.choose,Nat.centralBinom]
    rw [map_ofNat, add_comm]
  rw [← one_mul p] at hbin ⊢
  refine sun_general_irreducible p 1 t hp ho ht F (fun _ => rfl) ?_ ?_ (by simpa using hbin)
  · rw [he]
    exact irreducible_of_degree_eq_one (degree_X_add_C _)
  · rw [he]
    have h := wr_coprime ho
    let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    simpa [map_ofNat] using h.map (Polynomial.mapRingHom π)

/-- Arbitrarily large non-prime-power examples for every fixed positive odd shift. -/
theorem sun_infinite (t : ℕ) (ht : Odd t) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (∀ q r : ℕ, q.Prime → p+t ≠ q^(r+1)) ∧
      Irreducible (g (p+t)) := by
  obtain ⟨p,hp,ho,hN,hnear,hbin,hcomp⟩ := ovComposite t ht N
  exact ⟨p,hp,hN,hcomp,sun_near_prime p t hp ho (by omega) hbin⟩

namespace EqualDigits

lemma cancel_p (p : ℕ) (hp : p.Prime) (D T : ℤ[X])
    (hd : D.map (Int.castRingHom (ZMod p)) ≠ 0)
    (h : D.map (Int.castRingHom (ZMod (p^2))) ∣
      (C (p : ℤ) * T).map (Int.castRingHom (ZMod (p^2)))) :
    D.map (Int.castRingHom (ZMod p)) ∣ T.map (Int.castRingHom (ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  obtain ⟨U, V, he⟩ := ovLift _ D (p^2) h
  have hz : (C (p : ℤ)).map f = 0 := by
    rw [Polynomial.map_C]
    change C (((p : ℤ) : ZMod p)) = 0
    simp
  rw [Nat.cast_pow, _root_.map_pow] at he
  have he' := congrArg (Polynomial.map f) he
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, hz, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he'
  have hu := (mul_eq_zero.mp he'.symm).resolve_left hd
  have hv : C (p : ℤ) ∣ U := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (U.coeff i) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (fun R : (ZMod p)[X] => R.coeff i) hu
  obtain ⟨W, hw⟩ := hv
  have hz' : C (p : ℤ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
  have ht : T = D * W + C (p : ℤ) * V := by
    apply mul_left_cancel₀ hz'
    rw [he, hw]
    ring
  change D.map f ∣ T.map f
  rw [ht, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hz, zero_mul, add_zero]
  exact dvd_mul_right _ _

end EqualDigits

/-- Reciprocal form, using OMA.SunPrimeLift Babbage coefficients from @teamwong111 (R3)
based on the mathematics.distributed.systems project. -/
theorem gl_babbage (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    (F (a * p ^ r)).map (Int.castRingHom (ZMod (p ^ 2))) =
    ((F a).map (Int.castRingHom (ZMod (p ^ 2)))).comp (X ^ (p ^ r)) := by
  have cf (n k : ℕ) : (F n).coeff k = if k ≤ n then
      ((n.choose (n-k)^2 * (n-k).centralBinom : ℕ) : ℤ) else 0 := by
    rw [hf]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  ext k
  rw [coeff_map, OMA.SunPrimeLift.comp_pow_coeff _ hpr, cf]
  by_cases hd : p ^ r ∣ k
  · rw [if_pos hd, coeff_map, cf]
    obtain ⟨d,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left d hpr, mul_comm (p^r) d]
    simp only [Nat.mul_le_mul_right_iff hpr]
    by_cases h : d ≤ a
    · rw [if_pos h, if_pos h, ← Nat.sub_mul]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (OMA.SunPrimeLift.sunCoeff_mul_prime_pow_modEq_sq hp r a (a-d))
    · rw [if_neg h, if_neg h]
  · rw [if_neg hd]
    split_ifs with hk
    · have hnd : ¬ p ^ r ∣ a * p ^ r - k := by
        intro h
        have h1 := Nat.dvd_sub (dvd_mul_left (p ^ r) a) h
        rw [Nat.sub_sub_self hk] at h1
        exact hd h1
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (OMA.SunPrimeLift.prime_sq_dvd_sunCoeff_of_not_dvd hp r a _ hnd)
    · simp

theorem gl_power (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    (F (a * p ^ r)).map (Int.castRingHom (ZMod p)) =
    (F a).map (Int.castRingHom (ZMod p)) ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h0 : F 0 = 1 := by simp [hf, Nat.centralBinom]
    have h := gl_lucas p (a*p^r) 0 hp hp.pos F hf
    rw [add_zero, h0, Polynomial.map_one, mul_one, ih, ← pow_mul, ← pow_succ, mul_assoc,
      ← pow_succ] at h
    exact h

theorem t13_small (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (r : ℕ) : (X-C 2)^(13^r) ∣ (F (3*13^r-1)).map (Int.castRingHom (ZMod 13)) := by
  induction r with
  | zero =>
    simp only [pow_zero, mul_one, pow_one, show 3-1 = 2 by decide, gl_two F hf]
    rw [dvd_iff_isRoot, IsRoot.def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Int.coe_castRingHom, Int.cast_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    decide
  | succ r ih =>
    have ha : 0 < 13^r := by positivity
    rw [pow_succ, pow_mul, ← mul_assoc, show 3 * 13^r * 13 - 1 = (3*13^r-1)*13+12 by omega,
      gl_lucas 13 _ 12 (by decide) (by decide) F hf]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ih 13) _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
lemma t13_bez {R : Type*} [CommRing R] (y : R) :
    ∃ U V W : R,
      13 = U*((y^13)^3+18*(y^13)^2+54*y^13+20)
        - V*(y^3+18*y^2+54*y+20)^2 - 169*W := by
  refine ⟨6 + 9*y^1 + 3*y^2 + 5*y^3 + 9*y^4 ,
    -1 + 65*y^1 + 3*y^2 - 34*y^3 - 53*y^4 + 32*y^5 - 22*y^6 - 6*y^7 + 71*y^8 - 12*y^9 - 30*y^10 - 22*y^11 - 67*y^12 + 80*y^13 + 49*y^14 - 47*y^15 + 41*y^16 + 51*y^17 - 52*y^18 - 2*y^19 - 34*y^20 - 43*y^21 - 78*y^22 - 27*y^23 - 39*y^24 - 43*y^25 - 79*y^26 - 4*y^27 - 55*y^28 + 1*y^29 + 73*y^30 - 56*y^31 - 10*y^32 - 25*y^33 + 18*y^34 - 6*y^35 + 19*y^36 + 9*y^37 ,
    3 - 140*y^1 - 816*y^2 - 1344*y^3 - 264*y^4 + 1132*y^5 + 1161*y^6 + 315*y^7 + 149*y^8 - 562*y^9 - 1183*y^10 - 120*y^11 + 1046*y^12 + 1510*y^13 + 643*y^14 - 1386*y^15 - 1312*y^16 - 396*y^17 - 1001*y^18 - 800*y^19 + 531*y^20 + 1051*y^21 + 1611*y^22 + 2401*y^23 + 2708*y^24 + 2214*y^25 + 2102*y^26 + 2489*y^27 + 2492*y^28 + 1833*y^29 + 1257*y^30 - 149*y^31 - 701*y^32 + 544*y^33 + 963*y^34 + 567*y^35 - 25*y^36 - 280*y^37 - 494*y^38 - 405*y^39 - 153*y^40 - 27*y^41 - 2*y^42  , ?_⟩
  ring

lemma t13_quad :
    let D : (ZMod 13)[X] := X^2 + C 7 * X + C 3
    D.Monic ∧ D.natDegree = 2 ∧ Irreducible D := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro D
  have hd : D.natDegree = 2 := by
    simpa [D] using natDegree_quadratic (a := (1 : ZMod 13)) (b := 7) (c := 3) one_ne_zero
  have hm : D.Monic := by
    rw [Monic, leadingCoeff, hd]
    simp [D, coeff_X_pow]
  refine ⟨hm,hd,?_⟩
  by_contra hn
  obtain ⟨a,b,hc,hl⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hn
  simp [D, coeff_X_pow, coeff_C] at hc hl
  have h : ∀ a b : ZMod 13, 3 = a*b → 7 ≠ a+b := by decide
  exact h a b hc hl

lemma t13_alloc (P Q : (ZMod 13)[X]) (M : ℕ) (_hM : 0 < M)
    (hm : P.Monic) (hn : Q.Monic) (hp : 0 < P.natDegree) (hs : P.natDegree ≤ Q.natDegree)
    (hc : IsCoprime P Q)
    (he : P*Q = ((X-C 2) * (X^2 + C 7 * X + C 3)) ^ M) :
    P.natDegree = M ∧ Q.natDegree = 2*M ∧ P = (X-C 2)^M := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let L : (ZMod 13)[X] := X-C 2
  let D : (ZMod 13)[X] := X^2 + C 7 * X + C 3
  have hl : L.Monic := monic_X_sub_C 2
  have hl' : L.natDegree = 1 := natDegree_X_sub_C 2
  obtain ⟨hmD,hd,hi⟩ := t13_quad
  change P*Q = (L*D)^M at he
  rw [mul_pow] at he
  have hdeg := congrArg natDegree he
  rw [hm.natDegree_mul hn, (hl.pow M).natDegree_mul (hmD.pow M), natDegree_pow, natDegree_pow, hd, hl'] at hdeg
  have hcp : IsCoprime D P := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have hcq := hc.of_isCoprime_of_dvd_left h
    have hdvd : D^M ∣ P*Q := by rw [he]; exact dvd_mul_left _ _
    have hle := natDegree_le_of_dvd (hcq.pow_left.dvd_of_dvd_mul_right hdvd) hm.ne_zero
    rw [natDegree_pow, hd] at hle
    omega
  have hpL : P ∣ L^M := hcp.symm.pow_right.dvd_of_dvd_mul_right (he ▸ dvd_mul_right P Q)
  have hlP : L ∣ P := by
    by_contra h
    have hco := (irreducible_X_sub_C (2 : ZMod 13)).coprime_iff_not_dvd.mpr h
    exact not_isUnit_of_natDegree_pos P hp (hco.symm.pow_right.isUnit_of_dvd hpL)
  have hlQ := hc.of_isCoprime_of_dvd_left hlP
  have hlm : L^M ∣ P*Q := by rw [he]; exact dvd_mul_right _ _
  have ep : P = L^M := eq_of_monic_of_dvd_of_natDegree_le (hl.pow M) hm
    (hlQ.pow_left.dvd_of_dvd_mul_right hlm) (natDegree_le_of_dvd hpL (hl.pow M).ne_zero)
  have hde : P.natDegree = M := by rw [ep, natDegree_pow, hl', mul_one]
  exact ⟨hde, by omega, ep⟩

lemma t13_seed (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) :
    F 3 = X^3 + C 18 * X^2 + C 54 * X + C 20 := by
  rw [hf]
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  ring

lemma t13_full (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (e : ℕ) :
    (F (3*13^e)).map (Int.castRingHom (ZMod (13^2))) =
    (X^(13^e))^3 + 18*(X^(13^e))^2 + 54*X^(13^e) + 20 := by
  rw [gl_babbage F hf (by decide : Nat.Prime 13), t13_seed F hf]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
    add_comp, mul_comp, pow_comp, X_comp, map_ofNat, Polynomial.map_ofNat, ofNat_comp, Nat.cast_ofNat]

lemma t13_cp (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (e : ℕ) (P Q : ℤ[X]) (hm : P.Monic) (he : F (3*13^(e+1)) = P*Q) :
    IsCoprime (P.map (Int.castRingHom (ZMod 13))) (Q.map (Int.castRingHom (ZMod 13))) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let f := Int.castRingHom (ZMod 13)
  let g := Int.castRingHom (ZMod (13^2))
  let G := F (3*13^e)
  have heq : P.map f * Q.map f = G.map f ^ 13 := by
    have h := gl_lucas 13 (3*13^e) 0 (by decide) (by decide) F hf
    have h0 : F 0 = 1 := by simp [hf, Nat.centralBinom]
    rw [add_zero, mul_assoc, ← pow_succ, he, Polynomial.map_mul, h0, Polynomial.map_one, mul_one] at h
    exact h
  apply isCoprime_of_prime_dvd (fun h => (hm.map f).ne_zero h.1)
  intro z hz hP hQ
  have hd : z ∣ G.map f := hz.dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_left hP (Q.map f))
  obtain ⟨D,rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective z
  have h₁ := ovLiftProduct P Q D 13 hP hQ
  have h₂ := ovLiftProduct G G D 13 hd hd
  rw [← he, t13_full F hf, pow_succ 13 e, pow_mul] at h₁
  unfold G at h₂
  rw [← sq, Polynomial.map_pow, t13_full F hf] at h₂
  obtain ⟨U,V,W,hbez⟩ := t13_bez ((X : (ZMod (13^2))[X])^(13^e))
  have hz0 : (169 : (ZMod (13^2))[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod (13^2) →+* (ZMod (13^2))[X]) (show (169 : ZMod (13^2)) = 0 by decide)
  rw [hz0, zero_mul, sub_zero] at hbez
  have h13 : D.map g ∣ (C ((13 : ℕ) : ℤ) * 1).map g := by
    simp only [mul_one, g, Nat.cast_ofNat, map_ofNat, Polynomial.map_ofNat]
    calc
      _ ∣ _ := dvd_sub (dvd_mul_of_dvd_right h₁ U) (dvd_mul_of_dvd_right h₂ V)
      _ = 13 := hbez.symm
  have hu := EqualDigits.cancel_p 13 (by decide) D 1 hz.ne_zero h13
  rw [Polynomial.map_one] at hu
  exact hz.not_isUnit (isUnit_of_dvd_one hu)

theorem thirteen (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (e : ℕ) (P Q : ℤ[X]) (hm : P.Monic) (hn : Q.Monic)
    (hp : 0 < P.natDegree) (hs : P.natDegree ≤ Q.natDegree) (he : F (3*13^(e+1)) = P*Q) :
    let f := Int.castRingHom (ZMod 13)
    P.natDegree = 13^(e+1) ∧ Q.natDegree = 2*13^(e+1) ∧
    IsCoprime (P.map f) (Q.map f) ∧ P.map f = (X-C 2)^(13^(e+1)) ∧
    P.map f ∣ (F (3*13^(e+1)-1)).map f := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro f
  have hc := t13_cp F hf e P Q hm he
  have hv : (F 3).map f = (X-C 2) * (X^2 + C 7 * X + C 3) := by
    have hz : (13 : (ZMod 13)[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 13 →+* (ZMod 13)[X]) (show (13 : ZMod 13) = 0 by decide)
    rw [t13_seed F hf]
    simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat, map_ofNat]
    linear_combination (X^2 + 5*X + 2) * hz
  have hx : P.map f * Q.map f = ((X-C 2) * (X^2 + C 7 * X + C 3)) ^ (13^(e+1)) := by
    rw [← Polynomial.map_mul, ← he, ← hv]
    exact gl_power F hf (by decide : Nat.Prime 13) 3 (e+1)
  have h := t13_alloc (P.map f) (Q.map f) _ (by positivity) (hm.map f) (hn.map f)
    (by rwa [hm.natDegree_map]) (by rwa [hm.natDegree_map, hn.natDegree_map]) hc hx
  rw [hm.natDegree_map, hn.natDegree_map] at h
  exact ⟨h.1,h.2.1,hc,h.2.2,by rw [h.2.2]; exact t13_small F hf (e+1)⟩

open scoped ComplexConjugate

lemma ctNegative (n : ℕ) (F : ℤ[X])
    (hf : F = ∑ j ∈ range (n+1), C ((n.choose (n-j)^2*(n-j).centralBinom : ℕ) : ℤ) * X^j)
    (h : ∀ z : ℂ, 0 < z.im → Polynomial.eval z (F.map (Int.castRingHom ℂ)) ≠ 0)
    (z : ℂ) (hz : Polynomial.eval z (F.map (Int.castRingHom ℂ)) = 0) : z.re < 0 := by
  let f := Int.castRingHom ℂ
  have him : z.im = 0 := by
    refine le_antisymm (le_of_not_gt fun h' => h _ h' hz) ?_
    by_contra! h'
    apply h (conj z) (by rw [Complex.conj_im]; exact neg_pos.mpr h')
    let c := (starRingEnd ℂ)
    have hm : (F.map f).map c = F.map f := by
      rw [Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    change (F.map f).eval (c z) = 0
    rw [← hm, eval_map_apply, hz, map_zero]
  let g := Int.castRingHom ℝ
  have hm : (F.map g).map Complex.ofRealHom = F.map f := by
    rw [Polynomial.map_map]
    congr 1

  have hx : (F.map g).eval z.re = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom ((F.map g).eval z.re) = 0
    rw [← eval_map_apply, hm]
    change (F.map f).eval (z.re : ℂ) = 0
    rw [Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)]
    exact hz
  by_contra! hn
  have hpos : 0 < (F.map g).eval z.re := by
    rw [hf]
    simp only [g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [map_natCast]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (pow_nonneg hn i)) ?_
    refine ⟨0, by simp, ?_⟩
    simpa using Nat.centralBinom_pos n
  exact hpos.ne' hx

lemma ctRootSum (s : Multiset ℂ) (h : ∀ z ∈ s, z.re < 0) (hn : 0 < s.card) : s.sum.re < 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at hn
  | @cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have ha := h a (Multiset.mem_cons_self _ _)
    by_cases h0 : s = 0
    · simpa [h0] using ha
    · exact add_neg ha (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
        (Multiset.card_pos.mpr h0))

theorem ctPositive (n : ℕ) (F P : ℤ[X])
    (hf : F = ∑ j ∈ range (n+1), C ((n.choose (n-j)^2*(n-j).centralBinom : ℕ) : ℤ) * X^j)
    (h : ∀ z : ℂ, 0 < z.im → Polynomial.eval z (F.map (Int.castRingHom ℂ)) ≠ 0)
    (hP : P.Monic) (hd : 0 < P.natDegree) (hdvd : P ∣ F) :
    0 < P.coeff (P.natDegree-1) := by
  let f := Int.castRingHom ℂ
  have hs := IsAlgClosed.splits (P.map f)
  have hn : 0 < (P.map f).natDegree := by rw [hP.natDegree_map]; exact hd
  have ht := hs.nextCoeff_eq_neg_sum_roots_of_monic (hP.map f)
  have hr : ∀ z ∈ (P.map f).roots, z.re < 0 := by
    intro z hz
    apply ctNegative n F hf h
    exact (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (isRoot_of_mem_roots hz)).trans
      (Polynomial.map_dvd f hdvd)))
  have he := ctRootSum _ hr (hs.natDegree_eq_card_roots ▸ hn)
  have he' : 0 < (P.map f).nextCoeff.re := by
    rw [ht,Complex.neg_re]
    exact neg_pos.mpr he
  rw [nextCoeff_of_natDegree_pos hn, hP.natDegree_map, coeff_map] at he'
  change 0 < ((P.coeff (P.natDegree - 1) : ℂ)).re at he'
  rw [Complex.intCast_re] at he'
  exact_mod_cast he'

lemma wr_sum_inv (S : Multiset ℂ) (z : ℂ) (hz : 0 ≤ z.im)
    (hs : ∀ w ∈ S, w.im ≤ 0) :
    let a := (S.map fun w => 1 / (z-w)).sum
    a.im ≤ 0 ∧ (0 < z.im → a.im < 0 ∨ a = 0) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
    have hw := hs w (by simp)
    have h := ih (fun v hv => hs v (by simp [hv]))
    have h₀ : (1 / (z-w)).im ≤ 0 := by
      rw [one_div, Complex.inv_im, Complex.sub_im]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    refine ⟨add_nonpos h₀ h.1, fun hpos => Or.inl ?_⟩
    have hn : z-w ≠ 0 := by
      intro e
      have hh := congrArg Complex.im e
      rw [Complex.sub_im, Complex.zero_im] at hh
      linarith
    have hn' : (1 / (z-w)).im < 0 := by
      rw [one_div, Complex.inv_im, Complex.sub_im]
      exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hn)
    exact add_neg_of_neg_of_nonpos hn' h.1

lemma wr_halfplane {a z : ℂ} {P : ℂ[X]}
    (hs : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0)
    (hz : 0 ≤ z.im) (ha : 0 ≤ a.im) (hza : 0 < z.im ∨ 0 < a.im)
    (hv : P.eval z ≠ 0) :
    (P + C a * derivative P).eval z ≠ 0 := by
  intro he
  rw [eval_add, eval_mul, eval_C] at he
  have hn : a ≠ 0 := by
    rintro rfl
    simp [hv] at he
  have hroot (w : ℂ) (hw : w ∈ P.roots) : w.im ≤ 0 := by
    by_contra! h
    exact hs w h (isRoot_of_mem_roots hw)
  have h := wr_sum_inv P.roots z hz hroot
  have hlog : P.derivative.eval z / P.eval z = -a⁻¹ := by
    field_simp
    linear_combination he
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hv] at hlog
  rw [hlog] at h
  have hnn := Complex.normSq_pos.mpr hn
  rcases hza with hpos | hpos
  · rcases h.2 hpos with hneg | hz'
    · rw [Complex.neg_im, Complex.inv_im] at hneg
      exact (not_lt_of_ge (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha) hnn.le))) hneg
    exact (neg_ne_zero.mpr (inv_ne_zero hn)) hz'
  · have hh := h.1
    rw [Complex.neg_im, Complex.inv_im] at hh
    exact (not_le_of_gt (neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hnn))) hh

set_option maxHeartbeats 4500000 in
theorem sun_stable (n : ℕ) (F : ℤ[X]) (hf : F = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2*(n-j).centralBinom : ℕ) : ℤ) * X^j)
    (z : ℂ) (hz : 0 < z.im) : Polynomial.eval z (F.map (Int.castRingHom ℂ)) ≠ 0 := by
  let wrJ (n m : ℕ) (P : ℂ[X]) : ℂ[X] :=
    ∑ j ∈ range (n+1), C (P.coeff j / ((j+m).factorial : ℂ)) * X^(j+m)

  let wrB (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
    ∑ j ∈ range (n+1), C (1 / (j.factorial : ℂ)^2) * derivative^[j] P

  have wr_j_der (n m : ℕ) (P : ℂ[X]) :
      derivative (wrJ n (m+1) P) = wrJ n m P := by
    unfold wrJ
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.add_assoc, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow_succ, derivative_X, mul_one, ← mul_assoc, ← map_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (i : ℂ) + (m : ℂ) + 1 ≠ 0 := by
      norm_cast

    have hf : ((i+m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    rw [Nat.cast_add]
    congr 2
    field_simp

  have wr_j_rec (n m : ℕ) (a : ℂ) (P : ℂ[X]) (h : P.natDegree ≤ n) :
      wrJ (n+1) m ((X+C a)*P) =
        wrJ n (m+1) P + C a * derivative (wrJ n (m+1) P) := by
    rw [wr_j_der]
    unfold wrJ
    simp only [add_mul, coeff_add, coeff_C_mul, add_div, map_add, sum_add_distrib]
    rw [sum_range_succ' (fun j => C (((X : ℂ[X]) * P).coeff j / (↑(j + m).factorial : ℂ)) * X ^ (j+m)),
      sum_range_succ (fun j => C (a * P.coeff j / (↑(j + m).factorial : ℂ)) * X ^ (j+m))]
    rw [coeff_X_mul_zero, zero_div, map_zero, zero_mul, add_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1), mul_zero, zero_div, map_zero,
      zero_mul, add_zero, Finset.mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [coeff_X_mul, show i+1+m=i+(m+1) by omega]
    · exact sum_congr rfl fun i _ => by rw [mul_div_assoc, map_mul, mul_assoc]

  have wr_j_const (n m : ℕ) (a : ℂ) :
      wrJ n m (C a) = C (a / (m.factorial : ℂ)) * X^m := by
    unfold wrJ
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro i _ hi
    simp [coeff_C, hi]

  have wr_j_stable (ax : Prop) (n m : ℕ) (P : ℂ[X]) (hd : P.natDegree ≤ n)
      (hs : ∀ z : ℂ, 0 < z.im ∨ (ax ∧ 0 = z.im) → P.eval z ≠ 0) :
      ∀ z : ℂ, 0 < z.im ∨ (ax ∧ z = 1) → (wrJ n m P).eval z ≠ 0 := by
    induction n generalizing m P with
    | zero =>
      have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      have h := hs Complex.I (Or.inl (by simp))
      rw [he, eval_C] at h
      intro z hz
      rw [he, wr_j_const, eval_mul, eval_C, eval_pow, eval_X]
      have hn : z ≠ 0 := by rintro rfl; simp at hz
      exact mul_ne_zero (div_ne_zero h (by exact_mod_cast (Nat.factorial_ne_zero m)))
        (pow_ne_zero _ hn)
    | succ n ih =>
      by_cases h0 : P.natDegree = 0
      · have he := eq_C_of_natDegree_eq_zero h0
        have h := hs Complex.I (Or.inl (by simp))
        rw [he, eval_C] at h
        intro z hz
        rw [he, wr_j_const, eval_mul, eval_C, eval_pow, eval_X]
        have hn : z ≠ 0 := by rintro rfl; simp at hz
        exact mul_ne_zero (div_ne_zero h (by exact_mod_cast (Nat.factorial_ne_zero m)))
          (pow_ne_zero _ hn)
      obtain ⟨a,ha⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0))
      have ha' : a.im ≤ 0 := le_of_not_gt (fun h => hs a (Or.inl h) ha)
      have ha'' : ax → a.im < 0 := fun h => lt_of_le_of_ne ha'
        (fun he => hs a (Or.inr ⟨h,he.symm⟩) ha)
      obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr ha
      have hn : Q ≠ 0 := by intro h; rw [h, mul_zero] at hq; simp [hq] at h0
      rw [hq, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C] at hd
      have hdq : Q.natDegree ≤ n := by omega
      have hsq : ∀ z : ℂ, 0 < z.im ∨ (ax ∧ 0 = z.im) → Q.eval z ≠ 0 := by
        intro z hz he
        have h := hs z hz
        rw [hq, eval_mul, he, mul_zero] at h
        contradiction
      have hit := ih (m+1) Q hdq hsq
      intro z hz
      rw [hq, sub_eq_add_neg, ← map_neg, wr_j_rec n m _ Q hdq]
      apply wr_halfplane (fun w hw => hit w (Or.inl hw)) _ _ _ (hit z hz)
      · rcases hz with h | ⟨_,rfl⟩
        · exact h.le
        · simp
      · simpa using ha'
      · rcases hz with h | ⟨h,_⟩
        · exact Or.inl h
        · exact Or.inr (by simpa using ha'' h)

  have wr_b_eval (n : ℕ) (P : ℂ[X]) (z : ℂ) :
      (wrB n P).eval z = (wrJ n 0 (taylor z P)).eval 1 := by
    unfold wrB wrJ
    rw [eval_finsetSum, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, add_zero,
      taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
    have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    field_simp

  have wr_b_bound {n : ℕ} (P : ℂ[X]) (hd : P.natDegree ≤ n) : (wrB n P).natDegree ≤ n := by
    unfold wrB
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative P i).trans
      ((Nat.sub_le _ _).trans hd))

  have wr_b_stable {n : ℕ} (P : ℂ[X]) (hd : P.natDegree ≤ n)
      (hs : ∀ z : ℂ, 0 < z.im → P.eval z ≠ 0) :
      ∀ z : ℂ, 0 < z.im → (wrB n P).eval z ≠ 0 := by
    intro z hz
    rw [wr_b_eval]
    refine wr_j_stable True n 0 (taylor z P) (by rwa [natDegree_taylor]) ?_ 1 (Or.inr ⟨trivial,rfl⟩)
    intro w hw
    rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C]
    apply hs
    rw [Complex.add_im]
    rcases hw with h | ⟨_,h⟩ <;> linarith

  have wr_stable (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
      Polynomial.eval z (wrJ n 0 (wrB n (wrB n (X^n)))) ≠ 0 := by
    have hd : (X^n : ℂ[X]).natDegree ≤ n := natDegree_X_pow_le _
    have hs : ∀ z : ℂ, 0 < z.im → (X^n : ℂ[X]).eval z ≠ 0 := by
      intro w hw
      rw [eval_pow, eval_X]
      exact pow_ne_zero _ (by rintro rfl; simp at hw)
    have hd' := wr_b_bound _ hd
    have hs' := wr_b_stable _ hd hs
    refine wr_j_stable False n 0 _ (wr_b_bound _ hd') ?_ z (Or.inl hz)
    intro w hw
    exact wr_b_stable _ hd' hs' w (hw.resolve_right (fun h => h.1))

  have wt_factorial (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)

  have wt_dsc (j i : ℕ) :
      ((j+i).descFactorial i : ℂ) = ((j+i).factorial : ℂ) / (j.factorial : ℂ) := by
    rw [eq_div_iff (wt_factorial j),mul_comm]
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left i j) :
      j.factorial * (j+i).descFactorial i = (j+i).factorial)

  have wt_choose (n i : ℕ) (h : i ≤ n) :
      (n.choose i : ℂ) = (n.factorial : ℂ) / (i.factorial * ((n-i).factorial : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (wt_factorial _) (wt_factorial _)),← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

  have wt_one (n j : ℕ) : (wrB n (X^n)).coeff j =
      if j ≤ n then (n.factorial : ℂ) / (j.factorial * ((n-j).factorial : ℂ)^2) else 0 := by
    simp only [wrB, finsetSum_coeff, coeff_C_mul, coeff_iterate_derivative,
      coeff_X_pow, nsmul_eq_mul, wt_dsc]
    by_cases hj : j ≤ n
    · rw [if_pos hj, sum_eq_single (n-j)]
      · rw [Nat.add_sub_of_le hj,if_pos rfl]
        ring
      · intro i _ hi
        rw [if_neg (by omega : ¬ j+i = n),mul_zero,mul_zero]
      · intro h
        exact False.elim (h (mem_range.mpr (by omega)))
    rw [if_neg hj]
    apply sum_eq_zero
    intro i _
    rw [if_neg (by omega : ¬ j+i = n),mul_zero,mul_zero]

  have wt_two (n j : ℕ) (h : j ≤ n) :
      (wrB n (wrB n (X^n))).coeff j =
      (n.factorial : ℂ) / (j.factorial * ((n-j).factorial : ℂ)^2) * (n-j).centralBinom := by
    rw [show (n-j).centralBinom = ∑ i ∈ range (n-j+1), (n-j).choose i ^2 from
      (Nat.sum_range_choose_sq (n-j)).symm]
    conv_lhs => unfold wrB
    rw [finsetSum_coeff, Nat.cast_sum, Finset.mul_sum]
    symm
    trans ∑ i ∈ range (n-j+1), (C (1 / (i.factorial : ℂ)^2) *
      derivative^[i] (wrB n (X^n))).coeff j
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [coeff_C_mul, coeff_iterate_derivative,nsmul_eq_mul,wt_dsc,wt_one,if_pos (by omega),
        Nat.cast_pow,wt_choose _ i (by omega),show n-(j+i)=n-j-i by omega]
      have h₁ := wt_factorial (j+i)
      have h₂ := wt_factorial (n-j)
      field_simp
    · apply sum_subset (range_mono (by omega : n-j+1 ≤ n+1))
      intro i _ hi
      rw [mem_range] at hi
      rw [coeff_C_mul, coeff_iterate_derivative,wt_one,if_neg (by omega),smul_zero,mul_zero]

  have wr_ident (n : ℕ) (F : ℤ[X]) (hf : F = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2*(n-j).centralBinom : ℕ) : ℤ) * X^j) :
      F.map (Int.castRingHom ℂ) = C (n.factorial : ℂ) * wrJ n 0 (wrB n (wrB n (X^n))) := by
    unfold wrJ
    rw [hf,Polynomial.map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have h : j ≤ n := mem_range_succ_iff.mp hj
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_X,←mul_assoc,
      ← _root_.map_mul, add_zero,wt_two n j h]
    congr 2
    simp only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,
      Nat.choose_symm h,wt_choose n j h]
    ring

  rw [wr_ident n F hf,eval_mul,eval_C]
  exact mul_ne_zero (wt_factorial n) (wr_stable n z hz)

set_option maxHeartbeats 4500000 in
theorem ct_contra (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
    (M : ℕ) (hm : 0 < M) (hpm : 13 ∣ M) (hpow : ∃ e : ℕ, M = 13^e)
    (P Q : ℤ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (dP : P.natDegree = M) (dQ : Q.natDegree = 2*M)
    (hc : IsCoprime (P.map (Int.castRingHom (ZMod 13))) (Q.map (Int.castRingHom (ZMod 13))))
    (he : F (3*M) = P*Q)
    (hR : P.map (Int.castRingHom (ZMod 13)) ∣ (F (3*M-1)).map (Int.castRingHom (ZMod 13)))
    (hmod : P.map (Int.castRingHom (ZMod 2)) = X ^ P.natDegree)
    (hr : ∀ z : ℂ, 0 < z.im → Polynomial.eval z ((F (3*M)).map (Int.castRingHom ℂ)) ≠ 0) : False := by
  let E (P : ℤ[X]) := X * derivative P

  have Ecoeff (P : ℤ[X]) (k : ℕ) : (E P).coeff k = P.coeff k * (k : ℤ) := wr_euler_coeff P k

  have Eadd (P Q : ℤ[X]) : E (P+Q) = E P + E Q := by
    unfold E
    rw [map_add, mul_add]

  have Emul (P Q : ℤ[X]) : E (P*Q) = E P * Q + P * E Q := by
    unfold E
    rw [derivative_mul]; ring

  have Escalar (c : ℤ) (P : ℤ[X]) : E (C c * P) = C c * E P := by
    rw [Emul]; simp [E]

  have zero_mod (p : ℕ) (P : ℤ[X]) :
      P.map (Int.castRingHom (ZMod p)) = 0 ↔ C (p : ℤ) ∣ P := by
    rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
    apply forall_congr'
    intro i
    rw [coeff_zero, coeff_map]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

  have drop (p : ℕ) (hp : p.Prime) (P A : ℤ[X]) (hP : P.Monic)
      (ht : ∀ i ≥ P.natDegree, (p : ℤ) ∣ A.coeff i)
      (hd : P.map (Int.castRingHom (ZMod p)) ∣ A.map (Int.castRingHom (ZMod p))) :
      C (p : ℤ) ∣ A := by
    let : Fact p.Prime := ⟨hp⟩
    let f := Int.castRingHom (ZMod p)
    rw [← zero_mod]
    by_contra hn
    have H := natDegree_le_of_dvd hd hn
    rw [hP.natDegree_map] at H
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (ht _ H)

  have dropMul (p : ℕ) (hp : p.Prime) (P Q A B : ℤ[X]) (hP : P.Monic)
      (hc : IsCoprime (P.map (Int.castRingHom (ZMod p))) (Q.map (Int.castRingHom (ZMod p))))
      (ht : ∀ i ≥ P.natDegree, (p : ℤ) ∣ A.coeff i)
      (hd : C (p : ℤ) ∣ A*Q + P*B) :
      C (p : ℤ) ∣ A := by
    apply drop p hp P A hP ht
    apply hc.dvd_of_dvd_mul_right
    rw [← zero_mod, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at hd
    rw [eq_neg_of_add_eq_zero_left hd]
    exact dvd_neg.mpr (dvd_mul_right _ _)

  have descend (p : ℕ) (hp : p.Prime) (P Q : ℤ[X]) (hP : P.Monic) (hQ : Q.Monic)
      (hc : IsCoprime (P.map (Int.castRingHom (ZMod p))) (Q.map (Int.castRingHom (ZMod p))))
      (k : ℕ) (A B : ℤ[X])
      (ht : ∀ i ≥ P.natDegree, (p : ℤ)^k ∣ A.coeff i)
      (hu : ∀ i ≥ Q.natDegree, (p : ℤ)^k ∣ B.coeff i)
      (hd : C (p : ℤ)^k ∣ A*Q + P*B) :
      C (p : ℤ)^k ∣ A ∧ C (p : ℤ)^k ∣ B := by
    induction k generalizing A B with
    | zero => simp
    | succ k ih =>
      have hd' := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hd
      have d : (p : ℤ) ∣ (p : ℤ)^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero k)
      obtain ⟨U, eu⟩ := dropMul p hp P Q A B hP hc (fun i hi => d.trans (ht i hi)) hd'
      have h' : C (p : ℤ) ∣ B*P + Q*A := by
        rwa [mul_comm B, mul_comm Q, add_comm]
      obtain ⟨V, ev⟩ := dropMul p hp Q P B A hQ hc.symm (fun i hi => d.trans (hu i hi)) h'
      have np : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have nz := C_ne_zero.mpr np
      subst A B
      have hu' : ∀ i ≥ P.natDegree, (p : ℤ)^k ∣ U.coeff i := by
        intro i hi
        have hh := ht i hi
        rwa [coeff_C_mul, pow_succ', mul_dvd_mul_iff_left np] at hh
      have hv' : ∀ i ≥ Q.natDegree, (p : ℤ)^k ∣ V.coeff i := by
        intro i hi
        have hh := hu i hi
        rwa [coeff_C_mul, pow_succ', mul_dvd_mul_iff_left np] at hh
      rw [mul_assoc, mul_left_comm P, ← mul_add, pow_succ', mul_dvd_mul_iff_left nz] at hd
      rw [pow_succ', mul_dvd_mul_iff_left nz, mul_dvd_mul_iff_left nz]
      exact ih U V hu' hv' hd


  have descendEuler {p M : ℕ} (hp : p.Prime) (P Q R : ℤ[X]) (hP : P.Monic) (hQ : Q.Monic)
      (dP : P.natDegree = M) (dQ : Q.natDegree = 2*M)
      (hc : IsCoprime (P.map (Int.castRingHom (ZMod p))) (Q.map (Int.castRingHom (ZMod p))))
      (h1 : C (M : ℤ) ∣ E (P*Q)) (h2 : E (E (P*Q)) = C ((M : ℤ)^2) * R)
      (hpow : ∃ e : ℕ, M = p^e) :
      C (M : ℤ) ∣ E P ∧ C (M : ℤ) ∣ E Q ∧
      C ((M : ℤ)^2) ∣ E (E P) ∧ C ((M : ℤ)^2) ∣ E (E Q) := by
    obtain ⟨e, he⟩ := hpow
    have tc (U : ℤ[X]) (hU : M ∣ U.natDegree) (i : ℕ) (hi : U.natDegree ≤ i) :
        (M : ℤ) ∣ (E U).coeff i ∧ (M : ℤ)^2 ∣ (E (E U)).coeff i := by
      rw [Ecoeff, Ecoeff, Ecoeff]
      rcases hi.eq_or_lt with hh | hh
      · subst i
        have z : (M : ℤ) ∣ (U.natDegree : ℤ) := by exact_mod_cast hU
        rw [mul_assoc, ← sq]
        exact ⟨dvd_mul_of_dvd_right z _, dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd z _) _⟩
      · simp [coeff_eq_zero_of_natDegree_lt hh]
    have hP' : M ∣ P.natDegree := by rw [dP]
    have hQ' : M ∣ Q.natDegree := by rw [dQ]; exact dvd_mul_left _ _
    have hcp : C (M : ℤ) = C (p : ℤ)^e := by rw [he, Nat.cast_pow, map_pow]
    rw [Emul] at h1
    have hd : C (M : ℤ) ∣ E P ∧ C (M : ℤ) ∣ E Q := by
      rw [hcp] at h1 ⊢
      apply descend p hp P Q hP hQ hc e _ _ _ _ h1
      · intro i hi
        simpa only [he, Nat.cast_pow] using (tc P hP' i hi).1
      · intro i hi
        simpa only [he, Nat.cast_pow] using (tc Q hQ' i hi).1
    refine ⟨hd.1, hd.2, ?_⟩
    have h22 : C ((M : ℤ)^2) ∣ E (E P)*Q + P*E (E Q) := by
      have H : C ((M : ℤ)^2) ∣ E (E (P*Q)) := ⟨R,h2⟩
      have H' : C ((M : ℤ)^2) ∣ E P * E Q := by
        rw [map_pow, sq]
        exact mul_dvd_mul hd.1 hd.2
      rw [Emul P Q, Eadd, Emul (E P) Q, Emul P (E Q)] at H
      convert dvd_sub H (dvd_add H' H') using 1
      ring
    rw [map_pow, hcp, ← pow_mul] at h22 ⊢
    apply descend p hp P Q hP hQ hc (e*2) _ _ _ _ h22
    · intro i hi
      simpa only [he, Nat.cast_pow, pow_mul] using (tc P hP' i hi).2
    · intro i hi
      simpa only [he, Nat.cast_pow, pow_mul] using (tc Q hQ' i hi).2

  have Efactors {M : ℕ} (hm : 0 < M) (P U S : ℤ[X])
      (hu : E P = C (M : ℤ) * U) (hs : E (E P) = C ((M : ℤ)^2)*S) :
      E U = C (M : ℤ)*S := by
    have hz : C (M : ℤ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hm.ne')
    apply mul_left_cancel₀ hz
    rw [← Escalar, ← hu, hs, map_pow, sq, mul_assoc]

  have Ered {p : ℕ} (P Q : ℤ[X])
      (hp : C (p : ℤ) ∣ E P)
      (hd : P.map (Int.castRingHom (ZMod p)) ∣ Q.map (Int.castRingHom (ZMod p))) :
      P.map (Int.castRingHom (ZMod p)) ∣ (E Q).map (Int.castRingHom (ZMod p)) := by
    let f := Int.castRingHom (ZMod p)
    have he (A : ℤ[X]) : (E A).map f = X * derivative (A.map f) := by
      unfold E
      rw [Polynomial.map_mul, map_X, derivative_map]
    rw [← zero_mod, he] at hp
    obtain ⟨R,hR⟩ := hd
    rw [he, hR, derivative_mul, mul_add, ← mul_assoc, hp, zero_mul, zero_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _


  have termwise {p M : ℕ} (hm : 0 < M) (hpm : p ∣ M) (P S : ℤ[X]) (dP : P.natDegree = M)
      (hs : E (E P) = C ((M : ℤ)^2)*S) (i : ℕ) (hi : P.natDegree ≤ i) :
      (p : ℤ) ∣ (E S).coeff i := by
    rw [Ecoeff]
    rcases hi.eq_or_lt with he | he
    · rw [← he,dP]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hpm : (p : ℤ) ∣ M) _
    · have h := congrArg (fun A : ℤ[X] => A.coeff i) hs
      simp only [Ecoeff, coeff_C_mul, coeff_eq_zero_of_natDegree_lt he, zero_mul] at h
      have hz : (M : ℤ)^2 ≠ 0 := by positivity
      rw [(mul_eq_zero.mp h.symm).resolve_left hz,zero_mul]
      exact dvd_zero _

  have trace_extract {p M : ℕ} (hm : 0 < M) (hpm : p ∣ M)
      (P S : ℤ[X]) (hs : E (E P) = C ((M : ℤ)^2)*S) (h : C (p : ℤ) ∣ E S)
      (hpow : ∃ e : ℕ, M = p^e) : (p : ℤ)*M^2 ∣ P.coeff (M-1) := by
    let i := M-1
    have cop : IsCoprime (p : ℤ) (i : ℤ) := by
      obtain ⟨v,hv⟩ := hpm
      refine ⟨(v : ℤ),-1,?_⟩
      rw [show (i : ℤ) = (M : ℤ)-1 by unfold i; rw [Nat.cast_sub hm, Nat.cast_one],hv,Nat.cast_mul]
      ring
    have cop' : IsCoprime ((p : ℤ)*M^2) ((i : ℤ)^2) := by
      obtain ⟨e,he⟩ := hpow
      have hmp : IsCoprime (M : ℤ) (i : ℤ) := by
        rw [he, Nat.cast_pow]
        exact cop.pow_left
      exact (cop.mul_left hmp.pow_left).pow_right
    have hi := (C_dvd_iff_dvd_coeff _ _).mp h i
    rw [Ecoeff] at hi
    have hu := cop.dvd_of_dvd_mul_right hi
    apply cop'.dvd_of_dvd_mul_right
    have ht := congrArg (fun A : ℤ[X] => A.coeff i) hs
    simp only [Ecoeff, coeff_C_mul, mul_assoc, ← sq] at ht
    change (p : ℤ)*M^2 ∣ P.coeff i * (i : ℤ)^2
    rw [ht, mul_comm ((M : ℤ)^2)]
    exact mul_dvd_mul hu dvd_rfl

  have ctTrace {p M : ℕ} (hp : p.Prime) (hm : 0 < M) (hpm : p ∣ M)
      (P Q R : ℤ[X]) (hP : P.Monic) (hQ : Q.Monic)
      (dP : P.natDegree = M) (dQ : Q.natDegree = 2*M)
      (hc : IsCoprime (P.map (Int.castRingHom (ZMod p))) (Q.map (Int.castRingHom (ZMod p))))
      (h1 : C (M : ℤ) ∣ E (P*Q)) (h2 : E (E (P*Q)) = C ((M : ℤ)^2) * R)
      (hR : P.map (Int.castRingHom (ZMod p)) ∣ R.map (Int.castRingHom (ZMod p)))
      (hpow : ∃ e : ℕ, M = p^e) : (p : ℤ)*M^2 ∣ P.coeff (M-1) := by
    let f := Int.castRingHom (ZMod p)
    obtain ⟨⟨U,hu⟩,⟨V,hv⟩,⟨S,hs⟩,⟨T,ht⟩⟩ := descendEuler hp P Q R hP hQ dP dQ hc h1 h2 hpow
    have hr : R = S*Q + P*T + (U*V + U*V) := by
      apply mul_left_cancel₀ (show C ((M : ℤ)^2) ≠ 0 from C_ne_zero.mpr (by positivity))
      rw [← h2, Emul P Q, Eadd, Emul (E P) Q, Emul P (E Q), hs, ht, hu, hv, map_pow]
      ring
    have hpz : C (p : ℤ) ∣ C (M : ℤ) := map_dvd C (by exact_mod_cast hpm : (p : ℤ) ∣ M)
    have he := Ered P R (hpz.trans (show C (M : ℤ) ∣ E P from ⟨U,hu⟩)) hR
    have hz : (C (M : ℤ)).map f = 0 := (zero_mod _ _).mpr hpz
    apply trace_extract hm hpm P S hs _ hpow
    apply drop p hp P _ hP (termwise hm hpm P S dP hs)
    apply hc.dvd_of_dvd_mul_right
    change P.map f ∣ (E R).map f at he
    rw [hr,Eadd,Eadd,Eadd,Emul,Emul,Emul,Efactors hm P U S hu hs,Efactors hm Q V T hv ht,
      hu,hv] at he
    simp only [Polynomial.map_add,Polynomial.map_mul,hz,zero_mul,mul_zero,zero_add,add_zero] at he
    exact (dvd_add_left (dvd_mul_right _ _)).mp he

  have ct_coeff (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j) (n k : ℕ) :
      (F n).coeff k = if k ≤ n then
        ((n.choose (n-k)^2 * (n-k).centralBinom : ℕ) : ℤ) else 0 := by
    rw [hf]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]

  have ct_euler (F : ℕ → ℤ[X]) (hf : ∀ n : ℕ, F n = ∑ j ∈ range (n+1),
      C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j)
      (n : ℕ) (hn : 0 < n) :
      C (n : ℤ) ∣ E (F n) ∧ E (E (F n)) = C ((n : ℤ)^2) * (X * F (n-1)) := by
    have hc (j : ℕ) (h : j+1 ≤ n) : ((n.choose (n-(j+1)) : ℤ) * (↑(j+1 : ℕ) : ℤ)) =
        (n : ℤ) * ((n-1).choose (n-(j+1)) : ℤ) := by
      have e := Nat.choose_mul_succ_eq (n-1) (n-(j+1))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_sub_self h, mul_comm] at e
      exact_mod_cast e.symm
    constructor
    · rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [Ecoeff,ct_coeff F hf]
      split
      · rename_i h
        cases i with
        | zero => simp
        | succ j =>
          rw [Nat.cast_mul, Nat.cast_pow]
          refine ⟨((n-1).choose (n-(j+1)) : ℤ) * (n.choose (n-(j+1)) : ℤ) * ((n-(j+1)).centralBinom : ℤ), ?_⟩
          linear_combination ↑(n.choose (n-(j+1))) * ↑((n-(j+1)).centralBinom) * hc j h
      · simp
    ext i
    rw [Ecoeff, Ecoeff, coeff_C_mul]
    cases i with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, ct_coeff F hf,ct_coeff F hf]
      by_cases h : j+1 ≤ n
      · rw [if_pos h, if_pos (by omega : j ≤ n-1),show n-1-j=n-(j+1) by omega]
        simp only [Nat.cast_mul, Nat.cast_pow]
        have hh := congrArg (fun x : ℤ => x^2) (hc j h)

        linear_combination ↑((n-(j+1)).centralBinom) * hh
      · rw [if_neg h, if_neg (by omega : ¬ j ≤ n-1)]
        ring

  let R := C (9 : ℤ) * (X * F (3*M-1))
  have h1 := ct_euler F hf (3*M) (by omega)
  rw [he] at h1
  have hd : (13 : ℤ) * (M : ℤ)^2 ∣ P.coeff (M-1) := by
    refine ctTrace (by decide : Nat.Prime 13) hm hpm P Q R hP hQ dP dQ hc ?_ ?_ ?_ hpow
    · exact dvd_trans (map_dvd C (by rw [Nat.cast_mul]; exact dvd_mul_left _ _)) h1.1
    · rw [h1.2, Nat.cast_mul, Nat.cast_ofNat,show ((3:ℤ)*M)^2=(M:ℤ)^2*9 by ring, _root_.map_mul, mul_assoc]
    · unfold R
      rw [Polynomial.map_mul, Polynomial.map_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hR _) _
  have h2 : (2 : ℤ) ∣ P.coeff (M-1) := by
    change ((2 : ℕ) : ℤ) ∣ P.coeff (M-1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod 2)) (P.coeff (M-1)) = 0
    rw [← coeff_map, hmod, dP, coeff_X_pow, if_neg (by omega)]
  have oddM : Odd M := by
    obtain ⟨e,he'⟩ := hpow
    exact he' ▸ (show Odd (13^e) from Odd.pow (by decide))
  have hcop : IsCoprime (2 : ℤ) (13*(M : ℤ)^2) := by
    have H : Odd (13*(M : ℤ)^2) := Odd.mul (by decide) ((by exact_mod_cast oddM : Odd (M : ℤ)).pow)
    obtain ⟨k,hk⟩ := H
    exact ⟨-k,1,by rw [hk]; ring⟩
  have hb := hcop.mul_dvd h2 hd
  have hp := ctPositive _ _ P (hf _) hr hP (by omega) (by rw [he]; exact dvd_mul_right _ _)
  have hq := ctPositive _ _ Q (hf _) hr hQ (by omega) (by rw [he]; exact dvd_mul_left _ _)
  have hn := (gm_sun F hf (3*M)).2.1
  have hsum : (F (3*M)).nextCoeff = P.nextCoeff + Q.nextCoeff := by
    rw [he,hP.nextCoeff_mul hQ]
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (F (3*M)).natDegree), hn, ct_coeff F hf,
    if_pos (by omega), Nat.sub_sub_self (by omega : 1 ≤ 3*M), Nat.choose_one_right,
    nextCoeff_of_natDegree_pos (by omega : 0 < P.natDegree),
    nextCoeff_of_natDegree_pos (by omega : 0 < Q.natDegree), dP] at hsum
  rw [dP] at hp
  have hle := Int.le_of_dvd hp hb
  norm_num [Nat.centralBinom,Nat.choose] at hsum
  nlinarith


lemma sun_thirteen_small (e : ℕ) (P : ℤ[X]) (hm : P.Monic)
    (hmod : P.map (Int.castRingHom (ZMod 2)) = X ^ P.natDegree)
    (hr : 0 < P.natDegree ∧ P.natDegree ≤ (3*13^(e+1))/2) :
    ¬ P ∣ ∑ j ∈ range (3*13^(e+1)+1),
      C (((3*13^(e+1)).choose (3*13^(e+1)-j)^2 * (3*13^(e+1)-j).centralBinom : ℕ) : ℤ) * X^j := by
  intro hdiv
  let F (n : ℕ) := ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
  let M := 13^(e+1)
  obtain ⟨Q,hq⟩ := hdiv
  change F (3*M) = P * Q at hq
  obtain ⟨mn,dn,_⟩ := gm_sun F (fun _ => rfl) (3*M)
  rw [hq] at mn dn
  have mq := Monic.of_mul_monic_left hm mn
  rw [natDegree_mul hm.ne_zero mq.ne_zero] at dn
  obtain ⟨dp,dq,hc,_,hR⟩ := thirteen F (fun _ => rfl) e P Q hm mq hr.1 (by omega) hq
  exact ct_contra F (fun _ => rfl) M (by unfold M; positivity) (dvd_pow_self _ (by omega : e+1 ≠ 0))
    ⟨e+1,rfl⟩ P Q hm mq dp dq hc hq hR hmod (sun_stable _ _ rfl)

theorem sun_thirteen (e : ℕ) : Irreducible (g (3*13^(e+1))) := by
  let F (n : ℕ) := ∑ j ∈ range (n+1),
    C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j
  let M := 13^(e+1)
  have hdeg := OMA.R_oeis_a002893_R3.g_natDegree (3*M)
  have hpos : 0 < (g (3*M)).natDegree := by rw [hdeg]; unfold M; positivity
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hpos)
    (not_isUnit_of_natDegree_pos _ hpos)).mpr
  intro q _ hr hd
  rw [mem_Ioc, hdeg] at hr
  obtain ⟨P, hm, he, hmod, hdiv⟩ := OMA.SunBinary.reverse_factor (3*M) hd
  rw [← he] at hr hmod
  exact sun_thirteen_small e P hm hmod hr hdiv

/-- Odd degrees. Only small nonlinear factors remain. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → (∀ e : ℕ, n ≠ 3*13^(e+1)) →
    ∀ P : ℤ[X], P.Monic → P.map (Int.castRingHom (ZMod 2)) = X ^ P.natDegree →
    2 ≤ P.natDegree → P.natDegree ≤ n / 2 →
    (∀ p b t : ℕ, p.Prime → 5 ≤ p → t < p → n = b*p+t →
      let D := (∑ j ∈ range (b+1),
        C ((b.choose (b-j)^2 * (b-j).centralBinom : ℕ) : ℤ) * X^j).map (Int.castRingHom (ZMod p))
      Irreducible D → IsCoprime D ((X-C 4)*X^3) → P.natDegree ≤ t+2*b) →
    ¬ P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j

/-- Even degrees. The lower bound from R3 must fit under every prime gap bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) →
    ¬ 6^(p-1) ≡ 1 [MOD p^2] → n ≠ 2*p^(r+1)) →
    ∀ P : ℤ[X], P.Monic → P.map (Int.castRingHom (ZMod 2)) = X ^ P.natDegree →
    2 ≤ P.natDegree → P.natDegree ≤ n / 2 → 2^(padicValNat 2 n) ≤ P.natDegree →
    (∀ p b t : ℕ, p.Prime → 5 ≤ p → t < p → n = b*p+t →
      let D := (∑ j ∈ range (b+1),
        C ((b.choose (b-j)^2 * (b-j).centralBinom : ℕ) : ℤ) * X^j).map (Int.castRingHom (ZMod p))
      Irreducible D → IsCoprime D ((X-C 4)*X^3) → P.natDegree ≤ t+2*b) →
    ¬ P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j

theorem main : H1 → H2 → OMA.R_oeis_a002893_R3.H2 := by
  intro h₁ h₂ n hfamily P hm hmod h2 hs hb hd
  have H : (∀ p b t : ℕ, p.Prime → 5 ≤ p → t < p → n = b*p+t →
      let D := (∑ j ∈ range (b+1),
        C ((b.choose (b-j)^2 * (b-j).centralBinom : ℕ) : ℤ) * X^j).map (Int.castRingHom (ZMod p))
      Irreducible D → IsCoprime D ((X-C 4)*X^3) → P.natDegree ≤ t+2*b) := by
    intro p b t hp ho ht he D hi hc
    subst n
    exact sun_general_bound (fun k => ∑ j ∈ range (k+1),
      C ((k.choose (k-j)^2 * (k-j).centralBinom : ℕ) : ℤ) * X^j) (fun _ => rfl)
      p b t hp ho ht hi hc P hm hs hd
  rcases Nat.even_or_odd n with he | ho
  · exact h₂ n he hfamily P hm hmod h2 hs hb H hd
  · refine h₁ n ho ?_ P hm hmod h2 hs H hd
    intro e he
    subst n
    exact sun_thirteen_small e P hm hmod ⟨by omega,hs⟩ hd

end OMA.R_oeis_a002893_R3_H2_R1
