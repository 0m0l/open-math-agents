import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-!
# The degree of the first remainder at a rectangular crossing

The leading coefficients of p and q have proportional powers. Subtract
the corresponding multiple of p^s from q^r. The bracket with p gives
a lower bound for the outer degree of the remainder. At equality
its top term satisfies an inhomogeneous differential equation, and comparison at the lowest
inner exponent fixes the exact order of its leading coefficient. Above
the bound the top term is again constrained by a power identity, which
forces a divisibility condition on the drop in degree.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

open OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1 (degree_relation)

/-- Coefficient comparison after cancelling the leading scalar. -/
lemma scalar_of_cross {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : b.derivative*a = b*a.derivative) :
    ∃ c : K, c ≠ 0 ∧ b = C c*a := by
  have deg (z : K[X]) (hz : z ≠ 0) (h : z.derivative*a = z*a.derivative) :
      z.natDegree = a.natDegree := by
    simpa using degree_relation (n := 1) (m := 1) hz ha (by simpa using h)
  have hd := deg b hb he
  let c := b.leadingCoeff / a.leadingCoeff
  have hc := div_ne_zero (leadingCoeff_ne_zero.mpr hb) (leadingCoeff_ne_zero.mpr ha)
  refine ⟨c,hc,?_⟩
  by_contra hn
  have hh := deg (b-C c*a) (sub_ne_zero.mpr hn) (by
    rw [map_sub,derivative_mul,derivative_C]
    linear_combination he)
  have hz := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)
  apply hz
  rw [leadingCoeff,hh,coeff_sub,coeff_C_mul,← hd,coeff_natDegree,hd,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr ha)).symm

lemma aligned_powers {a b : K[X]} {n m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : 0 < n) (hm : 0 < m)
    (h : (m : K[X])*a.derivative*b = (n : K[X])*a*b.derivative) :
    ∃ c : K, c ≠ 0 ∧ b^n = C c*a^m := by
  apply scalar_of_cross (pow_ne_zero m ha) (pow_ne_zero n hb)
  rw [derivative_pow, derivative_pow, C_eq_natCast, C_eq_natCast]
  have eq (z : K[X]) (i : ℕ) (hi : 0 < i) : z^i = z^(i-1)*z := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [eq a m hm, eq b n hn]
  linear_combination -(a^(m-1)*b^(n-1))*h

lemma euler_coeff (f : K[X][X]) (i : ℕ) :
    (X*f.derivative).coeff i = (i : K[X])*f.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

/-- Multiplication by X makes the coefficient formula valid also at degree zero. -/
lemma top_bracket (p h : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    (X*(δ p*h.derivative-p.derivative*δ h)).natDegree ≤ p.natDegree+h.natDegree ∧
    (X*(δ p*h.derivative-p.derivative*δ h)).coeff (p.natDegree+h.natDegree) =
      (h.natDegree : K[X])*p.leadingCoeff.derivative*h.leadingCoeff -
      (p.natDegree : K[X])*p.leadingCoeff*h.leadingCoeff.derivative := by
  intro δ
  have dx (f : K[X][X]) (i : ℕ) : (δ f).coeff i = (f.coeff i).derivative := rfl
  have bd (f : K[X][X]) : (δ f).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [dx,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]
  have bx (f : K[X][X]) : (X*f.derivative).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]
  rw [mul_sub,mul_left_comm X (δ p),← mul_assoc X]
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (bd p) (bx h)))
      (natDegree_mul_le.trans (Nat.add_le_add (bx p) (bd h))))
  · rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le (bd p) (bx h),
      coeff_mul_add_eq_of_natDegree_le (bx p) (bd h),dx,dx,euler_coeff,euler_coeff,
      coeff_natDegree,coeff_natDegree]
    ring

omit [CharZero K] in
lemma bracket_remainder (p q : K[X][X]) (c d : K) (r s : ℕ) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let h := q^r-C (C c)*p^s
    δ p*q.derivative-p.derivative*δ q = C (C d) →
    X*(δ p*h.derivative-p.derivative*δ h) = C (C ((r : K)*d))*(X*q^(r-1)) := by
  intro δ h hj
  have dc : δ (C (C c)) = 0 := by
    ext i : 1
    change ((C (C c) : K[X][X]).coeff i).derivative = _
    simp only [coeff_C,coeff_zero]
    split <;> simp
  have dp (z : K[X][X]) (n : ℕ) : δ (z^n) = (n : K[X][X])*z^(n-1)*δ z := by
    simpa only [nsmul_eq_mul,smul_eq_mul,mul_assoc] using δ.leibniz_pow z n
  dsimp only [h]
  rw [map_sub,map_sub,derivative_mul,derivative_C,derivative_pow,derivative_pow,
    Derivation.leibniz,dc,dp,dp,smul_eq_mul,smul_eq_mul]
  simp only [map_mul,map_natCast]
  linear_combination X*(r : K[X][X])*q^(r-1)*hj

omit [CharZero K] in
lemma order_power (a : K[X]) (ha : a ≠ 0) (n : ℕ) :
    (a^n).natTrailingDegree = n*a.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ i ih => rw [pow_succ,natTrailingDegree_mul (pow_ne_zero i ha) ha,ih,Nat.succ_mul]

omit [CharZero K] in
lemma order_scalar {a : K[X]} {c : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    (C c*a).natTrailingDegree = a.natTrailingDegree := by
  rw [natTrailingDegree_mul (C_ne_zero.mpr hc) ha]
  simp

lemma drop_bound {r s t : ℕ} (hr : 1 < r) (hs : 1 < s) :
    r*t < 1+(r-1)*(s*t) := by
  have h : r ≤ (r-1)*s := by
    have := Nat.mul_le_mul_left (r-1) hs
    change (r-1)*2 ≤ _ at this
    omega
  rw [← mul_assoc]
  have := Nat.mul_le_mul_right t h
  omega

/-- The normalized top term determines the cancelling scalar. -/
lemma cancellation (p q : K[X][X]) (d : K) (r s t : ℕ)
    (hr : 1 < r) (hs : 1 < s) (ht : 0 < t)
    (hp : p.natDegree = r*t) (hq : q.natDegree = s*t) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p*q.derivative-p.derivative*δ q = C (C d) →
    ∃ c : K, c ≠ 0 ∧ q.leadingCoeff^r = C c*p.leadingCoeff^s ∧
      (q^r-C (C c)*p^s).natDegree < r*s*t := by
  intro δ hj
  have pn : 0 < p.natDegree := hp.symm ▸ Nat.mul_pos (by omega) ht
  have qn : 0 < q.natDegree := hq.symm ▸ Nat.mul_pos (by omega) ht
  have rel := LinearCoordinate.leading_relation p q d pn qn hj
  rw [hp,hq,Nat.cast_mul,Nat.cast_mul] at rel
  have re : (s : K[X])*p.leadingCoeff.derivative*q.leadingCoeff =
      (r : K[X])*p.leadingCoeff*q.leadingCoeff.derivative := by
    apply mul_left_cancel₀ (show (t : K[X]) ≠ 0 by exact_mod_cast ht.ne')
    linear_combination rel
  obtain ⟨c,hc,he⟩ := aligned_powers (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt pn))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt qn)) (by omega) (by omega) re
  refine ⟨c,hc,he,?_⟩
  have eq : (q^r).natDegree = r*s*t := by rw [natDegree_pow,hq]; ring
  have ep : (p^s).natDegree = r*s*t := by rw [natDegree_pow,hp]; ring
  have ub : (q^r-C (C c)*p^s).natDegree ≤ r*s*t :=
    (natDegree_sub_le _ _).trans (max_le eq.le ((natDegree_C_mul_le _ _).trans ep.le))
  apply lt_of_le_of_ne ub
  intro ee
  have nz := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (show 0 < (q^r-C (C c)*p^s).natDegree by rw [ee]; positivity))
  apply nz
  rw [leadingCoeff,ee,coeff_sub,coeff_C_mul,← eq,coeff_natDegree,eq,← ep,coeff_natDegree,
    leadingCoeff_pow,leadingCoeff_pow,he,sub_self]

omit [CharZero K] in
lemma degree_lattice {a b : K[X]} {r t T e : ℕ} {z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) (hr : 1 < r)
    (haT : a.natTrailingDegree = r*T) (h : b^(r*t) = C z*a^e) :
    t ∣ e*T := by
  have ho := congrArg natTrailingDegree h
  rw [order_power b hb,order_scalar (pow_ne_zero e ha) hz,order_power a ha,haT] at ho
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < r by omega)
  exact ⟨b.natTrailingDegree,by rw [ho]; ring⟩

/-- At the boundary, cancellation at the lowest inner exponent is impossible:
the two relevant slopes differ because T is strictly larger than t. -/
lemma boundary_order {a b w : K[X]} {e n t T r s : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) (hr : 1 < r)
    (hT : t < T) (hn : n = r*t) (haT : a.natTrailingDegree = r*T)
    (he : n+e = 1+(r-1)*(s*t)) (hwT : w.natTrailingDegree = 1+(r-1)*(s*T))
    (hid : X*((e : K[X])*a.derivative*b - (n : K[X])*a*b.derivative) = w) :
    r*T + b.natTrailingDegree = 1+(r-1)*(s*T) := by
  have eu (f : K[X]) (i : ℕ) : (X*f.derivative).coeff i = (i : K)*f.coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have cf (k : ℕ) : w.coeff k = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((e : K)*ij.1 - (n : K)*ij.2)*a.coeff ij.1*b.coeff ij.2 := by
    rw [← hid, show X*((e : K[X])*a.derivative*b - (n : K[X])*a*b.derivative) =
      C (e : K)*((X*a.derivative)*b) - C (n : K)*(a*(X*b.derivative)) by
        rw [map_natCast,map_natCast]; ring,
      coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    rw [eu,eu]
    ring
  have zero (i j : ℕ) (h : i < a.natTrailingDegree ∨ j < b.natTrailingDegree) :
      ((e : K)*i - (n : K)*j)*a.coeff i*b.coeff j = 0 := by
    rcases h with h|h <;> simp [coeff_eq_zero_of_lt_natTrailingDegree h]
  rw [← haT,← hwT]
  apply le_antisymm
  · by_contra! hlt
    apply (trailingCoeff_nonzero_iff_nonzero.mpr hw)
    rw [trailingCoeff,cf]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    apply zero
    dsimp at *
    omega
  · by_contra! hlt
    have hcoef := coeff_eq_zero_of_lt_natTrailingDegree hlt
    rw [cf, Finset.sum_eq_single_of_mem (a.natTrailingDegree,b.natTrailingDegree)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)] at hcoef
    · have nz : n*b.natTrailingDegree < e*a.natTrailingDegree := by
        rw [haT,hwT] at hlt
        rw [hn] at he
        rw [haT,hn]
        have aux : t*b.natTrailingDegree < e*T := by
          nlinarith only [hT, Nat.mul_le_mul_left t hlt.le, congrArg (· * T) he]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          Nat.mul_lt_mul_of_pos_left aux (show 0 < r by omega)
      have nonzero : (e : K)*a.natTrailingDegree - (n : K)*b.natTrailingDegree ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast nz.ne')
      exact mul_ne_zero (mul_ne_zero nonzero (trailingCoeff_nonzero_iff_nonzero.mpr ha))
        (trailingCoeff_nonzero_iff_nonzero.mpr hb) hcoef
    · rintro ⟨i,j⟩ hij hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      apply zero
      simp only [ne_eq, Prod.mk.injEq] at hne
      dsimp at *
      omega

/-- Equality in the bracket degree bound. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ)*i + (-(B : ℚ))*j = ↑(z*D : ℕ) then monomial i c else 0
    ∀ (p q : K[X][X]) (d : K) (r s t T A B m D u v i j k l γ : ℕ) (x : K),
      1 < r → 1 < s → Nat.Coprime r s →
      p.natDegree = r*t → q.natDegree = s*t →
      p.leadingCoeff.natTrailingDegree = r*T → q.leadingCoeff.natTrailingDegree = s*T →
      (∀ h, (p.coeff h).natDegree ≤ p.leadingCoeff.natDegree) →
      (∀ h, (q.coeff h).natDegree ≤ q.leadingCoeff.natDegree) →
      m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
      u < v → j < i → A*u = D+B*v → A*i = D+B*j →
      u ≤ t → v ≤ T → t < T → 3 ≤ Nat.gcd t T → D ∣ m*t → D ∣ m*T →
      2 ≤ k → D*k = m*u → D*l = m*v → D ≠ 2*m →
      D < m*γ → D+A*(B*γ) ≤ A*u → (¬ Nat.Coprime D γ ∨ D+γ < m*γ) →
      4 ≤ u → 16 ≤ u+v → x ≠ 0 →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
        ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (W A B D z f).natDegree = z*u ∧ (W A B D z f).natTrailingDegree = z*i ∧
        (taylor x (W A B D z f)).natTrailingDegree = z*γ) →
      ∀ c : K, c ≠ 0 → q.leadingCoeff^r = C c*p.leadingCoeff^s →
      let h := q^r-C (C c)*p^s
      let e := h.natDegree
      let b := h.leadingCoeff
      0 < e → e < r*s*t →
      p.natDegree+e = 1+(r-1)*q.natDegree →
      r*T + b.natTrailingDegree = 1+(r-1)*(s*T) →
      (e : K[X])*p.leadingCoeff.derivative*b - (p.natDegree : K[X])*p.leadingCoeff*b.derivative =
        C ((r : K)*d)*q.leadingCoeff^(r-1) →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q ≠ C (C d)

/-- Strict inequality with the second power relation. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ)*i + (-(B : ℚ))*j = ↑(z*D : ℕ) then monomial i c else 0
    ∀ (p q : K[X][X]) (d : K) (r s t T A B m D u v i j k l γ : ℕ) (x : K),
      1 < r → 1 < s → Nat.Coprime r s →
      p.natDegree = r*t → q.natDegree = s*t →
      p.leadingCoeff.natTrailingDegree = r*T → q.leadingCoeff.natTrailingDegree = s*T →
      (∀ h, (p.coeff h).natDegree ≤ p.leadingCoeff.natDegree) →
      (∀ h, (q.coeff h).natDegree ≤ q.leadingCoeff.natDegree) →
      m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
      u < v → j < i → A*u = D+B*v → A*i = D+B*j →
      u ≤ t → v ≤ T → t < T → 3 ≤ Nat.gcd t T → D ∣ m*t → D ∣ m*T →
      2 ≤ k → D*k = m*u → D*l = m*v → D ≠ 2*m →
      D < m*γ → D+A*(B*γ) ≤ A*u → (¬ Nat.Coprime D γ ∨ D+γ < m*γ) →
      4 ≤ u → 16 ≤ u+v → x ≠ 0 →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
        ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) →
      (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
        (W A B D z f).natDegree = z*u ∧ (W A B D z f).natTrailingDegree = z*i ∧
        (taylor x (W A B D z f)).natTrailingDegree = z*γ) →
      ∀ c : K, c ≠ 0 → q.leadingCoeff^r = C c*p.leadingCoeff^s →
      let h := q^r-C (C c)*p^s
      let e := h.natDegree
      let b := h.leadingCoeff
      0 < e → e < r*s*t →
      1+(r-1)*q.natDegree < p.natDegree+e → t ∣ e*T →
      (∃ z : K, z ≠ 0 ∧ b^p.natDegree = C z*p.leadingCoeff^e) →
      d ≠ 0 → δ p*q.derivative - p.derivative*δ q ≠ C (C d)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1.H4 := by
  intro boundary interior K _ _ _ δ W p q d r s t T A B m D u v i j k l γ x
    hr hs hcop hp hq hpT hqT hpbox hqbox hAB hm hB hcopAB hAD huv hji hu hi
    hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge hroot hd hj
  have ht : 0 < t := by omega
  have pn : 0 < p.natDegree := by rw [hp]; positivity
  have qn : 0 < q.natDegree := by rw [hq]; positivity
  obtain ⟨c,hc,htop,hlt⟩ := cancellation p q d r s t hr hs ht hp hq hj
  let h := q^r-C (C c)*p^s
  let g := C (C ((r : K)*d))*(X*q^(r-1))
  have ge : X*(δ p*h.derivative-p.derivative*δ h) = g :=
    bracket_remainder p q c d r s hj
  have gn : g.natDegree = 1+(r-1)*q.natDegree := by
    have nz : (r : K)*d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd
    dsimp only [g]
    rw [natDegree_C_mul (C_ne_zero.mpr nz),
      natDegree_X_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt qn)),natDegree_pow,add_comm]
  have top := top_bracket p h
  change (X*(δ p*h.derivative-p.derivative*δ h)).natDegree ≤ p.natDegree+h.natDegree ∧
    (X*(δ p*h.derivative-p.derivative*δ h)).coeff (p.natDegree+h.natDegree) = _ at top
  rw [ge] at top
  obtain ⟨bound,eq⟩ := top
  have hl : 0 < h.natDegree := by
    have hslope : p.natDegree < g.natDegree := by
      rw [gn,hp,hq]
      exact drop_bound hr hs
    omega
  rcases bound.eq_or_lt with he | he
  · have diff : (h.natDegree : K[X])*p.leadingCoeff.derivative*h.leadingCoeff -
        (p.natDegree : K[X])*p.leadingCoeff*h.leadingCoeff.derivative =
        C ((r : K)*d)*q.leadingCoeff^(r-1) := by
      rw [← he, coeff_natDegree] at eq
      refine eq.symm.trans ?_
      simp only [g,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,leadingCoeff_pow,one_mul]
    have hz := C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)) hd)
    have hzq := pow_ne_zero (r-1) (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt qn))
    have ho := boundary_order (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt pn))
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hl))
      (mul_ne_zero X_ne_zero (mul_ne_zero hz hzq)) hr htT hp hpT
      (e := h.natDegree) (by rw [← he,gn,hq])
      (by rw [natTrailingDegree_mul X_ne_zero (mul_ne_zero hz hzq),natTrailingDegree_X,
        order_scalar hzq (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd),
        order_power _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt qn)),hqT])
      (congrArg (X * ·) diff)
    exact boundary p q d r s t T A B m D u v i j k l γ x
      hr hs hcop hp hq hpT hqT hpbox hqbox hAB hm hB hcopAB hAD huv hji hu hi
      hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge hroot
      c hc htop hl hlt (he.symm.trans gn) ho diff hd hj
  · rw [coeff_eq_zero_of_natDegree_lt he] at eq
    have ap := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt pn)
    have ah := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hl)
    obtain ⟨z,hz,hwz⟩ := aligned_powers ap ah pn hl (sub_eq_zero.mp eq.symm)
    have grid : t ∣ h.natDegree*T := by
      have hh := hwz
      rw [hp] at hh
      exact degree_lattice ap ah hz hr hpT hh
    exact interior p q d r s t T A B m D u v i j k l γ x
      hr hs hcop hp hq hpT hqT hpbox hqbox hAB hm hB hcopAB hAD huv hji hu hi
      hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge hroot
      c hc htop hl hlt (gn ▸ he) grid ⟨z,hz,hwz⟩ hd hj

end
end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
