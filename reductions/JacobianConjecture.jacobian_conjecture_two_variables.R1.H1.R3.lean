import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1
import Mathlib

/-! A polynomial inverse for a plane Keller pair with one coordinate linear in Y. -/

namespace LinearCoordinate

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

private abbrev Twice (K : Type*) [Semiring K] := Polynomial (Polynomial K)

private def dx : Derivation K (Twice K) (Twice K) :=
  PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs

private theorem dx_coeff (q : Twice K) (n : ℕ) :
    (dx q).coeff n = (q.coeff n).derivative := rfl

private theorem dx_C (p : Polynomial K) : dx (C p) = C p.derivative := by
  ext n
  simp only [dx_coeff, coeff_C]
  split_ifs <;> simp

private theorem dx_X : dx (X : Twice K) = 0 := by
  ext n
  simp only [dx_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

private theorem dx_mul (p q : Twice K) :
    dx (p*q) = dx p*q+p*dx q := by
  calc
    _ = p*dx q+q*dx p := (dx : Derivation K (Twice K) (Twice K)).leibniz p q
    _ = _ := by ring

private theorem dx_pow (p : Twice K) (n : ℕ) :
    dx (p^n) = (n : Twice K)*p^(n-1)*dx p := by
  simpa only [nsmul_eq_mul, smul_eq_mul, mul_assoc] using (dx : Derivation K (Twice K) (Twice K)).leibniz_pow p n

private def first (a b : Polynomial K) : Twice K := C a*X+C b

private def jac (p q : Twice K) : Twice K := dx p*q.derivative-p.derivative*dx q

private theorem jacCoeff (a b : Polynomial K) (q : Twice K) (n : ℕ) :
    (jac (first a b) q).coeff n =
      a.derivative*(n : Polynomial K)*q.coeff n +
      b.derivative*((n+1 : ℕ) : Polynomial K)*q.coeff (n+1)-a*(q.coeff n).derivative := by
  have hp : dx (first a b) = C a.derivative*X + C b.derivative := by
    simp [first, dx_C, dx_X]
  have hq : (first a b).derivative = C a := by simp [first]
  have hx : (X*q.derivative).coeff n = (n : Polynomial K)*q.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [jac, hp, hq, add_mul, coeff_sub, coeff_add, mul_assoc, coeff_C_mul,
    hx, dx_coeff, coeff_derivative]
  push_cast
  ring

variable [CharZero K]

private theorem degrees_of_wronskian_zero {u v : Polynomial K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v=u*v.derivative) : u.natDegree = v.natDegree := by
  have hc := congrArg leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_derivative] at hc
  apply Nat.cast_injective (R := K)
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv))
  linear_combination hc

/-- A rational function with zero derivative in characteristic zero is constant:
a polynomial cross-multiplication form. -/
private theorem proportional {u v : Polynomial K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v=u*v.derivative) : ∃ c : K, u = C c*v := by
  have hd := degrees_of_wronskian_zero hu hv h
  let c := u.leadingCoeff/v.leadingCoeff
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hne
  let w := u-C c*v
  change w ≠ 0 at hne
  have hw : w.derivative*v=w*v.derivative := by
    simp only [w, derivative_sub, derivative_C_mul]
    linear_combination h
  have hwd := degrees_of_wronskian_zero hne hv hw
  have hz : w.leadingCoeff = 0 := by
    have hwd' := hwd.trans hd.symm
    have hcv : c*v.leadingCoeff = u.leadingCoeff := div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hv)
    rw [leadingCoeff, hwd', show w = u-C c*v by rfl, coeff_sub, coeff_C_mul, coeff_natDegree,
      hd, coeff_natDegree, hcv, sub_self]
  exact hne (leadingCoeff_eq_zero.mp hz)

omit [CharZero K] in
private theorem jac_sub_power (p q : Twice K) (s : K) (n : ℕ) :
    jac p (q-C (C s)*p^n) = jac p q := by
  have hd : dx (C (C s)*p^n) = C (C s)*((n : Twice K)*p^(n-1)*dx p) := by
    rw [dx_mul, dx_C, derivative_C, map_zero, zero_mul, zero_add, dx_pow]
  unfold jac
  rw [derivative_sub, derivative_C_mul, derivative_pow, Polynomial.C_eq_natCast, map_sub, hd]
  ring

private def evalInner (p : Twice K) : Polynomial K →+* Twice K :=
  eval₂RingHom (C.comp C) p

/-- Peel off powers of the first coordinate. The remainder has no Y terms. -/
theorem factor (a b : Polynomial K) (ha : a ≠ 0) (c : K) (q : Twice K)
    (h : jac (first a b) q = C (C c)) :
    ∃ H r : Polynomial K,
      q = evalInner (first a b) H + C r ∧ -a*r.derivative = C c := by
  let p := first a b
  have hdeg : p.natDegree=1 := natDegree_linear ha
  have hpLC : p.leadingCoeff=a := by rw [leadingCoeff,hdeg]; simp [p, first]
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hn0 : n=0
    · obtain ⟨r,hr⟩ : ∃ r : Polynomial K, q=C r :=
        ⟨q.coeff 0, eq_C_of_natDegree_eq_zero (hn.trans hn0)⟩
      refine ⟨0,r,by simp [hr],?_⟩
      have he := congrArg (fun x : Twice K => x.coeff 0) h
      rw [jacCoeff, hr] at he
      simpa using he
    have hnpos : 0 < n := by omega
    have hqn : q.coeff n ≠ 0 := by
      rw [← hn, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (fun hq => hn0 (by simp [← hn,hq]))
    have hcoeff := congrArg (fun x : Twice K => x.coeff n) h
    rw [jacCoeff, coeff_C, if_neg hn0] at hcoeff
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n+1), mul_zero, add_zero] at hcoeff
    have hW : (q.coeff n).derivative*a^n = q.coeff n*(a^n).derivative := by
      rw [derivative_pow, Polynomial.C_eq_natCast]
      nth_rw 2 [show n = n-1+1 by omega]
      rw [pow_succ]
      linear_combination -a^(n-1)*hcoeff
    obtain ⟨s, hs⟩ := proportional hqn (pow_ne_zero n ha) hW
    let part : Twice K := C (C s)*p^n
    let rest : Twice K := q-part
    have hpartDeg : part.natDegree ≤ n := by
      apply (natDegree_C_mul_le (C s) (p^n)).trans
      simp [hdeg]
    have hpartCoef : part.coeff n = C s*a^n := by
      rw [show part = C (C s)*p^n by rfl, coeff_C_mul]
      have hh : (p^n).natDegree=n := by simp [hdeg]
      have hlead : (p^n).coeff n = (p^n).leadingCoeff := by
        rw [← coeff_natDegree, hh]
      rw [hlead, leadingCoeff_pow, hpLC]
    have hrest : rest.natDegree < n := by
      have hle : rest.natDegree ≤ n := by simpa using natDegree_sub_le_of_le hn.le hpartDeg
      by_contra! hbad
      have he : rest.natDegree=n := le_antisymm hle hbad
      have hz : rest.leadingCoeff=0 := by rw [leadingCoeff, he, show rest=q-part by rfl,
        coeff_sub, hpartCoef, hs, sub_self]
      have h0 := leadingCoeff_eq_zero.mp hz
      exact hn0 (by simpa [h0] using he.symm)
    obtain ⟨H,r,hr,hd⟩ := ih rest.natDegree hrest rest
      (by simpa only [rest,part,p,jac_sub_power] using h) rfl
    have hEval : evalInner (first a b) (C s*X^n) = part := by
      change eval₂ (C.comp C) p (C s*X^n) = _
      rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      rfl
    refine ⟨H+C s*X^n,r,?_ ,hd⟩
    calc
      q = rest+part := (sub_add_cancel q part).symm
      _ = evalInner (first a b) H + C r + part := by rw [hr]
      _ = _ := by rw [map_add, hEval]; ring

/-- The coefficients of Y in the first coordinate and X in the final remainder
are nonzero field constants. -/
theorem triangular_form (a b : Polynomial K) (ha : a ≠ 0) (c : K) (hc : c ≠ 0)
    (q : Twice K) (h : jac (first a b) q = C (C c)) :
    ∃ a₀ s t : K, a₀ ≠ 0 ∧ s ≠ 0 ∧ a = C a₀ ∧ s = -c/a₀ ∧
      ∃ H : Polynomial K,
        q = evalInner (first a b) H + C (C s*X+C t) := by
  obtain ⟨H,r,hq,hr⟩ := factor a b ha c q h
  have hd : a*r.derivative = C (-c) := by
    rw [map_neg]
    linear_combination -hr
  have hdr : r.derivative ≠ 0 := by
    intro hzero
    apply hc
    have hz : C (-c) = 0 := by simpa [hzero] using hd.symm
    simpa using hz
  have hnat := congrArg natDegree hd
  rw [natDegree_mul ha hdr, natDegree_C] at hnat
  let a₀ := a.coeff 0
  have hA : a = C a₀ := eq_C_of_natDegree_eq_zero (by omega)
  have ha0 : a₀ ≠ 0 := by intro hz; exact ha (by simp [hA, hz])
  let s := -c/a₀
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) ha0
  have hsa : C a₀ * C s = C (-c) := by
    rw [← map_mul]
    congr 1
    dsimp [s]
    rw [mul_comm, div_mul_cancel₀ _ ha0]
  rw [hA, ← hsa] at hd
  have hrd : r.derivative = C s := mul_left_cancel₀ (C_ne_zero.mpr ha0) hd
  have hconst : (r-C s*X).derivative=0 := by simp [hrd]
  have hrform := eq_C_of_derivative_eq_zero hconst
  let t := (r-C s*X).coeff 0
  have hR : r=C s*X+C t := by
    change r-C s*X = C t at hrform
    linear_combination hrform
  exact ⟨a₀,s,t,ha0,hs,hA,rfl,H,by rwa [hR] at hq⟩

section Evaluation

omit [CharZero K]

variable {S : Type*} [CommRing S] [Algebra K S]

private def forward (a s t : K) (b H : Polynomial K) (p : S × S) : S × S :=
  let P := algebraMap K S a * p.2 + aeval p.1 b
  (P, algebraMap K S s*p.1+algebraMap K S t+aeval P H)

private def inverse (a s t : K) (b H : Polynomial K) (p : S × S) : S × S :=
  let x := algebraMap K S s⁻¹*(p.2-algebraMap K S t-aeval p.1 H)
  (x, algebraMap K S a⁻¹*(p.1-aeval x b))

private theorem inverse_mul_coeff {a : K} (h : a ≠ 0) :
    algebraMap K S a⁻¹ * algebraMap K S a = 1 := by
  rw [← map_mul, inv_mul_cancel₀ h, map_one]

/-- The inverse identities hold in every commutative algebra over the field,
in particular when the inputs are the two formal polynomial variables. -/
theorem triangular_two_sided (a s t : K) (b H : Polynomial K) (ha : a ≠ 0) (hs : s ≠ 0) :
    Function.LeftInverse (inverse (S := S) a s t b H) (forward a s t b H) ∧
    Function.RightInverse (inverse (S := S) a s t b H) (forward a s t b H) := by
  have ha' := inverse_mul_coeff (S := S) ha
  have hs' := inverse_mul_coeff (S := S) hs
  constructor
  · rintro ⟨u,v⟩
    let P := algebraMap K S a * v + aeval u b
    have hr : algebraMap K S s⁻¹ *
        (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H) = u := by
      calc
        _ = (algebraMap K S s⁻¹*algebraMap K S s)*u := by ring
        _ = _ := by rw [hs', one_mul]
    change (algebraMap K S s⁻¹ *
      (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H),
      algebraMap K S a⁻¹ * (P-aeval (algebraMap K S s⁻¹ *
        (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H)) b)) = (u,v)
    rw [hr]
    congr 1
    calc
      _ = (algebraMap K S a⁻¹ * algebraMap K S a)*v := by dsimp [P]; ring
      _ = _ := by rw [ha', one_mul]
  · rintro ⟨P,Q⟩
    let u := algebraMap K S s⁻¹*(Q-algebraMap K S t-aeval P H)
    have hp : algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b = P := by
      rw [← mul_assoc, mul_comm (algebraMap K S a), ha', one_mul, sub_add_cancel]
    change (algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b,
      algebraMap K S s*u+algebraMap K S t+
        aeval (algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b) H) = (P,Q)
    rw [hp]
    congr 1
    dsimp [u]
    rw [← mul_assoc, mul_comm (algebraMap K S s), hs', one_mul]
    ring

end Evaluation

section Transport

omit [CharZero K]

private def nested : MvPolynomial (Fin 2) K ≃ₐ[K] Twice K :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

private theorem nested_C (a : K) : nested (K := K) (MvPolynomial.C a) = C (C a) :=
  (nested (K := K)).commutes a

private theorem nested_Y : nested (K := K) (MvPolynomial.X 0) = X := by
  simp [nested, MvPolynomial.finSuccEquiv_X_zero]

private theorem nested_X : nested (K := K) (MvPolynomial.X 1) = C X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  change C (MvPolynomial.eval₂ C (fun _ : Fin 1 => X) (MvPolynomial.X 0)) = _
  rw [MvPolynomial.eval₂_X]

private theorem nested_deriv_inner (f : MvPolynomial (Fin 2) K) :
    nested (MvPolynomial.pderiv 1 f) = dx (nested f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nested_C, dx_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, dx_mul]
    fin_cases i <;> simp [nested_X, nested_Y, dx_X, dx_C]

private theorem nested_deriv_outer (f : MvPolynomial (Fin 2) K) :
    nested (MvPolynomial.pderiv 0 f) = (nested f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nested_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, derivative_mul]
    fin_cases i <;> simp [nested_X, nested_Y]

/-- The two partial derivatives match the exact Jacobian used in the problem. -/
theorem nested_jacobian (F : MvPolynomial.RegularFunction K (Fin 2) (Fin 2)) :
    nested F.Jacobian.det = -jac (nested (F 0)) (nested (F 1)) := by
  rw [Matrix.det_fin_two]
  change nested (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
    MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0)) = _
  simp only [map_sub, map_mul, nested_deriv_inner, nested_deriv_outer, jac]
  ring

end Transport

omit [CharZero K] in
private theorem map_forward {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) (a s t : K) (b H : Polynomial K) (p : S × S) :
    Prod.map f f (forward a s t b H p) = forward a s t b H (Prod.map f f p) := by
  simp only [forward, Prod.map, map_add, map_mul, AlgHom.commutes, ← aeval_algHom_apply]

omit [CharZero K] in
private theorem map_inverse {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) (a s t : K) (b H : Polynomial K) (p : S × S) :
    Prod.map f f (inverse a s t b H p) = inverse a s t b H (Prod.map f f p) := by
  simp only [inverse, Prod.map, map_sub, map_mul, AlgHom.commutes, ← aeval_algHom_apply]

omit [CharZero K] in
private theorem aeval_inner (b : Polynomial K) : aeval (C X : Twice K) b = C b := by
  induction b using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

/-- The exact two-sided polynomial inverse statement under the shape hypothesis on F₀.
The outer variable of nested polynomials is original coordinate 0. -/
theorem invert_of_linear_coordinate (F : MvPolynomial.RegularFunction K (Fin 2) (Fin 2))
    (a b : Polynomial K) (ha : a ≠ 0) (hshape : nested (F 0) = C a*X+C b)
    (c : K) (hc : c ≠ 0) (hJac : F.Jacobian.det = MvPolynomial.C c) :
    ∃ G : MvPolynomial.RegularFunction K (Fin 2) (Fin 2),
      G.comp F = MvPolynomial.RegularFunction.id K (Fin 2) ∧
      F.comp G = MvPolynomial.RegularFunction.id K (Fin 2) := by
  let B := MvPolynomial (Fin 2) K
  let Y : B := MvPolynomial.X 0
  let Z : B := MvPolynomial.X 1
  have h := nested_jacobian F
  rw [hJac, nested_C, hshape] at h
  have hneg : jac (first a b) (nested (F 1)) = C (C (-c)) := by
    change jac (C a*X+C b) (nested (F 1)) = _
    rw [map_neg, map_neg]
    linear_combination h
  obtain ⟨a₀,s,t,ha₀,hs,haeq,_,H,hF1⟩ :=
    triangular_form a b ha (-c) (neg_ne_zero.mpr hc) (nested (F 1)) hneg
  have h0 : nested (forward a₀ s t b H (Z,Y)).1 = first a b := by
    change nested (MvPolynomial.C a₀*MvPolynomial.X 0+aeval (MvPolynomial.X (1 : Fin 2) : B) b) = _
    rw [map_add, map_mul, nested_C, nested_Y, ← aeval_algHom_apply, nested_X, aeval_inner, first, haeq]
  have h1 : nested (forward a₀ s t b H (Z,Y)).2 = nested (F 1) := by
    change nested (MvPolynomial.C s*MvPolynomial.X 1+MvPolynomial.C t+
      aeval (forward a₀ s t b H (Z,Y)).1 H) = _
    rw [map_add, map_add, map_mul, nested_C, nested_X, nested_C, ← aeval_algHom_apply, h0, hF1]
    change C (C s)*C X+C (C t)+evalInner (first a b) H = _
    rw [map_add, map_mul]
    ring
  have hf : (F 0,F 1) = forward a₀ s t b H (Z,Y) :=
    Prod.ext (nested.injective (hshape.trans h0.symm)) (nested.injective h1.symm)
  let V := inverse a₀ s t b H (Y,Z)
  let G : MvPolynomial.RegularFunction K (Fin 2) (Fin 2) := ![V.2,V.1]
  have ⟨hLeft,hRight⟩ := triangular_two_sided (S := B) a₀ s t b H ha₀ hs
  refine ⟨G, ?_, ?_⟩
  · have hm := map_forward (MvPolynomial.bind₁ G) a₀ s t b H (Z,Y)
    rw [← hf] at hm
    simp only [Prod.map, Z, Y, MvPolynomial.bind₁_X_right] at hm
    change ((MvPolynomial.bind₁ G) (F 0),(MvPolynomial.bind₁ G) (F 1)) =
      forward a₀ s t b H (inverse a₀ s t b H (Y,Z)) at hm
    rw [hRight (Y,Z)] at hm
    funext i
    fin_cases i
    · exact congrArg Prod.fst hm
    · exact congrArg Prod.snd hm
  · have hm := map_inverse (MvPolynomial.bind₁ F) a₀ s t b H (Y,Z)
    simp only [Prod.map, Y, Z, MvPolynomial.bind₁_X_right] at hm
    rw [hf, hLeft (Z,Y)] at hm
    funext i
    fin_cases i
    · exact congrArg Prod.snd hm
    · exact congrArg Prod.fst hm

section DegreeBound

private abbrev Plane (K : Type*) [CommRing K] := MvPolynomial.RegularFunction K (Fin 2) (Fin 2)

omit [CharZero K] in
private theorem comp_assoc (F G H : Plane K) : (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (MvPolynomial.bind₁_bind₁ G F (H i)).symm

omit [CharZero K] in
private theorem comp_id (F : Plane K) : F.comp (MvPolynomial.RegularFunction.id K (Fin 2)) = F := by
  funext i
  exact MvPolynomial.bind₁_X_right F i

omit [CharZero K] in
private theorem id_comp (F : Plane K) : (MvPolynomial.RegularFunction.id K (Fin 2)).comp F = F := by
  funext i
  change MvPolynomial.bind₁ MvPolynomial.X (F i) = F i
  rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]

/-- The result includes the degree-zero case: then the other component is linear
in the outer variable and the exact degree-one theorem applies after swapping outputs. -/
theorem invert_of_outer_degree_le_one (F : Plane K) (hdeg : (nested (F 0)).natDegree ≤ 1)
    (c : K) (hc : c ≠ 0) (hJac : F.Jacobian.det = MvPolynomial.C c) :
    ∃ G : Plane K, G.comp F = MvPolynomial.RegularFunction.id K (Fin 2) ∧
      F.comp G = MvPolynomial.RegularFunction.id K (Fin 2) := by
  obtain ⟨a,b,hform⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  by_cases ha : a = 0
  swap
  · exact invert_of_linear_coordinate F a b ha hform c hc hJac
  have hP : nested (F 0) = C b := by simpa [ha] using hform
  have h := nested_jacobian F
  rw [hJac,nested_C,hP] at h
  have hprod : C b.derivative * (nested (F 1)).derivative = C (C (-c)) := by
    simp only [jac, dx_C, derivative_C, zero_mul, sub_zero, map_neg] at h ⊢
    linear_combination h
  have hC : C (C (-c)) ≠ (0 : Twice K) := by simpa [C_eq_zero] using hc
  have hmul : C b.derivative * (nested (F 1)).derivative ≠ 0 := hprod.trans_ne hC
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul), natDegree_C,
    natDegree_C, natDegree_derivative] at hd
  have hdeg' : (nested (F 1)).natDegree ≤ 1 := by omega
  obtain ⟨a',b',hform'⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg'
  have ha' : a' ≠ 0 := by
    intro hz
    have hzero : (nested (F 1)).derivative = 0 := by simp [hform', hz]
    exact hmul (by rw [hzero, mul_zero])
  let W : Plane K := ![MvPolynomial.X 1, MvPolynomial.X 0]
  let F' := F.comp W
  have h0 : F' 0 = F 1 := MvPolynomial.bind₁_X_right F 1
  have h1 : F' 1 = F 0 := MvPolynomial.bind₁_X_right F 0
  have hJac' : F'.Jacobian.det = MvPolynomial.C (-c) := by
    rw [map_neg, ← hJac, Matrix.det_fin_two, Matrix.det_fin_two]
    change MvPolynomial.pderiv 0 (F' 0) * MvPolynomial.pderiv 1 (F' 1) -
      MvPolynomial.pderiv 0 (F' 1) * MvPolynomial.pderiv 1 (F' 0) = _
    rw [h0,h1]
    change _ = -(MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
      MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0))
    ring
  obtain ⟨G',hGL,hGR⟩ := invert_of_linear_coordinate F' a' b' ha' (by rwa [h0])
    (-c) (neg_ne_zero.mpr hc) hJac'
  let I := MvPolynomial.RegularFunction.id K (Fin 2)
  have hWW : W.comp W = I := by
    funext i
    fin_cases i
    · exact MvPolynomial.bind₁_X_right W 1
    · exact MvPolynomial.bind₁_X_right W 0
  have hG'F : G'.comp F = W := by
    calc
      _ = (G'.comp F).comp I := (comp_id _).symm
      _ = ((G'.comp F).comp W).comp W := by
        rw [← hWW]
        exact (comp_assoc (G'.comp F) W W).symm
      _ = (G'.comp F').comp W := congrArg (fun A => A.comp W) (comp_assoc G' F W)
      _ = I.comp W := by rw [hGL]
      _ = _ := id_comp _
  refine ⟨W.comp G', ?_, ?_⟩
  · rw [comp_assoc, hG'F, hWW]
  · rw [← comp_assoc]
    exact hGR

end DegreeBound

/-- The highest outer-degree coefficient of a constant Jacobian gives
a weighted derivative identity for the two leading coefficients. -/
theorem leading_relation (p q : Twice K) (c : K)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) (hj : jac p q = C (C c)) :
    (q.natDegree : Polynomial K)*p.leadingCoeff.derivative*q.leadingCoeff =
      (p.natDegree : Polynomial K)*p.leadingCoeff*q.leadingCoeff.derivative := by
  have dx_bound (r : Twice K) : (dx r).natDegree ≤ r.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [dx_coeff, coeff_eq_zero_of_natDegree_lt hj, derivative_zero]
  have he := congrArg (fun r : Twice K => r.coeff (p.natDegree+q.natDegree-1)) hj
  have heq₁ : p.natDegree+q.natDegree-1 = p.natDegree+(q.natDegree-1) := by omega
  have heq₂ : p.natDegree+q.natDegree-1 = (p.natDegree-1)+q.natDegree := by omega
  have h₁ := coeff_mul_add_eq_of_natDegree_le (dx_bound p) (natDegree_derivative_le q)
  have h₂ := coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le p) (dx_bound q)
  rw [jac, coeff_sub, coeff_C, if_neg (by omega)] at he
  rw [heq₁, h₁, ← heq₁, heq₂, h₂] at he
  simp only [dx_coeff, coeff_derivative, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq,
    coeff_natDegree] at he
  have ep : ((p.natDegree-1 : ℕ) : Polynomial K)+1 = (p.natDegree : Polynomial K) := by
    exact_mod_cast Nat.sub_add_cancel hp
  have eq : ((q.natDegree-1 : ℕ) : Polynomial K)+1 = (q.natDegree : Polynomial K) := by
    exact_mod_cast Nat.sub_add_cancel hq
  rw [ep,eq] at he
  linear_combination he

/-- If one positive outer degree divides the other, subtracting a scalar power
strictly lowers the latter degree while retaining the constant Jacobian. -/
theorem cancel_divisible_outer_degree (p q : Twice K) (c : K)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) (d : ℕ)
    (hd : q.natDegree = p.natDegree*d) (hj : jac p q = C (C c)) :
    ∃ s : K, (q-C (C s)*p^d).natDegree < q.natDegree ∧
      jac p (q-C (C s)*p^d) = C (C c) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hd; omega)
  let a := p.leadingCoeff
  let b := q.leadingCoeff
  have hrel := leading_relation p q c hp hq hj
  change (q.natDegree : Polynomial K)*a.derivative*b =
    (p.natDegree : Polynomial K)*a*b.derivative at hrel
  rw [hd, Nat.cast_mul] at hrel
  have hc : (p.natDegree : Polynomial K) ≠ 0 := by
    exact_mod_cast hp.ne'
  have hdiff : b.derivative*a = (d : Polynomial K)*a.derivative*b := by
    apply mul_left_cancel₀ hc
    linear_combination -hrel
  have hW : b.derivative*a^d = b*(a^d).derivative := by
    rw [derivative_pow, C_eq_natCast]
    have haPow : a^d = a^(d-1)*a := by
      conv_lhs => rw [show d=d-1+1 by omega]
      rw [pow_succ]
    rw [haPow]
    linear_combination a^(d-1)*hdiff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hp)
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hq)
  obtain ⟨s,hs⟩ := proportional hb (pow_ne_zero d ha) hW
  refine ⟨s,?_,by rw [jac_sub_power, hj]⟩
  let part : Twice K := C (C s)*p^d
  let rest : Twice K := q-part
  change rest.natDegree < q.natDegree
  have hdeg : (p^d).natDegree=q.natDegree := by rw [natDegree_pow, hd, mul_comm]
  have hpart : part.natDegree ≤ q.natDegree := (natDegree_C_mul_le _ _).trans hdeg.le
  have hbound : rest.natDegree ≤ q.natDegree :=
    (natDegree_sub_le q part).trans (max_le le_rfl hpart)
  by_contra! hbad
  have heq := le_antisymm hbound hbad
  have hzero : rest.leadingCoeff = 0 := by
    rw [leadingCoeff, heq, show rest = q-part by rfl, show part = C (C s)*p^d by rfl,
      coeff_sub, coeff_natDegree, coeff_C_mul, ← hdeg, coeff_natDegree, leadingCoeff_pow]
    exact sub_eq_zero.mpr hs
  have hz := leadingCoeff_eq_zero.mp hzero
  simpa [hz, hq.ne'] using heq.symm

section Descent

private def invertible (F : Plane K) : Prop :=
  ∃ G : Plane K, G.comp F = MvPolynomial.RegularFunction.id K (Fin 2) ∧
    F.comp G = MvPolynomial.RegularFunction.id K (Fin 2)

omit [CharZero K] in
private theorem cancel_output_change {F T U : Plane K}
    (hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2))
    (h : invertible (F.comp T)) : invertible F := by
  obtain ⟨G,hG₁,hG₂⟩ := h
  have he : G.comp F = U := by
    calc
      _ = (G.comp F).comp (MvPolynomial.RegularFunction.id K (Fin 2)) := (comp_id _).symm
      _ = ((G.comp F).comp T).comp U := by rw [comp_assoc (G.comp F) T U, hTU]
      _ = (G.comp (F.comp T)).comp U := congrArg (fun A => A.comp U) (comp_assoc G F T)
      _ = _ := by rw [hG₁, id_comp]
  exact ⟨T.comp G, by rw [comp_assoc, he, hTU], by rw [← comp_assoc, hG₂]⟩

private def swapOutput : Plane K := ![MvPolynomial.X 1, MvPolynomial.X 0]

omit [CharZero K] in
private theorem swap_comp_inverse {F : Plane K} (h : invertible (F.comp swapOutput)) :
    invertible F := by
  apply cancel_output_change (U := swapOutput) _ h
  funext i
  fin_cases i
  · exact MvPolynomial.bind₁_X_right swapOutput 1
  · exact MvPolynomial.bind₁_X_right swapOutput 0

omit [CharZero K] in
private theorem swap_jac {F : Plane K} :
    (F.comp swapOutput).Jacobian.det = -F.Jacobian.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have h0 : F.comp swapOutput 0 = F 1 := MvPolynomial.bind₁_X_right F 1
  have h1 : F.comp swapOutput 1 = F 0 := MvPolynomial.bind₁_X_right F 0
  change MvPolynomial.pderiv 0 (F.comp swapOutput 0) * MvPolynomial.pderiv 1 (F.comp swapOutput 1) -
    MvPolynomial.pderiv 0 (F.comp swapOutput 1) * MvPolynomial.pderiv 1 (F.comp swapOutput 0) =
    -(MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
      MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0))
  rw [h0,h1]
  ring

private def deg₀ (F : Plane K) (i : Fin 2) : ℕ := (nested (F i)).natDegree

omit [CharZero K] in
private theorem deg₀_eq (F : Plane K) (i : Fin 2) : deg₀ F i = MvPolynomial.degreeOf 0 (F i) := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (F i))).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]

private theorem shrink (F : Plane K) (c : K) (h : F.Jacobian.det = MvPolynomial.C c)
    (hp : 0 < deg₀ F 0) (hq : 0 < deg₀ F 1) (hd : deg₀ F 0 ∣ deg₀ F 1) :
    ∃ F' : Plane K, deg₀ F' 0 = deg₀ F 0 ∧ deg₀ F' 1 < deg₀ F 1 ∧
      F'.Jacobian.det = MvPolynomial.C c ∧ (invertible F' → invertible F) := by
  obtain ⟨d,hd⟩ := hd
  have hj := nested_jacobian F
  rw [h,nested_C] at hj
  have hc : jac (nested (F 0)) (nested (F 1)) = C (C (-c)) := by
    rw [map_neg,map_neg]
    linear_combination hj
  obtain ⟨s,hs,hnew⟩ := cancel_divisible_outer_degree _ _ (-c) hp hq d hd hc
  let T : Plane K := ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let U : Plane K := ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let F' := F.comp T
  have h0 : F' 0 = F 0 := MvPolynomial.bind₁_X_right F 0
  have h1 : F' 1 = F 1 - MvPolynomial.C s*(F 0)^d := by
    change MvPolynomial.bind₁ F (MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d) = _
    simp
  have h1n : nested (F' 1) = nested (F 1)-C (C s)*(nested (F 0))^d := by
    rw [h1, map_sub, map_mul, nested_C, map_pow]
  have hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2) := by
    funext i
    fin_cases i
    · exact MvPolynomial.bind₁_X_right T 0
    · change MvPolynomial.bind₁ T (MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d) =
        MvPolynomial.X 1
      rw [map_add,map_mul,map_pow,MvPolynomial.bind₁_X_right,MvPolynomial.bind₁_X_right]
      simp [T]
  refine ⟨F', congrArg (fun q => (nested q).natDegree) h0, ?_, ?_, cancel_output_change hTU⟩
  · change (nested (F' 1)).natDegree < (nested (F 1)).natDegree
    rwa [h1n]
  · apply (nested (K := K)).injective
    rw [nested_jacobian, h0, h1n, hnew, nested_C, map_neg, map_neg, neg_neg]

set_option maxHeartbeats 1600000 in
/-- To prove the full plane statement it suffices to invert pairs of positive
outer degrees at least two for which neither degree divides the other. -/
theorem enough_nondividing
    (hard : ∀ (F : Plane K) (c : K), c ≠ 0 → F.Jacobian.det = MvPolynomial.C c →
      2 ≤ MvPolynomial.degreeOf 0 (F 0) → 2 ≤ MvPolynomial.degreeOf 0 (F 1) →
      ¬ MvPolynomial.degreeOf 0 (F 0) ∣ MvPolynomial.degreeOf 0 (F 1) →
      ¬ MvPolynomial.degreeOf 0 (F 1) ∣ MvPolynomial.degreeOf 0 (F 0) → invertible F)
    (F : Plane K) (c : K) (hc : c ≠ 0) (h : F.Jacobian.det = MvPolynomial.C c) :
    invertible F := by
  generalize hn : deg₀ F 0 + deg₀ F 1 = n
  induction n using Nat.strong_induction_on generalizing F c with
  | h n ih =>
    let S := F.comp swapOutput
    have hs0 : deg₀ S 0 = deg₀ F 1 :=
      congrArg (fun q => (nested q).natDegree) (MvPolynomial.bind₁_X_right F 1)
    have hs1 : deg₀ S 1 = deg₀ F 0 :=
      congrArg (fun q => (nested q).natDegree) (MvPolynomial.bind₁_X_right F 0)
    have hsJ : S.Jacobian.det = MvPolynomial.C (-c) := by rw [map_neg, ← h]; exact swap_jac
    by_cases hp : 2 ≤ deg₀ F 0
    swap
    · exact invert_of_outer_degree_le_one F (show deg₀ F 0 ≤ 1 by omega) c hc h
    by_cases hq : 2 ≤ deg₀ F 1
    swap
    · exact swap_comp_inverse (invert_of_outer_degree_le_one S
        (show deg₀ S 0 ≤ 1 by omega) (-c) (neg_ne_zero.mpr hc) hsJ)
    by_cases hd : deg₀ F 0 ∣ deg₀ F 1
    · obtain ⟨Q,hp',hq',hJ',hInv⟩ := shrink F c h (by omega) (by omega) hd
      exact hInv (ih _ (by omega) Q c hc hJ' rfl)
    by_cases he : deg₀ F 1 ∣ deg₀ F 0
    · obtain ⟨Q,hp',hq',hJ',hInv⟩ := shrink S (-c) hsJ (by omega) (by omega)
        (by rwa [hs0,hs1])
      exact swap_comp_inverse (hInv (ih _ (by omega) Q (-c) (neg_ne_zero.mpr hc) hJ' rfl))
    simp only [deg₀_eq] at hp hq hd he
    exact hard F c hc h hp hq hd he

end Descent


end

end LinearCoordinate

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3

open MvPolynomial

/-- The case of coprime degrees in variable zero, after discarding low degrees
and pairs in which one degree divides the other. -/
def H1 : Prop := ∀ {k : Type} [Field k] [CharZero k]
    (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = C c) →
    2 ≤ degreeOf 0 (F 0) → 2 ≤ degreeOf 0 (F 1) →
    ¬ degreeOf 0 (F 0) ∣ degreeOf 0 (F 1) →
    ¬ degreeOf 0 (F 1) ∣ degreeOf 0 (F 0) →
    Nat.Coprime (degreeOf 0 (F 0)) (degreeOf 0 (F 1)) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

/-- The case of degrees with a common proper divisor in variable zero. -/
def H2 : Prop := ∀ {k : Type} [Field k] [CharZero k]
    (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = C c) →
    2 ≤ degreeOf 0 (F 0) → 2 ≤ degreeOf 0 (F 1) →
    ¬ degreeOf 0 (F 0) ∣ degreeOf 0 (F 1) →
    ¬ degreeOf 0 (F 1) ∣ degreeOf 0 (F 0) →
    ¬ Nat.Coprime (degreeOf 0 (F 0)) (degreeOf 0 (F 1)) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H1 := by
  intro coprime common k _ _ F hJac
  obtain ⟨c,hc,he⟩ := hJac
  refine LinearCoordinate.enough_nondividing (F := F) (c := c) ?_ hc he
  intro Q d hd hJac' hm hn hmn hnm
  by_cases h : Nat.Coprime (degreeOf 0 (Q 0)) (degreeOf 0 (Q 1))
  · exact coprime Q ⟨d,hd,hJac'⟩ hm hn hmn hnm h
  · exact common Q ⟨d,hd,hJac'⟩ hm hn hmn hnm h

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3
