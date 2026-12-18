import OMAStatements.S_mo_283340

/-!
Proof of `OMA.S_mo_283340.main`:
Given a restricted derivation `D` of `L` and a universal restricted central extension
`π : Lhat → L`, we equip the dual-number Lie algebra `Lhat × Lhat` with the natural restricted
structure `(a, b)^[p] = (a^[p], (ad a)^(p - 1) b)` and form the pullback restricted central
extension `E = {(u, v) ∈ Lhat × Lhat | π v = D (π u)} → L`. The universal property of `π`
produces a unique restricted Lie lift `Lhat → E` over `π`, whose first component must be `id`
and whose second component gives the desired restricted derivation lift `Dhat` of `D`.
-/

open OMA.S_mo_283340

section HomLemmas

@[simp] private lemma rhom_add {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (x y : L₁) : f (x + y) = f x + f y :=
  f.map_add' x y

@[simp] private lemma rhom_zero {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) : f 0 = 0 :=
  f.toLieHom.map_zero

@[simp] private lemma rhom_neg {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (x : L₁) : f (-x) = -f x :=
  f.toLieHom.map_neg x

@[simp] private lemma rhom_sub {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (x y : L₁) : f (x - y) = f x - f y :=
  f.toLieHom.map_sub x y

@[simp] private lemma rhom_smul {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (c : K) (x : L₁) : f (c • x) = c • f x :=
  f.map_smul' c x

@[simp] private lemma rhom_lie {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (x y : L₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie'

@[simp] private lemma rhom_pMap {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (f : RestrictedLieHom K p L₁ L₂) (x : L₁) :
    f (RestrictedLieAlgebra.pMap K p x) = RestrictedLieAlgebra.pMap K p (f x) :=
  f.map_pMap x

@[simp] private lemma der_add {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) (x y : L) : D (x + y) = D x + D y :=
  D.map_add' x y

@[simp] private lemma der_zero {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) : D 0 = 0 :=
  D.toLinearMap.map_zero

@[simp] private lemma der_neg {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) (x : L) : D (-x) = -D x :=
  D.toLinearMap.map_neg x

@[simp] private lemma der_sub {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) (x y : L) : D (x - y) = D x - D y :=
  D.toLinearMap.map_sub x y

@[simp] private lemma der_smul {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) (c : K) (x : L) : D (c • x) = c • D x :=
  D.map_smul' c x

@[simp] private lemma der_lie {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L) (x y : L) : D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ :=
  D.map_lie x y

end HomLemmas

section Helpers

/-- Characteristic `p` binomial identity: in any ring of prime characteristic `p`,
`(-1)^i * C(p - 1, i) = 1` for every `i < p`. -/
private lemma choose_pred_cast {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (i : ℕ) (hi : i < p) :
    ((-1 : R) ^ i) * (Nat.choose (p - 1) i : R) = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp : p.Prime := Fact.out
    have hdiv : p ∣ Nat.choose p (i + 1) := hp.dvd_choose_self (Nat.succ_ne_zero i) hi
    have hcast : (Nat.choose p (i + 1) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdiv
    have hpas : Nat.choose (p - 1) i + Nat.choose (p - 1) (i + 1) = Nat.choose p (i + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      conv_rhs => rw [hp1, Nat.choose_succ_succ]
    have hrel : (Nat.choose (p - 1) (i + 1) : R) = -(Nat.choose (p - 1) i : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hpas
      push_cast at h
      rw [hcast] at h
      exact eq_neg_of_add_eq_zero_right h
    calc ((-1 : R) ^ (i + 1)) * (Nat.choose (p - 1) (i + 1) : R)
        = ((-1 : R) ^ i * (-1)) * (-(Nat.choose (p - 1) i : R)) := by rw [pow_succ, hrel]
      _ = (-1 : R) ^ i * ((-1 : R) * -(Nat.choose (p - 1) i : R)) := by rw [mul_assoc]
      _ = (-1 : R) ^ i * (Nat.choose (p - 1) i : R) := by rw [neg_one_mul, neg_neg]
      _ = 1 := ih (Nat.lt_of_succ_lt hi)

/-- For any ring `A` and elements `T B : A`, applying the commutator operator `X ↦ T * X - X * T`
`m` times to `B` yields `∑ i ∈ range (m + 1), (-1)^(m - i) * C(m, i) • (T^i * B * T^(m - i))`. -/
private lemma adEnd_iterate {A : Type*} [Ring A] (T B : A) (m : ℕ) :
    ((fun X : A => T * X - X * T) ^[m] B) =
      ∑ i ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ i * B * T ^ (m - i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hL : T * ∑ i ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ i * B * T ^ (m - i)) =
        ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ (i + 1) * B * T ^ (m - i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
      congr 1
      simp only [← mul_assoc, ← pow_succ']
    have hR : (∑ i ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ i * B * T ^ (m - i))) * T =
        ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ i * B * T ^ (m + 1 - i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [smul_mul_assoc]
      congr 1
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ, mul_assoc, mul_assoc]
    rw [hL, hR]
    rw [Finset.sum_range_succ (fun i =>
      ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ (i + 1) * B * T ^ (m - i))) m]
    rw [Finset.sum_range_succ' (fun i =>
      ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ i * B * T ^ (m + 1 - i))) m]
    rw [Finset.sum_range_succ' (fun i =>
      ((-1 : ℤ) ^ (m + 1 - i) * (Nat.choose (m + 1) i : ℤ)) •
        (T ^ i * B * T ^ (m + 1 - i))) (m + 1)]
    rw [Finset.sum_range_succ (fun i =>
      ((-1 : ℤ) ^ (m + 1 - (i + 1)) * (Nat.choose (m + 1) (i + 1) : ℤ)) •
        (T ^ (i + 1) * B * T ^ (m + 1 - (i + 1)))) m]
    have hmid :
        (∑ i ∈ Finset.range m,
            ((-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ)) • (T ^ (i + 1) * B * T ^ (m - i))) -
          (∑ i ∈ Finset.range m,
            ((-1 : ℤ) ^ (m - (i + 1)) * (Nat.choose m (i + 1) : ℤ)) •
              (T ^ (i + 1) * B * T ^ (m + 1 - (i + 1)))) =
        ∑ i ∈ Finset.range m,
          ((-1 : ℤ) ^ (m + 1 - (i + 1)) * (Nat.choose (m + 1) (i + 1) : ℤ)) •
            (T ^ (i + 1) * B * T ^ (m + 1 - (i + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have heq : m + 1 - (i + 1) = m - i := by omega
      have hsub : m - i = (m - (i + 1)) + 1 := by omega
      rw [heq, ← sub_smul]
      congr 1
      rw [hsub, pow_succ (-1 : ℤ)]
      have hpas : Nat.choose (m + 1) (i + 1) = Nat.choose m i + Nat.choose m (i + 1) :=
        Nat.choose_succ_succ m i
      rw [hpas]
      push_cast
      ring
    have hlast :
        ((-1 : ℤ) ^ (m - m) * (Nat.choose m m : ℤ)) • (T ^ (m + 1) * B * T ^ (m - m)) =
        ((-1 : ℤ) ^ (m + 1 - (m + 1)) * (Nat.choose (m + 1) (m + 1) : ℤ)) •
          (T ^ (m + 1) * B * T ^ (m + 1 - (m + 1))) := by
      simp
    have hzero :
        - (((-1 : ℤ) ^ (m - 0) * (Nat.choose m 0 : ℤ)) • (T ^ 0 * B * T ^ (m + 1 - 0))) =
        ((-1 : ℤ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℤ)) •
          (T ^ 0 * B * T ^ (m + 1 - 0)) := by
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ← neg_smul]
      congr 1
      rw [pow_succ, mul_neg_one]
    rw [add_sub_add_comm, hmid, ← hlast, ← hzero]
    abel

/-- Iterated `ad a` inside `ad` equals repeated commutator `X ↦ ad a * X - X * ad a`. -/
private lemma ad_ad_pow {K M : Type*} [CommRing K] [LieRing M] [LieAlgebra K M]
    (a b : M) (m : ℕ) :
    LieAlgebra.ad K M (((LieAlgebra.ad K M a) ^ m) b) =
      ((fun X : Module.End K M => LieAlgebra.ad K M a * X - X * LieAlgebra.ad K M a) ^[m]
        (LieAlgebra.ad K M b)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
    ext z
    simp only [LieAlgebra.ad_apply, LinearMap.sub_apply, Module.End.mul_apply]
    exact eq_sub_of_add_eq (leibniz_lie a (((LieAlgebra.ad K M a) ^ m) b) z).symm

/-- Helper computing `∑ c, f.coeff c` on `Polynomial A` for possibly noncommutative `A`. -/
private def sumCoeff {A : Type*} [Ring A] (f : Polynomial A) : A :=
  f.sum (fun _ a => a)

private lemma sumCoeff_eq_sum_range {A : Type*} [Ring A] (f : Polynomial A) (N : ℕ)
    (hdeg : f.natDegree < N) :
    sumCoeff f = ∑ k ∈ Finset.range N, f.coeff k := by
  unfold sumCoeff
  rw [Polynomial.sum_over_range' f (fun _ => rfl) N hdeg]

private lemma sumCoeff_C_mul_X_add_C_pow {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    sumCoeff ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n) = (a + b) ^ n := by
  have hX : ∀ h : Polynomial A,
      (Polynomial.X * h).sum (fun _ x => x) = h.sum (fun _ x => x) := by
    intro h
    have hd : (Polynomial.X * h).natDegree < h.natDegree + 2 := by
      have h1 : (Polynomial.X * h).natDegree ≤ Polynomial.X.natDegree + h.natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : (Polynomial.X : Polynomial A).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    rw [Polynomial.sum_over_range' (Polynomial.X * h) (fun _ => rfl) (h.natDegree + 2) hd]
    rw [Polynomial.sum_over_range' h (fun _ => rfl) (h.natDegree + 1) (by omega)]
    rw [Finset.sum_range_succ']
    simp [Polynomial.coeff_X_mul]
  have hCmul : ∀ (c : A) (h : Polynomial A),
      (Polynomial.C c * h).sum (fun _ x => x) = c * h.sum (fun _ x => x) := by
    intro c h
    have hd : (Polynomial.C c * h).natDegree < h.natDegree + 1 := by
      have := Polynomial.natDegree_C_mul_le c h
      omega
    rw [Polynomial.sum_over_range' (Polynomial.C c * h) (fun _ => rfl) (h.natDegree + 1) hd]
    rw [Polynomial.sum_over_range' h (fun _ => rfl) (h.natDegree + 1) (by omega)]
    simp only [Polynomial.coeff_C_mul, Finset.mul_sum]
  have hmul : ∀ f g : Polynomial A, sumCoeff (f * g) = sumCoeff f * sumCoeff g := by
    intro f g
    unfold sumCoeff
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_mul, Polynomial.sum_add_index p q _ (fun _ => rfl) (fun _ _ _ => rfl),
        Polynomial.sum_add_index (p * g) (q * g) _ (fun _ => rfl) (fun _ _ _ => rfl),
        hp, hq, ← add_mul]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hstep : ∀ k : ℕ, ∀ h : Polynomial A,
          (Polynomial.X ^ k * h).sum (fun _ x => x) = h.sum (fun _ x => x) := by
        intro k h
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ', mul_assoc, hX, ihk]
      have h1 : (Polynomial.C c * Polynomial.X ^ m * g).sum (fun _ x => x) =
          c * g.sum (fun _ x => x) := by
        rw [mul_assoc, hCmul, hstep]
      have h2 : (Polynomial.C c * Polynomial.X ^ m).sum (fun _ x => x) = c := by
        rw [hCmul, ← mul_one (Polynomial.X ^ m), hstep]
        rw [Polynomial.sum_over_range' (1 : Polynomial A) (fun _ => rfl) 1 (by simp)]
        simp
      rw [h1, h2]
  have h0 : sumCoeff (Polynomial.C a * Polynomial.X + Polynomial.C b) = a + b := by
    have hadd : ∀ p q : Polynomial A, sumCoeff (p + q) = sumCoeff p + sumCoeff q := by
      intro p q
      unfold sumCoeff
      exact Polynomial.sum_add_index p q _ (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hadd]
    unfold sumCoeff
    rw [hCmul, ← mul_one Polynomial.X, hX]
    have h1 : (1 : Polynomial A).sum (fun _ x => x) = 1 := by
      rw [Polynomial.sum_over_range' (1 : Polynomial A) (fun _ => rfl) 1 (by simp)]
      simp
    have hCb : (Polynomial.C b).sum (fun _ x => x) = b := by
      rw [← mul_one (Polynomial.C b), hCmul b 1, h1, mul_one]
    rw [h1, mul_one, hCb]
  induction n with
  | zero =>
    unfold sumCoeff
    rw [pow_zero, Polynomial.sum_over_range' (1 : Polynomial A) (fun _ => rfl) 1 (by simp)]
    simp
  | succ n ihn =>
    rw [pow_succ, hmul, ihn, h0, pow_succ]

/-- Derivative of `(C a * X + C b)^n` in `(End_K M)[X]`. -/
private lemma derivative_linear_pow {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    Polynomial.derivative ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n) =
      ∑ r ∈ Finset.range n,
        (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ r * Polynomial.C a *
          (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (n - 1 - r) := by
  let T : Polynomial A := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hT : Polynomial.derivative T = Polynomial.C a := by
    simp [T, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X]
  induction n with
  | zero => simp
  | succ n ih =>
    change Polynomial.derivative (T ^ (n + 1)) =
      ∑ r ∈ Finset.range (n + 1), T ^ r * Polynomial.C a * T ^ (n - r)
    rw [pow_succ, Polynomial.derivative_mul, ih, hT, Finset.sum_mul]
    rw [Finset.sum_range_succ (fun r => T ^ r * Polynomial.C a * T ^ (n - r)) n]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r < n := Finset.mem_range.mp hr
    rw [mul_assoc (T ^ r * Polynomial.C a), ← pow_succ, show n - 1 - r + 1 = n - r by omega]

/-- Two-variable polynomial cancellation identity in `K[u, v]` transferred to `A` via
`L_T` and `R_T`:
`∑ j ∈ range (p - 1), T^j * Ad(T)^(p - 2 - j)(B) = - ∑ r ∈ range (p - 1), T^r * B * T^(p - 2 - r)`. -/
private lemma commutator_geom_sum_eq_neg_sum {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {A : Type*} [Ring A] [Algebra K A] (T B : A) :
    (∑ j ∈ Finset.range (p - 1),
        T ^ j * ((fun X : A => T * X - X * T) ^[p - 2 - j] B)) =
      - ∑ r ∈ Finset.range (p - 1), T ^ r * B * T ^ (p - 2 - r) := by
  have hp : p.Prime := Fact.out
  let L : Module.End K A := LinearMap.mulLeft K T
  let R : Module.End K A := LinearMap.mulRight K T
  have hcommLR : L * R = R * L := by
    ext z
    simp [L, R, mul_assoc]
  let f₀ : Polynomial K →+* Module.End K A :=
    { toFun := Polynomial.eval₂ (algebraMap K (Module.End K A)) R
      map_one' := Polynomial.eval₂_one _ _
      map_mul' := fun _ _ =>
        Polynomial.eval₂_mul_noncomm _ _ (fun _ => Algebra.commutes _ R)
      map_zero' := Polynomial.eval₂_zero _ _
      map_add' := fun _ _ => Polynomial.eval₂_add _ _ }
  have hcomm_f₀ : ∀ q : Polynomial K, Commute (f₀ q) L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact hp₁.add_left hp₂
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc : Commute (f₀ (Polynomial.C c)) L := by
        simp only [f₀, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.eval₂_C]
        exact Algebra.commutes c L
      have hx : Commute (f₀ Polynomial.X) L := by
        simp only [f₀, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.eval₂_X]
        exact hcommLR.symm
      exact hc.mul_left (hx.pow_left m)
  let φ : Polynomial (Polynomial K) →+* Module.End K A :=
    { toFun := Polynomial.eval₂ f₀ L
      map_one' := Polynomial.eval₂_one _ _
      map_mul' := fun _ q =>
        Polynomial.eval₂_mul_noncomm _ _ (fun k => hcomm_f₀ (q.coeff k))
      map_zero' := Polynomial.eval₂_zero _ _
      map_add' := fun _ _ => Polynomial.eval₂_add _ _ }
  let u : Polynomial (Polynomial K) := Polynomial.X
  let v : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
  have hv0 : v ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  have hidPoly :
      ∑ j ∈ Finset.range (p - 1), u ^ j * (u - v) ^ (p - 2 - j) =
        - ∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 2 - r) := by
    apply mul_left_cancel₀ hv0
    have hgeom : v * ∑ j ∈ Finset.range (p - 1), u ^ j * (u - v) ^ (p - 2 - j) =
        u ^ (p - 1) - (u - v) ^ (p - 1) := by
      have hg := (Commute.all u (u - v)).mul_geom_sum₂ (p - 1)
      have huv : u - (u - v) = v := by ring
      rw [huv] at hg
      exact hg
    rw [hgeom]
    have hexp : (u - v) ^ (p - 1) = ∑ r ∈ Finset.range p, u ^ r * v ^ (p - 1 - r) := by
      rw [sub_eq_add_neg, add_pow]
      have hlen : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [hlen]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrp : r < p := Finset.mem_range.mp hr
      calc u ^ r * (-v) ^ (p - 1 - r) * ↑((p - 1).choose r)
          = ((-1 : Polynomial (Polynomial K)) ^ (p - 1 - r) *
              ↑((p - 1).choose (p - 1 - r))) * (u ^ r * v ^ (p - 1 - r)) := by
            rw [Nat.choose_symm (by omega), neg_eq_neg_one_mul v, mul_pow]
            ring
        _ = 1 * (u ^ r * v ^ (p - 1 - r)) := by
            rw [choose_pred_cast p (p - 1 - r) (by omega)]
        _ = u ^ r * v ^ (p - 1 - r) := one_mul _
    rw [hexp]
    have hlen : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    have hsplit : ∑ r ∈ Finset.range p, u ^ r * v ^ (p - 1 - r) =
        (∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 1 - r)) + u ^ (p - 1) := by
      have hp' : ∀ r, r < p - 1 → p - 1 - r = p - 1 - r := fun _ _ => rfl
      calc ∑ r ∈ Finset.range p, u ^ r * v ^ (p - 1 - r)
          = ∑ r ∈ Finset.range (p - 1 + 1), u ^ r * v ^ (p - 1 - r) := by rw [← hlen]
        _ = (∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 1 - r)) +
              u ^ (p - 1) * v ^ (p - 1 - (p - 1)) :=
            Finset.sum_range_succ (fun r => u ^ r * v ^ (p - 1 - r)) (p - 1)
        _ = (∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 1 - r)) + u ^ (p - 1) := by simp
    rw [hsplit]
    calc u ^ (p - 1) - ((∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 1 - r)) + u ^ (p - 1))
        = -∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 1 - r) := by ring
      _ = -(∑ r ∈ Finset.range (p - 1), v * (u ^ r * v ^ (p - 2 - r))) := by
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrp : r < p - 1 := Finset.mem_range.mp hr
          rw [show p - 1 - r = (p - 2 - r) + 1 by omega, pow_succ']
          ring
      _ = v * -∑ r ∈ Finset.range (p - 1), u ^ r * v ^ (p - 2 - r) := by
          rw [← Finset.mul_sum]
          ring
  have hidEnd := congrArg (fun q => (φ q) B) hidPoly
  have hφu : φ u = L := by simp [φ, u]
  have hφv : φ v = R := by simp [φ, v, f₀]
  have hLpow : ∀ n : ℕ, ∀ Z : A, (L ^ n) Z = T ^ n * Z := by
    intro n Z
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ', Module.End.mul_apply, ihn]; simp [L, pow_succ', mul_assoc]
  have hRpow : ∀ n : ℕ, ∀ Z : A, (R ^ n) Z = Z * T ^ n := by
    intro n Z
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ', Module.End.mul_apply, ihn]; simp [R, pow_succ, mul_assoc]
  have hLRpow : ∀ m : ℕ, ∀ Z : A, ((L - R) ^ m) Z = (fun X : A => T * X - X * T) ^[m] Z := by
    intro m Z
    induction m with
    | zero => simp
    | succ m ihn =>
      rw [pow_succ', Module.End.mul_apply, ihn, Function.iterate_succ_apply']
      simp [L, R]
  simp only [map_sum, map_neg, map_mul, map_pow, map_sub, hφu, hφv,
    LinearMap.sum_apply, LinearMap.neg_apply] at hidEnd
  rw [show (∑ j ∈ Finset.range (p - 1), ((L ^ j * (L - R) ^ (p - 2 - j)) B)) =
      ∑ j ∈ Finset.range (p - 1), T ^ j * ((fun X : A => T * X - X * T) ^[p - 2 - j] B) from
    Finset.sum_congr rfl fun j _ => by rw [Module.End.mul_apply, hLRpow, hLpow]] at hidEnd
  rw [show (∑ r ∈ Finset.range (p - 1), ((L ^ r * R ^ (p - 2 - r)) B)) =
      ∑ r ∈ Finset.range (p - 1), T ^ r * B * T ^ (p - 2 - r) from
    Finset.sum_congr rfl fun r _ => by rw [Module.End.mul_apply, hRpow, hLpow, mul_assoc]] at hidEnd
  exact hidEnd

end Helpers

section DualLie

/-- Dual-number Lie algebra `M[ε] = M × M` with bracket
`[(a₁, b₁), (a₂, b₂)] = ([a₁, a₂], [a₁, b₂] + [b₁, a₂])`. -/
private structure DualLie (M : Type*) where
  fst : M
  snd : M

private lemma DualLie.ext {M : Type*} {x y : DualLie M}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h₁ h₂; subst h₁; subst h₂; rfl

private instance {M : Type*} [Add M] : Add (DualLie M) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance {M : Type*} [Zero M] : Zero (DualLie M) :=
  ⟨⟨0, 0⟩⟩

private instance {M : Type*} [Neg M] : Neg (DualLie M) :=
  ⟨fun x => ⟨-x.fst, -x.snd⟩⟩

private instance {M : Type*} [Sub M] : Sub (DualLie M) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] private lemma dual_add_fst {M : Type*} [Add M] (x y : DualLie M) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma dual_add_snd {M : Type*} [Add M] (x y : DualLie M) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma dual_zero_fst {M : Type*} [Zero M] : (0 : DualLie M).fst = 0 := rfl
@[simp] private lemma dual_zero_snd {M : Type*} [Zero M] : (0 : DualLie M).snd = 0 := rfl
@[simp] private lemma dual_neg_fst {M : Type*} [Neg M] (x : DualLie M) :
    (-x).fst = -x.fst := rfl
@[simp] private lemma dual_neg_snd {M : Type*} [Neg M] (x : DualLie M) :
    (-x).snd = -x.snd := rfl
@[simp] private lemma dual_sub_fst {M : Type*} [Sub M] (x y : DualLie M) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma dual_sub_snd {M : Type*} [Sub M] (x y : DualLie M) :
    (x - y).snd = x.snd - y.snd := rfl

private instance {M : Type*} [AddCommGroup M] : AddCommGroup (DualLie M) where
  add_assoc a b c := by apply DualLie.ext <;> exact add_assoc _ _ _
  zero_add a := by apply DualLie.ext <;> exact zero_add _
  add_zero a := by apply DualLie.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply DualLie.ext <;> exact neg_add_cancel _
  add_comm a b := by apply DualLie.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply DualLie.ext <;> exact sub_eq_add_neg _ _

private instance {K M : Type*} [SMul K M] : SMul K (DualLie M) :=
  ⟨fun c x => ⟨c • x.fst, c • x.snd⟩⟩

@[simp] private lemma dual_smul_fst {K M : Type*} [SMul K M] (c : K) (x : DualLie M) :
    (c • x).fst = c • x.fst := rfl
@[simp] private lemma dual_smul_snd {K M : Type*} [SMul K M] (c : K) (x : DualLie M) :
    (c • x).snd = c • x.snd := rfl

private instance {K M : Type*} [Semiring K] [AddCommGroup M] [Module K M] :
    Module K (DualLie M) where
  one_smul a := by apply DualLie.ext <;> exact one_smul K _
  mul_smul c₁ c₂ a := by apply DualLie.ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by apply DualLie.ext <;> exact smul_zero c
  smul_add c a b := by apply DualLie.ext <;> exact smul_add c _ _
  add_smul c₁ c₂ a := by apply DualLie.ext <;> exact add_smul c₁ c₂ _
  zero_smul a := by apply DualLie.ext <;> exact zero_smul K _

private instance {M : Type*} [LieRing M] : Bracket (DualLie M) (DualLie M) :=
  ⟨fun x y => ⟨⁅x.fst, y.fst⁆, ⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆⟩⟩

@[simp] private lemma dual_lie_fst {M : Type*} [LieRing M] (x y : DualLie M) :
    ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl
@[simp] private lemma dual_lie_snd {M : Type*} [LieRing M] (x y : DualLie M) :
    ⁅x, y⁆.snd = ⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆ := rfl

private instance {M : Type*} [LieRing M] : LieRing (DualLie M) where
  add_lie x y z := by apply DualLie.ext <;> simp [add_lie]; abel
  lie_add x y z := by apply DualLie.ext <;> simp [lie_add]; abel
  lie_self x := by
    apply DualLie.ext
    · simp [lie_self]
    · simp only [dual_lie_snd, dual_zero_snd]
      rw [← lie_skew x.fst x.snd]
      abel
  leibniz_lie x y z := by
    apply DualLie.ext
    · exact leibniz_lie x.fst y.fst z.fst
    · simp only [dual_lie_snd, dual_lie_fst, dual_add_snd, lie_add, add_lie]
      have h1 := leibniz_lie x.fst y.fst z.snd
      have h2 := leibniz_lie x.fst y.snd z.fst
      have h3 := leibniz_lie x.snd y.fst z.fst
      rw [h1, h2, h3]
      abel

private instance {K M : Type*} [CommRing K] [LieRing M] [LieAlgebra K M] :
    LieAlgebra K (DualLie M) where
  lie_smul c x y := by
    apply DualLie.ext <;> simp [lie_smul, smul_add]

private lemma dual_ad_pow {K M : Type*} [CommRing K] [LieRing M] [LieAlgebra K M]
    (a b x y : M) (n : ℕ) :
    ((LieAlgebra.ad K (DualLie M) ⟨a, b⟩ ^ n) ⟨x, y⟩).fst = ((LieAlgebra.ad K M a) ^ n) x ∧
    ((LieAlgebra.ad K (DualLie M) ⟨a, b⟩ ^ n) ⟨x, y⟩).snd =
      ((LieAlgebra.ad K M a) ^ n) y +
        ∑ i ∈ Finset.range n, ((LieAlgebra.ad K M a) ^ i) ⁅b, ((LieAlgebra.ad K M a) ^ (n - 1 - i)) x⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    constructor
    · simp [ih1, pow_succ', Module.End.mul_apply]
    · simp only [dual_lie_snd, ih1, ih2, lie_add, Nat.add_sub_cancel]
      have hstep : ⁅a, ((LieAlgebra.ad K M a) ^ n) y⁆ = ((LieAlgebra.ad K M a) ^ (n + 1)) y := by
        rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
      rw [hstep, add_assoc]
      congr 1
      rw [Finset.sum_range_succ' (fun i => ((LieAlgebra.ad K M a) ^ i) ⁅b, ((LieAlgebra.ad K M a) ^ (n - i)) x⁆) n]
      simp only [Nat.sub_zero, pow_zero, Module.End.one_apply]
      congr 1
      rw [← LieAlgebra.ad_apply K M a, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
      congr 2
      rw [show n - 1 - i = n - (i + 1) by omega]

private lemma dualPoly_pow {K M : Type*} [CommRing K] [LieRing M] [LieAlgebra K M]
    (x₁ x₂ y₁ y₂ : M) (n : ℕ) :
    let T := Polynomial.C (LieAlgebra.ad K M x₁) * Polynomial.X + Polynomial.C (LieAlgebra.ad K M y₁)
    let W := Polynomial.C (LieAlgebra.ad K M x₂) * Polynomial.X + Polynomial.C (LieAlgebra.ad K M y₂)
    let P := Polynomial.C (LieAlgebra.ad K (DualLie M) ⟨x₁, x₂⟩) * Polynomial.X +
      Polynomial.C (LieAlgebra.ad K (DualLie M) ⟨y₁, y₂⟩)
    ∀ (k : ℕ) (u v : M),
      ((P ^ n).coeff k ⟨u, v⟩).fst = (T ^ n).coeff k u ∧
      ((P ^ n).coeff k ⟨u, v⟩).snd = (T ^ n).coeff k v +
        (∑ j ∈ Finset.range n, T ^ j * W * T ^ (n - 1 - j)).coeff k u := by
  intro T W P
  have hstep : ∀ (Q : Polynomial (Module.End K (DualLie M)))
      (Q₁ Q₂ : Polynomial (Module.End K M)),
      (∀ c u v, (Q.coeff c ⟨u, v⟩).fst = Q₁.coeff c u ∧
        (Q.coeff c ⟨u, v⟩).snd = Q₁.coeff c v + Q₂.coeff c u) →
      ∀ c u v, ((P * Q).coeff c ⟨u, v⟩).fst = (T * Q₁).coeff c u ∧
        ((P * Q).coeff c ⟨u, v⟩).snd = (T * Q₁).coeff c v + (T * Q₂ + W * Q₁).coeff c u := by
    intro Q Q₁ Q₂ hQ c u v
    have hPmul : ∀ (A : Polynomial (Module.End K (DualLie M))),
        (P * A).coeff c = (match c with
          | 0 => LieAlgebra.ad K (DualLie M) ⟨y₁, y₂⟩ * A.coeff 0
          | d + 1 => LieAlgebra.ad K (DualLie M) ⟨x₁, x₂⟩ * A.coeff d +
              LieAlgebra.ad K (DualLie M) ⟨y₁, y₂⟩ * A.coeff (d + 1)) := by
      intro A
      dsimp only [P]
      rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases c with
      | zero => simp
      | succ d => simp [Polynomial.coeff_X_mul]
    have hTmul : ∀ (B : Polynomial (Module.End K M)),
        (T * B).coeff c = (match c with
          | 0 => LieAlgebra.ad K M y₁ * B.coeff 0
          | d + 1 => LieAlgebra.ad K M x₁ * B.coeff d + LieAlgebra.ad K M y₁ * B.coeff (d + 1)) := by
      intro B
      dsimp only [T]
      rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases c with
      | zero => simp
      | succ d => simp [Polynomial.coeff_X_mul]
    have hWmul : ∀ (B : Polynomial (Module.End K M)),
        (W * B).coeff c = (match c with
          | 0 => LieAlgebra.ad K M y₂ * B.coeff 0
          | d + 1 => LieAlgebra.ad K M x₂ * B.coeff d + LieAlgebra.ad K M y₂ * B.coeff (d + 1)) := by
      intro B
      dsimp only [W]
      rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases c with
      | zero => simp
      | succ d => simp [Polynomial.coeff_X_mul]
    rw [hPmul Q, hTmul Q₁, Polynomial.coeff_add, hTmul Q₂, hWmul Q₁]
    cases c with
    | zero =>
      rcases hQ 0 u v with ⟨h1, h2⟩
      simp only [Module.End.mul_apply, LieAlgebra.ad_apply, LinearMap.add_apply]
      constructor
      · simp [h1]
      · simp only [dual_lie_snd, h1, h2, lie_add]
        abel
    | succ d =>
      rcases hQ d u v with ⟨h1d, h2d⟩
      rcases hQ (d + 1) u v with ⟨h1s, h2s⟩
      simp only [LinearMap.add_apply, Module.End.mul_apply, LieAlgebra.ad_apply]
      constructor
      · simp [h1d, h1s]
      · simp only [dual_add_snd, dual_lie_snd, h1d, h2d, h1s, h2s, lie_add]
        abel
  induction n with
  | zero =>
    intro k u v
    cases k <;> simp [Polynomial.coeff_one]
  | succ n ihn =>
    have hnext := hstep (P ^ n) (T ^ n) (∑ j ∈ Finset.range n, T ^ j * W * T ^ (n - 1 - j)) ihn
    intro k u v
    rcases hnext k u v with ⟨h1, h2⟩
    rw [pow_succ' P n, pow_succ' T n]
    refine ⟨h1, ?_⟩
    have hsumPoly : T * (∑ j ∈ Finset.range n, T ^ j * W * T ^ (n - 1 - j)) + W * T ^ n =
        ∑ j ∈ Finset.range (n + 1), T ^ j * W * T ^ (n + 1 - 1 - j) := by
      have hs1 : ∑ j ∈ Finset.range (n + 1), T ^ j * W * T ^ (n + 1 - 1 - j) =
          (∑ j ∈ Finset.range n, T ^ (j + 1) * W * T ^ (n - (j + 1))) + W * T ^ n := by
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ' (fun j => T ^ j * W * T ^ (n - j)) n]
        simp
      have hs2 : T * (∑ j ∈ Finset.range n, T ^ j * W * T ^ (n - 1 - j)) =
          ∑ j ∈ Finset.range n, T ^ (j + 1) * W * T ^ (n - (j + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 1 - j = n - (j + 1) by omega]
      rw [hs1, hs2]
    rw [h2, hsumPoly]

private lemma phi_coeff_eq_ad {K M : Type*} [CommRing K] [LieRing M] [LieAlgebra K M]
    (x₁ y₁ : M) (m c : ℕ) :
    let T := Polynomial.C (LieAlgebra.ad K M x₁) * Polynomial.X + Polynomial.C (LieAlgebra.ad K M y₁)
    let Φ := (fun Z : Polynomial (Module.End K M) => T * Z - Z * T) ^[m]
      (Polynomial.C (LieAlgebra.ad K M x₁))
    Φ.coeff c = LieAlgebra.ad K M ((T ^ m).coeff c x₁) := by
  intro T Φ
  induction m generalizing c with
  | zero =>
    cases c with
    | zero => simp [Φ]
    | succ c => simp [Φ, Polynomial.coeff_one]
  | succ m ih =>
    dsimp only [Φ] at ih ⊢
    rw [Function.iterate_succ_apply']
    set Z := (fun Z : Polynomial (Module.End K M) => T * Z - Z * T) ^[m]
      (Polynomial.C (LieAlgebra.ad K M x₁))
    have hTmul : ∀ A : Polynomial (Module.End K M),
        (T * A).coeff c = (match c with
          | 0 => LieAlgebra.ad K M y₁ * A.coeff 0
          | d + 1 => LieAlgebra.ad K M x₁ * A.coeff d + LieAlgebra.ad K M y₁ * A.coeff (d + 1)) := by
      intro A
      dsimp only [T]
      rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases c with
      | zero => simp
      | succ d => simp [Polynomial.coeff_X_mul]
    have hmulT : ∀ A : Polynomial (Module.End K M),
        (A * T).coeff c = (match c with
          | 0 => A.coeff 0 * LieAlgebra.ad K M y₁
          | d + 1 => A.coeff d * LieAlgebra.ad K M x₁ + A.coeff (d + 1) * LieAlgebra.ad K M y₁) := by
      intro A
      dsimp only [T]
      rw [mul_add, Polynomial.coeff_add]
      cases c with
      | zero => rw [← mul_assoc]; simp
      | succ d => rw [← mul_assoc]; simp [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    rw [Polynomial.coeff_sub, hTmul Z, hmulT Z, pow_succ' T m, hTmul (T ^ m)]
    cases c with
    | zero =>
      simp only [ih 0, Module.End.mul_apply]
      ext z
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LieAlgebra.ad_apply]
      exact (eq_sub_of_add_eq (leibniz_lie y₁ ((T ^ m).coeff 0 x₁) z).symm).symm
    | succ d =>
      simp only [ih d, ih (d + 1), LinearMap.add_apply, map_add, Module.End.mul_apply]
      ext z
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LieAlgebra.ad_apply]
      have h1 := eq_sub_of_add_eq (leibniz_lie x₁ ((T ^ m).coeff d x₁) z).symm
      have h2 := eq_sub_of_add_eq (leibniz_lie y₁ ((T ^ m).coeff (d + 1) x₁) z).symm
      rw [h1, h2]
      abel

private instance instDualRestricted {K M : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [LieRing M] [LieAlgebra K M] [RestrictedLieAlgebra K p M] :
    RestrictedLieAlgebra K p (DualLie M) where
  pMap x := ⟨RestrictedLieAlgebra.pMap K p x.fst, ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd⟩
  pMap_smul c x := by
    have hp : p.Prime := Fact.out
    apply DualLie.ext
    · exact RestrictedLieAlgebra.pMap_smul c x.fst
    · simp only [dual_smul_fst, dual_smul_snd, map_smul, smul_pow, LinearMap.smul_apply, smul_smul]
      congr 1
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  bracket_pMap x y := by
    have hp : p.Prime := Fact.out
    apply DualLie.ext
    · rw [dual_lie_fst, (dual_ad_pow (K := K) x.fst x.snd y.fst y.snd p).1]
      exact RestrictedLieAlgebra.bracket_pMap x.fst y.fst
    · rcases dual_ad_pow (K := K) x.fst x.snd y.fst y.snd p with ⟨_, h2⟩
      rw [h2, dual_lie_snd, RestrictedLieAlgebra.bracket_pMap (K := K) (p := p) x.fst y.snd]
      congr 1
      rw [← LieAlgebra.ad_apply K M (((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd)]
      rw [ad_ad_pow (K := K), adEnd_iterate]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [hp1]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hip : i < p := Finset.mem_range.mp hi
      have hchar : ((-1 : K) ^ (p - 1 - i)) * (Nat.choose (p - 1) i : K) = 1 := by
        have hsymm : Nat.choose (p - 1) i = Nat.choose (p - 1) (p - 1 - i) :=
          (Nat.choose_symm (Nat.le_pred_of_lt hip)).symm
        rw [hsymm]
        exact choose_pred_cast p (p - 1 - i) (by omega)
      rw [← Int.cast_smul_eq_zsmul K]
      push_cast
      rw [hchar, one_smul]
      rfl
  pMap_add x y := by
    have hp : p.Prime := Fact.out
    apply DualLie.ext
    · change RestrictedLieAlgebra.pMap K p (x.fst + y.fst) =
        RestrictedLieAlgebra.pMap K p x.fst + RestrictedLieAlgebra.pMap K p y.fst +
          (∑ i ∈ Finset.Ico 1 p, jacobsonS K p (DualLie M) i x y).fst
      rw [RestrictedLieAlgebra.pMap_add x.fst y.fst]
      congr 1
      have hfstSum : ∀ s : Finset ℕ, ∀ f : ℕ → DualLie M,
          (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
      rw [hfstSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold jacobsonS
      rw [dual_smul_fst]
      congr 1
      exact (dualPoly_pow (K := K) x.fst x.snd y.fst y.snd (p - 1) (i - 1) x.fst x.snd).1.symm
    · let T : Polynomial (Module.End K M) :=
        Polynomial.C (LieAlgebra.ad K M x.fst) * Polynomial.X +
          Polynomial.C (LieAlgebra.ad K M y.fst)
      let W : Polynomial (Module.End K M) :=
        Polynomial.C (LieAlgebra.ad K M x.snd) * Polynomial.X +
          Polynomial.C (LieAlgebra.ad K M y.snd)
      let Φ : ℕ → Polynomial (Module.End K M) := fun m =>
        (fun Z : Polynomial (Module.End K M) => T * Z - Z * T) ^[m]
          (Polynomial.C (LieAlgebra.ad K M x.fst))
      have hWTm : ∀ m c : ℕ,
          (W * T ^ m).coeff c x.fst =
            -((Polynomial.X * Φ m).coeff c x.snd + (Φ m).coeff c y.snd) := by
        intro m c
        have hW : (W * T ^ m).coeff c = (match c with
          | 0 => LieAlgebra.ad K M y.snd * (T ^ m).coeff 0
          | d + 1 => LieAlgebra.ad K M x.snd * (T ^ m).coeff d +
              LieAlgebra.ad K M y.snd * (T ^ m).coeff (d + 1)) := by
          dsimp only [W]
          rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul]
          cases c with
          | zero => simp
          | succ d => simp [Polynomial.coeff_X_mul]
        rw [hW]
        cases c with
        | zero =>
          simp only [Polynomial.coeff_X_mul_zero, LinearMap.zero_apply, zero_add,
            Module.End.mul_apply, LieAlgebra.ad_apply]
          rw [phi_coeff_eq_ad (K := K), LieAlgebra.ad_apply,
            ← lie_skew ((T ^ m).coeff 0 x.fst) y.snd, neg_neg]
        | succ d =>
          simp only [Polynomial.coeff_X_mul, LinearMap.add_apply, Module.End.mul_apply,
            LieAlgebra.ad_apply]
          rw [phi_coeff_eq_ad (K := K), phi_coeff_eq_ad (K := K),
            LieAlgebra.ad_apply, LieAlgebra.ad_apply,
            ← lie_skew ((T ^ m).coeff d x.fst) x.snd,
            ← lie_skew ((T ^ m).coeff (d + 1) x.fst) y.snd]
          abel
      have hQWTm : ∀ (Q : Polynomial (Module.End K M)) (m c : ℕ),
          (Q * W * T ^ m).coeff c x.fst =
            -((Q * (Polynomial.X * Φ m)).coeff c x.snd + (Q * Φ m).coeff c y.snd) := by
        intro Q m c
        rw [mul_assoc, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
        simp only [LinearMap.sum_apply, Module.End.mul_apply, hWTm m,
          map_neg, map_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add]
      have hjac : ∀ i ∈ Finset.Ico 1 p,
          (jacobsonS K p (DualLie M) i x y).snd =
            (T ^ (p - 1)).coeff (i - 1) x.snd + (T ^ (p - 1)).coeff i y.snd := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hip : i < p := (Finset.mem_Ico.mp hi).2
        unfold jacobsonS
        rw [dual_smul_snd]
        have hdp := (dualPoly_pow (K := K) x.fst x.snd y.fst y.snd (p - 1) (i - 1) x.fst x.snd).2
        let Pdual : Polynomial (Module.End K (DualLie M)) :=
          Polynomial.C (LieAlgebra.ad K (DualLie M) ⟨x.fst, x.snd⟩) * Polynomial.X +
            Polynomial.C (LieAlgebra.ad K (DualLie M) ⟨y.fst, y.snd⟩)
        change (i : K)⁻¹ • (((Pdual ^ (p - 1)).coeff (i - 1) ⟨x.fst, x.snd⟩).snd) = _
        rw [hdp]
        have hmid : (∑ j ∈ Finset.range (p - 1), T ^ j * W * T ^ (p - 1 - 1 - j)).coeff (i - 1)
            x.fst =
            ((Polynomial.X * Polynomial.derivative (T ^ (p - 1))).coeff (i - 1) x.snd +
              (Polynomial.derivative (T ^ (p - 1))).coeff (i - 1) y.snd) := by
          rw [Polynomial.finsetSum_coeff]
          simp only [LinearMap.sum_apply]
          have hcongr : (∑ j ∈ Finset.range (p - 1),
              (T ^ j * W * T ^ (p - 1 - 1 - j)).coeff (i - 1) x.fst) =
              -((Polynomial.X * ∑ j ∈ Finset.range (p - 1), T ^ j * Φ (p - 2 - j)).coeff
                (i - 1) x.snd +
              (∑ j ∈ Finset.range (p - 1), T ^ j * Φ (p - 2 - j)).coeff (i - 1) y.snd) := by
            have h1 : ∀ j ∈ Finset.range (p - 1),
                (T ^ j * W * T ^ (p - 1 - 1 - j)).coeff (i - 1) x.fst =
                  -((T ^ j * (Polynomial.X * Φ (p - 2 - j))).coeff (i - 1) x.snd +
                    (T ^ j * Φ (p - 2 - j)).coeff (i - 1) y.snd) := by
              intro j _
              simpa [Nat.sub_sub] using hQWTm (T ^ j) (p - 2 - j) (i - 1)
            rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
            congr 1
            congr 1
            · rw [Finset.mul_sum, Polynomial.finsetSum_coeff, LinearMap.sum_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, (Polynomial.commute_X (T ^ j)).symm.eq, mul_assoc]
            · rw [Polynomial.finsetSum_coeff, LinearMap.sum_apply]
          rw [hcongr]
          have hcomm := commutator_geom_sum_eq_neg_sum (K := K) p T
            (Polynomial.C (LieAlgebra.ad K M x.fst))
          change (∑ j ∈ Finset.range (p - 1), T ^ j * Φ (p - 2 - j)) =
            -∑ r ∈ Finset.range (p - 1),
              T ^ r * Polynomial.C (LieAlgebra.ad K M x.fst) * T ^ (p - 2 - r) at hcomm
          have hderiv : Polynomial.derivative (T ^ (p - 1)) =
              ∑ r ∈ Finset.range (p - 1),
                T ^ r * Polynomial.C (LieAlgebra.ad K M x.fst) * T ^ (p - 2 - r) := by
            simpa [Nat.sub_sub] using
              derivative_linear_pow (LieAlgebra.ad K M x.fst) (LieAlgebra.ad K M y.fst) (p - 1)
          rw [hcomm, ← hderiv, mul_neg (Polynomial.X : Polynomial (Module.End K M))]
          simp only [Polynomial.coeff_neg, LinearMap.neg_apply, neg_add, neg_neg]
        rw [hmid]
        have hi0 : (i : K) ≠ 0 := by
          intro hzero
          have hdvd := (CharP.cast_eq_zero_iff K p i).mp hzero
          exact Nat.not_lt.mpr (Nat.le_of_dvd hi1 hdvd) hip
        have hnat : ∀ (n : ℕ) (w : M), ((n : Module.End K M) w) = (n : K) • w := by
          intro n w
          induction n with
          | zero => simp
          | succ n ihn => simp [Nat.cast_add, add_smul, ihn]
        have hder_c : ∀ v : M,
            ((Polynomial.derivative (T ^ (p - 1))).coeff (i - 1)) v =
              (i : K) • ((T ^ (p - 1)).coeff i v) := by
          intro v
          rw [Polynomial.coeff_derivative, show i - 1 + 1 = i by omega, Module.End.mul_apply]
          have hcast : ((↑(i - 1) + 1 : Module.End K M) v) = (i : K) • v := by
            have h' : (↑(i - 1) + 1 : Module.End K M) = (i : Module.End K M) := by
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
            rw [h', hnat]
          rw [hcast, map_smul]
        have hxder_c : ∀ v : M,
            ((Polynomial.X * Polynomial.derivative (T ^ (p - 1))).coeff (i - 1)) v =
              ((i - 1 : ℕ) : K) • ((T ^ (p - 1)).coeff (i - 1) v) := by
          intro v
          cases i with
          | zero => omega
          | succ k =>
            cases k with
            | zero => simp
            | succ m =>
              simp only [Nat.add_one_sub_one, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
                Module.End.mul_apply]
              have hcast : ((↑m + 1 : Module.End K M) v) = ((m + 1 : ℕ) : K) • v := by
                rw [← Nat.cast_succ, hnat]
              rw [hcast, map_smul]
        rw [hder_c y.snd, hxder_c x.snd]
        have hcomb : (T ^ (p - 1)).coeff (i - 1) x.snd +
            ((i - 1 : ℕ) : K) • (T ^ (p - 1)).coeff (i - 1) x.snd =
            (i : K) • (T ^ (p - 1)).coeff (i - 1) x.snd := by
          conv_lhs => lhs; rw [← one_smul K ((T ^ (p - 1)).coeff (i - 1) x.snd)]
          rw [← add_smul]
          congr 1
          have hcast : (1 : K) + ((i - 1 : ℕ) : K) = (i : K) := by
            have := congrArg (Nat.cast : ℕ → K) (Nat.add_sub_cancel' hi1)
            simpa using this
          exact hcast
        rw [← add_assoc, hcomb, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hi0,
          one_smul, one_smul]
      have hsndSum : ∀ s : Finset ℕ, ∀ f : ℕ → DualLie M,
          (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
      change ((LieAlgebra.ad K M (x.fst + y.fst)) ^ (p - 1)) (x.snd + y.snd) =
        ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd +
          ((LieAlgebra.ad K M y.fst) ^ (p - 1)) y.snd +
          (∑ i ∈ Finset.Ico 1 p, jacobsonS K p (DualLie M) i x y).snd
      rw [hsndSum, Finset.sum_congr rfl hjac, Finset.sum_add_distrib]
      have hTdeg : T.natDegree ≤ 1 := by
        have h1 : (Polynomial.C (LieAlgebra.ad K M x.fst) * Polynomial.X).natDegree ≤ 1 := by
          calc (Polynomial.C (LieAlgebra.ad K M x.fst) * Polynomial.X).natDegree
              ≤ (Polynomial.C (LieAlgebra.ad K M x.fst)).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by simp [Polynomial.natDegree_X_le]
            _ = 1 := rfl
        have h2 : (Polynomial.C (LieAlgebra.ad K M y.fst)).natDegree ≤ 1 := by simp
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)
      have hsum1 :
          ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd +
            ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff (i - 1) x.snd =
          ∑ k ∈ Finset.range p, (T ^ (p - 1)).coeff k x.snd := by
        have hIco : ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff (i - 1) x.snd =
            ∑ k ∈ Finset.range (p - 1), (T ^ (p - 1)).coeff k x.snd := by
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi
            have := Finset.mem_Ico.mp hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_Ico.mp hi₁).1
            have h2 := (Finset.mem_Ico.mp hi₂).1
            omega
          · intro k hk
            have hkp := Finset.mem_range.mp hk
            refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have htop : (T ^ (p - 1)).coeff (p - 1) x.snd =
            ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd := by
          have hlead : ∀ n : ℕ, (T ^ n).coeff n = (LieAlgebra.ad K M x.fst) ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              have hdeg : (T ^ n).natDegree ≤ n := by
                calc (T ^ n).natDegree ≤ n * T.natDegree := Polynomial.natDegree_pow_le
                  _ ≤ n * 1 := Nat.mul_le_mul_left n hTdeg
                  _ = n := mul_one n
              rw [pow_succ', add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ihn,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero, pow_succ']
          rw [hlead]
        rw [hIco, add_comm, ← htop]
        rw [← Finset.sum_range_succ (fun k => (T ^ (p - 1)).coeff k x.snd) (p - 1),
          Nat.sub_add_cancel hp.pos]
      have hsum2 :
          ((LieAlgebra.ad K M y.fst) ^ (p - 1)) y.snd +
            ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff i y.snd =
          ∑ k ∈ Finset.range p, (T ^ (p - 1)).coeff k y.snd := by
        have hbot : (T ^ (p - 1)).coeff 0 y.snd = ((LieAlgebra.ad K M y.fst) ^ (p - 1)) y.snd := by
          have hconst : ∀ n : ℕ, (T ^ n).coeff 0 = (LieAlgebra.ad K M y.fst) ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ', add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_mul_zero, mul_zero, zero_add, Polynomial.coeff_C_mul, ihn,
                pow_succ']
          rw [hconst]
        rw [← hbot]
        have hIco : ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff i y.snd =
            ∑ k ∈ Finset.range (p - 1), (T ^ (p - 1)).coeff (k + 1) y.snd := by
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi
            have := Finset.mem_Ico.mp hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_Ico.mp hi₁).1
            have h2 := (Finset.mem_Ico.mp hi₂).1
            omega
          · intro k hk
            have hkp := Finset.mem_range.mp hk
            refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi
            have h1 := (Finset.mem_Ico.mp hi).1
            rw [Nat.sub_add_cancel h1]
        rw [hIco, add_comm, ← Finset.sum_range_succ' (fun k => (T ^ (p - 1)).coeff k y.snd) (p - 1),
          Nat.sub_add_cancel hp.pos]
      have hdegT : (T ^ (p - 1)).natDegree < p := by
        calc (T ^ (p - 1)).natDegree ≤ (p - 1) * T.natDegree := Polynomial.natDegree_pow_le
          _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left (p - 1) hTdeg
          _ = p - 1 := mul_one _
          _ < p := Nat.sub_lt hp.pos Nat.one_pos
      have htot := sumCoeff_eq_sum_range (T ^ (p - 1)) p hdegT
      rw [sumCoeff_C_mul_X_add_C_pow] at htot
      have hadadd : LieAlgebra.ad K M x.fst + LieAlgebra.ad K M y.fst =
          LieAlgebra.ad K M (x.fst + y.fst) := (map_add (LieAlgebra.ad K M) x.fst y.fst).symm
      rw [hadadd] at htot
      calc ((LieAlgebra.ad K M (x.fst + y.fst)) ^ (p - 1)) (x.snd + y.snd)
          = (∑ k ∈ Finset.range p, (T ^ (p - 1)).coeff k) (x.snd + y.snd) := by rw [← htot]
        _ = (∑ k ∈ Finset.range p, (T ^ (p - 1)).coeff k x.snd) +
            (∑ k ∈ Finset.range p, (T ^ (p - 1)).coeff k y.snd) := by
            simp only [map_add, LinearMap.sum_apply]
        _ = (((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd +
              ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff (i - 1) x.snd) +
            (((LieAlgebra.ad K M y.fst) ^ (p - 1)) y.snd +
              ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff i y.snd) := by rw [hsum1, hsum2]
        _ = ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd +
              ((LieAlgebra.ad K M y.fst) ^ (p - 1)) y.snd +
            ((∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff (i - 1) x.snd) +
              ∑ i ∈ Finset.Ico 1 p, (T ^ (p - 1)).coeff i y.snd) := by abel

@[simp] private lemma dual_pMap_fst {K M : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [LieRing M] [LieAlgebra K M] [RestrictedLieAlgebra K p M] (x : DualLie M) :
    (RestrictedLieAlgebra.pMap K p x).fst = RestrictedLieAlgebra.pMap K p x.fst := by
  unfold instDualRestricted
  rfl

@[simp] private lemma dual_pMap_snd {K M : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [LieRing M] [LieAlgebra K M] [RestrictedLieAlgebra K p M] (x : DualLie M) :
    (RestrictedLieAlgebra.pMap K p x).snd = ((LieAlgebra.ad K M x.fst) ^ (p - 1)) x.snd := by
  unfold instDualRestricted
  rfl

end DualLie

section Pullback

private lemma hom_map_ad_pow {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    (π : RestrictedLieHom K p L₁ L₂) (a b : L₁) (n : ℕ) :
    π (((LieAlgebra.ad K L₁ a) ^ n) b) = ((LieAlgebra.ad K L₂ (π a)) ^ n) (π b) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, rhom_lie, ihn,
      pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]

/-- Pullback restricted central extension `E = {(u, v) : Lhat × Lhat | π v = D (π u)}`. -/
private structure Pullback {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) where
  val : DualLie Lhat
  prop : π val.snd = D (π val.fst)

private lemma Pullback.ext {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    {π : RestrictedLieHom K p Lhat L} {D : LieDerivation K L}
    {x y : Pullback p π D} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Add (Pullback p π D) :=
  ⟨fun x y => ⟨x.val + y.val, by simp [x.prop, y.prop]⟩⟩

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Zero (Pullback p π D) :=
  ⟨⟨0, by simp⟩⟩

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Neg (Pullback p π D) :=
  ⟨fun x => ⟨-x.val, by simp [x.prop]⟩⟩

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Sub (Pullback p π D) :=
  ⟨fun x y => ⟨x.val - y.val, by simp [x.prop, y.prop]⟩⟩

@[simp] private lemma pb_add_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (x y : Pullback p π D) : (x + y).val = x.val + y.val := rfl

@[simp] private lemma pb_zero_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    (0 : Pullback p π D).val = 0 := rfl

@[simp] private lemma pb_neg_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (x : Pullback p π D) : (-x).val = -x.val := rfl

@[simp] private lemma pb_sub_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (x y : Pullback p π D) : (x - y).val = x.val - y.val := rfl

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    AddCommGroup (Pullback p π D) where
  add_assoc a b c := by apply Pullback.ext; exact add_assoc a.val b.val c.val
  zero_add a := by apply Pullback.ext; exact zero_add a.val
  add_zero a := by apply Pullback.ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Pullback.ext; exact neg_add_cancel a.val
  add_comm a b := by apply Pullback.ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by apply Pullback.ext; exact sub_eq_add_neg a.val b.val

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    SMul K (Pullback p π D) :=
  ⟨fun c x => ⟨c • x.val, by simp [x.prop]⟩⟩

@[simp] private lemma pb_smul_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (c : K) (x : Pullback p π D) : (c • x).val = c • x.val := rfl

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Module K (Pullback p π D) where
  one_smul a := by apply Pullback.ext; exact one_smul K a.val
  mul_smul c₁ c₂ a := by apply Pullback.ext; exact mul_smul c₁ c₂ a.val
  smul_zero c := by apply Pullback.ext; exact smul_zero c
  smul_add c a b := by apply Pullback.ext; exact smul_add c a.val b.val
  add_smul c₁ c₂ a := by apply Pullback.ext; exact add_smul c₁ c₂ a.val
  zero_smul a := by apply Pullback.ext; exact zero_smul K a.val

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    Bracket (Pullback p π D) (Pullback p π D) :=
  ⟨fun x y => ⟨⁅x.val, y.val⁆, by
    simp only [dual_lie_snd, dual_lie_fst, rhom_add, rhom_lie, x.prop, y.prop, der_lie]
    rw [add_comm ⁅D (π x.val.fst), π y.val.fst⁆]⟩⟩

@[simp] private lemma pb_lie_val {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (x y : Pullback p π D) : ⁅x, y⁆.val = ⁅x.val, y.val⁆ := rfl

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    LieRing (Pullback p π D) where
  add_lie x y z := by apply Pullback.ext; exact add_lie x.val y.val z.val
  lie_add x y z := by apply Pullback.ext; exact lie_add x.val y.val z.val
  lie_self x := by apply Pullback.ext; exact lie_self x.val
  leibniz_lie x y z := by apply Pullback.ext; exact leibniz_lie x.val y.val z.val

private instance {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L) :
    LieAlgebra K (Pullback p π D) where
  lie_smul c x y := by apply Pullback.ext; exact lie_smul c x.val y.val

private lemma poly_coeff_map {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (T₁ T₀ : Module.End K M) (S₁ S₀ : Module.End K N)
    (h₁ : ∀ x, f (T₁ x) = S₁ (f x)) (h₀ : ∀ x, f (T₀ x) = S₀ (f x))
    (n k : ℕ) (x : M) :
    f (((Polynomial.C T₁ * Polynomial.X + Polynomial.C T₀) ^ n).coeff k x) =
      ((Polynomial.C S₁ * Polynomial.X + Polynomial.C S₀) ^ n).coeff k (f x) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Polynomial.coeff_one]
  | succ n ihn =>
    rw [pow_succ', pow_succ', add_mul, add_mul, mul_assoc, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, zero_add, Module.End.mul_apply]
      rw [h₀, ihn]
    | succ k =>
      simp only [Polynomial.coeff_X_mul, LinearMap.add_apply, map_add, Module.End.mul_apply]
      rw [h₁, h₀, ihn k, ihn (k + 1)]

private lemma pullback_ad_pow {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (x y : Pullback p π D) (n : ℕ) :
    (((LieAlgebra.ad K (Pullback p π D) x) ^ n) y).val =
      ((LieAlgebra.ad K (DualLie Lhat) x.val) ^ n) y.val := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, pb_lie_val, ihn,
      pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]

private def pullbackRestricted {K : Type*} (p : ℕ) [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) (D : LieDerivation K L)
    (hD : IsRestrictedDerivation K p L D) :
    RestrictedLieAlgebra K p (Pullback p π D) where
  pMap x := ⟨RestrictedLieAlgebra.pMap K p x.val, by
    rw [dual_pMap_fst, dual_pMap_snd, hom_map_ad_pow, x.prop, ← hD (π x.val.fst), rhom_pMap]⟩
  pMap_smul c x := by
    apply Pullback.ext
    exact RestrictedLieAlgebra.pMap_smul c x.val
  bracket_pMap x y := by
    apply Pullback.ext
    rw [pb_lie_val, RestrictedLieAlgebra.bracket_pMap (K := K) (p := p), pullback_ad_pow]
  pMap_add x y := by
    apply Pullback.ext
    change RestrictedLieAlgebra.pMap K p (x.val + y.val) =
      RestrictedLieAlgebra.pMap K p x.val +
        RestrictedLieAlgebra.pMap K p y.val +
        (∑ i ∈ Finset.Ico 1 p, jacobsonS K p (Pullback p π D) i x y).val
    rw [RestrictedLieAlgebra.pMap_add x.val y.val]
    congr 1
    let valLM : Pullback p π D →ₗ[K] DualLie Lhat :=
      { toFun := Pullback.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsum : (∑ i ∈ Finset.Ico 1 p, jacobsonS K p (Pullback p π D) i x y).val =
        ∑ i ∈ Finset.Ico 1 p, (jacobsonS K p (Pullback p π D) i x y).val := by
      change valLM (∑ i ∈ Finset.Ico 1 p, jacobsonS K p (Pullback p π D) i x y) = _
      exact map_sum valLM _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold jacobsonS
    rw [pb_smul_val]
    congr 1
    exact (poly_coeff_map valLM (LieAlgebra.ad K (Pullback p π D) x)
      (LieAlgebra.ad K (Pullback p π D) y) (LieAlgebra.ad K (DualLie Lhat) x.val)
      (LieAlgebra.ad K (DualLie Lhat) y.val) (fun _ => rfl) (fun _ => rfl) (p - 1) (i - 1) x).symm

end Pullback

theorem OMA.solution : type_of% @OMA.S_mo_283340.main := by
  intro K _ p _ _ L _ _ _ _ Lhat _ _ _ π hπ D hD
  let instPB := pullbackRestricted p π D hD
  letI := instPB
  have hpb_pMap_val : ∀ u : Pullback p π D,
      (RestrictedLieAlgebra.pMap K p u).val = RestrictedLieAlgebra.pMap K p u.val := fun _ => rfl
  let q : RestrictedLieHom K p (Pullback p π D) L :=
    { toFun := fun u => π u.val.fst
      map_add' := fun x y => by simp only [pb_add_val, dual_add_fst, rhom_add]
      map_smul' := fun c x => by simp only [pb_smul_val, dual_smul_fst, rhom_smul, RingHom.id_apply]
      map_lie' := fun {x y} => by simp only [pb_lie_val, dual_lie_fst, rhom_lie]
      map_pMap := fun x => by simp only [hpb_pMap_val, dual_pMap_fst, rhom_pMap] }
  have hq : IsRestrictedCentralExtension K p q := by
    constructor
    · intro y
      rcases hπ.1.1 y with ⟨u, hu⟩
      rcases hπ.1.1 (D y) with ⟨v, hv⟩
      refine ⟨⟨⟨u, v⟩, ?_⟩, hu⟩
      simp [hu, hv]
    · intro z hz e
      have hz1 : π z.val.fst = 0 := hz
      have hz2 : π z.val.snd = 0 := by
        calc π z.val.snd = D (π z.val.fst) := z.prop
          _ = D 0 := by rw [hz1]
          _ = 0 := der_zero D
      apply Pullback.ext
      apply DualLie.ext
      · exact hπ.1.2 z.val.fst hz1 e.val.fst
      · simp only [pb_lie_val, dual_lie_snd, hπ.1.2 z.val.fst hz1 e.val.snd,
          hπ.1.2 z.val.snd hz2 e.val.fst, add_zero, pb_zero_val, dual_zero_snd]
  rcases hπ.2 (Pullback p π D) q hq with ⟨φ, hφq, _⟩
  let fstHom : RestrictedLieHom K p Lhat Lhat :=
    { toFun := fun x => (φ x).val.fst
      map_add' := fun x y => by simp only [rhom_add, pb_add_val, dual_add_fst]
      map_smul' := fun c x => by simp only [rhom_smul, pb_smul_val, dual_smul_fst, RingHom.id_apply]
      map_lie' := fun {x y} => by simp only [rhom_lie, pb_lie_val, dual_lie_fst]
      map_pMap := fun x => by simp only [rhom_pMap, hpb_pMap_val, dual_pMap_fst] }
  let idHom : RestrictedLieHom K p Lhat Lhat :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl
      map_pMap := fun _ => rfl }
  have huniq : ∀ g : RestrictedLieHom K p Lhat Lhat, (∀ x, π (g x) = π x) → g = idHom := by
    intro g hg
    have hu := (hπ.2 Lhat π hπ.1)
    have h1 := hu.choose_spec.2 g hg
    have h2 := hu.choose_spec.2 idHom (fun _ => rfl)
    exact h1.trans h2.symm
  have hfst : ∀ x : Lhat, (φ x).val.fst = x := by
    have heq := huniq fstHom (fun x => hφq x)
    intro x
    exact congrArg (fun f => f x) heq
  let Dhat : LieDerivation K Lhat :=
    { toFun := fun x => (φ x).val.snd
      map_add' := fun x y => by simp only [rhom_add, pb_add_val, dual_add_snd]
      map_smul' := fun c x => by simp only [rhom_smul, pb_smul_val, dual_smul_snd, RingHom.id_apply]
      map_lie := fun x y => by
        have hl := congrArg (fun u => u.val.snd) (rhom_lie p φ x y)
        simp only [pb_lie_val, dual_lie_snd, hfst x, hfst y] at hl
        rw [hl, add_comm] }
  have hDhat : ∀ u : Lhat, Dhat u = (φ u).val.snd := fun _ => rfl
  refine ⟨Dhat, ?_, ?_⟩
  · intro x
    have hp' := congrArg (fun u => u.val.snd) (rhom_pMap p φ x)
    simp only [hpb_pMap_val, dual_pMap_snd, hfst x] at hp'
    exact hp'
  · intro x
    rw [hDhat]
    have hx := (φ x).prop
    simpa [hfst x] using hx
