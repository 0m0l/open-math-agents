import OMAStatements.S_mo_309428

open OMA.S_mo_309428
open scoped TensorProduct

namespace OMA.P_mo_309428

abbrev K : Type := RatFunc (ZMod 2)

def L : Type := RatFunc (ZMod 2)

noncomputable instance : Field L := inferInstanceAs (Field (RatFunc (ZMod 2)))

noncomputable def L.toK : L ≃+* K := RingEquiv.refl (RatFunc (ZMod 2))

instance : CharP K 2 := inferInstance

instance : CharP L 2 := inferInstanceAs (CharP (RatFunc (ZMod 2)) 2)

noncomputable def kToL : K →+* L := L.toK.symm.toRingHom.comp (frobenius K 2)

noncomputable instance : Algebra K L := kToL.toAlgebra

lemma algebraMap_K_L (x : K) : algebraMap K L x = L.toK.symm (x ^ 2) := rfl

lemma toK_algebraMap (x : K) : L.toK (algebraMap K L x) = x ^ 2 := rfl

noncomputable def sL : L := L.toK.symm RatFunc.X

lemma sL_ne_zero : sL ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : K) = 0 := by
    have := congrArg L.toK h
    simpa [sL] using this
  exact RatFunc.X_ne_zero h1

lemma sL_sq : sL ^ 2 = algebraMap K L RatFunc.X := by
  apply L.toK.injective
  simp [sL, toK_algebraMap]

lemma poly_zmod2_decomp (p : Polynomial (ZMod 2)) :
    ∃ p0 p1 : Polynomial (ZMod 2), p = p0 ^ 2 + Polynomial.X * p1 ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨p0, p1, hp⟩
    rcases hq with ⟨q0, q1, hq⟩
    refine ⟨p0 + q0, p1 + q1, ?_⟩
    rw [hp, hq, add_pow_char, add_pow_char]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine ⟨Polynomial.monomial m a, 0, ?_⟩
      have ha : a ^ 2 = a := by revert a; decide
      simp [Polynomial.monomial_pow, ha, two_mul, mul_comm]
    · refine ⟨0, Polynomial.monomial m a, ?_⟩
      have ha : a ^ 2 = a := by revert a; decide
      simp [Polynomial.monomial_pow, ha, Polynomial.X_mul_monomial, two_mul, add_comm]
      rw [show m + m + 1 = 1 + m * 2 by omega]

lemma L_decomp (x : L) : ∃ a b : K, x = algebraMap K L a + algebraMap K L b * sL := by
  have hx : L.toK x = algebraMap (Polynomial (ZMod 2)) K (L.toK x).num /
      algebraMap (Polynomial (ZMod 2)) K (L.toK x).denom :=
    (RatFunc.num_div_denom (L.toK x)).symm
  have hd : algebraMap (Polynomial (ZMod 2)) K (L.toK x).denom ≠ 0 :=
    (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (L.toK x)))
  obtain ⟨p0, p1, hp⟩ := poly_zmod2_decomp ((L.toK x).num * (L.toK x).denom)
  refine ⟨algebraMap (Polynomial (ZMod 2)) K p0 / algebraMap (Polynomial (ZMod 2)) K (L.toK x).denom,
    algebraMap (Polynomial (ZMod 2)) K p1 / algebraMap (Polynomial (ZMod 2)) K (L.toK x).denom, ?_⟩
  apply L.toK.injective
  rw [map_add, map_mul, toK_algebraMap, toK_algebraMap]
  nth_rw 1 [hx]
  have hs : L.toK sL = algebraMap (Polynomial (ZMod 2)) K Polynomial.X := by
    simp [sL, RatFunc.algebraMap_X]
  rw [hs]
  have hpK : algebraMap (Polynomial (ZMod 2)) K (L.toK x).num *
      algebraMap (Polynomial (ZMod 2)) K (L.toK x).denom =
      (algebraMap (Polynomial (ZMod 2)) K p0) ^ 2 +
      algebraMap (Polynomial (ZMod 2)) K Polynomial.X *
      (algebraMap (Polynomial (ZMod 2)) K p1) ^ 2 := by
    rw [← map_mul, hp, map_add, map_mul, map_pow, map_pow]
  field_simp [hd]
  rw [hpK]
  ring

lemma L_indep (a b : K) (h : algebraMap K L a + algebraMap K L b * sL = 0) :
    a = 0 ∧ b = 0 := by
  have hK : a ^ 2 + b ^ 2 * RatFunc.X = 0 := by
    have := congrArg L.toK h
    simpa [toK_algebraMap, sL] using this
  have hb : b = 0 := by
    by_contra hb
    have hX : RatFunc.X = (a / b) ^ 2 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have h1 : b ^ 2 * RatFunc.X = a ^ 2 := by
        have h2 := CharTwo.add_eq_zero.mp hK
        exact h2.symm
      rw [div_pow]
      field_simp [hb2]
      exact (mul_comm _ _).trans h1
    set r : K := a / b
    have hr : algebraMap (Polynomial (ZMod 2)) K r.num /
        algebraMap (Polynomial (ZMod 2)) K r.denom = r := RatFunc.num_div_denom r
    have hd : algebraMap (Polynomial (ZMod 2)) K r.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
    have hpolyK : algebraMap (Polynomial (ZMod 2)) K (Polynomial.X * r.denom ^ 2) =
        algebraMap (Polynomial (ZMod 2)) K (r.num ^ 2) := by
      rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, hX]
      nth_rw 1 [← hr]
      rw [div_pow]
      field_simp [hd]
    have hpoly : Polynomial.X * r.denom ^ 2 = r.num ^ 2 :=
      (IsFractionRing.injective (Polynomial (ZMod 2)) K) hpolyK
    have hd0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hX0 : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
    have hn0 : r.num ≠ 0 := by
      intro hn
      rw [hn, zero_pow (by decide : 2 ≠ 0)] at hpoly
      exact mul_ne_zero hX0 (pow_ne_zero 2 hd0) hpoly
    have hdeg := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul hX0 (pow_ne_zero 2 hd0), Polynomial.natDegree_X,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
    omega
  subst hb
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hK
  exact ⟨eq_zero_of_pow_eq_zero hK, rfl⟩

noncomputable def LBasis : Module.Basis (Fin 2) K L :=
  Module.Basis.mk
    (v := ![1, sL])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : algebraMap K L (g 0) + algebraMap K L (g 1) * sL = 0 := by
        simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
      have ⟨h1, h2⟩ := L_indep (g 0) (g 1) h0
      fin_cases i
      · exact h1
      · exact h2)
    (by
      intro x _
      obtain ⟨a, b, rfl⟩ := L_decomp x
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a, b], ?_⟩
      simp [Fin.sum_univ_two, Algebra.smul_def])

lemma LBasis_zero : LBasis 0 = 1 := by simp [LBasis]
lemma LBasis_one : LBasis 1 = sL := by simp [LBasis]

lemma LBasis_repr_apply (a b : K) :
    LBasis.repr (algebraMap K L a + algebraMap K L b * sL) 0 = a ∧
    LBasis.repr (algebraMap K L a + algebraMap K L b * sL) 1 = b := by
  have h : algebraMap K L a + algebraMap K L b * sL = a • LBasis 0 + b • LBasis 1 := by
    simp [LBasis_zero, LBasis_one, Algebra.smul_def]
  rw [h, map_add, map_smul, map_smul, LBasis.repr_self, LBasis.repr_self]
  simp

instance : FiniteDimensional K L := Module.Finite.of_basis LBasis

lemma ideal_sq_eq_bot_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R]
    (I : Ideal R) (hTwo : ∀ x ∈ I, ∀ r : R, x * r ∈ I)
    (hSq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) : I = ⊥ := by
  obtain ⟨J, hIJ⟩ := ComplementedLattice.exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  rw [Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  rw [eq_bot_iff]
  intro x hx
  have hxb : x = x * b := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (a + b) := by rw [hab]
      _ = x * a + x * b := mul_add x a b
      _ = 0 + x * b := by rw [hSq x hx a ha]
      _ = x * b := zero_add _
  have hmemI : x * b ∈ I := hTwo x hx b
  have hmemJ : x * b ∈ J := J.smul_mem x hb
  have hmemInf : x * b ∈ I ⊓ J := ⟨hmemI, hmemJ⟩
  rw [hIJ.inf_eq_bot] at hmemInf
  rw [hxb]
  exact hmemInf

lemma central_nilpotent_eq_zero {R : Type*} [Ring R] [IsSemisimpleRing R]
    (u : R) (hc : ∀ r : R, r * u = u * r) (hsq : u * u = 0) : u = 0 := by
  let I : Ideal R := Ideal.span {u}
  have hmem : ∀ x ∈ I, ∃ r : R, x = r * u := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]; exact ⟨1, (one_mul u).symm⟩
    · exact ⟨0, (zero_mul u).symm⟩
    · rintro _ _ _ _ ⟨r1, rfl⟩ ⟨r2, rfl⟩; exact ⟨r1 + r2, (add_mul r1 r2 u).symm⟩
    · rintro c _ _ ⟨r, rfl⟩; exact ⟨c * r, by simp [smul_eq_mul, mul_assoc]⟩
  have hTwo : ∀ x ∈ I, ∀ t : R, x * t ∈ I := by
    intro x hx t
    obtain ⟨r, rfl⟩ := hmem x hx
    rw [mul_assoc, ← hc t, ← mul_assoc]
    exact Ideal.mul_mem_left I (r * t) (Ideal.subset_span rfl)
  have hSq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
    intro x hx y hy
    obtain ⟨r, rfl⟩ := hmem x hx
    obtain ⟨t, rfl⟩ := hmem y hy
    calc (r * u) * (t * u) = r * (u * t) * u := by simp [mul_assoc]
      _ = r * (t * u) * u := by rw [hc t]
      _ = r * t * (u * u) := by simp [mul_assoc]
      _ = 0 := by rw [hsq, mul_zero]
  have hbot : I = ⊥ := ideal_sq_eq_bot_of_isSemisimpleRing I hTwo hSq
  have hu : u ∈ I := Ideal.subset_span rfl
  rw [hbot] at hu
  exact hu

lemma twoSided_ideal_central_idempotent {R : Type*} [Ring R] [IsSemisimpleRing R]
    (I : Ideal R) (hTwo : ∀ x ∈ I, ∀ r : R, x * r ∈ I) :
    ∃ z ∈ I, (∀ r : R, r * z = z * r) ∧ z * z = z ∧ ∀ x ∈ I, x = x * z := by
  obtain ⟨J, hIJ⟩ := ComplementedLattice.exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  rw [Submodule.mem_sup] at h1
  obtain ⟨z, hz, w, hw, hzw⟩ := h1
  have hIw : ∀ x ∈ I, x * w = 0 := by
    intro x hx
    have hmemI : x * w ∈ I := hTwo x hx w
    have hmemJ : x * w ∈ J := J.smul_mem x hw
    have hmemInf : x * w ∈ I ⊓ J := ⟨hmemI, hmemJ⟩
    rw [hIJ.inf_eq_bot] at hmemInf
    exact hmemInf
  have hIz : ∀ x ∈ I, x = x * z := by
    intro x hx
    calc x = x * 1 := (mul_one x).symm
      _ = x * (z + w) := by rw [hzw]
      _ = x * z + x * w := mul_add x z w
      _ = x * z + 0 := by rw [hIw x hx]
      _ = x * z := add_zero _
  have hzz : z * z = z := (hIz z hz).symm
  let U : Ideal R := Ideal.span {y : R | ∃ r : R, y = w * r * z}
  have hUTwo : ∀ x ∈ U, ∀ t : R, x * t ∈ U := by
    intro x hx t
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, rfl⟩
      have hzt : z * t = z * t * z := hIz (z * t) (hTwo z hz t)
      have heq : (w * r * z) * t = w * (r * z * t) * z := by
        calc (w * r * z) * t = w * r * (z * t) := by simp [mul_assoc]
          _ = w * r * (z * t * z) := by rw [← hzt]
          _ = w * (r * z * t) * z := by simp [mul_assoc]
      rw [heq]
      exact Ideal.subset_span ⟨r * z * t, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact U.add_mem ha hb
    · intro c a _ ha
      simpa [smul_eq_mul, mul_assoc] using U.mul_mem_left c ha
  have hUSq : ∀ x ∈ U, ∀ y ∈ U, x * y = 0 := by
    intro x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r1, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨r2, rfl⟩
        have hzw0 : z * w = 0 := hIw z hz
        calc (w * r1 * z) * (w * r2 * z) = w * r1 * (z * w) * r2 * z := by simp [mul_assoc]
          _ = 0 := by rw [hzw0]; simp
      · simp
      · intro a b _ _ ha hb
        rw [mul_add, ha, hb, add_zero]
      · intro c a _ ha
        have hzcw : (z * c) * w = 0 := hIw (z * c) (hTwo z hz c)
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ‹a ∈ U›
        · rintro _ ⟨r2, rfl⟩
          calc (w * r1 * z) * (c • (w * r2 * z))
              = w * r1 * ((z * c) * w) * r2 * z := by simp [smul_eq_mul, mul_assoc]
            _ = 0 := by rw [hzcw]; simp
        · simp
        · intro u v _ _ hu hv
          rw [smul_add, mul_add, hu, hv, add_zero]
        · intro d u _ hu
          have hzdw : (z * (c * d)) * w = 0 := hIw (z * (c * d)) (hTwo z hz (c * d))
          rw [smul_smul]
          clear hu ha
          -- handle general c * d directly via induction on y instead
          exact by
            have h1 : ∀ v ∈ U, ∀ s : R, (w * r1 * z) * (s * v) = 0 := by
              intro v hv
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
              · rintro _ ⟨r3, rfl⟩ s
                have hzs : (z * s) * w = 0 := hIw (z * s) (hTwo z hz s)
                calc (w * r1 * z) * (s * (w * r3 * z))
                    = w * r1 * ((z * s) * w) * r3 * z := by simp [mul_assoc]
                  _ = 0 := by rw [hzs]; simp
              · intro s; simp
              · intro p q _ _ hp hq s
                rw [mul_add, mul_add, hp s, hq s, add_zero]
              · intro e p _ hp s
                simpa [smul_eq_mul, mul_assoc] using hp (s * e)
            simpa [smul_eq_mul] using h1 u ‹u ∈ U› (c * d)
    · simp
    · intro a b _ _ ha hb
      rw [add_mul, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_eq_mul, mul_assoc, ha, mul_zero]
  have hUbot : U = ⊥ := ideal_sq_eq_bot_of_isSemisimpleRing U hUTwo hUSq
  have hwrz : ∀ r : R, w * r * z = 0 := by
    intro r
    have hmem : w * r * z ∈ U := Ideal.subset_span ⟨r, rfl⟩
    rw [hUbot] at hmem
    exact hmem
  refine ⟨z, hz, ?_, hzz, hIz⟩
  intro r
  have h1 : r * z = z * r * z := by
    calc r * z = (z + w) * r * z := by rw [hzw, one_mul]
      _ = z * r * z + w * r * z := by rw [add_mul, add_mul]
      _ = z * r * z + 0 := by rw [hwrz r]
      _ = z * r * z := add_zero _
  have h2 : z * r = z * r * z := hIz (z * r) (hTwo z hz r)
  rw [h1, ← h2]

noncomputable def coord1Map (T : Type*) [AddCommGroup T] [Module K T] :
    L ⊗[K] T →ₗ[K] T :=
  TensorProduct.lift
    { toFun := fun ℓ => (LBasis.repr ℓ 1) • LinearMap.id
      map_add' := fun x y => by ext t; simp [add_smul]
      map_smul' := fun c x => by ext t; simp [mul_smul] }

lemma coord1Map_tmul {T : Type*} [AddCommGroup T] [Module K T] (ℓ : L) (t : T) :
    coord1Map T (ℓ ⊗ₜ[K] t) = (LBasis.repr ℓ 1) • t := rfl

noncomputable def coord0Map (T : Type*) [AddCommGroup T] [Module K T] :
    L ⊗[K] T →ₗ[K] T :=
  TensorProduct.lift
    { toFun := fun ℓ => (LBasis.repr ℓ 0) • LinearMap.id
      map_add' := fun x y => by ext t; simp [add_smul]
      map_smul' := fun c x => by ext t; simp [mul_smul] }

lemma coord0Map_tmul {T : Type*} [AddCommGroup T] [Module K T] (ℓ : L) (t : T) :
    coord0Map T (ℓ ⊗ₜ[K] t) = (LBasis.repr ℓ 0) • t := rfl

lemma tensor_L_decomp {T : Type*} [AddCommGroup T] [Module K T] (z : L ⊗[K] T) :
    z = (1 : L) ⊗ₜ[K] coord0Map T z + sL ⊗ₜ[K] coord1Map T z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul ℓ t =>
    obtain ⟨a, b, rfl⟩ := L_decomp ℓ
    have ⟨h0, h1⟩ := LBasis_repr_apply a b
    rw [coord0Map_tmul, coord1Map_tmul, h0, h1]
    rw [TensorProduct.add_tmul]
    congr 1
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    nth_rw 1 [hx, hy]
    abel

lemma central_elem_in_K {T : Type*} [Ring T] [Algebra K T] [IsSemisimpleRing (L ⊗[K] T)]
    {B : Type*} [Ring B] [Algebra L B] [Algebra K B] [IsScalarTower K L B]
    (f : T →ₐ[K] B) (hf : Function.Injective f)
    (x : L) (e : T) (he : e ≠ 0) (he_idem : e * e = e)
    (he_cent : ∀ t : T, t * e = e * t)
    (hx_in : ∃ y : T, f y = x • f e) : ∃ c : K, x = algebraMap K L c := by
  obtain ⟨y, hy⟩ := hx_in
  have hy_cent : ∀ t : T, t * y = y * t := by
    intro t
    apply hf
    rw [map_mul, map_mul, hy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← map_mul, he_cent t, map_mul]
  have hy_sq : y * y = (L.toK x) • e := by
    apply hf
    rw [map_mul, hy, smul_mul_smul_comm, ← map_mul, he_idem, map_smul,
      algebra_compatible_smul L (L.toK x) (f e)]
    congr 1
    apply L.toK.injective
    simp [toK_algebraMap, sq]
  let u : L ⊗[K] T := 1 ⊗ₜ[K] y + x ⊗ₜ[K] e
  have hu_cent : ∀ r : L ⊗[K] T, r * u = u * r := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul ℓ t =>
      simp only [u, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_comm ℓ x, hy_cent t, he_cent t]
    | add r1 r2 h1 h2 =>
      rw [add_mul, mul_add u, h1, h2]
  have hu_sq : u * u = 0 := by
    have h1 : (1 ⊗ₜ[K] y : L ⊗[K] T) * (x ⊗ₜ[K] e) = (x ⊗ₜ[K] e) * (1 ⊗ₜ[K] y) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul, hy_cent e]
    have h2 : u * u = (1 ⊗ₜ[K] y) * (1 ⊗ₜ[K] y) + (x ⊗ₜ[K] e) * (x ⊗ₜ[K] e) := by
      have hchar : ∀ a : L ⊗[K] T, a + a = 0 := fun a => by
        have : (2 : ℕ) • a = 0 := by
          have : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc (2 : ℕ) • a = ((2 : ℕ) : K) • a := by rw [Nat.cast_smul_eq_nsmul]
            _ = (0 : K) • a := by rw [Nat.cast_ofNat, this]
            _ = 0 := zero_smul K a
        rw [two_nsmul] at this
        exact this
      calc u * u = (1 ⊗ₜ[K] y) * (1 ⊗ₜ[K] y) +
            ((1 ⊗ₜ[K] y) * (x ⊗ₜ[K] e) + (x ⊗ₜ[K] e) * (1 ⊗ₜ[K] y)) +
            (x ⊗ₜ[K] e) * (x ⊗ₜ[K] e) := by
            simp only [u, add_mul, mul_add, add_assoc]; abel
        _ = (1 ⊗ₜ[K] y) * (1 ⊗ₜ[K] y) + 0 + (x ⊗ₜ[K] e) * (x ⊗ₜ[K] e) := by
            rw [h1, hchar]
        _ = (1 ⊗ₜ[K] y) * (1 ⊗ₜ[K] y) + (x ⊗ₜ[K] e) * (x ⊗ₜ[K] e) := by rw [add_zero]
    rw [h2]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hy_sq, he_idem]
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hxsq : algebraMap K L (L.toK x) = x * x := by
      apply L.toK.injective
      simp [toK_algebraMap, sq]
    rw [hxsq, ← TensorProduct.add_tmul]
    have : x * x + x * x = 0 := CharTwo.add_self_eq_zero (x * x)
    rw [this, TensorProduct.zero_tmul]
  have hu0 : u = 0 := central_nilpotent_eq_zero u hu_cent hu_sq
  obtain ⟨a, b, rfl⟩ := L_decomp x
  have hcoord := congrArg (coord1Map T) hu0
  have h10 : LBasis.repr (1 : L) 1 = 0 := by
    have := (LBasis_repr_apply 1 0).2
    simpa using this
  have h1x : LBasis.repr (algebraMap K L a + algebraMap K L b * sL) 1 = b :=
    (LBasis_repr_apply a b).2
  simp only [u] at hcoord
  rw [map_add, map_zero, coord1Map_tmul, coord1Map_tmul, h10, h1x, zero_smul, zero_add] at hcoord
  have hb : b = 0 := by
    by_contra hb
    have : e = 0 := by
      calc e = (b⁻¹ * b) • e := by rw [inv_mul_cancel₀ hb, one_smul]
        _ = b⁻¹ • (b • e) := by rw [mul_smul]
        _ = b⁻¹ • 0 := by rw [hcoord]
        _ = 0 := smul_zero _
    exact he this
  subst hb
  exact ⟨a, by simp⟩

abbrev Mat3L : Type := Matrix (Fin 3) (Fin 3) L

instance : FiniteDimensional K Mat3L := inferInstance

instance : IsSemisimpleRing Mat3L := inferInstance

-- S2: M_3(K) embedded in M_3(L)
noncomputable def S2 : Subalgebra K Mat3L where
  carrier := {M : Mat3L | ∀ i j, ∃ c : K, M i j = algebraMap K L c}
  mul_mem' := by
    intro M N hM hN i j
    choose cM hcM using hM
    choose cN hcN using hN
    refine ⟨∑ r : Fin 3, cM i r * cN r j, ?_⟩
    simp [Matrix.mul_apply, map_sum, map_mul, hcM, hcN]
  one_mem' := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, by simp [Matrix.one_apply, hij]⟩
    · exact ⟨0, by simp [Matrix.one_apply, hij]⟩
  add_mem' := by
    intro M N hM hN i j
    obtain ⟨a, ha⟩ := hM i j
    obtain ⟨b, hb⟩ := hN i j
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  algebraMap_mem' := fun c i j => by
    by_cases hij : i = j
    · exact ⟨c, by simp [Matrix.algebraMap_eq_diagonal, hij]⟩
    · exact ⟨0, by simp [Matrix.algebraMap_eq_diagonal, hij]⟩

noncomputable def S2Equiv : Matrix (Fin 3) (Fin 3) K ≃ₐ[K] S2 :=
  AlgEquiv.ofBijective
    { toFun := fun M => ⟨M.map (algebraMap K L), fun i j => ⟨M i j, rfl⟩⟩
      map_one' := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      map_mul' := by
        intro M N
        ext i j
        simp [Matrix.mul_apply, map_sum, map_mul]
      map_zero' := by ext i j; simp
      map_add' := fun M N => by ext i j; simp
      commutes' := fun c => by
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.algebraMap_eq_diagonal, hij] }
    ⟨by
      intro M N h
      ext i j
      have h1 : algebraMap K L (M i j) = algebraMap K L (N i j) := by
        have := congrArg (fun X : S2 => X.1 i j) h
        simpa using this
      exact (algebraMap K L).injective h1,
     by
      rintro ⟨M, hM⟩
      have hM' := hM
      choose c hc using hM'
      refine ⟨Matrix.of c, ?_⟩
      ext i j
      exact (hc i j).symm⟩

lemma S2_finrank : Module.finrank K S2 = 9 := by
  rw [← S2Equiv.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix]

lemma S2_separable : IsSeparableAlgebra K S2 := by
  intro E _ _
  have e1 : E ⊗[K] Matrix (Fin 3) (Fin 3) K ≃ₐ[K] E ⊗[K] S2 :=
    Algebra.TensorProduct.congr AlgEquiv.refl S2Equiv
  have e2 : Matrix (Fin 3) (Fin 3) E ≃ₐ[K] E ⊗[K] Matrix (Fin 3) (Fin 3) K :=
    matrixEquivTensor (Fin 3) K E
  exact (e2.trans e1).toRingEquiv.isSemisimpleRing

lemma S2_maximal : IsMaximalSeparable S2 := by
  refine ⟨S2_separable, ?_⟩
  intro T hS2T hTsep
  apply le_antisymm _ hS2T
  intro M hMT i j
  have : IsSemisimpleRing (L ⊗[K] T) := hTsep L
  have hsingle : ∀ a b : Fin 3, Matrix.single a b (1 : L) ∈ T := by
    intro a b
    apply hS2T
    intro r c
    by_cases h : a = r ∧ b = c
    · exact ⟨1, by simp [Matrix.single, h.1, h.2]⟩
    · exact ⟨0, by simp [Matrix.single, h]⟩
  let y : T := ∑ r : Fin 3,
    (⟨Matrix.single r i 1, hsingle r i⟩ : T) * ⟨M, hMT⟩ * ⟨Matrix.single j r 1, hsingle j r⟩
  have hy : T.val y = (M i j) • T.val (1 : T) := by
    ext a b
    simp only [y, map_sum, map_mul, Subalgebra.coe_val, OneMemClass.coe_one,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.single]
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three]
  exact central_elem_in_K T.val Subtype.val_injective (M i j) 1 one_ne_zero (one_mul 1)
    (fun t => by simp) ⟨y, hy⟩

-- Basis matrices for S1 = D x K inside M_3(L)
noncomputable def e1 : Mat3L := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
noncomputable def e2 : Mat3L := Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
noncomputable def Im : Mat3L := Matrix.of ![![0, 1, 0], ![1, 1, 0], ![0, 0, 0]]
noncomputable def Jm : Mat3L := Matrix.of ![![sL, 0, 0], ![sL, sL, 0], ![0, 0, 0]]
noncomputable def IJm : Mat3L := Matrix.of ![![sL, sL, 0], ![0, sL, 0], ![0, 0, 0]]

lemma e1_add_e2 : e1 + e2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]

lemma e1_mul_e1 : e1 * e1 = e1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_mul_e2 : e2 * e2 = e2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_three]

lemma e1_mul_e2 : e1 * e2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_mul_e1 : e2 * e1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2, Matrix.mul_apply, Fin.sum_univ_three]

lemma e1_mul_Im : e1 * Im = Im := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Im, Matrix.mul_apply, Fin.sum_univ_three]

lemma Im_mul_e1 : Im * e1 = Im := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Im, Matrix.mul_apply, Fin.sum_univ_three]

lemma e1_mul_Jm : e1 * Jm = Jm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Jm, Matrix.mul_apply, Fin.sum_univ_three]

lemma Jm_mul_e1 : Jm * e1 = Jm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Jm, Matrix.mul_apply, Fin.sum_univ_three]

lemma e1_mul_IJm : e1 * IJm = IJm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, IJm, Matrix.mul_apply, Fin.sum_univ_three]

lemma IJm_mul_e1 : IJm * e1 = IJm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, IJm, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_mul_Im : e2 * Im = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Im, Matrix.mul_apply, Fin.sum_univ_three]

lemma Im_mul_e2 : Im * e2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Im, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_mul_Jm : e2 * Jm = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Jm, Matrix.mul_apply, Fin.sum_univ_three]

lemma Jm_mul_e2 : Jm * e2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Jm, Matrix.mul_apply, Fin.sum_univ_three]

lemma e2_mul_IJm : e2 * IJm = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, IJm, Matrix.mul_apply, Fin.sum_univ_three]

lemma IJm_mul_e2 : IJm * e2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2, IJm, Matrix.mul_apply, Fin.sum_univ_three]

lemma Im_mul_Im : Im * Im = Im + e1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Im, e1, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero]

lemma Im_mul_Jm : Im * Jm = IJm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Im, Jm, IJm, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero]

lemma Jm_mul_Im : Jm * Im = IJm + Jm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Im, Jm, IJm, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero]

lemma Jm_mul_Jm : Jm * Jm = (RatFunc.X : K) • e1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Jm, e1, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero,
      Algebra.smul_def, ← sq, sL_sq]

lemma Im_mul_IJm : Im * IJm = IJm + Jm := by
  rw [← Im_mul_Jm, ← mul_assoc, Im_mul_Im, add_mul, Im_mul_Jm, e1_mul_Jm]

lemma IJm_mul_Im : IJm * Im = Jm := by
  rw [← Im_mul_Jm, mul_assoc, Jm_mul_Im, mul_add, Im_mul_IJm, Im_mul_Jm]
  ext i j
  simp only [Matrix.add_apply]
  rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

lemma Jm_mul_IJm : Jm * IJm = (RatFunc.X : K) • (Im + e1) := by
  rw [← Im_mul_Jm, ← mul_assoc, Jm_mul_Im, add_mul, ← Im_mul_Jm, mul_assoc, Jm_mul_Jm]
  rw [Algebra.mul_smul_comm, Im_mul_e1, ← smul_add]

lemma IJm_mul_Jm : IJm * Jm = (RatFunc.X : K) • Im := by
  rw [← Im_mul_Jm, mul_assoc, Jm_mul_Jm, Algebra.mul_smul_comm, Im_mul_e1]

lemma IJm_mul_IJm : IJm * IJm = (RatFunc.X : K) • e1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [IJm, e1, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero,
      Algebra.smul_def, ← sq, sL_sq]

-- Explicit quaternion algebra D(E) over any field extension E / K
structure DAlg (E : Type) [Field E] [Algebra K E] where
  a : E
  b : E
  c : E
  d : E

namespace DAlg

variable {E : Type} [Field E] [Algebra K E]

lemma ext {x y : DAlg E} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; congr

noncomputable def alpha (E : Type) [Field E] [Algebra K E] : E := algebraMap K E RatFunc.X

lemma alpha_ne_zero : alpha E ≠ 0 := by
  simp only [alpha, ne_eq, map_eq_zero]
  exact RatFunc.X_ne_zero

lemma two_eq_zero_E (x : E) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2E : (2 : E) = 0 := by
    have := congrArg (algebraMap K E) h2
    rw [map_ofNat, map_zero] at this
    exact this
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2E]
    _ = 0 := zero_mul x

instance : Zero (DAlg E) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (DAlg E) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (DAlg E) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg (DAlg E) := ⟨fun x => x⟩
instance : Sub (DAlg E) := ⟨fun x y => x + y⟩
instance : SMul E (DAlg E) := ⟨fun r x => ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩⟩

noncomputable instance : Mul (DAlg E) :=
  ⟨fun x y =>
    let t := alpha E
    ⟨x.a * y.a + x.b * y.b + t * (x.c * y.c + x.c * y.d + x.d * y.d),
     x.a * y.b + x.b * y.a + x.b * y.b + t * (x.c * y.d + x.d * y.c),
     x.a * y.c + x.b * y.d + x.c * y.a + x.c * y.b + x.d * y.b,
     x.a * y.d + x.b * y.c + x.b * y.d + x.c * y.b + x.d * y.a⟩⟩

@[simp] lemma zero_a : (0 : DAlg E).a = 0 := rfl
@[simp] lemma zero_b : (0 : DAlg E).b = 0 := rfl
@[simp] lemma zero_c : (0 : DAlg E).c = 0 := rfl
@[simp] lemma zero_d : (0 : DAlg E).d = 0 := rfl

@[simp] lemma one_a : (1 : DAlg E).a = 1 := rfl
@[simp] lemma one_b : (1 : DAlg E).b = 0 := rfl
@[simp] lemma one_c : (1 : DAlg E).c = 0 := rfl
@[simp] lemma one_d : (1 : DAlg E).d = 0 := rfl

@[simp] lemma add_a (x y : DAlg E) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : DAlg E) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : DAlg E) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_d (x y : DAlg E) : (x + y).d = x.d + y.d := rfl

@[simp] lemma neg_a (x : DAlg E) : (-x).a = x.a := rfl
@[simp] lemma neg_b (x : DAlg E) : (-x).b = x.b := rfl
@[simp] lemma neg_c (x : DAlg E) : (-x).c = x.c := rfl
@[simp] lemma neg_d (x : DAlg E) : (-x).d = x.d := rfl

@[simp] lemma smul_a (r : E) (x : DAlg E) : (r • x).a = r * x.a := rfl
@[simp] lemma smul_b (r : E) (x : DAlg E) : (r • x).b = r * x.b := rfl
@[simp] lemma smul_c (r : E) (x : DAlg E) : (r • x).c = r * x.c := rfl
@[simp] lemma smul_d (r : E) (x : DAlg E) : (r • x).d = r * x.d := rfl

@[simp] lemma mul_a (x y : DAlg E) :
    (x * y).a = x.a * y.a + x.b * y.b + alpha E * (x.c * y.c + x.c * y.d + x.d * y.d) := rfl
@[simp] lemma mul_b (x y : DAlg E) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b + alpha E * (x.c * y.d + x.d * y.c) := rfl
@[simp] lemma mul_c (x y : DAlg E) :
    (x * y).c = x.a * y.c + x.b * y.d + x.c * y.a + x.c * y.b + x.d * y.b := rfl
@[simp] lemma mul_d (x y : DAlg E) :
    (x * y).d = x.a * y.d + x.b * y.c + x.b * y.d + x.c * y.b + x.d * y.a := rfl

noncomputable instance : Ring (DAlg E) where
  add_assoc x y z := by apply DAlg.ext <;> simp [add_assoc]
  zero_add x := by apply DAlg.ext <;> simp
  add_zero x := by apply DAlg.ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by apply DAlg.ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel x := by apply DAlg.ext <;> simp [two_eq_zero_E]
  sub_eq_add_neg _ _ := rfl
  mul_assoc x y z := by
    have h2 : (2 : E) = 0 := by simpa [one_add_one_eq_two] using two_eq_zero_E (1 : E)
    apply DAlg.ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;>
      apply sub_eq_zero.mp <;> ring_nf <;> simp [h2]
  one_mul x := by apply DAlg.ext <;> simp
  mul_one x := by apply DAlg.ext <;> simp
  left_distrib x y z := by apply DAlg.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  right_distrib x y z := by apply DAlg.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  zero_mul x := by apply DAlg.ext <;> simp
  mul_zero x := by apply DAlg.ext <;> simp

noncomputable instance : Algebra E (DAlg E) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply DAlg.ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply DAlg.ext <;> simp }
  commutes' := fun r x => by apply DAlg.ext <;> simp [mul_comm]
  smul_def' := fun r x => by apply DAlg.ext <;> simp

@[simp] lemma algebraMap_a (r : E) : (algebraMap E (DAlg E) r).a = r := rfl
@[simp] lemma algebraMap_b (r : E) : (algebraMap E (DAlg E) r).b = 0 := rfl
@[simp] lemma algebraMap_c (r : E) : (algebraMap E (DAlg E) r).c = 0 := rfl
@[simp] lemma algebraMap_d (r : E) : (algebraMap E (DAlg E) r).d = 0 := rfl

def linEquiv (E : Type) [Field E] [Algebra K E] : DAlg E ≃ₗ[E] (Fin 4 → E) where
  toFun x := ![x.a, x.b, x.c, x.d]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv x := by apply DAlg.ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional E (DAlg E) :=
  (linEquiv E).symm.finiteDimensional

instance : IsArtinianRing (DAlg E) := isArtinian_of_tower E inferInstance

def iE : DAlg E := ⟨0, 1, 0, 0⟩
def jE : DAlg E := ⟨0, 0, 1, 0⟩
def ijE : DAlg E := ⟨0, 0, 0, 1⟩

@[simp] lemma iE_a : (iE : DAlg E).a = 0 := rfl
@[simp] lemma iE_b : (iE : DAlg E).b = 1 := rfl
@[simp] lemma iE_c : (iE : DAlg E).c = 0 := rfl
@[simp] lemma iE_d : (iE : DAlg E).d = 0 := rfl
@[simp] lemma jE_a : (jE : DAlg E).a = 0 := rfl
@[simp] lemma jE_b : (jE : DAlg E).b = 0 := rfl
@[simp] lemma jE_c : (jE : DAlg E).c = 1 := rfl
@[simp] lemma jE_d : (jE : DAlg E).d = 0 := rfl
@[simp] lemma ijE_a : (ijE : DAlg E).a = 0 := rfl
@[simp] lemma ijE_b : (ijE : DAlg E).b = 0 := rfl
@[simp] lemma ijE_c : (ijE : DAlg E).c = 0 := rfl
@[simp] lemma ijE_d : (ijE : DAlg E).d = 1 := rfl

lemma isSimpleRing : IsSimpleRing (DAlg E) := by
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨⟨⟨0, 1, by intro h; have := congrArg DAlg.a h; exact zero_ne_one this⟩⟩, ?_⟩
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rw [Ideal.eq_top_iff_one]
    have hne : ∃ q ∈ I, q ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun q hq => h q hq)
    obtain ⟨q, hqI, hq0⟩ := hne
    have hcommI : ∀ x ∈ I, ∀ r : DAlg E, r * x + x * r ∈ I := fun x hx r =>
      I.add_mem (I.mul_mem_left r hx) (hI.mul_mem_of_left r hx)
    have h2E : (2 : E) = 0 := by simpa [one_add_one_eq_two] using two_eq_zero_E (1 : E)
    have h1 : iE * q + q * iE = ⟨0, 0, q.c, q.d⟩ := by
      apply DAlg.ext <;> simp <;> apply sub_eq_zero.mp <;> ring_nf <;> simp [h2E]
    have h1I : (⟨0, 0, q.c, q.d⟩ : DAlg E) ∈ I := h1 ▸ hcommI q hqI iE
    have h2 : jE * (⟨0, 0, q.c, q.d⟩ : DAlg E) + (⟨0, 0, q.c, q.d⟩ : DAlg E) * jE =
        algebraMap E (DAlg E) (alpha E * q.d) := by
      apply DAlg.ext <;> simp <;> apply sub_eq_zero.mp <;> ring_nf <;> simp [h2E]
    have h2I : algebraMap E (DAlg E) (alpha E * q.d) ∈ I := h2 ▸ hcommI _ h1I jE
    have hscalar : ∀ r : E, r ≠ 0 → algebraMap E (DAlg E) r ∈ I → (1 : DAlg E) ∈ I := by
      intro r hr hmem
      have : algebraMap E (DAlg E) r⁻¹ * algebraMap E (DAlg E) r = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hr, map_one]
      rw [← this]
      exact I.mul_mem_left _ hmem
    by_cases hd : q.d ≠ 0
    · exact hscalar (alpha E * q.d) (mul_ne_zero alpha_ne_zero hd) h2I
    · push Not at hd
      rw [hd] at h1I
      by_cases hc : q.c ≠ 0
      · have h3 : (⟨0, 0, q.c, 0⟩ : DAlg E) * jE = algebraMap E (DAlg E) (alpha E * q.c) := by
          apply DAlg.ext <;> simp [mul_comm]
        have h3I : algebraMap E (DAlg E) (alpha E * q.c) ∈ I := h3 ▸ hI.mul_mem_of_left jE h1I
        exact hscalar (alpha E * q.c) (mul_ne_zero alpha_ne_zero hc) h3I
      · push Not at hc
        have hqab : q = ⟨q.a, q.b, 0, 0⟩ := by apply DAlg.ext <;> simp [hc, hd]
        rw [hqab] at hqI
        by_cases hb : q.b ≠ 0
        · have h4 : (⟨q.a, q.b, 0, 0⟩ : DAlg E) * jE + jE * (⟨q.a, q.b, 0, 0⟩ : DAlg E) =
              ⟨0, 0, q.b, 0⟩ := by
            apply DAlg.ext <;> simp <;> apply sub_eq_zero.mp <;> ring_nf <;> simp [h2E]
          have h4I : (⟨0, 0, q.b, 0⟩ : DAlg E) ∈ I := by
            have := hcommI _ hqI jE
            rw [add_comm] at this
            rwa [h4] at this
          have h5 : (⟨0, 0, q.b, 0⟩ : DAlg E) * jE = algebraMap E (DAlg E) (alpha E * q.b) := by
            apply DAlg.ext <;> simp [mul_comm]
          have h5I : algebraMap E (DAlg E) (alpha E * q.b) ∈ I := h5 ▸ hI.mul_mem_of_left jE h4I
          exact hscalar (alpha E * q.b) (mul_ne_zero alpha_ne_zero hb) h5I
        · push Not at hb
          have ha : q.a ≠ 0 := by
            intro ha
            exact hq0 (by apply DAlg.ext <;> simp [ha, hb, hc, hd])
          have hqa : (⟨q.a, q.b, 0, 0⟩ : DAlg E) = algebraMap E (DAlg E) q.a := by
            apply DAlg.ext <;> simp [hb]
          rw [hqa] at hqI
          exact hscalar q.a ha hqI

instance : IsSemisimpleRing (DAlg E) := by
  have := isSimpleRing (E := E)
  exact IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr inferInstance

noncomputable def baseChangeMap (E : Type) [Field E] [Algebra K E] : E ⊗[K] DAlg K →+* DAlg E := by
  letI : Algebra K (DAlg E) := Algebra.compHom (DAlg E) (algebraMap K E)
  letI : IsScalarTower K E (DAlg E) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Algebra.TensorProduct.lift
    ((Algebra.ofId E (DAlg E)).restrictScalars K)
    { toFun := fun x => ⟨algebraMap K E x.a, algebraMap K E x.b, algebraMap K E x.c, algebraMap K E x.d⟩
      map_one' := by apply DAlg.ext <;> simp
      map_mul' := fun x y => by apply DAlg.ext <;> simp [alpha]
      map_zero' := by apply DAlg.ext <;> simp
      map_add' := fun x y => by apply DAlg.ext <;> simp
      commutes' := fun r => by
        apply DAlg.ext <;>
          simp [IsScalarTower.algebraMap_apply K E (DAlg E)] }
    (fun r x => by apply DAlg.ext <;> simp [mul_comm])).toRingHom

lemma baseChangeMap_tmul (E : Type) [Field E] [Algebra K E] (r : E) (x : DAlg K) :
    baseChangeMap E (r ⊗ₜ[K] x) =
      ⟨r * algebraMap K E x.a, r * algebraMap K E x.b,
       r * algebraMap K E x.c, r * algebraMap K E x.d⟩ := by
  have h : baseChangeMap E (r ⊗ₜ[K] x) =
      algebraMap E (DAlg E) r *
        ⟨algebraMap K E x.a, algebraMap K E x.b, algebraMap K E x.c, algebraMap K E x.d⟩ := rfl
  rw [h]
  apply DAlg.ext <;> simp

noncomputable def baseChangeEquiv (E : Type) [Field E] [Algebra K E] : E ⊗[K] DAlg K ≃+* DAlg E :=
  RingEquiv.ofBijective (baseChangeMap E)
    ⟨by
      let inv : DAlg E → E ⊗[K] DAlg K := fun x =>
        x.a ⊗ₜ[K] (1 : DAlg K) + x.b ⊗ₜ[K] iE + x.c ⊗ₜ[K] jE + x.d ⊗ₜ[K] ijE
      have hleft : ∀ z : E ⊗[K] DAlg K, inv (baseChangeMap E z) = z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp [inv]
        | tmul r x =>
          have hx : x = x.a • (1 : DAlg K) + x.b • iE + x.c • jE + x.d • ijE := by
            apply DAlg.ext <;> simp
          rw [baseChangeMap_tmul]
          dsimp only [inv]
          conv_rhs => rw [hx]
          have htmul : ∀ (c : K) (y : DAlg K),
              (r * algebraMap K E c) ⊗ₜ[K] y = r ⊗ₜ[K] (c • y) := fun c y => by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
          simp only [TensorProduct.tmul_add, htmul]
        | add z1 z2 h1 h2 =>
          have hinv_add : ∀ u v : DAlg E, inv (u + v) = inv u + inv v := fun u v => by
            simp only [inv, add_a, add_b, add_c, add_d, TensorProduct.add_tmul]
            abel
          rw [map_add, hinv_add, h1, h2]
      exact Function.LeftInverse.injective hleft,
     by
      intro x
      refine ⟨x.a ⊗ₜ[K] (1 : DAlg K) + x.b ⊗ₜ[K] iE + x.c ⊗ₜ[K] jE + x.d ⊗ₜ[K] ijE, ?_⟩
      simp only [map_add, baseChangeMap_tmul]
      apply DAlg.ext <;> simp⟩

end DAlg

-- Embed DAlg K x K into Mat3L as S1
noncomputable def S1MapFun (p : DAlg K × K) : Mat3L :=
  p.1.a • e1 + p.1.b • Im + p.1.c • Jm + p.1.d • IJm + p.2 • e2

lemma S1MapFun_mul (p q : DAlg K × K) : S1MapFun (p * q) = S1MapFun p * S1MapFun q := by
  rcases p with ⟨⟨a1, b1, c1, d1⟩, e1'⟩
  rcases q with ⟨⟨a2, b2, c2, d2⟩, e2'⟩
  have hX1 : ∀ u v : K, u * (v * RatFunc.X) = RatFunc.X * (u * v) := fun _ _ => by ring
  have hX2 : ∀ u v : K, RatFunc.X * (u + v) = RatFunc.X * u + RatFunc.X * v := mul_add _
  simp only [S1MapFun, Prod.fst_mul, Prod.snd_mul,
    DAlg.mul_a, DAlg.mul_b, DAlg.mul_c, DAlg.mul_d,
    DAlg.alpha, Algebra.algebraMap_self, RingHom.id_apply,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    e1_mul_e1, e1_mul_Im, Im_mul_e1, e1_mul_Jm, Jm_mul_e1, e1_mul_IJm, IJm_mul_e1,
    e1_mul_e2, e2_mul_e1, e2_mul_e2,
    e2_mul_Im, Im_mul_e2, e2_mul_Jm, Jm_mul_e2, e2_mul_IJm, IJm_mul_e2,
    Im_mul_Im, Im_mul_Jm, Jm_mul_Im, Jm_mul_Jm, Im_mul_IJm, IJm_mul_Im,
    Jm_mul_IJm, IJm_mul_Jm, IJm_mul_IJm, smul_zero, add_zero, zero_add,
    hX2, add_smul, hX1]
  conv_rhs => simp only [mul_comm a2, mul_comm b2, mul_comm c2, mul_comm d2, mul_comm e2']
  abel

noncomputable def S1Map : DAlg K × K →ₐ[K] Mat3L where
  toFun := S1MapFun
  map_one' := by
    change S1MapFun (1, 1) = 1
    simp [S1MapFun, e1_add_e2]
  map_mul' := S1MapFun_mul
  map_zero' := by
    change S1MapFun (0, 0) = 0
    simp [S1MapFun]
  map_add' p q := by
    simp only [S1MapFun, Prod.fst_add, Prod.snd_add, DAlg.add_a, DAlg.add_b, DAlg.add_c, DAlg.add_d, add_smul]
    abel
  commutes' r := by
    simp only [S1MapFun, Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_one, Prod.snd_one]
    have h1 : (r • (1 : DAlg K)) = ⟨r, 0, 0, 0⟩ := by
      apply DAlg.ext <;> simp
    rw [h1]
    simp [← smul_add, e1_add_e2]

lemma L_basis_mat_indep (a b c d e : L)
    (h : a • e1 + b • Im + c • Jm + d • IJm + e • e2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h00 : a + c * sL + d * sL = 0 := by
    have := congrArg (fun M : Mat3L => M 0 0) h
    simpa [e1, e2, Im, Jm, IJm, add_assoc] using this
  have h01 : b + d * sL = 0 := by
    have := congrArg (fun M : Mat3L => M 0 1) h
    simpa [e1, e2, Im, Jm, IJm] using this
  have h10 : b + c * sL = 0 := by
    have := congrArg (fun M : Mat3L => M 1 0) h
    simpa [e1, e2, Im, Jm, IJm] using this
  have h11 : a + b + c * sL + d * sL = 0 := by
    have := congrArg (fun M : Mat3L => M 1 1) h
    simpa [e1, e2, Im, Jm, IJm, add_assoc] using this
  have h22 : e = 0 := by
    have := congrArg (fun M : Mat3L => M 2 2) h
    simpa [e1, e2, Im, Jm, IJm] using this
  have hb : b = 0 := by
    have hsum : (a + c * sL + d * sL) + (a + b + c * sL + d * sL) = 0 := by
      rw [h00, h11, add_zero]
    have h2L : ∀ x : L, x + x = 0 := CharTwo.add_self_eq_zero
    have h2 : (2 : L) = 0 := by simpa [one_add_one_eq_two] using h2L 1
    have : b = (a + c * sL + d * sL) + (a + b + c * sL + d * sL) -
        2 * (a + c * sL + d * sL) := by ring
    rw [this, hsum, h2, zero_mul, sub_zero]
  subst hb
  simp only [zero_add] at h01 h10
  have hd : d = 0 := (mul_eq_zero.mp h01).resolve_right sL_ne_zero
  have hc : c = 0 := (mul_eq_zero.mp h10).resolve_right sL_ne_zero
  subst hc; subst hd
  simp only [zero_mul, add_zero] at h00
  exact ⟨h00, rfl, rfl, rfl, h22⟩

lemma S1Map_injective : Function.Injective S1Map := by
  intro p q hpq
  have hsub : S1Map (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hL : algebraMap K L (p - q).1.a • e1 + algebraMap K L (p - q).1.b • Im +
      algebraMap K L (p - q).1.c • Jm + algebraMap K L (p - q).1.d • IJm +
      algebraMap K L (p - q).2 • e2 = 0 := by
    simpa [S1Map, S1MapFun, algebra_compatible_smul L] using hsub
  obtain ⟨ha, hb, hc, hd, he⟩ := L_basis_mat_indep _ _ _ _ _ hL
  have hinj := (algebraMap K L).injective
  have ha0 : (p - q).1.a = 0 := hinj (by simpa using ha)
  have hb0 : (p - q).1.b = 0 := hinj (by simpa using hb)
  have hc0 : (p - q).1.c = 0 := hinj (by simpa using hc)
  have hd0 : (p - q).1.d = 0 := hinj (by simpa using hd)
  have he0 : (p - q).2 = 0 := hinj (by simpa using he)
  apply sub_eq_zero.mp
  apply Prod.ext
  · apply DAlg.ext <;> assumption
  · exact he0

noncomputable def S1 : Subalgebra K Mat3L := S1Map.range

noncomputable def S1Equiv : (DAlg K × K) ≃ₐ[K] S1 :=
  AlgEquiv.ofInjective S1Map S1Map_injective

lemma S1_finrank : Module.finrank K S1 = 5 := by
  rw [← S1Equiv.toLinearEquiv.finrank_eq]
  rw [Module.finrank_prod, (DAlg.linEquiv K).finrank_eq, Module.finrank_pi, Module.finrank_self]
  norm_num

lemma S1_separable : IsSeparableAlgebra K S1 := by
  intro E _ _
  have e1 : E ⊗[K] (DAlg K × K) ≃ₐ[K] E ⊗[K] S1 :=
    Algebra.TensorProduct.congr AlgEquiv.refl S1Equiv
  have e2 : E ⊗[K] (DAlg K × K) ≃ₐ[K] (E ⊗[K] DAlg K) × (E ⊗[K] K) :=
    Algebra.TensorProduct.prodRight K K E (DAlg K) K
  have e3 : (E ⊗[K] DAlg K) × (E ⊗[K] K) ≃+* DAlg E × E :=
    RingEquiv.prodCongr (DAlg.baseChangeEquiv E) (Algebra.TensorProduct.rid K E E).toRingEquiv
  have e : DAlg E × E ≃+* E ⊗[K] S1 := (e2.toRingEquiv.trans e3).symm.trans e1.toRingEquiv
  exact e.isSemisimpleRing

-- Norm form of D is anisotropic over K
lemma poly_norm_eq_zero (n : ℕ) :
    ∀ p1 p2 p3 p4 : Polynomial (ZMod 2),
      p1.natDegree + p2.natDegree + p3.natDegree + p4.natDegree ≤ n →
      p1 ^ 2 + p1 * p2 + p2 ^ 2 + Polynomial.X * (p3 ^ 2 + p3 * p4 + p4 ^ 2) = 0 →
      p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p1 p2 p3 p4 hdeg hEq
    have hzmod : ∀ u v : ZMod 2, u ^ 2 + u * v + v ^ 2 = 0 → u = 0 ∧ v = 0 := by
      decide
    have hev1 : (p1.eval 0) ^ 2 + (p1.eval 0) * (p2.eval 0) + (p2.eval 0) ^ 2 = 0 := by
      have := congrArg (Polynomial.eval 0) hEq
      simpa using this
    obtain ⟨h10, h20⟩ := hzmod _ _ hev1
    have hdvd1 : Polynomial.X ∣ p1 := by
      rw [← sub_zero (Polynomial.X : Polynomial (ZMod 2)), ← Polynomial.C_0,
        Polynomial.dvd_iff_isRoot]
      exact h10
    have hdvd2 : Polynomial.X ∣ p2 := by
      rw [← sub_zero (Polynomial.X : Polynomial (ZMod 2)), ← Polynomial.C_0,
        Polynomial.dvd_iff_isRoot]
      exact h20
    obtain ⟨q1, rfl⟩ := hdvd1
    obtain ⟨q2, rfl⟩ := hdvd2
    have hEq2 : Polynomial.X * (q1 ^ 2 + q1 * q2 + q2 ^ 2) + (p3 ^ 2 + p3 * p4 + p4 ^ 2) = 0 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      calc Polynomial.X * (Polynomial.X * (q1 ^ 2 + q1 * q2 + q2 ^ 2) +
              (p3 ^ 2 + p3 * p4 + p4 ^ 2))
          = (Polynomial.X * q1) ^ 2 + (Polynomial.X * q1) * (Polynomial.X * q2) +
              (Polynomial.X * q2) ^ 2 + Polynomial.X * (p3 ^ 2 + p3 * p4 + p4 ^ 2) := by ring
        _ = 0 := hEq
        _ = Polynomial.X * 0 := by rw [mul_zero]
    have hev2 : (p3.eval 0) ^ 2 + (p3.eval 0) * (p4.eval 0) + (p4.eval 0) ^ 2 = 0 := by
      have := congrArg (Polynomial.eval 0) hEq2
      simpa using this
    obtain ⟨h30, h40⟩ := hzmod _ _ hev2
    have hdvd3 : Polynomial.X ∣ p3 := by
      rw [← sub_zero (Polynomial.X : Polynomial (ZMod 2)), ← Polynomial.C_0,
        Polynomial.dvd_iff_isRoot]
      exact h30
    have hdvd4 : Polynomial.X ∣ p4 := by
      rw [← sub_zero (Polynomial.X : Polynomial (ZMod 2)), ← Polynomial.C_0,
        Polynomial.dvd_iff_isRoot]
      exact h40
    obtain ⟨q3, rfl⟩ := hdvd3
    obtain ⟨q4, rfl⟩ := hdvd4
    have hEq3 : q1 ^ 2 + q1 * q2 + q2 ^ 2 + Polynomial.X * (q3 ^ 2 + q3 * q4 + q4 ^ 2) = 0 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      calc Polynomial.X * (q1 ^ 2 + q1 * q2 + q2 ^ 2 + Polynomial.X * (q3 ^ 2 + q3 * q4 + q4 ^ 2))
          = Polynomial.X * (q1 ^ 2 + q1 * q2 + q2 ^ 2) +
              ((Polynomial.X * q3) ^ 2 + (Polynomial.X * q3) * (Polynomial.X * q4) +
              (Polynomial.X * q4) ^ 2) := by ring
        _ = 0 := hEq2
        _ = Polynomial.X * 0 := by rw [mul_zero]
    by_cases hall : q1 = 0 ∧ q2 = 0 ∧ q3 = 0 ∧ q4 = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hall
      simp
    · have hle : ∀ q : Polynomial (ZMod 2), q.natDegree ≤ (Polynomial.X * q).natDegree := by
        intro q
        by_cases hq : q = 0
        · simp [hq]
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq, Polynomial.natDegree_X]; omega
      have hlt_of_ne : ∀ q : Polynomial (ZMod 2), q ≠ 0 →
          q.natDegree < (Polynomial.X * q).natDegree := by
        intro q hq
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq, Polynomial.natDegree_X]; omega
      have hsum_lt : q1.natDegree + q2.natDegree + q3.natDegree + q4.natDegree < n := by
        have h1 := hle q1; have h2 := hle q2; have h3 := hle q3; have h4 := hle q4
        by_cases hq1 : q1 ≠ 0
        · have := hlt_of_ne q1 hq1; omega
        · by_cases hq2 : q2 ≠ 0
          · have := hlt_of_ne q2 hq2; omega
          · by_cases hq3 : q3 ≠ 0
            · have := hlt_of_ne q3 hq3; omega
            · have hq4 : q4 ≠ 0 := by
                intro hq4
                push Not at hq1 hq2 hq3
                exact hall ⟨hq1, hq2, hq3, hq4⟩
              have := hlt_of_ne q4 hq4; omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hsum_lt q1 q2 q3 q4 le_rfl hEq3
      simp

lemma K_norm_eq_zero (a b c d : K)
    (h : a ^ 2 + a * b + b ^ 2 + RatFunc.X * (c ^ 2 + c * d + d ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let D : Polynomial (ZMod 2) := a.denom * b.denom * c.denom * d.denom
  have hD0 : D ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero a)
      (RatFunc.denom_ne_zero b)) (RatFunc.denom_ne_zero c)) (RatFunc.denom_ne_zero d)
  have hDK : algebraMap (Polynomial (ZMod 2)) K D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  let p1 : Polynomial (ZMod 2) := a.num * (b.denom * c.denom * d.denom)
  let p2 : Polynomial (ZMod 2) := b.num * (a.denom * c.denom * d.denom)
  let p3 : Polynomial (ZMod 2) := c.num * (a.denom * b.denom * d.denom)
  let p4 : Polynomial (ZMod 2) := d.num * (a.denom * b.denom * c.denom)
  have ha : algebraMap (Polynomial (ZMod 2)) K p1 = algebraMap (Polynomial (ZMod 2)) K D * a := by
    rw [← RatFunc.num_div_denom a]
    have hda : algebraMap (Polynomial (ZMod 2)) K a.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero a)
    simp only [p1, D, map_mul]
    field_simp [hda]
  have hb : algebraMap (Polynomial (ZMod 2)) K p2 = algebraMap (Polynomial (ZMod 2)) K D * b := by
    rw [← RatFunc.num_div_denom b]
    have hdb : algebraMap (Polynomial (ZMod 2)) K b.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero b)
    simp only [p2, D, map_mul]
    field_simp [hdb]
  have hc : algebraMap (Polynomial (ZMod 2)) K p3 = algebraMap (Polynomial (ZMod 2)) K D * c := by
    rw [← RatFunc.num_div_denom c]
    have hdc : algebraMap (Polynomial (ZMod 2)) K c.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)
    simp only [p3, D, map_mul]
    field_simp [hdc]
  have hd : algebraMap (Polynomial (ZMod 2)) K p4 = algebraMap (Polynomial (ZMod 2)) K D * d := by
    rw [← RatFunc.num_div_denom d]
    have hdd : algebraMap (Polynomial (ZMod 2)) K d.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero d)
    simp only [p4, D, map_mul]
    field_simp [hdd]
  have hpolyK : algebraMap (Polynomial (ZMod 2)) K
      (p1 ^ 2 + p1 * p2 + p2 ^ 2 + Polynomial.X * (p3 ^ 2 + p3 * p4 + p4 ^ 2)) = 0 := by
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, ha, hb, hc, hd]
    calc _ = (algebraMap (Polynomial (ZMod 2)) K D) ^ 2 *
            (a ^ 2 + a * b + b ^ 2 + RatFunc.X * (c ^ 2 + c * d + d ^ 2)) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hpoly : p1 ^ 2 + p1 * p2 + p2 ^ 2 + Polynomial.X * (p3 ^ 2 + p3 * p4 + p4 ^ 2) = 0 :=
    (IsFractionRing.injective (Polynomial (ZMod 2)) K) (by simpa using hpolyK)
  obtain ⟨h1, h2, h3, h4⟩ := poly_norm_eq_zero _ p1 p2 p3 p4 le_rfl hpoly
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hDK; rw [← ha, h1, map_zero, mul_zero]
  · apply mul_left_cancel₀ hDK; rw [← hb, h2, map_zero, mul_zero]
  · apply mul_left_cancel₀ hDK; rw [← hc, h3, map_zero, mul_zero]
  · apply mul_left_cancel₀ hDK; rw [← hd, h4, map_zero, mul_zero]

lemma D_left_inv (a b c d : K) (hne : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ q' : DAlg K, S1Map (q', 0) * S1Map (⟨a, b, c, d⟩, 0) = e1 := by
  let N : K := a ^ 2 + a * b + b ^ 2 + RatFunc.X * (c ^ 2 + c * d + d ^ 2)
  have hN : N ≠ 0 := fun h0 => hne (K_norm_eq_zero a b c d h0)
  let qbar : DAlg K := ⟨a + b, b, c, d⟩
  let q' : DAlg K := N⁻¹ • qbar
  refine ⟨q', ?_⟩
  rw [← map_mul]
  have hmul : (q', (0 : K)) * (⟨a, b, c, d⟩, (0 : K)) = (1, 0) := by
    apply Prod.ext
    · have h2K : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
      have h2 : (2 : K) = 0 := by simpa [one_add_one_eq_two] using h2K 1
      apply DAlg.ext
      · change N⁻¹ * (a + b) * a + N⁻¹ * b * b +
            RatFunc.X * (N⁻¹ * c * c + N⁻¹ * c * d + N⁻¹ * d * d) = 1
        have : N⁻¹ * (a + b) * a + N⁻¹ * b * b +
            RatFunc.X * (N⁻¹ * c * c + N⁻¹ * c * d + N⁻¹ * d * d) = N⁻¹ * N := by
          dsimp only [N]; ring
        rw [this, inv_mul_cancel₀ hN]
      · change N⁻¹ * (a + b) * b + N⁻¹ * b * a + N⁻¹ * b * b +
            RatFunc.X * (N⁻¹ * c * d + N⁻¹ * d * c) = 0
        apply sub_eq_zero.mp
        calc _ = 2 * (N⁻¹ * a * b + N⁻¹ * b * b + RatFunc.X * N⁻¹ * c * d) := by ring
          _ = 0 := by rw [h2, zero_mul]
      · change N⁻¹ * (a + b) * c + N⁻¹ * b * d + N⁻¹ * c * a + N⁻¹ * c * b + N⁻¹ * d * b = 0
        apply sub_eq_zero.mp
        calc _ = 2 * (N⁻¹ * a * c + N⁻¹ * b * c + N⁻¹ * b * d) := by ring
          _ = 0 := by rw [h2, zero_mul]
      · change N⁻¹ * (a + b) * d + N⁻¹ * b * c + N⁻¹ * b * d + N⁻¹ * c * b + N⁻¹ * d * a = 0
        apply sub_eq_zero.mp
        calc _ = 2 * (N⁻¹ * a * d + N⁻¹ * b * d + N⁻¹ * b * c) := by ring
          _ = 0 := by rw [h2, zero_mul]
    · simp
  rw [hmul]
  simp [S1Map, S1MapFun]

lemma e1_mem_S1 : e1 ∈ S1 := ⟨(1, 0), by simp [S1Map, S1MapFun]⟩
lemma e2_mem_S1 : e2 ∈ S1 := ⟨(0, 1), by simp [S1Map, S1MapFun]⟩
lemma Im_mem_S1 : Im ∈ S1 := ⟨(DAlg.iE, 0), by simp [S1Map, S1MapFun, DAlg.iE]⟩
lemma Jm_mem_S1 : Jm ∈ S1 := ⟨(DAlg.jE, 0), by simp [S1Map, S1MapFun, DAlg.jE]⟩
lemma IJm_mem_S1 : IJm ∈ S1 := ⟨(DAlg.ijE, 0), by simp [S1Map, S1MapFun, DAlg.ijE]⟩

noncomputable def muMap (T : Subalgebra K Mat3L) : L ⊗[K] T →ₐ[K] Mat3L :=
  Algebra.TensorProduct.lift ((Algebra.ofId L Mat3L).restrictScalars K) T.val
    (fun r t => Algebra.commutes r t.1)

lemma muMap_tmul (T : Subalgebra K Mat3L) (r : L) (t : T) :
    muMap T (r ⊗ₜ[K] t) = r • t.1 := by
  rw [Algebra.smul_def]
  rfl

lemma muMap_smul (T : Subalgebra K Mat3L) (r : L) (z : L ⊗[K] T) :
    muMap T (r • z) = r • muMap T z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c t =>
    have h1 : r • (c ⊗ₜ[K] t) = (r * c) ⊗ₜ[K] t := rfl
    rw [h1, muMap_tmul, muMap_tmul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

lemma mu_injective (T : Subalgebra K Mat3L) [IsSemisimpleRing (L ⊗[K] T)] :
    Function.Injective (muMap T) := by
  let μ := muMap T
  rw [injective_iff_map_eq_zero]
  let I : Ideal (L ⊗[K] T) := RingHom.ker μ.toRingHom
  have hTwo : ∀ x ∈ I, ∀ r : L ⊗[K] T, x * r ∈ I := by
    intro x hx r
    have hx0 : μ x = 0 := hx
    change μ (x * r) = 0
    rw [map_mul, hx0, zero_mul]
  obtain ⟨z, hzI, hzCent, hzIdem, hIz⟩ := twoSided_ideal_central_idempotent I hTwo
  have hz0 : z = 0 := by
    let a : T := coord0Map T z
    let b : T := coord1Map T z
    have hzd : z = (1 : L) ⊗ₜ[K] a + sL ⊗ₜ[K] b := tensor_L_decomp z
    have hab : a * b = b * a := by
      have hcomm := hzCent ((1 : L) ⊗ₜ[K] b)
      have hL : ((1 : L) ⊗ₜ[K] b) * z = (1 : L) ⊗ₜ[K] (b * a) + sL ⊗ₜ[K] (b * b) := by
        nth_rw 1 [hzd]
        simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul]
      have hR : z * ((1 : L) ⊗ₜ[K] b) = (1 : L) ⊗ₜ[K] (a * b) + sL ⊗ₜ[K] (b * b) := by
        nth_rw 1 [hzd]
        simp [add_mul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hL, hR] at hcomm
      have hc0 := congrArg (coord0Map T) hcomm
      have h01 : LBasis.repr (1 : L) 0 = 1 := by
        have := (LBasis_repr_apply 1 0).1; simpa using this
      have h0s : LBasis.repr sL 0 = 0 := by
        have := (LBasis_repr_apply 0 1).1; simpa using this
      simp only [map_add, coord0Map_tmul, h01, h0s, one_smul, zero_smul, add_zero] at hc0
      exact hc0.symm
    have hzz : z * z = (1 : L) ⊗ₜ[K] (a * a + (RatFunc.X : K) • (b * b)) := by
      have hchar : ∀ x : L ⊗[K] T, x + x = 0 := fun x => by
        have : (2 : ℕ) • x = 0 := by
          have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc (2 : ℕ) • x = ((2 : ℕ) : K) • x := by rw [Nat.cast_smul_eq_nsmul]
            _ = (0 : K) • x := by rw [Nat.cast_ofNat, h2]
            _ = 0 := zero_smul K x
        rw [two_nsmul] at this
        exact this
      have hcross : ((1 : L) ⊗ₜ[K] a) * (sL ⊗ₜ[K] b) = (sL ⊗ₜ[K] b) * ((1 : L) ⊗ₜ[K] a) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul, hab]
      calc z * z = ((1 : L) ⊗ₜ[K] a) * ((1 : L) ⊗ₜ[K] a) +
            (((1 : L) ⊗ₜ[K] a) * (sL ⊗ₜ[K] b) + (sL ⊗ₜ[K] b) * ((1 : L) ⊗ₜ[K] a)) +
            (sL ⊗ₜ[K] b) * (sL ⊗ₜ[K] b) := by
            rw [hzd]; simp only [add_mul, mul_add, add_assoc]; abel
        _ = ((1 : L) ⊗ₜ[K] a) * ((1 : L) ⊗ₜ[K] a) + 0 + (sL ⊗ₜ[K] b) * (sL ⊗ₜ[K] b) := by
            rw [hcross, hchar]
        _ = (1 : L) ⊗ₜ[K] (a * a) + (sL * sL) ⊗ₜ[K] (b * b) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
        _ = (1 : L) ⊗ₜ[K] (a * a) + (1 : L) ⊗ₜ[K] ((RatFunc.X : K) • (b * b)) := by
            rw [show sL * sL = sL ^ 2 from (sq sL).symm, sL_sq,
              ← mul_one (algebraMap K L RatFunc.X), ← Algebra.smul_def, TensorProduct.smul_tmul]
        _ = (1 : L) ⊗ₜ[K] (a * a + (RatFunc.X : K) • (b * b)) := by
            rw [TensorProduct.tmul_add]
    have hb0 : b = 0 := by
      have h1 := congrArg (coord1Map T) (hzIdem.symm.trans hzz)
      have h10 : LBasis.repr (1 : L) 1 = 0 := by
        have := (LBasis_repr_apply 1 0).2; simpa using this
      simpa [b, coord1Map_tmul, h10] using h1
    have hza : z = (1 : L) ⊗ₜ[K] a := by rw [hzd, hb0, TensorProduct.tmul_zero, add_zero]
    have ha0 : a = 0 := by
      have hmu : μ z = 0 := hzI
      rw [hza] at hmu
      have hmu1 : μ ((1 : L) ⊗ₜ[K] a) = a.1 := by
        simp [μ, muMap_tmul]
      rw [hmu1] at hmu
      exact Subtype.ext hmu
    rw [hza, ha0, TensorProduct.tmul_zero]
  intro x hx
  have hxI : x ∈ I := hx
  rw [hIz x hxI, hz0, mul_zero]

lemma block_diag_decomp (M : Mat3L) (h12 : e1 * M * e2 = 0) (h21 : e2 * M * e1 = 0) :
    ∃ a b c d e : L, M = a • e1 + b • Im + c • Jm + d • IJm + e • e2 := by
  have hm02 : M 0 2 = 0 := by
    have := congrArg (fun X : Mat3L => X 0 2) h12
    simpa [e1, e2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hm12 : M 1 2 = 0 := by
    have := congrArg (fun X : Mat3L => X 1 2) h12
    simpa [e1, e2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hm20 : M 2 0 = 0 := by
    have := congrArg (fun X : Mat3L => X 2 0) h21
    simpa [e1, e2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hm21 : M 2 1 = 0 := by
    have := congrArg (fun X : Mat3L => X 2 1) h21
    simpa [e1, e2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  let b : L := M 0 0 + M 1 1
  let d : L := (M 0 1 + b) * sL⁻¹
  let c : L := (M 1 0 + b) * sL⁻¹
  let a : L := M 0 0 + c * sL + d * sL
  let e : L := M 2 2
  refine ⟨a, b, c, d, e, ?_⟩
  have h2L : ∀ x : L, x + x = 0 := CharTwo.add_self_eq_zero
  have h2 : (2 : L) = 0 := by simpa [one_add_one_eq_two] using h2L 1
  have h4 : (4 : L) = 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this, h2, mul_zero]
  have hsinv : sL⁻¹ * sL = 1 := inv_mul_cancel₀ sL_ne_zero
  ext i j
  fin_cases i <;> fin_cases j
  · simp [a, b, c, d, e1, e2, Im, Jm, IJm]; apply sub_eq_zero.mp; ring_nf; simp [h2, h4]
  · simp [b, d, e1, e2, Im, Jm, IJm, mul_assoc, hsinv]; apply sub_eq_zero.mp; ring_nf; simp [h2]
  · simp [e1, e2, Im, Jm, IJm, hm02]
  · simp [b, c, e1, e2, Im, Jm, IJm, mul_assoc, hsinv]; apply sub_eq_zero.mp; ring_nf; simp [h2]
  · simp [a, b, c, d, e1, e2, Im, Jm, IJm]; apply sub_eq_zero.mp; ring_nf; simp [h2, h4]
  · simp [e1, e2, Im, Jm, IJm, hm12]
  · simp [e1, e2, Im, Jm, IJm, hm20]
  · simp [e1, e2, Im, Jm, IJm, hm21]
  · simp [e, e1, e2, Im, Jm, IJm]

lemma S1_maximal : IsMaximalSeparable S1 := by
  refine ⟨S1_separable, ?_⟩
  intro T hS1T hTsep
  apply le_antisymm _ hS1T
  have : IsSemisimpleRing (L ⊗[K] T) := hTsep L
  have : IsSemisimpleRing T := by
    have := hTsep K
    exact (Algebra.TensorProduct.lid K T).toRingEquiv.isSemisimpleRing
  have he1T : e1 ∈ T := hS1T e1_mem_S1
  have he2T : e2 ∈ T := hS1T e2_mem_S1
  have hImT : Im ∈ T := hS1T Im_mem_S1
  have hJmT : Jm ∈ T := hS1T Jm_mem_S1
  have hIJmT : IJm ∈ T := hS1T IJm_mem_S1
  -- Step 1: e1 * M * e2 = 0 for all M in T
  have h12 : ∀ M ∈ T, e1 * M * e2 = 0 := by
    intro M hMT
    by_contra hv0
    let v : Mat3L := e1 * M * e2
    have hvT : v ∈ T := T.mul_mem (T.mul_mem he1T hMT) he2T
    have he1v : e1 * v = v := by simp [v, ← mul_assoc, e1_mul_e1]
    have hve2 : v * e2 = v := by simp [v, mul_assoc, e2_mul_e2]
    let μ := muMap T
    have hμinj : Function.Injective μ := mu_injective T
    let v0 : T := ⟨v, hvT⟩
    let v1 : T := ⟨Im * v, T.mul_mem hImT hvT⟩
    let v2 : T := ⟨Jm * v, T.mul_mem hJmT hvT⟩
    let v3 : T := ⟨IJm * v, T.mul_mem hIJmT hvT⟩
    let Φ : (Fin 4 → L) →ₗ[L] (Fin 2 → L) :=
      { toFun := fun f i =>
          (μ (f 0 ⊗ₜ[K] v0 + f 1 ⊗ₜ[K] v1 + f 2 ⊗ₜ[K] v2 + f 3 ⊗ₜ[K] v3)) i.castSucc 2
        map_add' := fun f g => by
          ext i
          simp only [Pi.add_apply, TensorProduct.add_tmul, map_add, Matrix.add_apply]
          ring
        map_smul' := fun r f => by
          ext i
          have hsmul : ∀ (c : L) (t : T), (r * c) ⊗ₜ[K] t = r • (c ⊗ₜ[K] t) := fun _ _ => rfl
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            hsmul, ← smul_add, μ, muMap_smul, Matrix.smul_apply] }
    have hΦinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      let w : L ⊗[K] T := f 0 ⊗ₜ[K] v0 + f 1 ⊗ₜ[K] v1 + f 2 ⊗ₜ[K] v2 + f 3 ⊗ₜ[K] v3
      have hμw_form : μ w = f 0 • v + f 1 • (Im * v) + f 2 • (Jm * v) + f 3 • (IJm * v) := by
        simp [w, μ, muMap_tmul, v0, v1, v2, v3]
      have hμw_e1 : e1 * μ w = μ w := by
        rw [hμw_form, mul_add, mul_add, mul_add]
        simp [Algebra.mul_smul_comm, ← mul_assoc, he1v, e1_mul_Im, e1_mul_Jm, e1_mul_IJm]
      have hμw_e2 : μ w * e2 = μ w := by
        rw [hμw_form, add_mul, add_mul, add_mul]
        simp [Algebra.smul_mul_assoc, mul_assoc, hve2]
      have hμw0 : μ w = 0 := by
        ext i j
        have hi0 : μ w 0 2 = 0 := congrFun hf 0
        have hi1 : μ w 1 2 = 0 := congrFun hf 1
        have h1 := congrArg (fun X : Mat3L => X i j) hμw_e1
        have h2 := congrArg (fun X : Mat3L => X i j) hμw_e2
        fin_cases i <;> fin_cases j <;>
          simp [e1, e2, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
        · exact h2.symm
        · exact h2.symm
        · exact hi0
        · exact h2.symm
        · exact h2.symm
        · exact hi1
        · exact h1.symm
        · exact h1.symm
        · exact h1.symm
      have hw0 : w = 0 := hμinj (by simpa using hμw0)
      have hcoord_zero : ∀ c0 c1 c2 c3 : K,
          S1Map (⟨c0, c1, c2, c3⟩, 0) * v = 0 →
          c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
        intro c0 c1 c2 c3 hmul0
        by_contra hne
        obtain ⟨q', hq'⟩ := D_left_inv c0 c1 c2 c3 hne
        have hv_zero : v = 0 := by
          calc v = e1 * v := he1v.symm
            _ = (S1Map (q', 0) * S1Map (⟨c0, c1, c2, c3⟩, 0)) * v := by rw [hq']
            _ = S1Map (q', 0) * (S1Map (⟨c0, c1, c2, c3⟩, 0) * v) := by rw [mul_assoc]
            _ = S1Map (q', 0) * 0 := by rw [hmul0]
            _ = 0 := mul_zero _
        exact hv0 hv_zero
      have hcoord0 : LBasis.repr (f 0) 0 = 0 ∧ LBasis.repr (f 1) 0 = 0 ∧
          LBasis.repr (f 2) 0 = 0 ∧ LBasis.repr (f 3) 0 = 0 := by
        apply hcoord_zero
        have hcw : (coord0Map T w).1 = 0 := by rw [hw0, map_zero]; rfl
        rw [← hcw]
        simp only [w, map_add, coord0Map_tmul, Subalgebra.coe_add, Subalgebra.coe_smul,
          v0, v1, v2, v3, S1Map, S1MapFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, zero_smul, add_zero, add_mul, smul_mul_assoc, he1v]
      have hcoord1 : LBasis.repr (f 0) 1 = 0 ∧ LBasis.repr (f 1) 1 = 0 ∧
          LBasis.repr (f 2) 1 = 0 ∧ LBasis.repr (f 3) 1 = 0 := by
        apply hcoord_zero
        have hcw : (coord1Map T w).1 = 0 := by rw [hw0, map_zero]; rfl
        rw [← hcw]
        simp only [w, map_add, coord1Map_tmul, Subalgebra.coe_add, Subalgebra.coe_smul,
          v0, v1, v2, v3, S1Map, S1MapFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, zero_smul, add_zero, add_mul, smul_mul_assoc, he1v]
      ext j
      apply LBasis.repr.injective
      ext idx
      simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero]
      fin_cases idx
      · fin_cases j
        · exact hcoord0.1
        · exact hcoord0.2.1
        · exact hcoord0.2.2.1
        · exact hcoord0.2.2.2
      · fin_cases j
        · exact hcoord1.1
        · exact hcoord1.2.1
        · exact hcoord1.2.2.1
        · exact hcoord1.2.2.2
    have hle := LinearMap.finrank_le_finrank_of_injective hΦinj
    simp at hle
  -- Step 2: e2 * M * e1 = 0 for all M in T
  have h21 : ∀ M ∈ T, e2 * M * e1 = 0 := by
    let I : Ideal T :=
      { carrier := {x : T | e2 * x.1 * e1 = x.1}
        add_mem' := fun {x y} hx hy => by
          change e2 * (x.1 + y.1) * e1 = x.1 + y.1
          rw [mul_add, add_mul, hx, hy]
        zero_mem' := by change e2 * 0 * e1 = 0; simp
        smul_mem' := fun r x hx => by
          change e2 * (r.1 * x.1) * e1 = r.1 * x.1
          have h12r : e1 * r.1 * e2 = 0 := h12 r.1 r.2
          have hre2 : r.1 * e2 = e2 * r.1 * e2 := by
            calc r.1 * e2 = (e1 + e2) * r.1 * e2 := by rw [e1_add_e2, one_mul]
              _ = e1 * r.1 * e2 + e2 * r.1 * e2 := by rw [add_mul, add_mul]
              _ = 0 + e2 * r.1 * e2 := by rw [h12r]
              _ = e2 * r.1 * e2 := zero_add _
          calc e2 * (r.1 * x.1) * e1 = e2 * (r.1 * (e2 * x.1 * e1)) * e1 := by rw [hx]
            _ = e2 * (r.1 * e2) * x.1 * (e1 * e1) := by simp [mul_assoc]
            _ = e2 * (e2 * r.1 * e2) * x.1 * e1 := by rw [hre2, e1_mul_e1]
            _ = (e2 * e2) * r.1 * e2 * x.1 * e1 := by simp [mul_assoc]
            _ = (e2 * r.1 * e2) * x.1 * e1 := by rw [e2_mul_e2]
            _ = (r.1 * e2) * x.1 * e1 := by rw [← hre2]
            _ = r.1 * (e2 * x.1 * e1) := by simp [mul_assoc]
            _ = r.1 * x.1 := by rw [hx] }
    have hITwo : ∀ x ∈ I, ∀ r : T, x * r ∈ I := by
      intro x hx r
      change e2 * (x.1 * r.1) * e1 = x.1 * r.1
      have h12r : e1 * r.1 * e2 = 0 := h12 r.1 r.2
      have he1r : e1 * r.1 = e1 * r.1 * e1 := by
        calc e1 * r.1 = e1 * r.1 * (e1 + e2) := by rw [e1_add_e2, mul_one]
          _ = e1 * r.1 * e1 + e1 * r.1 * e2 := by rw [mul_add]
          _ = e1 * r.1 * e1 + 0 := by rw [h12r]
          _ = e1 * r.1 * e1 := add_zero _
      calc e2 * (x.1 * r.1) * e1 = e2 * ((e2 * x.1 * e1) * r.1) * e1 := by rw [hx]
        _ = (e2 * e2) * x.1 * (e1 * r.1 * e1) := by simp [mul_assoc]
        _ = e2 * x.1 * (e1 * r.1) := by rw [e2_mul_e2, ← he1r]
        _ = (e2 * x.1 * e1) * r.1 := by simp [mul_assoc]
        _ = x.1 * r.1 := by rw [hx]
    have hISq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
      intro x hx y hy
      apply Subtype.ext
      change x.1 * y.1 = 0
      calc x.1 * y.1 = (e2 * x.1 * e1) * (e2 * y.1 * e1) := by rw [hx, hy]
        _ = e2 * x.1 * (e1 * e2) * y.1 * e1 := by simp [mul_assoc]
        _ = 0 := by rw [e1_mul_e2]; simp
    have hIbot : I = ⊥ := ideal_sq_eq_bot_of_isSemisimpleRing I hITwo hISq
    intro M hMT
    let x : T := ⟨e2 * M * e1, T.mul_mem (T.mul_mem he2T hMT) he1T⟩
    have hxI : x ∈ I := by
      change e2 * (e2 * M * e1) * e1 = e2 * M * e1
      calc e2 * (e2 * M * e1) * e1 = (e2 * e2) * M * (e1 * e1) := by simp [mul_assoc]
        _ = e2 * M * e1 := by rw [e2_mul_e2, e1_mul_e1]
    rw [hIbot] at hxI
    exact congrArg Subtype.val hxI
  -- Step 3: M in T is block diagonal, extract coordinates in K
  have he1_cent : ∀ t : T, t * ⟨e1, he1T⟩ = ⟨e1, he1T⟩ * t := by
    intro t
    apply Subtype.ext
    change t.1 * e1 = e1 * t.1
    have h1 := h12 t.1 t.2
    have h2 := h21 t.1 t.2
    calc t.1 * e1 = (e1 + e2) * t.1 * e1 := by rw [e1_add_e2, one_mul]
      _ = e1 * t.1 * e1 + e2 * t.1 * e1 := by rw [add_mul, add_mul]
      _ = e1 * t.1 * e1 + 0 := by rw [h2]
      _ = e1 * t.1 * e1 + e1 * t.1 * e2 := by rw [h1]
      _ = e1 * t.1 * (e1 + e2) := by rw [← mul_add]
      _ = e1 * t.1 := by rw [e1_add_e2, mul_one]
  have he2_cent : ∀ t : T, t * ⟨e2, he2T⟩ = ⟨e2, he2T⟩ * t := by
    intro t
    apply Subtype.ext
    change t.1 * e2 = e2 * t.1
    have h1 := h12 t.1 t.2
    have h2 := h21 t.1 t.2
    calc t.1 * e2 = (e1 + e2) * t.1 * e2 := by rw [e1_add_e2, one_mul]
      _ = e1 * t.1 * e2 + e2 * t.1 * e2 := by rw [add_mul, add_mul]
      _ = 0 + e2 * t.1 * e2 := by rw [h1]
      _ = e2 * t.1 * e1 + e2 * t.1 * e2 := by rw [h2]
      _ = e2 * t.1 * (e1 + e2) := by rw [← mul_add]
      _ = e2 * t.1 := by rw [e1_add_e2, mul_one]
  have he1_ne : (⟨e1, he1T⟩ : T) ≠ 0 := by
    intro h
    have := congrArg (fun x : T => x.1 0 0) h
    simp [e1] at this
  have he2_ne : (⟨e2, he2T⟩ : T) ≠ 0 := by
    intro h
    have := congrArg (fun x : T => x.1 2 2) h
    simp [e2] at this
  have hscalar_e1 : ∀ x : L, x • e1 ∈ T → ∃ r : K, x = algebraMap K L r := fun x hx =>
    central_elem_in_K T.val Subtype.val_injective x ⟨e1, he1T⟩ he1_ne
      (Subtype.ext e1_mul_e1) he1_cent ⟨⟨x • e1, hx⟩, rfl⟩
  have hscalar_e2 : ∀ x : L, x • e2 ∈ T → ∃ r : K, x = algebraMap K L r := fun x hx =>
    central_elem_in_K T.val Subtype.val_injective x ⟨e2, he2T⟩ he2_ne
      (Subtype.ext e2_mul_e2) he2_cent ⟨⟨x • e2, hx⟩, rfl⟩
  have hmul_s2_in_K : ∀ x : L, (x * sL ^ 2) • e1 ∈ T → ∃ r : K, x = algebraMap K L r := by
    intro x hx
    obtain ⟨r, hr⟩ := hscalar_e1 (x * sL ^ 2) hx
    refine ⟨r / RatFunc.X, ?_⟩
    rw [map_div₀, ← sL_sq, ← hr]
    field_simp [sL_ne_zero]
  intro M hMT
  obtain ⟨a, b, c, d, e, hM⟩ := block_diag_decomp M (h12 M hMT) (h21 M hMT)
  have h2L : ∀ x : L, x + x = 0 := CharTwo.add_self_eq_zero
  have h2A : ∀ X : Mat3L, X + X = 0 := fun X => by ext i j; exact h2L _
  -- Extract e
  have heT : e • e2 ∈ T := by
    have : e2 * M * e2 = e • e2 := by
      rw [hM]
      simp [mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        e2_mul_e1, e2_mul_Im, e2_mul_Jm, e2_mul_IJm, e2_mul_e2]
    rw [← this]
    exact T.mul_mem (T.mul_mem he2T hMT) he2T
  obtain ⟨eK, rfl⟩ := hscalar_e2 e heT
  -- M1 = e1 * M * e1
  let M1 : Mat3L := a • e1 + b • Im + c • Jm + d • IJm
  have hM1T : M1 ∈ T := by
    have : e1 * M * e1 = M1 := by
      rw [hM]
      simp [M1, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        e1_mul_e1, e1_mul_Im, Im_mul_e1, e1_mul_Jm, Jm_mul_e1, e1_mul_IJm, IJm_mul_e1, e1_mul_e2]
    rw [← this]
    exact T.mul_mem (T.mul_mem he1T hMT) he1T
  -- X1 = Im * M1 + M1 * Im = c • Jm + d • IJm
  have hX1 : Im * M1 + M1 * Im = c • Jm + d • IJm := by
    dsimp only [M1]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Im_mul_e1, e1_mul_Im, Im_mul_Im, Im_mul_Jm, Jm_mul_Im, Im_mul_IJm, IJm_mul_Im, smul_add]
    have hzero : ∀ X Y : Mat3L, X + X = 0 := fun X _ => h2A X
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : (2 : L) = 0 := by simpa [one_add_one_eq_two] using h2L 1
    apply sub_eq_zero.mp; ring_nf; simp [h2]
  have hX1T : c • Jm + d • IJm ∈ T := by
    rw [← hX1]; exact T.add_mem (T.mul_mem hImT hM1T) (T.mul_mem hM1T hImT)
  -- X2 = Jm * X1 + X1 * Jm = (d * sL^2) • e1
  have hX2 : Jm * (c • Jm + d • IJm) + (c • Jm + d • IJm) * Jm = (d * sL ^ 2) • e1 := by
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Jm_mul_Jm, Jm_mul_IJm, IJm_mul_Jm, algebra_compatible_smul L (RatFunc.X : K),
      ← sL_sq, smul_smul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : (2 : L) = 0 := by simpa [one_add_one_eq_two] using h2L 1
    apply sub_eq_zero.mp; ring_nf; simp [h2]
  have hX2T : (d * sL ^ 2) • e1 ∈ T := by
    rw [← hX2]; exact T.add_mem (T.mul_mem hJmT hX1T) (T.mul_mem hX1T hJmT)
  obtain ⟨dK, rfl⟩ := hmul_s2_in_K d hX2T
  -- Extract c
  have hcJmT : c • Jm ∈ T := by
    have hdT : algebraMap K L dK • IJm ∈ T := by
      rw [← algebra_compatible_smul L dK IJm]; exact T.smul_mem hIJmT dK
    have : c • Jm = (c • Jm + algebraMap K L dK • IJm) + algebraMap K L dK • IJm := by
      rw [add_assoc, h2A, add_zero]
    rw [this]; exact T.add_mem hX1T hdT
  have hcT : (c * sL ^ 2) • e1 ∈ T := by
    have : (c • Jm) * Jm = (c * sL ^ 2) • e1 := by
      rw [Algebra.smul_mul_assoc, Jm_mul_Jm, algebra_compatible_smul L (RatFunc.X : K), ← sL_sq, smul_smul]
    rw [← this]; exact T.mul_mem hcJmT hJmT
  obtain ⟨cK, rfl⟩ := hmul_s2_in_K c hcT
  -- M2 = a • e1 + b • Im in T
  have hM2T : a • e1 + b • Im ∈ T := by
    have hcdT : algebraMap K L cK • Jm + algebraMap K L dK • IJm ∈ T := hX1T
    have : a • e1 + b • Im = M1 + (algebraMap K L cK • Jm + algebraMap K L dK • IJm) := by
      dsimp only [M1]
      rw [add_assoc (a • e1 + b • Im), add_assoc (a • e1 + b • Im), h2A, add_zero]
    rw [this]; exact T.add_mem hM1T hcdT
  -- Extract b
  have hbT : (b * sL ^ 2) • e1 ∈ T := by
    have h1 : (a • e1 + b • Im) * Jm + Jm * (a • e1 + b • Im) = b • Jm := by
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        e1_mul_Jm, Jm_mul_e1, Im_mul_Jm, Jm_mul_Im, smul_add]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 : (2 : L) = 0 := by simpa [one_add_one_eq_two] using h2L 1
      apply sub_eq_zero.mp; ring_nf; simp [h2]
    have hbJmT : b • Jm ∈ T := by
      rw [← h1]; exact T.add_mem (T.mul_mem hM2T hJmT) (T.mul_mem hJmT hM2T)
    have h2 : (b • Jm) * Jm = (b * sL ^ 2) • e1 := by
      rw [Algebra.smul_mul_assoc, Jm_mul_Jm, algebra_compatible_smul L (RatFunc.X : K), ← sL_sq, smul_smul]
    rw [← h2]; exact T.mul_mem hbJmT hJmT
  obtain ⟨bK, rfl⟩ := hmul_s2_in_K b hbT
  -- Extract a
  have haT : a • e1 ∈ T := by
    have hbImT : algebraMap K L bK • Im ∈ T := by
      rw [← algebra_compatible_smul L bK Im]; exact T.smul_mem hImT bK
    have : a • e1 = (a • e1 + algebraMap K L bK • Im) + algebraMap K L bK • Im := by
      rw [add_assoc, h2A, add_zero]
    rw [this]; exact T.add_mem hM2T hbImT
  obtain ⟨aK, rfl⟩ := hscalar_e1 a haT
  -- Conclude M in S1
  refine ⟨(⟨aK, bK, cK, dK⟩, eK), ?_⟩
  rw [hM]
  simp [S1Map, S1MapFun, algebra_compatible_smul L]

end OMA.P_mo_309428

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309428.main) := by
  intro h
  have heq := h OMA.P_mo_309428.K OMA.P_mo_309428.Mat3L
    OMA.P_mo_309428.S1 OMA.P_mo_309428.S2
    OMA.P_mo_309428.S1_maximal OMA.P_mo_309428.S2_maximal
  rw [OMA.P_mo_309428.S1_finrank, OMA.P_mo_309428.S2_finrank] at heq
  omega

