import OMAStatements.S_mo_261719

open OMA.S_mo_261719 AlgebraicGeometry CategoryTheory Polynomial

namespace OMA.P_mo_261719

noncomputable section

lemma smooth_polynomial (R : Type*) [CommRing R] : Algebra.Smooth R (Polynomial R) := by
  have : Algebra.Smooth R (MvPolynomial PUnit.{1} R) :=
    { formallySmooth := inferInstance
      finitePresentation := inferInstance }
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R PUnit.{1})

lemma smooth_mvPolynomial (n : ℕ) : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ) :=
  { formallySmooth := inferInstance
    finitePresentation := inferInstance }

lemma ufm_mvPolynomial (n : ℕ) : UniqueFactorizationMonoid (MvPolynomial (Fin n) ℂ) := by
  induction n with
  | zero =>
    exact MulEquiv.uniqueFactorizationMonoid
      (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm.toRingEquiv.toMulEquiv inferInstance
  | succ n ih =>
    have : UniqueFactorizationMonoid (MvPolynomial (Fin n) ℂ) := ih
    exact MulEquiv.uniqueFactorizationMonoid
      (MvPolynomial.finSuccEquiv ℂ n).symm.toRingEquiv.toMulEquiv inferInstance

lemma dvd_of_dvd_mul_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {g q u v : R} (huv : IsRelPrime u v)
    (hu : g ∣ q * u) (hv : g ∣ q * v) : g ∣ q := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid R
  have h1 : g ∣ gcd (q * u) (q * v) := dvd_gcd hu hv
  have h2 : g ∣ q * gcd u v := h1.trans (gcd_mul_left' q u v).dvd
  have h3 : IsUnit (gcd u v) := huv (gcd_dvd_left u v) (gcd_dvd_right u v)
  exact h3.dvd_mul_right.mp h2

lemma isRelPrime_C_X_X {A : Type*} [CommRing A] [IsDomain A] :
    IsRelPrime (Polynomial.C (Polynomial.X : Polynomial A) : Polynomial (Polynomial A)) Polynomial.X := by
  intro d hd1 hd2
  rcases hd2 with ⟨r, hr⟩
  rcases Polynomial.prime_X.irreducible.isUnit_or_isUnit hr with hunit | hrunit
  · exact hunit
  · rcases hrunit with ⟨u, rfl⟩
    have hXd : (Polynomial.X : Polynomial (Polynomial A)) ∣ d :=
      ⟨(u⁻¹ : Units _), by rw [hr, mul_assoc, Units.mul_inv, mul_one]⟩
    rcases dvd_trans hXd hd1 with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (0 : Polynomial A)) hq
    simp at hev

section Construction

variable {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]

abbrev BaseR (A : Type) [CommRing A] := Polynomial (Polynomial A)

def c0 : A →+* BaseR A := Polynomial.C.comp Polynomial.C

def uElem : BaseR A := Polynomial.C Polynomial.X

def vElem : BaseR A := Polynomial.X

def vec (f : A) : Fin 3 → BaseR A := ![c0 f, uElem, vElem]

abbrev QuotMod (f : A) : Type := (Fin 3 → BaseR A) ⧸ Submodule.span (BaseR A) {vec f}

instance instIsTorsionFreeQuotMod (f : A) : Module.IsTorsionFree (BaseR A) (QuotMod f) := by
  refine ⟨fun {g} hg x y hxy => ?_⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  have hsub : g • (x - y) ∈ Submodule.span (BaseR A) {vec f} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]
    exact hxy
  rw [Submodule.mem_span_singleton] at hsub
  obtain ⟨q, hq⟩ := hsub
  have h1 : g * (x - y) 1 = q * uElem := by
    have := congrFun hq 1
    simpa [vec, Pi.smul_apply, smul_eq_mul] using this.symm
  have h2 : g * (x - y) 2 = q * vElem := by
    have := congrFun hq 2
    simpa [vec, Pi.smul_apply, smul_eq_mul] using this.symm
  have hdvd : g ∣ q :=
    dvd_of_dvd_mul_of_isRelPrime (isRelPrime_C_X_X (A := A)) ⟨(x - y) 1, h1.symm⟩ ⟨(x - y) 2, h2.symm⟩
  obtain ⟨r, hr⟩ := hdvd
  have hxy_mem : x - y ∈ Submodule.span (BaseR A) {vec f} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    funext i
    have hi := congrFun hq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hr] at hi
    exact mul_left_cancel₀ hg0 (by linear_combination hi)
  rw [Submodule.Quotient.eq]
  exact hxy_mem

def psi0 (f : A) : (Fin 3 → BaseR A) →ₗ[BaseR A] BaseR A where
  toFun x := uElem * x 0 - c0 f * x 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def psi1 (f : A) : (Fin 3 → BaseR A) →ₗ[BaseR A] BaseR A where
  toFun x := vElem * x 0 - c0 f * x 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def psi2 (f : A) : (Fin 3 → BaseR A) →ₗ[BaseR A] BaseR A where
  toFun x := vElem * x 1 - uElem * x 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def xi0 (f : A) : QuotMod f →ₗ[BaseR A] BaseR A :=
  Submodule.liftQ (Submodule.span (BaseR A) {vec f}) (psi0 f) (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change uElem * c0 f - c0 f * uElem = 0
    ring)

def xi1 (f : A) : QuotMod f →ₗ[BaseR A] BaseR A :=
  Submodule.liftQ (Submodule.span (BaseR A) {vec f}) (psi1 f) (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change vElem * c0 f - c0 f * vElem = 0
    ring)

def xi2 (f : A) : QuotMod f →ₗ[BaseR A] BaseR A :=
  Submodule.liftQ (Submodule.span (BaseR A) {vec f}) (psi2 f) (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change vElem * uElem - uElem * vElem = 0
    ring)

def xi (f : A) : Fin 3 → (QuotMod f →ₗ[BaseR A] BaseR A) := ![xi0 f, xi1 f, xi2 f]

lemma xi_rel (f : A) :
    (vElem : BaseR A) • xi0 f + (-(uElem : BaseR A)) • xi1 f + c0 f • xi2 f = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ x =>
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    xi0, xi1, xi2, Submodule.liftQ_apply, psi0, psi1, psi2, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma dvd_X_of_eval_zero {S : Type*} [CommRing S] (p : Polynomial S) (hp : p.eval 0 = 0) :
    Polynomial.X ∣ p := by
  have h := Polynomial.dvd_iff_isRoot.mpr hp
  simpa using h

lemma dual_span {f : A} (hf : f ≠ 0) (α : QuotMod f →ₗ[BaseR A] BaseR A) :
    ∃ p q r : BaseR A, α = p • xi0 f + q • xi1 f + r • xi2 f := by
  let a : BaseR A := α (Submodule.Quotient.mk (Pi.single 0 1))
  let b : BaseR A := α (Submodule.Quotient.mk (Pi.single 1 1))
  let c : BaseR A := α (Submodule.Quotient.mk (Pi.single 2 1))
  have hα_apply : ∀ x : Fin 3 → BaseR A,
      α (Submodule.Quotient.mk x) = a * x 0 + b * x 1 + c * x 2 := by
    intro x
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hx]
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, map_add, map_smul,
      smul_eq_mul]
    ring
  have hrel : c0 f * a + uElem * b + vElem * c = 0 := by
    have h0 : Submodule.Quotient.mk (p := Submodule.span (BaseR A) {vec f}) (vec f) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _))
    have := congrArg α h0
    rw [map_zero, hα_apply] at this
    simpa [vec, mul_comm] using this
  have hrel0 : Polynomial.C f * a.eval 0 + Polynomial.X * b.eval 0 = 0 := by
    have := congrArg (Polynomial.eval (0 : Polynomial A)) hrel
    simpa [c0, uElem, vElem] using this
  have ha00 : (a.eval 0).eval 0 = 0 := by
    have := congrArg (Polynomial.eval (0 : A)) hrel0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero, Polynomial.eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hf
  obtain ⟨p0, hp0⟩ := dvd_X_of_eval_zero (a.eval 0) ha00
  have hb0 : b.eval 0 = -(Polynomial.C f * p0) := by
    have hX : (Polynomial.X : Polynomial A) ≠ 0 := Polynomial.X_ne_zero
    rw [hp0] at hrel0
    have : Polynomial.X * (Polynomial.C f * p0 + b.eval 0) = 0 := by linear_combination hrel0
    have hsum := (mul_eq_zero.mp this).resolve_left hX
    linear_combination hsum
  let p : BaseR A := Polynomial.C p0
  let a' : BaseR A := a - p * uElem
  let b' : BaseR A := b + p * c0 f
  have ha'0 : a'.eval 0 = 0 := by
    simp [a', p, uElem, hp0]
    ring
  have hb'0 : b'.eval 0 = 0 := by
    simp [b', p, c0, hb0]
    ring
  obtain ⟨q, hq⟩ := dvd_X_of_eval_zero a' ha'0
  obtain ⟨r, hr⟩ := dvd_X_of_eval_zero b' hb'0
  have hc : c = -(q * c0 f + r * uElem) := by
    have hrel' : c0 f * a' + uElem * b' + vElem * c = 0 := by
      dsimp [a', b']
      linear_combination hrel
    rw [hq, hr] at hrel'
    have hX : (vElem : BaseR A) ≠ 0 := Polynomial.X_ne_zero
    have : vElem * (q * c0 f + r * uElem + c) = 0 := by
      dsimp [vElem] at hrel' ⊢
      linear_combination hrel'
    have hsum := (mul_eq_zero.mp this).resolve_left hX
    linear_combination hsum
  refine ⟨p, q, r, ?_⟩
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [hα_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    xi0, xi1, xi2, Submodule.liftQ_apply, psi0, psi1, psi2, LinearMap.coe_mk, AddHom.coe_mk]
  have ha : a = p * uElem + q * vElem := by
    dsimp [a', vElem] at hq ⊢
    linear_combination hq
  have hb : b = -p * c0 f + r * vElem := by
    dsimp [b', vElem] at hr ⊢
    linear_combination hr
  rw [ha, hb, hc]
  ring

lemma dual_rel {f : A} {p q r : BaseR A}
    (h : p • xi0 f + q • xi1 f + r • xi2 f = 0) :
    ∃ s : BaseR A, p = s * vElem ∧ q = -(s * uElem) ∧ r = s * c0 f := by
  have h0 : p * uElem + q * vElem = 0 := by
    have := congrArg (fun F => F (Submodule.Quotient.mk (Pi.single 0 1))) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      xi0, xi1, xi2, Submodule.liftQ_apply, psi0, psi1, psi2, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_one, mul_zero, sub_zero, zero_sub] at this
    linear_combination this
  have h1 : -(p * c0 f) + r * vElem = 0 := by
    have := congrArg (fun F => F (Submodule.Quotient.mk (Pi.single 1 1))) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      xi0, xi1, xi2, Submodule.liftQ_apply, psi0, psi1, psi2, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_one, mul_zero, sub_zero, zero_sub] at this
    linear_combination this
  have hp0 : p.eval 0 = 0 := by
    have := congrArg (Polynomial.eval (0 : Polynomial A)) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, uElem, vElem, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, add_zero, Polynomial.eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_right Polynomial.X_ne_zero
  obtain ⟨s, hs⟩ := dvd_X_of_eval_zero p hp0
  have hX : (vElem : BaseR A) ≠ 0 := Polynomial.X_ne_zero
  have hp : p = s * vElem := by
    dsimp [vElem]
    rw [hs, mul_comm]
  have hq : q = -(s * uElem) := by
    rw [hp] at h0
    have : vElem * (s * uElem + q) = 0 := by linear_combination h0
    have hsum := (mul_eq_zero.mp this).resolve_left hX
    linear_combination hsum
  have hr : r = s * c0 f := by
    rw [hp] at h1
    have : vElem * (r - s * c0 f) = 0 := by linear_combination h1
    have hsum := (mul_eq_zero.mp this).resolve_left hX
    linear_combination hsum
  exact ⟨s, hp, hq, hr⟩

end Construction

def piR {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : BaseR A →+* B :=
  φ.comp ((Polynomial.evalRingHom (0 : A)).comp (Polynomial.evalRingHom (0 : Polynomial A)))

lemma piR_c0 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    piR φ (c0 a) = φ a := by
  simp [piR, c0]

lemma piR_u {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : piR φ uElem = 0 := by
  simp [piR, uElem]

lemma piR_v {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : piR φ vElem = 0 := by
  simp [piR, vElem]

section MainEquiv

variable {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
variable [CommRing B]
variable {m : ℕ} (hm : 0 < m) (f : Fin m → A) (hf : ∀ k, f k ≠ 0)
variable (φ : A →+* B) (hφ_surj : Function.Surjective φ)
variable (hker : RingHom.ker φ = Ideal.span (Set.range f))

abbrev TotalE (f : Fin m → A) : Type := (k : Fin m) → (Fin 3 → QuotMod (f k))

instance instModuleTotalE (f : Fin m → A) : Module (BaseR A) (TotalE f) :=
  Pi.module _ _ _

instance instFiniteTotalE (f : Fin m → A) : Module.Finite (BaseR A) (TotalE f) :=
  Module.Finite.pi

def inclE (f : Fin m → A) (k : Fin m) (i : Fin 3) : QuotMod (f k) →ₗ[BaseR A] TotalE f where
  toFun x k' i' :=
    if h : k' = k then
      if i' = i then h ▸ x else 0
    else 0
  map_add' x y := by
    funext k' i'
    by_cases hk : k' = k
    · subst hk
      by_cases hi : i' = i <;> simp [hi]
    · simp [hk]
  map_smul' r x := by
    funext k' i'
    by_cases hk : k' = k
    · subst hk
      by_cases hi : i' = i <;> simp [hi]
    · simp [hk]

lemma sum_inclE (e : TotalE f) :
    e = ∑ k : Fin m, ∑ i : Fin 3, inclE f k i (e k i) := by
  funext k' i'
  simp only [Finset.sum_apply, inclE, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k']
  · rw [Finset.sum_eq_single i']
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h
      exact absurd (Finset.mem_univ i') h
  · intro k _ hk
    simp [hk.symm]
  · intro h
    exact absurd (Finset.mem_univ k') h

def yDual (f : Fin m → A) (k : Fin m) (i j : Fin 3) : Module.Dual (BaseR A) (TotalE f) where
  toFun e := xi (f k) j (e k i)
  map_add' e1 e2 := by simp
  map_smul' r e := by simp

lemma yDual_comp_inclE_same (k : Fin m) (i j : Fin 3) :
    (yDual f k i j).comp (inclE f k i) = xi (f k) j := by
  apply LinearMap.ext
  intro x
  simp [yDual, inclE]

lemma yDual_comp_inclE_ne {k k' : Fin m} {i i' j : Fin 3} (h : k' ≠ k ∨ i' ≠ i) :
    (yDual f k i j).comp (inclE f k' i') = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, yDual, inclE, LinearMap.coe_mk,
    AddHom.coe_mk]
  rcases h with hk | hi
  · have : k ≠ k' := hk.symm
    simp [this]
  · by_cases hk : k = k'
    · subst hk
      have : i ≠ i' := hi.symm
      simp [this]
    · simp [hk]

lemma yDual_rel (f : Fin m → A) (k : Fin m) (i : Fin 3) :
    (vElem : BaseR A) • yDual f k i 0 + (-(uElem : BaseR A)) • yDual f k i 1 +
      c0 (f k) • yDual f k i 2 = 0 := by
  apply LinearMap.ext
  intro e
  change vElem * xi0 (f k) (e k i) + (-uElem) * xi1 (f k) (e k i) +
    c0 (f k) * xi2 (f k) (e k i) = 0
  have h := congrArg (fun F => F (e k i)) (xi_rel (f k))
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] using h

def ySym (f : Fin m → A) (k : Fin m) (i j : Fin 3) :
    SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) :=
  SymmetricAlgebra.ι (BaseR A) (Module.Dual (BaseR A) (TotalE f)) (yDual f k i j)

def Ymat (f : Fin m → A) (k : Fin m) :
    Matrix (Fin 3) (Fin 3) (SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f))) :=
  Matrix.of fun i j => ySym f k i j

def hElem (f : Fin m → A) : SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) :=
  ∏ k : Fin m, (Ymat f k).det

def Zmat (m : ℕ) (B : Type) [CommRing B] (k : Fin m) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m × Fin 3 × Fin 3) B) :=
  Matrix.of fun i j => MvPolynomial.X (k, i, j)

def dElem (m : ℕ) (B : Type) [CommRing B] : MvPolynomial (Fin m × Fin 3 × Fin 3) B :=
  ∏ k : Fin m, (Zmat m B k).det

lemma piR_f (f : Fin m → A) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) : piR φ (c0 (f k)) = 0 := by
  rw [piR_c0]
  have hmem : f k ∈ RingHom.ker φ := by
    rw [hker]
    exact Ideal.subset_span ⟨k, rfl⟩
  exact hmem

def dualToP_comp (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (k : Fin m) (i : Fin 3) (α : QuotMod (f k) →ₗ[BaseR A] BaseR A) :
    MvPolynomial (Fin m × Fin 3 × Fin 3) B :=
  let h := dual_span (hf k) α
  let p := h.choose
  let q := h.choose_spec.choose
  let r := h.choose_spec.choose_spec.choose
  MvPolynomial.C (piR φ p) * MvPolynomial.X (k, i, 0) +
  MvPolynomial.C (piR φ q) * MvPolynomial.X (k, i, 1) +
  MvPolynomial.C (piR φ r) * MvPolynomial.X (k, i, 2)

lemma dualToP_comp_eq (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) (i : Fin 3) {p q r : BaseR A} :
    dualToP_comp f hf φ k i (p • xi0 (f k) + q • xi1 (f k) + r • xi2 (f k)) =
      MvPolynomial.C (piR φ p) * MvPolynomial.X (k, i, 0) +
      MvPolynomial.C (piR φ q) * MvPolynomial.X (k, i, 1) +
      MvPolynomial.C (piR φ r) * MvPolynomial.X (k, i, 2) := by
  unfold dualToP_comp
  set h := dual_span (hf k) (p • xi0 (f k) + q • xi1 (f k) + r • xi2 (f k))
  set p' := h.choose
  set q' := h.choose_spec.choose
  set r' := h.choose_spec.choose_spec.choose
  have heq : p' • xi0 (f k) + q' • xi1 (f k) + r' • xi2 (f k) =
      p • xi0 (f k) + q • xi1 (f k) + r • xi2 (f k) := h.choose_spec.choose_spec.choose_spec.symm
  have hdiff : (p' - p) • xi0 (f k) + (q' - q) • xi1 (f k) + (r' - r) • xi2 (f k) = 0 := by
    apply LinearMap.ext; intro x
    have hx := congrArg (fun F => F x) heq
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at hx ⊢
    linear_combination hx
  obtain ⟨s, hs1, hs2, hs3⟩ := dual_rel hdiff
  have hp : piR φ p' = piR φ p := by
    have := congrArg (piR φ) hs1
    simp only [map_sub, map_mul, piR_v, mul_zero] at this
    exact sub_eq_zero.mp this
  have hq : piR φ q' = piR φ q := by
    have := congrArg (piR φ) hs2
    simp only [map_sub, map_neg, map_mul, piR_u, mul_zero, neg_zero] at this
    exact sub_eq_zero.mp this
  have hr : piR φ r' = piR φ r := by
    have := congrArg (piR φ) hs3
    simp only [map_sub, map_mul, piR_f f φ hker k, mul_zero] at this
    exact sub_eq_zero.mp this
  change MvPolynomial.C (piR φ p') * MvPolynomial.X (k, i, 0) +
    MvPolynomial.C (piR φ q') * MvPolynomial.X (k, i, 1) +
    MvPolynomial.C (piR φ r') * MvPolynomial.X (k, i, 2) = _
  rw [hp, hq, hr]

lemma dualToP_comp_add (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (k : Fin m) (i : Fin 3) (α β : QuotMod (f k) →ₗ[BaseR A] BaseR A) :
    dualToP_comp f hf φ k i (α + β) =
      dualToP_comp f hf φ k i α + dualToP_comp f hf φ k i β := by
  obtain ⟨p1, q1, r1, rfl⟩ := dual_span (hf k) α
  obtain ⟨p2, q2, r2, rfl⟩ := dual_span (hf k) β
  have hsum : (p1 • xi0 (f k) + q1 • xi1 (f k) + r1 • xi2 (f k)) +
      (p2 • xi0 (f k) + q2 • xi1 (f k) + r2 • xi2 (f k)) =
      (p1 + p2) • xi0 (f k) + (q1 + q2) • xi1 (f k) + (r1 + r2) • xi2 (f k) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [hsum, dualToP_comp_eq f hf φ hker, dualToP_comp_eq f hf φ hker, dualToP_comp_eq f hf φ hker]
  simp only [map_add]
  ring

lemma dualToP_comp_smul (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (k : Fin m) (i : Fin 3) (c : BaseR A)
    (α : QuotMod (f k) →ₗ[BaseR A] BaseR A) :
    dualToP_comp f hf φ k i (c • α) =
      MvPolynomial.C (piR φ c) * dualToP_comp f hf φ k i α := by
  obtain ⟨p, q, r, rfl⟩ := dual_span (hf k) α
  have hsmul : c • (p • xi0 (f k) + q • xi1 (f k) + r • xi2 (f k)) =
      (c * p) • xi0 (f k) + (c * q) • xi1 (f k) + (c * r) • xi2 (f k) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [hsmul, dualToP_comp_eq f hf φ hker, dualToP_comp_eq f hf φ hker]
  simp only [map_mul]
  ring

lemma dualToP_comp_zero (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) (i : Fin 3) :
    dualToP_comp f hf φ k i 0 = 0 := by
  have h0 : (0 : QuotMod (f k) →ₗ[BaseR A] BaseR A) =
      (0 : BaseR A) • xi0 (f k) + (0 : BaseR A) • xi1 (f k) + (0 : BaseR A) • xi2 (f k) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]; ring
  rw [h0, dualToP_comp_eq f hf φ hker]
  simp

lemma dualToP_comp_xi (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) (i j : Fin 3) :
    dualToP_comp f hf φ k i (xi (f k) j) = MvPolynomial.X (k, i, j) := by
  fin_cases j
  · change dualToP_comp f hf φ k i (xi (f k) 0) = MvPolynomial.X (k, i, 0)
    have h : xi (f k) 0 = (1 : BaseR A) • xi0 (f k) + (0 : BaseR A) • xi1 (f k) + (0 : BaseR A) • xi2 (f k) := by
      apply LinearMap.ext; intro x
      simp only [xi, Matrix.cons_val_zero, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [h, dualToP_comp_eq f hf φ hker]
    simp
  · change dualToP_comp f hf φ k i (xi (f k) 1) = MvPolynomial.X (k, i, 1)
    have h : xi (f k) 1 = (0 : BaseR A) • xi0 (f k) + (1 : BaseR A) • xi1 (f k) + (0 : BaseR A) • xi2 (f k) := by
      apply LinearMap.ext; intro x
      change xi1 (f k) x = _
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [h, dualToP_comp_eq f hf φ hker]
    simp
  · change dualToP_comp f hf φ k i (xi (f k) 2) = MvPolynomial.X (k, i, 2)
    have h : xi (f k) 2 = (0 : BaseR A) • xi0 (f k) + (0 : BaseR A) • xi1 (f k) + (1 : BaseR A) • xi2 (f k) := by
      apply LinearMap.ext; intro x
      change xi2 (f k) x = _
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [h, dualToP_comp_eq f hf φ hker]
    simp

lemma yDual_span (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (α : Module.Dual (BaseR A) (TotalE f)) :
    ∃ coeff : Fin m → Fin 3 → Fin 3 → BaseR A,
      α = ∑ k : Fin m, ∑ i : Fin 3, ∑ j : Fin 3, coeff k i j • yDual f k i j := by
  have hcomp : ∀ (k : Fin m) (i : Fin 3),
      ∃ c : Fin 3 → BaseR A, α.comp (inclE f k i) = ∑ j : Fin 3, c j • xi (f k) j := by
    intro k i
    obtain ⟨p, q, r, h⟩ := dual_span (hf k) (α.comp (inclE f k i))
    refine ⟨![p, q, r], ?_⟩
    rw [Fin.sum_univ_three]
    simpa [xi] using h
  choose coeff hcoeff using hcomp
  refine ⟨coeff, ?_⟩
  apply LinearMap.ext
  intro e
  conv_lhs => rw [sum_inclE f e]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (fun F => F (e k i)) (hcoeff k i)
  simpa [yDual] using this

def algebraBaseRP (φ : A →+* B) : Algebra (BaseR A) (MvPolynomial (Fin m × Fin 3 × Fin 3) B) :=
  (MvPolynomial.C.comp (piR φ)).toAlgebra

def dualToP (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    letI := algebraBaseRP (m := m) φ
    Module.Dual (BaseR A) (TotalE f) →ₗ[BaseR A] MvPolynomial (Fin m × Fin 3 × Fin 3) B :=
  letI := algebraBaseRP (m := m) φ
  { toFun := fun α => ∑ k : Fin m, ∑ i : Fin 3, dualToP_comp f hf φ k i (α.comp (inclE f k i))
    map_add' := fun α β => by
      simp only [LinearMap.add_comp, dualToP_comp_add f hf φ hker, Finset.sum_add_distrib]
    map_smul' := fun c α => by
      change ∑ k : Fin m, ∑ i : Fin 3, dualToP_comp f hf φ k i ((c • α).comp (inclE f k i)) =
        MvPolynomial.C (piR φ c) *
          ∑ k : Fin m, ∑ i : Fin 3, dualToP_comp f hf φ k i (α.comp (inclE f k i))
      simp only [LinearMap.smul_comp, dualToP_comp_smul f hf φ hker, Finset.mul_sum] }

lemma dualToP_yDual (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) (i j : Fin 3) :
    dualToP f hf φ hker (yDual f k i j) = MvPolynomial.X (k, i, j) := by
  unfold dualToP
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · rw [yDual_comp_inclE_same, dualToP_comp_xi f hf φ hker]
    · intro i' _ hi'
      rw [yDual_comp_inclE_ne f (Or.inr hi'), dualToP_comp_zero f hf φ hker]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [yDual_comp_inclE_ne f (Or.inl hk'), dualToP_comp_zero f hf φ hker]
  · intro h
    exact absurd (Finset.mem_univ k) h

def mapS_to_P (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    letI := algebraBaseRP (m := m) φ
    SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) →ₐ[BaseR A]
      MvPolynomial (Fin m × Fin 3 × Fin 3) B :=
  letI := algebraBaseRP (m := m) φ
  SymmetricAlgebra.lift (dualToP f hf φ hker)

lemma mapS_to_P_ySym (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (k : Fin m) (i j : Fin 3) :
    mapS_to_P f hf φ hker (ySym f k i j) = MvPolynomial.X (k, i, j) := by
  let _ := algebraBaseRP (m := m) φ
  change SymmetricAlgebra.lift (dualToP f hf φ hker)
    (SymmetricAlgebra.ι (BaseR A) (Module.Dual (BaseR A) (TotalE f)) (yDual f k i j)) =
    MvPolynomial.X (k, i, j)
  rw [SymmetricAlgebra.lift_ι_apply, dualToP_yDual]

lemma mapS_to_P_hElem (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    mapS_to_P f hf φ hker (hElem f) = dElem m B := by
  let _ := algebraBaseRP (m := m) φ
  unfold hElem dElem
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Matrix.det_fin_three, Ymat, Zmat, mapS_to_P_ySym]

def mapLocF (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    Localization.Away (hElem f) →+* Localization.Away (dElem m B) :=
  letI := algebraBaseRP (m := m) φ
  IsLocalization.Away.lift (hElem f)
    (g := (algebraMap (MvPolynomial (Fin m × Fin 3 × Fin 3) B)
      (Localization.Away (dElem m B))).comp (mapS_to_P f hf φ hker).toRingHom)
    (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapS_to_P_hElem]
      exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (dElem m B)) (dElem m B))

lemma mapLocF_algebraMap_S (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (x : SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f))) :
    mapLocF f hf φ hker (algebraMap _ (Localization.Away (hElem f)) x) =
      algebraMap _ (Localization.Away (dElem m B)) (mapS_to_P f hf φ hker x) := by
  let _ := algebraBaseRP (m := m) φ
  simp [mapLocF, IsLocalization.Away.lift_eq]

set_option maxHeartbeats 800000 in
lemma ιW_kill_relations (hm : 0 < m) (f : Fin m → A) :
    let ιW : BaseR A →+* Localization.Away (hElem f) :=
      (algebraMap (SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)))
        (Localization.Away (hElem f))).comp (algebraMap (BaseR A) _)
    ιW vElem = 0 ∧ ιW uElem = 0 ∧ ∀ k : Fin m, ιW (c0 (f k)) = 0 := by
  intro ιW
  have hall : ∀ k : Fin m, ιW vElem = 0 ∧ ιW (-uElem) = 0 ∧ ιW (c0 (f k)) = 0 := by
    intro k
    let W := Localization.Away (hElem f)
    let toW : SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) →+* W :=
      algebraMap _ W
    let M : Matrix (Fin 3) (Fin 3) W := (Ymat f k).map toW
    have hdet_unit : IsUnit M.det := by
      have hh : IsUnit (toW (hElem f)) := IsLocalization.Away.algebraMap_isUnit (hElem f)
      have hprod : toW (hElem f) = ∏ k' : Fin m, ((Ymat f k').map toW).det := by
        change toW (∏ k' : Fin m, (Ymat f k').det) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun k' _ => ?_
        simp [Matrix.det_fin_three, Ymat]
      rw [hprod] at hh
      exact isUnit_of_dvd_unit
        (Finset.dvd_prod_of_mem (fun k' => ((Ymat f k').map toW).det) (Finset.mem_univ k)) hh
    let w : Fin 3 → W := ![ιW vElem, ιW (-uElem), ιW (c0 (f k))]
    have hMw : M.mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, M, w, Matrix.map_apply,
        Ymat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hrel := congrArg (fun z => toW (SymmetricAlgebra.ι (BaseR A) (Module.Dual (BaseR A) (TotalE f)) z))
        (yDual_rel f k i)
      simp only [map_add, map_smul, map_zero, Algebra.smul_def, map_mul] at hrel
      change toW (ySym f k i 0) * ιW vElem + toW (ySym f k i 1) * ιW (-uElem) +
        toW (ySym f k i 2) * ιW (c0 (f k)) = 0
      rw [mul_comm (toW (ySym f k i 0)), mul_comm (toW (ySym f k i 1)),
        mul_comm (toW (ySym f k i 2))]
      exact hrel
    have hdetw : M.det • w = 0 := by
      have h1 : M.adjugate.mulVec (M.mulVec w) = 0 := by rw [hMw, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hw0 : w = 0 := by
      ext j
      have hj := congrFun hdetw j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact hdet_unit.mul_right_eq_zero.mp hj
    exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2⟩
  let k0 : Fin m := ⟨0, hm⟩
  refine ⟨(hall k0).1, ?_, fun k => (hall k).2.2⟩
  have hneg := (hall k0).2.1
  rw [map_neg, neg_eq_zero] at hneg
  exact hneg

def gB_to_W (hm : 0 < m) (f : Fin m → A) (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) : B →+* Localization.Away (hElem f) :=
  let ιW : BaseR A →+* Localization.Away (hElem f) :=
    (algebraMap (SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)))
      (Localization.Away (hElem f))).comp (algebraMap (BaseR A) _)
  let gA : A →+* Localization.Away (hElem f) := ιW.comp c0
  have hle : RingHom.ker φ ≤ RingHom.ker gA := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact (ιW_kill_relations hm f).2.2 k
  let eQ : A ⧸ RingHom.ker φ ≃+* B := RingHom.quotientKerEquivOfSurjective hφ_surj
  (Ideal.Quotient.lift (RingHom.ker φ) gA fun a ha => hle ha).comp eQ.symm.toRingHom

lemma gB_to_W_comp_phi (hm : 0 < m) (f : Fin m → A) (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) (a : A) :
    gB_to_W hm f φ hφ_surj hker (φ a) =
      algebraMap (SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)))
        (Localization.Away (hElem f)) (algebraMap (BaseR A) _ (c0 a)) := by
  let ιW : BaseR A →+* Localization.Away (hElem f) :=
    (algebraMap (SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)))
      (Localization.Away (hElem f))).comp (algebraMap (BaseR A) _)
  let gA : A →+* Localization.Away (hElem f) := ιW.comp c0
  have hle : ∀ x ∈ RingHom.ker φ, gA x = 0 := by
    intro x hx
    have hsub : RingHom.ker φ ≤ RingHom.ker gA := by
      rw [hker, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact (ιW_kill_relations hm f).2.2 k
    exact hsub hx
  have heq : (RingHom.quotientKerEquivOfSurjective hφ_surj).symm (φ a) = Ideal.Quotient.mk _ a := by
    apply (RingHom.quotientKerEquivOfSurjective hφ_surj).injective
    simp
  exact congrArg (Ideal.Quotient.lift (RingHom.ker φ) gA hle) heq

def mapP_to_W (hm : 0 < m) (f : Fin m → A) (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    MvPolynomial (Fin m × Fin 3 × Fin 3) B →+* Localization.Away (hElem f) :=
  MvPolynomial.eval₂Hom (gB_to_W hm f φ hφ_surj hker)
    (fun x => algebraMap _ (Localization.Away (hElem f)) (ySym f x.1 x.2.1 x.2.2))

lemma mapP_to_W_dElem (hm : 0 < m) (f : Fin m → A) (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    mapP_to_W hm f φ hφ_surj hker (dElem m B) =
      algebraMap _ (Localization.Away (hElem f)) (hElem f) := by
  change mapP_to_W hm f φ hφ_surj hker (∏ k : Fin m, (Zmat m B k).det) =
    algebraMap _ (Localization.Away (hElem f)) (∏ k : Fin m, (Ymat f k).det)
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Matrix.det_fin_three, Zmat, Ymat, mapP_to_W]

def mapLocG (hm : 0 < m) (f : Fin m → A) (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    Localization.Away (dElem m B) →+* Localization.Away (hElem f) :=
  IsLocalization.Away.lift (dElem m B) (g := mapP_to_W hm f φ hφ_surj hker) (by
    rw [mapP_to_W_dElem]
    exact IsLocalization.Away.algebraMap_isUnit (hElem f))

lemma mapLocG_algebraMap_P (hm : 0 < m) (f : Fin m → A) (φ : A →+* B)
    (hφ_surj : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (p : MvPolynomial (Fin m × Fin 3 × Fin 3) B) :
    mapLocG hm f φ hφ_surj hker (algebraMap _ (Localization.Away (dElem m B)) p) =
      mapP_to_W hm f φ hφ_surj hker p := by
  simp [mapLocG, IsLocalization.Away.lift_eq]

lemma mapLocF_comp_mapLocG (hm : 0 < m) (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hφ_surj : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    (mapLocF f hf φ hker).comp (mapLocG hm f φ hφ_surj hker) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dElem m B))
  apply MvPolynomial.ringHom_ext
  · intro b
    obtain ⟨a, rfl⟩ := hφ_surj b
    simp only [RingHom.comp_apply, RingHom.id_apply, mapLocG_algebraMap_P, mapP_to_W,
      MvPolynomial.eval₂Hom_C, gB_to_W_comp_phi, mapLocF_algebraMap_S]
    let _ := algebraBaseRP (m := m) φ
    have hcomm : mapS_to_P f hf φ hker (algebraMap (BaseR A) _ (c0 a)) = MvPolynomial.C (φ a) := by
      rw [AlgHom.commutes]
      change MvPolynomial.C (piR φ (c0 a)) = MvPolynomial.C (φ a)
      rw [piR_c0]
    rw [hcomm]
  · intro x
    simp only [RingHom.comp_apply, RingHom.id_apply, mapLocG_algebraMap_P, mapP_to_W,
      MvPolynomial.eval₂Hom_X', mapLocF_algebraMap_S, mapS_to_P_ySym]

set_option maxHeartbeats 800000 in
lemma mapLocG_comp_mapLocF (hm : 0 < m) (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hφ_surj : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    (mapLocG hm f φ hφ_surj hker).comp (mapLocF f hf φ hker) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (hElem f))
  let toW : SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) →+*
      Localization.Away (hElem f) :=
    algebraMap _ (Localization.Away (hElem f))
  let L : SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f)) →+*
      Localization.Away (hElem f) :=
    ((mapLocG hm f φ hφ_surj hker).comp (mapLocF f hf φ hker)).comp toW
  change L = toW
  have hBase : L.comp (algebraMap (BaseR A) _) = toW.comp (algebraMap (BaseR A) _) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext a
        simp only [RingHom.comp_apply, L, toW]
        change mapLocG hm f φ hφ_surj hker
          (mapLocF f hf φ hker
            (algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ (c0 a)))) =
          algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ (c0 a))
        rw [mapLocF_algebraMap_S]
        let _ := algebraBaseRP (m := m) φ
        have hcomm : mapS_to_P f hf φ hker (algebraMap (BaseR A) _ (c0 a)) =
            MvPolynomial.C (φ a) := by
          rw [AlgHom.commutes]
          change MvPolynomial.C (piR φ (c0 a)) = MvPolynomial.C (φ a)
          rw [piR_c0]
        rw [hcomm, mapLocG_algebraMap_P]
        simp [mapP_to_W, gB_to_W_comp_phi]
      · simp only [RingHom.comp_apply, L, toW]
        change mapLocG hm f φ hφ_surj hker
          (mapLocF f hf φ hker
            (algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ uElem))) =
          algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ uElem)
        rw [mapLocF_algebraMap_S]
        let _ := algebraBaseRP (m := m) φ
        have hcomm : mapS_to_P f hf φ hker (algebraMap (BaseR A) _ uElem) = 0 := by
          rw [AlgHom.commutes]
          change MvPolynomial.C (piR φ uElem) = 0
          rw [piR_u, map_zero]
        rw [hcomm, map_zero, map_zero]
        exact (ιW_kill_relations hm f).2.1.symm
    · simp only [RingHom.comp_apply, L, toW]
      change mapLocG hm f φ hφ_surj hker
        (mapLocF f hf φ hker
          (algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ vElem))) =
        algebraMap _ (Localization.Away (hElem f)) (algebraMap (BaseR A) _ vElem)
      rw [mapLocF_algebraMap_S]
      let _ := algebraBaseRP (m := m) φ
      have hcomm : mapS_to_P f hf φ hker (algebraMap (BaseR A) _ vElem) = 0 := by
        rw [AlgHom.commutes]
        change MvPolynomial.C (piR φ vElem) = 0
        rw [piR_v, map_zero]
      rw [hcomm, map_zero, map_zero]
      exact (ιW_kill_relations hm f).1.symm
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    exact RingHom.congr_fun hBase r
  | ι α =>
    obtain ⟨coeff, rfl⟩ := yDual_span f hf α
    simp only [map_sum, map_smul, Algebra.smul_def, map_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · exact RingHom.congr_fun hBase (coeff k i j)
    · simp only [RingHom.comp_apply, L, toW]
      change mapLocG hm f φ hφ_surj hker
        (mapLocF f hf φ hker (algebraMap _ (Localization.Away (hElem f)) (ySym f k i j))) =
        algebraMap _ (Localization.Away (hElem f)) (ySym f k i j)
      rw [mapLocF_algebraMap_S, mapS_to_P_ySym, mapLocG_algebraMap_P]
      simp [mapP_to_W]
  | mul x y hx hy =>
    simp only [map_mul, hx, hy]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

def equivLoc (hm : 0 < m) (f : Fin m → A) (hf : ∀ k, f k ≠ 0) (φ : A →+* B)
    (hφ_surj : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    Localization.Away (hElem f) ≃+* Localization.Away (dElem m B) :=
  { toFun := mapLocF f hf φ hker
    invFun := mapLocG hm f φ hφ_surj hker
    left_inv := fun x =>
      RingHom.congr_fun (mapLocG_comp_mapLocF hm f hf φ hφ_surj hker) x
    right_inv := fun x =>
      RingHom.congr_fun (mapLocF_comp_mapLocG hm f hf φ hφ_surj hker) x
    map_mul' := map_mul (mapLocF f hf φ hker)
    map_add' := map_add (mapLocF f hf φ hker) }

end MainEquiv

lemma smooth_localization_dElem (m : ℕ) (B : Type) [CommRing B] :
    Algebra.Smooth B (Localization.Away (dElem m B)) := by
  let P := MvPolynomial (Fin m × Fin 3 × Fin 3) B
  have : Algebra.Smooth B P :=
    { formallySmooth := inferInstance
      finitePresentation := inferInstance }
  have : Algebra.Smooth P (Localization.Away (dElem m B)) :=
    Algebra.Smooth.of_isLocalization_Away (dElem m B)
  exact Algebra.Smooth.comp B P (Localization.Away (dElem m B))

def section_dElem (m : ℕ) (B : Type) [CommRing B] :
    Localization.Away (dElem m B) →+* B :=
  let s0 : MvPolynomial (Fin m × Fin 3 × Fin 3) B →+* B :=
    MvPolynomial.eval₂Hom (RingHom.id B) fun x => if x.2.1 = x.2.2 then (1 : B) else 0
  have hd : s0 (dElem m B) = 1 := by
    unfold dElem
    rw [map_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [RingHom.map_det s0]
    have hmat : s0.mapMatrix (Zmat m B k) = (1 : Matrix (Fin 3) (Fin 3) B) := by
      ext i j
      simp [Zmat, s0, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  IsLocalization.Away.lift (dElem m B) (g := s0) (by rw [hd]; exact isUnit_one)

lemma section_dElem_algebraMap (m : ℕ) (B : Type) [CommRing B] (b : B) :
    section_dElem m B (algebraMap B (Localization.Away (dElem m B)) b) = b := by
  change section_dElem m B
    (algebraMap (MvPolynomial (Fin m × Fin 3 × Fin 3) B) (Localization.Away (dElem m B))
      (MvPolynomial.C b)) = b
  simp [section_dElem, IsLocalization.Away.lift_eq]

lemma smooth_SpecMap_of_ringEquiv_comp_smooth {B W T : Type} [CommRing B] [CommRing W] [CommRing T]
    [Algebra B T] [Algebra.Smooth B T] (e : W ≃+* T) :
    Smooth (Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (algebraMap B T)))) := by
  have hcomp :
      Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (algebraMap B T))) =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap B T)) := by
    rw [← Spec.map_comp]
    rfl
  rw [hcomp]
  have : IsIso (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom e.toRingHom), ?_, ?_⟩⟩
    · rw [← Spec.map_comp]
      have : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
        ext x; simp
      rw [this, Spec.map_id]
    · rw [← Spec.map_comp]
      have : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
        ext x; simp
      rw [this, Spec.map_id]
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap B T))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.smooth_algebraMap (R := B) (S := T)).mpr inferInstance
  exact AlgebraicGeometry.smooth_comp _ _

lemma smooth_baseR (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] :
    Algebra.Smooth ℂ (BaseR A) := by
  have : Algebra.Smooth A (Polynomial A) := smooth_polynomial A
  have : Algebra.Smooth ℂ (Polynomial A) := Algebra.Smooth.comp ℂ A (Polynomial A)
  have : Algebra.Smooth (Polynomial A) (Polynomial (Polynomial A)) := smooth_polynomial (Polynomial A)
  exact Algebra.Smooth.comp ℂ (Polynomial A) (Polynomial (Polynomial A))

lemma realized_of_ker_eq_bot {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ.toRingHom = ⊥) :
    RealizedSingularityTypes B := by
  have hφ_inj : Function.Injective φ :=
    (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr hker
  let eRB : A ≃+* B := RingEquiv.ofBijective φ.toRingHom ⟨hφ_inj, hφ_surj⟩
  refine ⟨CommRingCat.of A, inferInstance, inferInstance, inferInstance,
    ModuleCat.of A PUnit, Module.finitePresentation_of_finite A PUnit,
    ⟨fun {_} _ _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
  let S := SymmetricAlgebra A (Module.Dual A PUnit)
  have hDualSub : Subsingleton (Module.Dual A PUnit) := ⟨fun f g => by
    ext ⟨⟩
    rw [show (PUnit.unit : PUnit) = 0 from rfl, map_zero, map_zero]⟩
  let eSR : S ≃+* A :=
    { toFun := SymmetricAlgebra.algebraMapInv
      invFun := algebraMap A S
      left_inv := fun x => by
        induction x using SymmetricAlgebra.induction with
        | algebraMap r =>
          exact congrArg (algebraMap A S)
            (SymmetricAlgebra.algebraMap_leftInverse (R := A) (M := Module.Dual A PUnit) r)
        | ι α =>
          have hα : α = 0 := Subsingleton.elim α 0
          subst hα
          simp
        | mul x y hx hy => simp [map_mul, hx, hy]
        | add x y hx hy => simp [map_add, hx, hy]
      right_inv := fun r =>
        SymmetricAlgebra.algebraMap_leftInverse (R := A) (M := Module.Dual A PUnit) r
      map_mul' := map_mul _
      map_add' := map_add _ }
  let eSB : S ≃+* B := eSR.trans eRB
  refine ⟨Spec (CommRingCat.of S), 𝟙 _,
    Spec.map (CommRingCat.ofHom eSB.symm.toRingHom),
    Spec.map (CommRingCat.ofHom eSB.toRingHom), inferInstance, ?_, ?_⟩
  · have : IsIso (Spec.map (CommRingCat.ofHom eSB.symm.toRingHom)) := by
      refine ⟨⟨Spec.map (CommRingCat.ofHom eSB.toRingHom), ?_, ?_⟩⟩
      · rw [← Spec.map_comp]
        have : CommRingCat.ofHom eSB.toRingHom ≫ CommRingCat.ofHom eSB.symm.toRingHom = 𝟙 _ := by
          ext x; simp
        rw [this, Spec.map_id]
      · rw [← Spec.map_comp]
        have : CommRingCat.ofHom eSB.symm.toRingHom ≫ CommRingCat.ofHom eSB.toRingHom = 𝟙 _ := by
          ext x; simp
        rw [this, Spec.map_id]
    infer_instance
  · rw [← Spec.map_comp]
    have : CommRingCat.ofHom eSB.symm.toRingHom ≫ CommRingCat.ofHom eSB.toRingHom = 𝟙 _ := by
      ext x; simp
    rw [this, Spec.map_id]

lemma realized_of_generators {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B]
    {m : ℕ} (hm : 0 < m) (f : Fin m → A) (hf : ∀ k, f k ≠ 0)
    (φ : A →+* B) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    RealizedSingularityTypes B := by
  have : Algebra.Smooth ℂ (BaseR A) := smooth_baseR A
  let S := SymmetricAlgebra (BaseR A) (Module.Dual (BaseR A) (TotalE f))
  let W_ring := Localization.Away (hElem f)
  let T := Localization.Away (dElem m B)
  let e : W_ring ≃+* T := equivLoc hm f hf φ hφ_surj hker
  have : Algebra.Smooth B T := smooth_localization_dElem m B
  let sec : T →+* B := section_dElem m B
  refine ⟨CommRingCat.of (BaseR A), inferInstance, inferInstance, inferInstance,
    ModuleCat.of (BaseR A) (TotalE f),
    Module.finitePresentation_of_finite (BaseR A) (TotalE f),
    (inferInstance : Module.IsTorsionFree (BaseR A) (TotalE f)),
    Spec (CommRingCat.of W_ring),
    Spec.map (CommRingCat.ofHom (algebraMap S W_ring)),
    Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (algebraMap B T))),
    Spec.map (CommRingCat.ofHom (sec.comp e.toRingHom)),
    inferInstance,
    smooth_SpecMap_of_ringEquiv_comp_smooth e, ?_⟩
  rw [← Spec.map_comp]
  have hsec :
      CommRingCat.ofHom (e.symm.toRingHom.comp (algebraMap B T)) ≫
        CommRingCat.ofHom (sec.comp e.toRingHom) = 𝟙 _ := by
    ext b
    change sec (e (e.symm (algebraMap B T b))) = b
    rw [e.apply_symm_apply]
    exact section_dElem_algebraMap m B b
  rw [hsec, Spec.map_id]

end

end OMA.P_mo_261719

theorem OMA.solution : type_of% @OMA.S_mo_261719.main := by
  intro B _ _ _
  classical
  obtain ⟨n, φ, hφ_surj⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ) (S := B)).mp inferInstance
  have : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ) := OMA.P_mo_261719.smooth_mvPolynomial n
  have : UniqueFactorizationMonoid (MvPolynomial (Fin n) ℂ) := OMA.P_mo_261719.ufm_mvPolynomial n
  by_cases hker0 : RingHom.ker φ.toRingHom = ⊥
  · exact OMA.P_mo_261719.realized_of_ker_eq_bot φ hφ_surj hker0
  · obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker φ.toRingHom)
    let s' : Finset (MvPolynomial (Fin n) ℂ) := s.filter (· ≠ 0)
    have hs'_span : Ideal.span (s' : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker φ.toRingHom := by
      rw [← hs]
      refine le_antisymm (Ideal.span_mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)) ?_
      rw [Ideal.span_le]
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · exact Ideal.subset_span (Finset.mem_filter.mpr ⟨hx, hx0⟩)
    have hs'_ne : s'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.coe_empty, Ideal.span_empty] at hs'_span
      exact hker0 hs'_span.symm
    let m : ℕ := s'.card
    have hm : 0 < m := Finset.card_pos.mpr hs'_ne
    let f : Fin m → MvPolynomial (Fin n) ℂ := fun k => (s'.equivFin.symm k).1
    have hf : ∀ k, f k ≠ 0 := fun k => (Finset.mem_filter.mp (s'.equivFin.symm k).2).2
    have hrange : Set.range f = (s' : Set (MvPolynomial (Fin n) ℂ)) := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact (s'.equivFin.symm k).2
      · intro hx
        exact ⟨s'.equivFin ⟨x, hx⟩, by simp [f]⟩
    have hker : RingHom.ker φ.toRingHom = Ideal.span (Set.range f) := by
      rw [hrange, hs'_span]
    exact OMA.P_mo_261719.realized_of_generators hm f hf φ.toRingHom hφ_surj hker
