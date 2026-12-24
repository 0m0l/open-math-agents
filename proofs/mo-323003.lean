import OMAStatements.S_mo_323003

noncomputable section

open OMA.S_mo_323003

namespace OMA.P_mo_323003

/-- The free rank-three algebra with basis (1,x,y) and products (x^2=e y),
(xy=y^2=0). -/
structure Thick {A : Type} (e : A) where
  a : A
  b : A
  c : A

namespace Thick

variable {A : Type} {e : A}

lemma ext {x y : Thick e} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) : x = y := by cases x; cases y; congr

variable [CommRing A]

section

local instance : Zero (Thick e) := ⟨⟨0, 0, 0⟩⟩
local instance : One (Thick e) := ⟨⟨1, 0, 0⟩⟩
local instance : Add (Thick e) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
local instance : Neg (Thick e) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
local instance : Mul (Thick e) :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a,
    x.a * y.c + x.c * y.a + e * x.b * y.b⟩⟩

@[simp] lemma a_zero : (0 : Thick e).a = 0 := rfl
@[simp] lemma b_zero : (0 : Thick e).b = 0 := rfl
@[simp] lemma c_zero : (0 : Thick e).c = 0 := rfl
@[simp] lemma a_one : (1 : Thick e).a = 1 := rfl
@[simp] lemma b_one : (1 : Thick e).b = 0 := rfl
@[simp] lemma c_one : (1 : Thick e).c = 0 := rfl
@[simp] lemma a_add (x y : Thick e) : (x + y).a = x.a + y.a := rfl
@[simp] lemma b_add (x y : Thick e) : (x + y).b = x.b + y.b := rfl
@[simp] lemma c_add (x y : Thick e) : (x + y).c = x.c + y.c := rfl
@[simp] lemma a_mul (x y : Thick e) : (x * y).a = x.a * y.a := rfl
@[simp] lemma b_mul (x y : Thick e) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma c_mul (x y : Thick e) :
    (x * y).c = x.a * y.c + x.c * y.a + e * x.b * y.b := rfl

@[simp] lemma a_neg (x : Thick e) : (-x).a = -x.a := rfl
@[simp] lemma b_neg (x : Thick e) : (-x).b = -x.b := rfl
@[simp] lemma c_neg (x : Thick e) : (-x).c = -x.c := rfl

instance : CommRing (Thick e) := by
  apply CommRing.ofMinimalAxioms <;> intros <;> apply ext <;> simp <;> ring

end

@[simp] lemma a_sub (x y : Thick e) : (x - y).a = x.a - y.a := by simp only [sub_eq_add_neg]; rfl
@[simp] lemma b_sub (x y : Thick e) : (x - y).b = x.b - y.b := by simp only [sub_eq_add_neg]; rfl
@[simp] lemma c_sub (x y : Thick e) : (x - y).c = x.c - y.c := by simp only [sub_eq_add_neg]; rfl
def scalar (e : A) : A →+* Thick e where
  toFun r := ⟨r, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' r s := by apply Thick.ext <;> simp
  map_mul' r s := by apply Thick.ext <;> simp

def changeCoeffs {A' : Type} [CommRing A'] {e' : A'} (f : A →+* A')
    (hf : f e = e') : Thick e →+* Thick e' where
  toFun q := ⟨f q.a, f q.b, f q.c⟩
  map_zero' := by apply Thick.ext <;> simp
  map_one' := by apply Thick.ext <;> simp
  map_add' q r := by apply Thick.ext <;> simp
  map_mul' q r := by apply Thick.ext <;> simp [hf]

lemma cube_eq_zero {q : Thick e} (hq : q.a = 0) : q ^ 3 = 0 := by
  apply Thick.ext <;> simp [pow_succ, hq]

end Thick

open TrivSqZeroExt

abbrev R := DualNumber ℂ
abbrev eps : R := DualNumber.eps
abbrev A := Polynomial R
abbrev E : A := Polynomial.C eps
abbrev B := Thick E

noncomputable def liftC : ℂ →+* R := algebraMap ℂ R
noncomputable def liftP : ℂ →+* A := Polynomial.C.comp liftC

noncomputable instance : Algebra R B :=
  ((Thick.scalar E).comp Polynomial.C).toAlgebra

noncomputable instance : Algebra ℂ B :=
  ((algebraMap R B).comp liftC).toAlgebra

instance : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := B) fun _ => rfl

noncomputable def c : ℂ →+* B := algebraMap ℂ B
noncomputable def baseC : R →+* B := algebraMap R B

noncomputable def x : B := ⟨0, 1, 0⟩
noncomputable def y : B := ⟨0, 0, 1⟩
noncomputable def t : B := (Thick.scalar E) Polynomial.X

noncomputable def coords : Fin 3 → B := ![x, y, t]

@[simp] lemma liftC_fst (r : ℂ) : (liftC r).fst = r := rfl
@[simp] lemma liftC_snd (r : ℂ) : (liftC r).snd = 0 := rfl

lemma scalar_apply (r : A) : Thick.scalar E r = ⟨r, 0, 0⟩ := rfl

lemma baseScalar_apply (r : R) :
    baseC r = ⟨Polynomial.C r, 0, 0⟩ := rfl

lemma c_apply (r : ℂ) : c r = ⟨liftP r, 0, 0⟩ := rfl

lemma x_cube : x ^ 3 = 0 := Thick.cube_eq_zero rfl

lemma closedEmbedding :
    Function.Surjective (MvPolynomial.aeval (R := R) coords) := by
  let f := MvPolynomial.aeval (R := R) coords
  let S : Subalgebra R B := f.range
  have hx : x ∈ S := ⟨MvPolynomial.X 0, MvPolynomial.aeval_X _ _⟩
  have hy : y ∈ S := ⟨MvPolynomial.X 1, MvPolynomial.aeval_X _ _⟩
  have ht : t ∈ S := ⟨MvPolynomial.X 2, MvPolynomial.aeval_X _ _⟩
  have hscalar : ∀ r : A, Thick.scalar E r ∈ S := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem ht n)
  intro q
  have h := S.add_mem (S.add_mem (hscalar q.a) (S.mul_mem (hscalar q.b) hx))
    (S.mul_mem (hscalar q.c) hy)
  have heq : Thick.scalar E q.a + Thick.scalar E q.b * x + Thick.scalar E q.c * y = q := by
    apply Thick.ext <;> simp [scalar_apply, x, y]
  exact heq ▸ h

lemma familyFlat : Module.Flat R B := by
  let l : B ≃ₗ[R] A × A × A :=
    { toFun := fun q => (q.a, q.b, q.c)
      invFun := fun q => ⟨q.1, q.2.1, q.2.2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun q => by cases q; rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r q
        change (((r • q).a, (r • q).b, (r • q).c) : A × A × A) =
          (r • q.a, r • q.b, r • q.c)
        simp only [Algebra.smul_def]
        change (((baseC r * q).a, (baseC r * q).b, (baseC r * q).c) : A × A × A) =
          (Polynomial.C r * q.a, Polynomial.C r * q.b, Polynomial.C r * q.c)
        simp [baseScalar_apply] }
  exact Module.Flat.of_linearEquiv l

noncomputable def reducedMap : B →+* Polynomial ℂ :=
  (Polynomial.mapRingHom ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).comp
    { toFun := Thick.a
      map_zero' := rfl
      map_one' := rfl
      map_add' := Thick.a_add
      map_mul' := Thick.a_mul }

lemma reducedSurj : Function.Surjective reducedMap := by
  intro f
  have h : Function.Surjective ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) :=
    fun r => ⟨liftC r, rfl⟩
  obtain ⟨g, hg⟩ := Polynomial.map_surjective _ h f
  exact ⟨Thick.scalar E g, hg⟩

lemma reducedKer (q : B) (hq : reducedMap q = 0) : IsNilpotent q := by
  have h (n : ℕ) : (q.a.coeff n).fst = 0 := by
    simpa [reducedMap, Polynomial.coeff_map] using
      congrArg (fun p : Polynomial ℂ => p.coeff n) hq
  have hs : q.a ^ 2 = 0 := by
    rw [pow_two]
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro i _
    ext <;> simp [h]
  refine ⟨6, ?_⟩
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
  exact Thick.cube_eq_zero (by simpa [pow_two] using hs)

lemma baseUnique (s r : PrimeSpectrum R) : s = r := by
  apply PrimeSpectrum.ext
  ext a
  have h (q : PrimeSpectrum R) : a ∈ q.asIdeal ↔ a.fst = 0 := by
    constructor
    · intro ha
      by_contra hk
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hk)))
    · intro ha
      obtain ⟨k, hk⟩ := (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr
        (⟨1, by simpa using ha⟩) : IsNilpotent a)
      exact q.isPrime.mem_of_pow_mem k (hk.symm ▸ q.asIdeal.zero_mem)
  rw [h s, h r]

lemma curveFiber (s : PrimeSpectrum R) : Order.krullDim (FiberPrimes (B := B) s) = 1 := by
  let e := Ideal.primeSpectrumOrderIsoZeroLocusOfSurj reducedMap reducedSurj rfl
  let d : PrimeSpectrum.zeroLocus (RingHom.ker reducedMap) ≃o FiberPrimes (B := B) s :=
    { toFun := fun q => ⟨q.1, baseUnique _ _⟩
      invFun := fun q => ⟨q.1, by
        intro a ha
        obtain ⟨k, hk⟩ := reducedKer a ha
        exact q.1.isPrime.mem_of_pow_mem k (hk.symm ▸ q.1.asIdeal.zero_mem)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [← Order.krullDim_eq_of_orderIso (e.trans d)]
  change ringKrullDim (Polynomial ℂ) = 1
  apply le_antisymm
  · simpa [ringKrullDim_eq_zero_of_field] using (Polynomial.ringKrullDim_le (R := ℂ))
  · simpa [ringKrullDim_eq_zero_of_field] using
      (ringKrullDim_succ_le_ringKrullDim_polynomial (R := ℂ))

lemma unitDenom (a : ℂ) (ha : a ≠ 0) : IsUnit (x - c a) := by
  rw [sub_eq_add_neg]
  exact (show IsNilpotent x from ⟨3, x_cube⟩).isUnit_add_right_of_commute
    (by simpa only [map_neg] using (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha)).map c)
    (show Commute x (-c a) from mul_comm (G := B) _ _)

noncomputable def invDenom (a : ℂ) : B :=
  ⟨-liftP a⁻¹, -(liftP a⁻¹)^2, -E * (liftP a⁻¹)^3⟩

lemma inverseDenom (a : ℂ) (ha : a ≠ 0) :
    Ring.inverse (x - c a) = invDenom a := by
  have h : liftP a * liftP a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have he : (x - c a) * invDenom a = 1 := by
    apply Thick.ext
    · simp only [Thick.a_mul, Thick.a_sub, Thick.a_one, invDenom, x, c_apply]
      linear_combination h
    · simp [invDenom, x, c_apply]
      linear_combination liftP a⁻¹ * h
    · simp [invDenom, x, c_apply]
      linear_combination E * (liftP a⁻¹)^2 * h
  calc
    Ring.inverse (x - c a) = Ring.inverse (x - c a) * 1 := (mul_one (M := B) _).symm
    _ = Ring.inverse (x - c a) * ((x - c a) * invDenom a) :=
      congrArg (fun q : B => Ring.inverse (x - c a) * q) he.symm
    _ = invDenom a := Ring.inverse_mul_cancel_left _ _ (unitDenom a ha)

noncomputable def u (p : Fin 3 → ℂ) : B := (y - c (p 1)) * Ring.inverse (x - c (p 0))
noncomputable def v (p : Fin 3 → ℂ) : B := (t - c (p 2)) * Ring.inverse (x - c (p 0))
noncomputable def w (p : Fin 3 → ℂ) : B := u p - c (p 1 * (p 0)⁻¹)
noncomputable def alpha (p : Fin 3 → ℂ) : ℂ := p 1 * ((p 0)⁻¹)^2

lemma w_formula (p : Fin 3 → ℂ) (ha : p 0 ≠ 0) :
    w p = ⟨0, liftP (alpha p), E * liftP (p 1 * ((p 0)⁻¹)^3) - liftP (p 0)⁻¹⟩ := by
  unfold w u
  rw [inverseDenom _ ha]
  have h₂ : liftP (alpha p) = liftP (p 1) * (liftP (p 0)⁻¹)^2 := by
    rw [alpha, map_mul, map_pow]
  have h₃ : liftP (p 1 * ((p 0)⁻¹)^3) = liftP (p 1) * (liftP (p 0)⁻¹)^3 := by
    rw [map_mul, map_pow]
  rw [h₂, h₃]
  apply Thick.ext <;> simp [invDenom, c_apply, y, map_mul] <;> ring

lemma w_sq (p : Fin 3 → ℂ) (ha : p 0 ≠ 0) :
    w p ^ 2 = ⟨0, 0, E * (liftP (alpha p))^2⟩ := by
  rw [w_formula p ha, pow_two]
  apply Thick.ext <;> simp [pow_two, mul_assoc]

abbrev D := Thick eps

noncomputable def specialize (r : ℂ) : B →+* D :=
  Thick.changeCoeffs (Polynomial.evalRingHom (liftC r)) (by simp)

noncomputable def ratio (p : Fin 3 → ℂ) : ℂ := -(p 1 * (p 0)⁻¹)

def aligned (p : Fin 3 → ℂ) (q : D) : Prop := q.b.fst = ratio p * q.c.fst

lemma aligned_add {p : Fin 3 → ℂ} {q r : D} (hq : aligned p q) (hr : aligned p r) :
    aligned p (q + r) := by
  unfold aligned at *
  simp [hq, hr, mul_add]

lemma aligned_mul {p : Fin 3 → ℂ} {q r : D} (hq : aligned p q) (hr : aligned p r) :
    aligned p (q * r) := by
  unfold aligned at *
  simp [hq, hr]
  ring

lemma aligned_w (p : Fin 3 → ℂ) (ha : p 0 ≠ 0) :
    aligned p (specialize (p 2) (w p)) := by
  rw [w_formula p ha]
  change (Polynomial.eval (liftC (p 2)) (liftP (alpha p))).fst =
    ratio p * (Polynomial.eval (liftC (p 2))
      (E * liftP (p 1 * ((p 0)⁻¹)^3) - liftP (p 0)⁻¹)).fst
  simp [liftP, ratio, alpha, pow_two, mul_assoc]

lemma specialize_scalar (k : ℂ) (r : R) :
    specialize k (baseC r) = ⟨r, 0, 0⟩ := by
  apply Thick.ext <;> simp [specialize, Thick.changeCoeffs, baseScalar_apply]

lemma specialize_v (p : Fin 3 → ℂ) : specialize (p 2) (v p) = 0 := by
  rw [v, map_mul, map_sub]
  have h : specialize (p 2) t = specialize (p 2) (c (p 2)) := by
    apply Thick.ext <;> simp [specialize, Thick.changeCoeffs, t, scalar_apply, c_apply, liftP]
  rw [h, sub_self, zero_mul]

noncomputable def projection (p : Fin 3 → ℂ) := chartMap (R := R) coords p

lemma projection_X0 (p : Fin 3 → ℂ) : projection p (MvPolynomial.X 0) = u p := by
  simp [projection, chartMap, coords, u, c]

lemma projection_X1 (p : Fin 3 → ℂ) : projection p (MvPolynomial.X 1) = v p := by
  simp [projection, chartMap, coords, v, c]

lemma aligned_image (p : Fin 3 → ℂ) (ha : p 0 ≠ 0) (q : (projection p).range) :
    aligned p (specialize (p 2) (q : B)) := by
  obtain ⟨f, hf⟩ := q.2
  rw [← hf]
  clear hf q
  change aligned p (specialize (p 2) (projection p f))
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (MvPolynomial (Fin 2) R) r by rfl]
    rw [AlgHom.commutes]
    change aligned p (specialize (p 2) (baseC r))
    rw [specialize_scalar]
    simp [aligned]
  | add f g hf hg =>
    rw [map_add, map_add]
    exact aligned_add hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul]
    apply aligned_mul hf
    fin_cases i
    · change aligned p (specialize (p 2) (projection p (MvPolynomial.X 0)))
      rw [projection_X0]
      have he : u p = w p + c (p 1 * (p 0)⁻¹) := (sub_add_cancel _ _).symm
      rw [he, map_add]
      exact aligned_add (aligned_w p ha) (by
        rw [show c (p 1 * (p 0)⁻¹) = baseC (liftC (p 1 * (p 0)⁻¹)) by rfl,
          specialize_scalar]
        simp [aligned])
    · change aligned p (specialize (p 2) (projection p (MvPolynomial.X 1)))
      rw [projection_X1, specialize_v]
      simp [aligned]

lemma flat_ann_eps {M : Type} [AddCommGroup M] [Module R M] [Module.Flat R M]
    {m : M} (hm : eps • m = 0) : ∃ n : M, eps • n = m := by
  let f : Fin 1 → R := fun _ => eps
  let a : Fin 1 → M := fun _ => m
  have he : ∑ i, f i • a i = 0 := by simpa [f, a] using hm
  obtain ⟨k, b, z, hz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero he
  have hfac (j : Fin k) : b 0 j = eps * liftC (b 0 j).snd := by
    have h := congrArg TrivSqZeroExt.snd (hb j)
    have hf : (b 0 j).fst = 0 := by simpa [f] using h
    ext <;> simp [hf]
  refine ⟨∑ j, liftC (b 0 j).snd • z j, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul, ← hfac]
  exact (hz 0).symm

/-- At the parameter value given by the center, the image satisfies a linear
constraint on its two normal coefficients modulo ε. The square of the shifted
target coordinate would violate that constraint if it were ε times an image
element, but ε kills this square. -/
lemma notFlat (p : Fin 3 → ℂ) (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) :
    ¬ Module.Flat R (projection p).range := by
  intro hf
  let _ := hf
  have hw : w p ∈ (projection p).range := by
    apply Subalgebra.sub_mem
    · exact ⟨MvPolynomial.X 0, projection_X0 p⟩
    · exact (projection p).range.algebraMap_mem (liftC _)
  let m : (projection p).range := ⟨w p ^ 2, (projection p).range.pow_mem hw 2⟩
  have hm : eps • m = 0 := by
    apply Subtype.ext
    change baseC eps * w p ^ 2 = 0
    rw [baseScalar_apply, w_sq p ha]
    have hE : E * E = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    apply Thick.ext <;> simp [← mul_assoc, hE]
  obtain ⟨q, hq⟩ := flat_ann_eps (M := (projection p).range) (m := m) hm
  have hh : (specialize (p 2) (baseC eps)) * specialize (p 2) (q : B) =
      specialize (p 2) (w p ^ 2) := by
    rw [← map_mul]
    exact congrArg (fun a : (projection p).range => specialize (p 2) (a : B)) hq
  rw [specialize_scalar, w_sq p ha] at hh
  have hx : (specialize (p 2) (q : B)).b.fst = 0 := by
    simpa [specialize, Thick.changeCoeffs] using congrArg (fun a : D => a.b.snd) hh
  have hy : (specialize (p 2) (q : B)).c.fst = (alpha p)^2 := by
    simpa [specialize, Thick.changeCoeffs, liftP, pow_two] using
      congrArg (fun a : D => a.c.snd) hh
  have h := aligned_image p ha q
  rw [aligned, hx, hy] at h
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb (inv_ne_zero ha)))
    (pow_ne_zero _ (mul_ne_zero hb (pow_ne_zero _ (inv_ne_zero ha))))) h.symm

end OMA.P_mo_323003

open OMA.P_mo_323003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323003.main) := by
  intro h
  have hchart : ∃ f : MvPolynomial (Fin 3) ℂ, f ≠ 0 ∧ ∀ p,
      MvPolynomial.eval p f ≠ 0 → IsUnit (coords 0 - c (p 0)) := by
    refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero _, ?_⟩
    intro p hp
    apply unitDenom
    simpa using hp
  obtain ⟨f, hf, hgood⟩ := @h 2 (by decide) R B _ _ _ _ _ _
    coords closedEmbedding familyFlat curveFiber hchart
  let g := f * MvPolynomial.X 0 * MvPolynomial.X 1
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero hf (MvPolynomial.X_ne_zero _))
    (MvPolynomial.X_ne_zero _)
  obtain ⟨p, hp⟩ : ∃ p, MvPolynomial.eval p g ≠ 0 := by
    by_contra! hzero
    apply hg
    apply MvPolynomial.funext
    intro p
    simpa using hzero p
  have hp' : MvPolynomial.eval p f * p 0 * p 1 ≠ 0 := by simpa [g] using hp
  have ha : p 0 ≠ 0 := fun he => hp' (by simp [he])
  have hb : p 1 ≠ 0 := fun he => hp' (by simp [he])
  exact notFlat p ha hb (hgood p (fun he => hp' (by simp [he]))).2

end
