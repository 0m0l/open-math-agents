import OMAStatements.S_mo_152100

/- Crux.
Let k = ZMod 5, A = k[x,y,z]/(z² - x⁵y - xy⁵), S = A ∖ (x,y,z),
R = S⁻¹A, and I = (x²,xy) in R. For each ordered pair
(a,b) ∈ {(x,y),(y,x)}, put B_b = k[b,t,w]/(w² - t⁵ - t), and map
A to B_b by a ↦ bt, b ↦ b, and z ↦ b³w. Let R_b = S⁻¹B_b
using the images of S under this map. There is an open immersion
Spec R_b into the pinned normalization of the blow-up of I,
with image the inverse image of D₊(xbT), whose composite to Spec R
is induced by the localized map R → R_b. In Spec R_b the inverse
image of the other normalized chart is the basic open D(t).
-/

open Polynomial
open scoped nonZeroDivisors

noncomputable section

namespace MO152100

abbrev Q {A : Type*} [CommRing A] (a : A) := QuadraticAlgebra A a 0

def qeval {A B : Type*} [CommRing A] [CommRing B] {a : A} (f : A →+* B)
    (w : B) (hw : w * w = f a) : Q a →+* B where
  toFun z := f z.re + f z.im * w
  map_zero' := by simp
  map_one' := by change f 1 + f 0 * w = 1; simp
  map_add' z v := by simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> ring
  map_mul' z v := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul]
    linear_combination -(f z.im * f v.im) * hw

@[simp] theorem qeval_apply {A B : Type*} [CommRing A] [CommRing B] {a : A}
    (f : A →+* B) (w : B) (hw) (z : Q a) :
    qeval f w hw z = f z.re + f z.im * w := rfl

def qmap {A B : Type*} [CommRing A] [CommRing B] {a : A} {b c : B}
    (f : A →+* B) (h : f a = c * c * b) : Q a →+* Q b :=
  qeval ((algebraMap B (Q b)).comp f) ⟨0,c⟩ (by
    ext <;> simp [h, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring)

@[simp] theorem qmap_re {A B : Type*} [CommRing A] [CommRing B] {a : A} {b c : B}
    (f : A →+* B) (h : f a = c * c * b) (z : Q a) :
    (qmap f h z).re = f z.re := by
  simp [qmap, QuadraticAlgebra.re_mul]

@[simp] theorem qmap_im {A B : Type*} [CommRing A] [CommRing B] {a : A} {b c : B}
    (f : A →+* B) (h : f a = c * c * b) (z : Q a) :
    (qmap f h z).im = f z.im * c := by
  simp [qmap, QuadraticAlgebra.im_mul]

theorem sq_integral_coord {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a : A} (ha : Squarefree a)
    {b : FractionRing A} (hb : ∃ d : A, algebraMap A (FractionRing A) d =
      algebraMap A (FractionRing A) a * b * b) :
    ∃ c : A, algebraMap A (FractionRing A) c = b := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨r, ⟨s, hs⟩, hrs, hb⟩ := IsFractionRing.exists_reduced_fraction A b
  rw [IsFractionRing.mk'_eq_div] at hb
  change algebraMap A (FractionRing A) r / algebraMap A (FractionRing A) s = b at hb
  subst b
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hsn := (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs)
  have hds : d * (s * s) = a * (r * r) := by
    apply hinj
    simp only [map_mul]
    rw [hd]
    field_simp
  have hs2 : s * s ∣ a * (r * r) := ⟨d, by rw [← hds, mul_comm]⟩
  have hsr : s ∣ r :=
    hrs.symm.dvd_of_dvd_mul_right (ha.dvd_of_squarefree_of_mul_dvd_mul_right hs2)
  obtain ⟨c, rfl⟩ := hsr
  exact ⟨c, by rw [map_mul, mul_comm, mul_div_cancel_right₀ _ hsn]⟩

theorem fraction_nonsquare {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a : A} (ha : Squarefree a) (hnu : ¬ IsUnit a)
    (b : FractionRing A) : b ^ 2 ≠ algebraMap A (FractionRing A) a := by
  intro he
  obtain ⟨d, hd⟩ := sq_integral_coord ha (b := b) ⟨a*a, by
    rw [map_mul, mul_assoc, show b * b = algebraMap A (FractionRing A) a by simpa only [pow_two] using he]⟩
  have hh : d * d = a := (IsFractionRing.injective A (FractionRing A)) (by
    rw [map_mul, hd, ← pow_two, he])
  have hu : IsUnit d := ha d ⟨1, by rw [mul_one, hh]⟩
  exact hnu (hh ▸ hu.mul hu)

theorem squarefree_poly_of_derivative_C {A : Type*} [CommRing A] [IsDomain A]
    {f : A[X]} {a : A} (ha : a ≠ 0) (hder : derivative f = C a)
    {n : ℕ} (hcoeff : Squarefree (f.coeff n)) : Squarefree f := by
  intro g hg
  obtain ⟨q, hq⟩ := hg
  have hgd : g ∣ derivative f := by
    rw [hq, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left g _) (dvd_mul_right g _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right g _) _)
  have hdeg : g.natDegree = 0 := by
    have h := natDegree_le_of_dvd (hder ▸ hgd) (C_ne_zero.mpr ha)
    simpa using h
  have hgC := eq_C_of_natDegree_eq_zero hdeg
  have hc : g.coeff 0 * g.coeff 0 ∣ f.coeff n := by
    refine ⟨q.coeff n, ?_⟩
    conv_lhs => rw [hq, hgC, ← C_mul, coeff_C_mul]
  rw [hgC]
  exact (hcoeff _ hc).map C

section Normality

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] {a : A}

abbrev QuadFractionBase (A : Type*) [CommRing A] := FractionRing A
abbrev QuadFraction (a : A) := Q (algebraMap A (QuadFractionBase A) a)

def fractionMap : Q a →+* (QuadFraction a) :=
  qmap (c := 1) (algebraMap A (QuadFractionBase A)) (by simp)

theorem fractionMap_injective : Function.Injective (fractionMap (a := a)) := by
  intro x y he
  apply QuadraticAlgebra.ext
  · exact IsFractionRing.injective A (QuadFractionBase A) (by simpa [fractionMap] using congrArg QuadraticAlgebra.re he)
  · exact IsFractionRing.injective A (QuadFractionBase A) (by simpa [fractionMap] using congrArg QuadraticAlgebra.im he)

theorem quadratic_domain (ha : Squarefree a) (hnu : ¬ IsUnit a) : IsDomain (Q a) := by
  letI : Fact (∀ r : (QuadFractionBase A), r ^ 2 ≠ algebraMap A (QuadFractionBase A) a + 0 * r) :=
    ⟨fun r => by simpa using fraction_nonsquare ha hnu r⟩
  exact (fractionMap_injective (a := a)).isDomain (fractionMap (a := a))

theorem quadratic_normal [IsIntegrallyClosed A] (ha : Squarefree a)
    (hnu : ¬ IsUnit a) (h2 : IsUnit (2 : A)) : IsIntegrallyClosed (Q a) := by
  letI : Fact (∀ r : (QuadFractionBase A), r ^ 2 ≠ algebraMap A (QuadFractionBase A) a + 0 * r) :=
    ⟨fun r => by simpa using fraction_nonsquare ha hnu r⟩
  letI : Algebra (Q a) (QuadFraction a) := fractionMap.toAlgebra
  letI : IsScalarTower A (Q a) (QuadFraction a) := IsScalarTower.of_algebraMap_eq (by
    intro r
    change algebraMap (QuadFractionBase A) (QuadFraction a) (algebraMap A (QuadFractionBase A) r) = fractionMap (algebraMap A (Q a) r)
    ext <;> simp [fractionMap])
  haveI : IsDomain (Q a) := quadratic_domain ha hnu
  haveI : FaithfulSMul (Q a) (QuadFraction a) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    fractionMap_injective
  haveI : IsFractionRing (Q a) (QuadFraction a) := IsFractionRing.of_field (Q a) (QuadFraction a) (by
    intro z
    obtain ⟨r, s, hs, hr⟩ := IsFractionRing.div_surjective A z.re
    obtain ⟨t, v, hv, ht⟩ := IsFractionRing.div_surjective A z.im
    have hsn : algebraMap A (QuadFractionBase A) s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    have hvn : algebraMap A (QuadFractionBase A) v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
    let den : Q a := algebraMap A _ (s * v)
    refine ⟨⟨r * v, t * s⟩, den, (eq_div_iff ?_).mpr ?_⟩
    · change fractionMap den ≠ 0
      intro hz
      have h := congrArg QuadraticAlgebra.re hz
      simpa [den, fractionMap, hsn, hvn] using h
    · change z * fractionMap den = fractionMap _
      apply QuadraticAlgebra.ext
      · simp [den, fractionMap, QuadraticAlgebra.re_mul]
        rw [← hr]
        field_simp <;> ring
      · simp [den, fractionMap, QuadraticAlgebra.im_mul]
        rw [← ht]
        field_simp <;> ring)
  refine (isIntegrallyClosed_iff (QuadFraction a)).mpr ?_
  intro z hz
  have hza : IsIntegral A z := isIntegral_trans z hz
  let conjugate : (QuadFraction a) →ₐ[A] (QuadFraction a) :=
    ⟨starRingEnd (QuadFraction a), by
      intro r
      change star (algebraMap (QuadFractionBase A) (QuadFraction a) (algebraMap A (QuadFractionBase A) r)) = algebraMap (QuadFractionBase A) (QuadFraction a) (algebraMap A (QuadFractionBase A) r)
      apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, zero_mul, add_zero, neg_zero]⟩
  have hzstar : IsIntegral A (star z) := hza.map conjugate
  have htrace : IsIntegral A (QuadraticAlgebra.trace z) := by
    apply (isIntegral_algebraMap_iff (B := (QuadFraction a)) QuadraticAlgebra.algebraMap_injective).mp
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star]
    exact hza.add hzstar
  have hnorm : IsIntegral A (QuadraticAlgebra.norm z) := by
    apply (isIntegral_algebraMap_iff (B := (QuadFraction a)) QuadraticAlgebra.algebraMap_injective).mp
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact hza.mul hzstar
  obtain ⟨ct, hct⟩ := (isIntegrallyClosed_iff (QuadFractionBase A)).mp ‹IsIntegrallyClosed A› htrace
  obtain ⟨cn, hcn⟩ := (isIntegrallyClosed_iff (QuadFractionBase A)).mp ‹IsIntegrallyClosed A› hnorm
  obtain ⟨u, hu⟩ := h2
  let cr := (↑u⁻¹ : A) * ct
  have hcr : algebraMap A (QuadFractionBase A) cr = z.re := by
    change algebraMap A (QuadFractionBase A) ((↑u⁻¹ : A) * ct) = _
    rw [map_mul, hct, QuadraticAlgebra.trace_def, zero_mul, add_zero, ← mul_assoc,
      ← map_ofNat (algebraMap A (QuadFractionBase A)) 2, ← hu, ← map_mul]
    simp
  obtain ⟨ci, hci⟩ := sq_integral_coord ha (b := z.im) ⟨cr * cr - cn, by
    rw [map_sub, map_mul, hcr, hcn, QuadraticAlgebra.norm_def]
    ring⟩
  refine ⟨⟨cr, ci⟩, ?_⟩
  change fractionMap ⟨cr, ci⟩ = z
  ext <;> simp [fractionMap, hcr, hci]

end Normality

namespace Model

abbrev k := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev A := (Polynomial k)[X]
def x₀ : A := X
def y₀ : A := C X
def F : A := y₀ * x₀^5 + C ((X : k[X])^5) * x₀
def G : A := x₀^5 + x₀

theorem char_five : ((5 : ℕ) : k[X]) = 0 := CharP.cast_eq_zero _ 5

theorem F_derivative : derivative F = C ((X : k[X])^5) := by
  unfold F x₀ y₀
  rw [derivative_add, derivative_mul, derivative_mul, derivative_X_pow,
    derivative_C, derivative_C, derivative_X, char_five]
  simp

theorem G_derivative : derivative G = 1 := by
  unfold G x₀
  rw [derivative_add, derivative_X_pow, derivative_X, char_five]
  simp

theorem F_squarefree : Squarefree F :=
  squarefree_poly_of_derivative_C (pow_ne_zero 5 X_ne_zero) F_derivative
    (n := 5) (by
      have e : F.coeff 5 = (X : k[X]) := by
        unfold F x₀ y₀
        rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
        simp
      rw [e]
      exact (prime_X : Prime (X : k[X])).irreducible.squarefree)

theorem G_squarefree : Squarefree G :=
  squarefree_poly_of_derivative_C (one_ne_zero : (1 : k[X]) ≠ 0) (by simp [G_derivative])
    (n := 1) (by simp [G, x₀, coeff_X_pow, coeff_X])

theorem F_nonunit : ¬ IsUnit F := by
  intro h
  have hu := h.map (evalRingHom 0)
  exact not_isUnit_zero (by simpa [F, x₀, y₀] using hu : IsUnit (0 : k[X]))

theorem G_nonunit : ¬ IsUnit G := by
  intro h
  have hu := h.map (evalRingHom 0)
  exact not_isUnit_zero (by simpa [G, x₀] using hu : IsUnit (0 : k[X]))

theorem two_unit : IsUnit (2 : A) := by
  have h : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (by decide)
  simpa only [map_ofNat] using (h.map (C : k →+* k[X])).map (C : k[X] →+* A)

instance : IsDomain (Q F) := quadratic_domain F_squarefree F_nonunit
instance : IsDomain (Q G) := quadratic_domain G_squarefree G_nonunit
instance : IsIntegrallyClosed (Q F) := quadratic_normal F_squarefree F_nonunit two_unit
instance : IsIntegrallyClosed (Q G) := quadratic_normal G_squarefree G_nonunit two_unit
instance : IsNoetherianRing (Q F) := by
  letI : IsScalarTower A (Q F) (Q F) := IsScalarTower.of_algebraMap_eq (R := A) (S := Q F) (A := Q F) (fun _ => rfl)
  exact IsNoetherianRing.of_finite A (Q F)

def x₁ : Q F := algebraMap A _ x₀
def y₁ : Q F := algebraMap A _ y₀
def z₁ : Q F := ⟨0, 1⟩
def t₁ : Q G := algebraMap A _ x₀
def b₁ : Q G := algebraMap A _ y₀
def w₁ : Q G := ⟨0, 1⟩

def originPoly : A →+* k := eval₂RingHom (evalRingHom 0) 0
def origin : Q F →+* k := qeval originPoly 0 (by simp [originPoly, F, x₀, y₀])
instance : (RingHom.ker origin).IsPrime := RingHom.ker_isPrime origin

abbrev S := (RingHom.ker origin).primeCompl
abbrev R := Localization.AtPrime (RingHom.ker origin)
instance : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R S (by
  exact (RingHom.ker origin).primeCompl_le_nonZeroDivisors)

def x : R := algebraMap (Q F) R x₁
def y : R := algebraMap (Q F) R y₁
def z : R := algebraMap (Q F) R z₁

def substY : A →+* A := compRingHom (x₀ * y₀)

theorem substY_x : substY x₀ = x₀ * y₀ := by simp [substY, x₀]
theorem substY_y : substY y₀ = y₀ := by simp [substY, y₀]

theorem substY_F : substY F = y₀^3 * y₀^3 * G := by
  have h : substY (C ((X : k[X])^5)) = y₀^5 := by
    calc
      substY (C ((X : k[X])^5)) = C ((X : k[X])^5) := C_comp
      _ = y₀^5 := (map_pow C _ _)
  have hy : substY (C (X : k[X])) = y₀ := substY_y
  simp only [F, map_add, map_mul, map_pow, substY_x, substY_y, hy, h, G]
  ring

def chartY : Q F →+* Q G := qmap substY substY_F

theorem chartY_x : chartY x₁ = t₁ * b₁ := by
  ext <;> simp [chartY, x₁, t₁, b₁, substY_x, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem chartY_y : chartY y₁ = b₁ := by
  ext <;> simp [chartY, y₁, b₁, substY_y]

theorem chartY_z : chartY z₁ = b₁^3 * w₁ := by
  have e : b₁^3 = algebraMap A (Q G) (y₀^3) := ((algebraMap A (Q G)).map_pow _ _).symm
  rw [e]
  apply QuadraticAlgebra.ext <;>
    simp only [chartY, z₁, w₁, qmap_re, qmap_im, map_zero, map_one, one_mul,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]

abbrev J : Ideal k[X] := Ideal.span {X^6}
abbrev T := k[X] ⧸ J

def u : T := Ideal.Quotient.mk J X

theorem u6 : u^6 = 0 := by
  rw [u, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem u5 : u^5 ≠ 0 := by
  rw [u, ← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have h' := natDegree_le_of_dvd h (pow_ne_zero 5 (X_ne_zero : (X : k[X]) ≠ 0))
  simp at h'

def evalTPoly : A →+* T := eval₂RingHom (Ideal.Quotient.mk J) 0

def evalT (w : T) (hw : w^2 = 0) : Q G →+* T :=
  qeval evalTPoly w (by simpa [evalTPoly, G, x₀, pow_two] using hw)

def α₀ : Q G →+* T := evalT 0 (by simp)
def β₀ : Q G →+* T := evalT (u^3) (by rw [← pow_mul]; exact u6)

theorem evalT_b (w : T) (hw) : evalT w hw b₁ = u := by simp [evalT, evalTPoly, b₁, y₀, u]
theorem evalT_t (w : T) (hw) : evalT w hw t₁ = 0 := by simp [evalT, evalTPoly, t₁, x₀]
theorem evalT_w (w : T) (hw) : evalT w hw w₁ = w := by simp [evalT, w₁]

theorem evalT_diff : α₀ (b₁^2 * w₁) ≠ β₀ (b₁^2 * w₁) := by
  simp only [α₀, β₀, map_mul, map_pow, evalT_b, evalT_w, mul_zero, ← pow_add]
  exact Ne.symm u5

theorem αβ_base : α₀.comp chartY = β₀.comp chartY := by
  ext q : 1
  simp only [RingHom.comp_apply, α₀, β₀, evalT, qeval_apply, chartY, qmap_re, qmap_im,
    mul_zero, add_zero, map_mul, map_pow]
  have h : evalTPoly y₀ = u := by simp [evalTPoly, y₀, u]
  rw [h, mul_assoc, ← pow_add, u6, mul_zero, add_zero]

end Model

namespace Model

theorem substY_inj : Function.Injective substY := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change p.comp (x₀ * y₀) = 0 at hp
  have h := congrArg natDegree hp
  rw [natDegree_comp, natDegree_zero] at h
  have hd : (x₀*y₀).natDegree = 1 := by
    rw [x₀, y₀, mul_comm, natDegree_C_mul X_ne_zero, natDegree_X]
  rw [hd, mul_one] at h
  rw [eq_C_of_natDegree_eq_zero h, C_comp] at hp
  rw [eq_C_of_natDegree_eq_zero h, hp]

theorem chartY_inj : Function.Injective chartY := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  have h₁ := congrArg QuadraticAlgebra.re hq
  have h₂ := congrArg QuadraticAlgebra.im hq
  simp only [chartY, qmap_re, QuadraticAlgebra.re_zero] at h₁
  simp only [chartY, qmap_im, QuadraticAlgebra.im_zero] at h₂
  exact QuadraticAlgebra.ext (substY_inj (h₁.trans substY.map_zero.symm))
    (substY_inj ((mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))
      |>.trans substY.map_zero.symm))

abbrev SY := S.map chartY
abbrev CY := Localization SY

theorem SY_nonzero : SY ≤ (Q G)⁰ := by
  rintro _ ⟨p, hp, rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  exact (map_ne_zero_iff _ chartY_inj).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ((RingHom.ker origin).primeCompl_le_nonZeroDivisors hp))

instance : IsDomain CY := IsLocalization.isDomain_of_le_nonZeroDivisors CY SY_nonzero
instance : IsIntegrallyClosed CY := isIntegrallyClosed_of_isLocalization CY SY SY_nonzero

def ry : R →+* CY := IsLocalization.map CY chartY S.le_comap_map

theorem ry_inj : Function.Injective ry := IsLocalization.map_injective_of_injective
  (g := chartY) S R CY chartY_inj

def liftY : Q G →+* CY := algebraMap _ _
def t : CY := liftY t₁
def b : CY := liftY b₁
def w : CY := liftY w₁

theorem ry_x : ry x = t * b := by
  change ry (algebraMap (Q F) R x₁) = _
  unfold ry
  rw [IsLocalization.map_eq, chartY_x, map_mul]
  rfl

theorem ry_y : ry y = b := by
  change ry (algebraMap (Q F) R y₁) = _
  unfold ry
  rw [IsLocalization.map_eq, chartY_y]
  rfl

theorem ry_z : ry z = b^3 * w := by
  change ry (algebraMap (Q F) R z₁) = _
  unfold ry
  rw [IsLocalization.map_eq, chartY_z, map_mul, map_pow]
  rfl

theorem evalTPoly_substY : evalTPoly.comp substY = evalTPoly := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [substY, evalTPoly]
  · simp [substY, evalTPoly, x₀, y₀]

theorem α_base_val (q : Q F) : α₀ (chartY q) = Ideal.Quotient.mk J (q.re.coeff 0) := by
  simp only [α₀, evalT, qeval_apply, chartY, qmap_re, qmap_im, mul_zero, add_zero]
  rw [← RingHom.comp_apply, evalTPoly_substY]
  simp [evalTPoly, eval₂_at_zero]

theorem quot_unit (p : k[X]) (hp : p.eval 0 ≠ 0) : IsUnit (Ideal.Quotient.mk J p) := by
  rw [← X_mul_divX_add p, map_add, map_mul]
  have hnil : IsNilpotent (u * Ideal.Quotient.mk J p.divX) := ⟨6, by rw [mul_pow, u6, zero_mul]⟩
  have hc : IsUnit (p.coeff 0) := isUnit_iff_ne_zero.mpr (by rwa [coeff_zero_eq_eval_zero])
  exact hnil.isUnit_add_right_of_commute ((hc.map C).map (Ideal.Quotient.mk J)) (Commute.all ..)

theorem α_base_unit (q : Q F) (hq : q ∈ S) : IsUnit (α₀ (chartY q)) := by
  rw [α_base_val]
  apply quot_unit
  change origin q ≠ 0 at hq
  simpa [origin, originPoly, eval₂_at_zero] using hq

theorem α_unit (q : SY) : IsUnit (α₀ q.val) := by
  obtain ⟨p, hp, e⟩ := q.property
  rw [← e]
  exact α_base_unit p hp

theorem β_unit (q : SY) : IsUnit (β₀ q.val) := by
  obtain ⟨p, hp, e⟩ := q.property
  rw [← e, ← RingHom.comp_apply, ← αβ_base]
  exact α_base_unit p hp

def α : CY →+* T := IsLocalization.lift α_unit
def β : CY →+* T := IsLocalization.lift β_unit

theorem α_eval (p : Q G) : α (liftY p) = α₀ p := IsLocalization.lift_eq α_unit p
theorem β_eval (p : Q G) : β (liftY p) = β₀ p := IsLocalization.lift_eq β_unit p

theorem αβ_ry : α.comp ry = β.comp ry := by
  apply IsLocalization.ringHom_ext S
  rw [RingHom.comp_assoc, RingHom.comp_assoc, ry, IsLocalization.map_comp]
  change α.comp (liftY.comp chartY) = β.comp (liftY.comp chartY)
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
  rw [show α.comp liftY = α₀ from RingHom.ext α_eval,
      show β.comp liftY = β₀ from RingHom.ext β_eval, αβ_base]

theorem αβ_ne : α (b^2*w) ≠ β (b^2*w) := by
  simpa only [b, w, ← map_pow, ← map_mul, α_eval, β_eval] using evalT_diff

def aGen : R := x^2
def bGen : R := x*y
def I : Ideal R := Ideal.span {aGen,bGen}

theorem aGen_mem : aGen ∈ I := Ideal.subset_span (Set.mem_insert _ _)
theorem bGen_mem : bGen ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem x_ne_zero : x ≠ 0 := by
  have h := IsLocalization.injective R (RingHom.ker origin).primeCompl_le_nonZeroDivisors
  exact (map_ne_zero_iff _ h).mpr (by
    intro he
    exact X_ne_zero (congrArg QuadraticAlgebra.re he))

theorem y_ne_zero : y ≠ 0 := by
  have h := IsLocalization.injective R (RingHom.ker origin).primeCompl_le_nonZeroDivisors
  exact (map_ne_zero_iff _ h).mpr (by
    intro he
    exact (C_ne_zero.mpr X_ne_zero) (congrArg QuadraticAlgebra.re he))

theorem I_ne_bot : I ≠ ⊥ := by
  intro h
  exact pow_ne_zero 2 x_ne_zero (Ideal.mem_bot.mp (h ▸ aGen_mem))

theorem α_kills : I ≤ RingHom.ker (α.comp ry) := by
  rw [I, Ideal.span_le]
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | he
  · simp [aGen, ry_x, t, α_eval, α₀, evalT_t]
  · obtain rfl := Set.mem_singleton_iff.mp he
    simp [bGen, ry_x, ry_y, t, α_eval, α₀, evalT_t]

end Model

end MO152100

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open OMA.S_mo_152100 HomogeneousLocalization
open scoped nonZeroDivisors

namespace MO152100

section Rees

variable {R : Type*} [CommRing R]

def rt (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) : reesAlgebra I :=
  reesTerm I n ⟨r, hr⟩

lemma rt_poly (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    (rt I n r hr : R[X]) = monomial n r := rfl

lemma rt_homogeneous (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    rt I n r hr ∈ reesGrade I n :=
  (reesTerm I n ⟨r, hr⟩).property

lemma homog_eq_rt (I : Ideal R) {n : ℕ} {p : reesAlgebra I} (hp : p ∈ reesGrade I n) :
    p = rt I n ((p : R[X]).coeff n) (p.property n) := by
  apply Subtype.ext
  rw [rt_poly]
  ext j
  by_cases h : j = n
  · subst j
    simp
  · rw [hp j h, coeff_monomial, if_neg (Ne.symm h)]

lemma cover_pair (a b : R) (I : Ideal R) (hI : I = Ideal.span {a,b})
    (ha : a ∈ I ^ 1) (hb : b ∈ I ^ 1) :
    Proj.basicOpen (reesGrade I) (rt I 1 a ha) ⊔
      Proj.basicOpen (reesGrade I) (rt I 1 b hb) = ⊤ := by
  let x := rt I 1 a ha
  let y := rt I 1 b hb
  let J : Ideal (reesAlgebra I) := Ideal.span {x,y}
  have h1 : ∀ r (hr : r ∈ I ^ 1), rt I 1 r hr ∈ J := by
    intro r hr
    change rt I 1 r hr ∈ J
    have hspan : r ∈ Ideal.span {a,b} := by simpa [hI] using hr
    revert hr
    induction hspan using Submodule.span_induction with
    | mem r h =>
      intro hr
      rcases (Set.mem_insert_iff.mp h) with rfl | h
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | zero =>
      intro hr
      have e : rt I 1 0 hr = 0 := by apply Subtype.ext; simp [rt_poly]
      rw [e]
      exact J.zero_mem
    | add r s hr hs ih jh =>
      intro hrs
      have e : rt I 1 (r + s) hrs = rt I 1 r (by simpa [hI] using hr) +
          rt I 1 s (by simpa [hI] using hs) := by
        apply Subtype.ext
        simpa [rt_poly] using (map_add (monomial 1) r s)
      rw [e]
      exact J.add_mem (ih _) (jh _)
    | smul c r hr ih =>
      intro hcr
      have e : rt I 1 (c • r) hcr =
          (algebraMap R (reesAlgebra I) c) * rt I 1 r (by simpa [hI] using hr) := by
        apply Subtype.ext
        change monomial 1 (c * r) = C c * monomial 1 r
        rw [C_mul_monomial]
      rw [e]
      exact J.mul_mem_left _ (ih _)
  have hn : ∀ n r (hr : r ∈ I ^ (n + 1)), rt I (n+1) r hr ∈ J := by
    intro n r hr
    have eq : I • I^n = I^(n+1) := by
      change I * I^n = I^(n+1)
      rw [pow_succ']
    have hm : r ∈ I • I^n := eq ▸ hr
    refine Submodule.smul_induction_on' hm
      (p := fun r h => rt I (n+1) r (eq ▸ h) ∈ J) ?_ ?_
    · intro r hr s hs
      have e : rt I (n+1) (r • s) (eq ▸ Submodule.smul_mem_smul hr hs) =
          rt I n s hs * rt I 1 r (by simpa using hr) := by
        apply Subtype.ext
        change monomial (n+1) (r * s) = monomial n s * monomial 1 r
        rw [monomial_mul_monomial, mul_comm]
      rw [e]
      exact J.mul_mem_left _ (h1 _ _)
    · intro r hr s hs ih jh
      have e : rt I (n+1) (r + s) (eq ▸ Submodule.add_mem _ hr hs) =
          rt I (n+1) r (eq ▸ hr) + rt I (n+1) s (eq ▸ hs) := by
        apply Subtype.ext
        simpa [rt_poly] using (map_add (monomial (n+1)) r s)
      rw [e]
      exact J.add_mem ih jh
  have hirr : (HomogeneousIdeal.irrelevant (reesGrade I)).toIdeal ≤ J := by
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro p hp
    obtain ⟨n, hnp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hpos, hp⟩ := Set.mem_iUnion.mp hnp
    change p ∈ reesGrade I n at hp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [homog_eq_rt I hp]
    exact hn _ _ _
  let g : Bool → reesAlgebra I := fun v => if v then y else x
  have hg : Set.range g = {x,y} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp [g]
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact ⟨false, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨true, rfl⟩
  have he := Proj.iSup_basicOpen_eq_top (reesGrade I) g (hg ▸ hirr)
  rw [iSup_bool_eq, show g false = x from rfl, show g true = y from rfl, sup_comm] at he
  exact he

end Rees

end MO152100

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace

noncomputable section

namespace MO152100

theorem exists_global_of_zero_on_overlap {Y : Scheme} (U V : Y.Opens)
    (hcover : U ⊔ V = ⊤) (s : Γ(Y, U))
    (hs : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0) :
    ∃ g : Γ(Y, ⊤), Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g = s := by
  let W : Bool → Y.Opens
    | false => U
    | true => V
  let a : ∀ b, Γ(Y, W b)
    | false => s
    | true => 0
  have hW : (⊤ : Y.Opens) ≤ ⨆ b, W b := by
    rw [← hcover]
    exact sup_le (le_iSup W false) (le_iSup W true)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf W a := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact hs.trans (map_zero _).symm
    · simp only [W, a]
      have he : (V ⊓ U : Y.Opens) = U ⊓ V := inf_comm ..
      change _ = _
      rw [map_zero]
      have e : (Opens.infLERight V U).op =
          (homOfLE (inf_le_left : U ⊓ V ≤ U)).op ≫ (eqToHom he).op := Subsingleton.elim _ _
      rw [e, Functor.map_comp, CommRingCat.comp_apply, hs, map_zero]
    · rfl
  obtain ⟨g, hg, -⟩ :=
    Y.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) hW a hcompat
  exact ⟨g, hg false⟩

theorem not_surjective_of_two_evaluations {R B : Type*} [CommRing R] [CommRing B]
    {Y : Scheme} (f : R →+* Γ(Y, ⊤)) (U V : Y.Opens) (hcover : U ⊔ V = ⊤)
    (s : Γ(Y, U)) (hs : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0)
    (α β : Γ(Y, U) →+* B)
    (heq : ∀ r : R, α (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f r)) =
      β (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f r)))
    (hne : α s ≠ β s) : ¬ Function.Surjective f := by
  obtain ⟨g, hg⟩ := exists_global_of_zero_on_overlap U V hcover s hs
  intro h
  obtain ⟨r, rfl⟩ := h g
  apply hne
  rw [← hg]
  exact heq r


theorem restrictToDivisor_kills {R : Type*} [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (.of R)) {I : Ideal R} {r : R} (hr : r ∈ I) :
    restrictToDivisor f I r = 0 := by
  have e : divisorToSpec f I =
      pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
    pullback.condition
  unfold restrictToDivisor
  rw [e, Scheme.Hom.comp_appTop]
  simp only [RingHom.comp_apply, CommRingCat.hom_comp]
  have h := CategoryTheory.congr_fun
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I))) r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  rw [← h]
  change (pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).appTop.hom
    ((Scheme.ΓSpecIso (.of (R ⧸ I))).inv.hom ((Ideal.Quotient.mk I) r)) = 0
  rw [show (Ideal.Quotient.mk I) r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  simp

universe u

theorem spec_map_eval {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    (Scheme.ΓSpecIso (.of B)).hom
        ((Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a)) = f a := by
  have h := CategoryTheory.congr_fun (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) a
  change (Scheme.ΓSpecIso (.of B)).inv (f a) =
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) at h
  rw [← h]
  exact CategoryTheory.congr_fun (Scheme.ΓSpecIso (.of B)).inv_hom_id (f a)

theorem non_surj_on_two_charts {R B T : Type u} [CommRing R] [CommRing B] [CommRing T]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (I : Ideal R)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (t c d : Γ(X, U)) (ht : X.basicOpen t = U ⊓ V)
    (r : R) (hr : r ∈ I)
    (hmul : t * c = f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of R)).inv r) * d)
    (j : Spec (.of B) ⟶ X) (hjU : (⊤ : (Spec (.of B)).Opens) ≤ j ⁻¹ᵁ U)
    (bmap : R →+* B) (hj : j ≫ f = Spec.map (CommRingCat.ofHom bmap))
    (α β : B →+* T) (heq : α.comp bmap = β.comp bmap)
    (hkill : I ≤ RingHom.ker (α.comp bmap))
    (hne : α ((Scheme.ΓSpecIso (.of B)).hom (j.appLE U ⊤ hjU c)) ≠
      β ((Scheme.ΓSpecIso (.of B)).hom (j.appLE U ⊤ hjU c))) :
    ¬ Function.Surjective (restrictToDivisor f I) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let E := exceptionalDivisor f I
  let p : E ⟶ X := pullback.fst f q
  let W := p ⁻¹ᵁ U
  let Z := p ⁻¹ᵁ V
  have hcover : W ⊔ Z = ⊤ := by rw [← p.preimage_sup, hUV, p.preimage_top]
  let s := p.app U c
  have ht' : E.basicOpen (p.app U t) = W ⊓ Z := by
    rw [← p.preimage_basicOpen, ht, p.preimage_inf]
  let res := E.presheaf.map (homOfLE (inf_le_left : W ⊓ Z ≤ W)).op
  have hunit : IsUnit (res (p.app U t)) := by
    have hh (D : E.Opens) (hD : D ≤ W) (e : E.basicOpen (p.app U t) = D) :
        IsUnit (E.presheaf.map (homOfLE hD).op (p.app U t)) := by
      subst D
      exact E.toRingedSpace.isUnit_res_basicOpen (p.app U t)
    exact hh _ inf_le_left ht' 
  have hb : p.app U (f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of R)).inv r)) = 0 := by
    have h : f.appLE ⊤ U (by simp) ≫ p.app U =
        (divisorToSpec f I).appTop ≫ E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
      calc
        _ = f.appLE ⊤ U (by simp) ≫ p.appLE U W le_rfl :=
          congrArg (fun z => f.appLE ⊤ U (by simp) ≫ z) p.app_eq_appLE
        _ = (p ≫ f).appLE ⊤ W (by simp) := p.appLE_comp_appLE f ⊤ U W (by simp) le_rfl
        _ = _ := rfl
    have hh := CategoryTheory.congr_fun h ((Scheme.ΓSpecIso (.of R)).inv r)
    change p.app U (f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of R)).inv r)) =
      E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (restrictToDivisor f I r) at hh
    rw [hh, restrictToDivisor_kills f hr, map_zero]
  have hs : res s = 0 := by
    have hh := congrArg (fun a => res (p.app U a)) hmul
    have hh' : res (p.app U t) * res s = 0 := by
      simpa only [map_mul, hb, zero_mul, map_zero] using hh
    exact hunit.mul_left_cancel (hh'.trans (mul_zero _).symm)
  obtain ⟨g, hg⟩ := exists_global_of_zero_on_overlap W Z hcover s hs
  let qT := Ideal.Quotient.lift I (α.comp bmap) hkill
  let lift1 : Spec (.of T) ⟶ E :=
    pullback.lift (Spec.map (CommRingCat.ofHom α) ≫ j) (Spec.map (CommRingCat.ofHom qT)) (by
      rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_comp]
      rfl)
  let lift2 : Spec (.of T) ⟶ E :=
    pullback.lift (Spec.map (CommRingCat.ofHom β) ≫ j) (Spec.map (CommRingCat.ofHom qT)) (by
      rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext heq.symm)
  have lift_p (φ : B →+* T) (l : Spec (.of T) ⟶ E)
      (hl : l ≫ p = Spec.map (CommRingCat.ofHom φ) ≫ j) :
      l.appTop g = (Spec.map (CommRingCat.ofHom φ)).appTop (j.appLE U ⊤ hjU c) := by
    have hW : (⊤ : (Spec (.of T)).Opens) ≤ l ⁻¹ᵁ W := by
      change ⊤ ≤ (l ≫ p) ⁻¹ᵁ U
      rw [hl, Scheme.Hom.comp_preimage, top_le_iff.mp hjU]
      exact le_rfl
    have h₁ := l.map_appLE hW (homOfLE (le_top : W ≤ ⊤)).op
    have h₂ := l.appLE_comp_appLE p U W ⊤ le_rfl hW
    have h₃ := (Spec.map (CommRingCat.ofHom φ)).appLE_comp_appLE j U ⊤ ⊤ hjU le_rfl
    have congrLE (l₁ l₂ : Spec (.of T) ⟶ X) (e : l₁ = l₂)
        (e₁ : ⊤ ≤ l₁ ⁻¹ᵁ U) (e₂ : ⊤ ≤ l₂ ⁻¹ᵁ U) :
        l₁.appLE U ⊤ e₁ = l₂.appLE U ⊤ e₂ := by
      subst l₂
      rfl
    have h₄ := h₂.trans ((congrLE _ _ hl _ _).trans h₃.symm)
    have ha := CategoryTheory.congr_fun h₁ g
    change l.appLE W ⊤ hW (E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g) =
      l.appLE ⊤ ⊤ _ g at ha
    rw [hg] at ha
    have hb := CategoryTheory.congr_fun h₄ c
    change l.appLE W ⊤ hW (p.appLE U W le_rfl c) =
      (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_rfl (j.appLE U ⊤ hjU c) at hb
    rw [p.appLE_eq_app] at hb
    have happ {Y : Scheme.{u}} (m : Spec (.of T) ⟶ Y) (h : ⊤ ≤ m ⁻¹ᵁ ⊤) :
        m.appLE ⊤ ⊤ h = m.appTop := (m.app_eq_appLE (U := ⊤)).symm
    rw [happ l _] at ha
    have hc := CategoryTheory.congr_fun (happ (Spec.map (CommRingCat.ofHom φ)) le_rfl)
      (j.appLE U ⊤ hjU c)
    exact ha.symm.trans (hb.trans hc)
  intro H
  obtain ⟨a, rfl⟩ := H g
  have eq12 : lift1 ≫ divisorToSpec f I = lift2 ≫ divisorToSpec f I := by
    simp only [divisorToSpec, ← Category.assoc]
    change (lift1 ≫ p) ≫ f = (lift2 ≫ p) ≫ f
    rw [show lift1 ≫ p = Spec.map (CommRingCat.ofHom α) ≫ j from pullback.lift_fst _ _ _,
      show lift2 ≫ p = Spec.map (CommRingCat.ofHom β) ≫ j from pullback.lift_fst _ _ _,
      Category.assoc, Category.assoc, hj, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext heq)
  have eq12' := CategoryTheory.congr_fun (congrArg Scheme.Hom.appTop eq12)
    ((Scheme.ΓSpecIso (.of R)).inv a)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at eq12'
  change lift1.appTop (restrictToDivisor f I a) = lift2.appTop (restrictToDivisor f I a) at eq12'
  rw [lift_p α lift1 (pullback.lift_fst _ _ _), lift_p β lift2 (pullback.lift_fst _ _ _)] at eq12'
  apply hne
  have e : j.appLE U ⊤ hjU c =
      (Scheme.ΓSpecIso (.of B)).inv ((Scheme.ΓSpecIso (.of B)).hom (j.appLE U ⊤ hjU c)) :=
    (CategoryTheory.congr_fun (Scheme.ΓSpecIso (.of B)).hom_inv_id _).symm
  rw [e] at eq12'
  let a := (Scheme.ΓSpecIso (.of B)).hom (j.appLE U ⊤ hjU c)
  exact (spec_map_eval α a).symm.trans
    ((congrArg (fun v => (Scheme.ΓSpecIso (.of T)).hom v) eq12').trans (spec_map_eval β a))

namespace Model

theorem chartY_coeff (c : k) :
    chartY (algebraMap A (Q F) (C (C c))) = algebraMap A (Q G) (C (C c)) := by
  apply QuadraticAlgebra.ext <;> simp [chartY, substY]

theorem chartY_ft : chartY.FiniteType := by
  classical
  letI : Algebra (Q F) (Q G) := chartY.toAlgebra
  let D := Algebra.adjoin (Q F) ({t₁, w₁} : Set (Q G))
  have ht : t₁ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hw : w₁ ∈ D := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb : b₁ ∈ D := by
    rw [← chartY_y]
    exact D.algebraMap_mem y₁
  have hc (c : k) : algebraMap A (Q G) (C (C c)) ∈ D := by
    rw [← chartY_coeff]
    exact D.algebraMap_mem _
  have hC (p : k[X]) : algebraMap A (Q G) (C p) ∈ D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact D.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      exact D.mul_mem (hc c) (D.pow_mem hb _)
  have hA (p : A) : algebraMap A (Q G) p ∈ D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact D.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact D.mul_mem (hC c) (D.pow_mem ht _)
  have hD : D = ⊤ := by
    apply top_unique
    intro v _
    have e : v = algebraMap A (Q G) v.re + algebraMap A (Q G) v.im * w₁ := by
      apply QuadraticAlgebra.ext <;> simp [w₁, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [e]
    exact D.add_mem (hA _) (D.mul_mem (hA _) hw)
  refine ⟨⟨{t₁, w₁}, ?_⟩⟩
  simpa [D] using hD

theorem ry_ft : @RingHom.FiniteType R CY _ _ ry :=
  RingHom.finiteType_localizationPreserves chartY S R CY chartY_ft

end Model

namespace Model

def swapPoly : A →+* A := eval₂RingHom (eval₂RingHom (C.comp C : k →+* A) x₀) y₀

theorem swapPoly_x : swapPoly x₀ = y₀ := by simp [swapPoly, x₀]
theorem swapPoly_y : swapPoly y₀ = x₀ := by simp [swapPoly, y₀]
theorem swapPoly_C (c : k) : swapPoly (C (C c)) = C (C c) := by simp [swapPoly]

theorem swapPoly_swapPoly : swapPoly.comp swapPoly = RingHom.id A := by
  apply Polynomial.ringHom_ext
  · intro a
    have e : (swapPoly.comp swapPoly).comp (C : k[X] →+* A) = C := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, swapPoly_C]
      · exact (congrArg swapPoly swapPoly_y).trans swapPoly_x
    exact RingHom.congr_fun e a
  · exact (congrArg swapPoly swapPoly_x).trans swapPoly_y

theorem swapPoly_F : swapPoly F = F := by
  rw [show F = y₀ * x₀^5 + y₀^5 * x₀ by unfold F y₀; rw [map_pow]]
  simp only [map_add, map_mul, map_pow, swapPoly_y, swapPoly_x]
  ring

def swapQ : Q F →+* Q F := qmap (c := 1) swapPoly (by simp [swapPoly_F])

theorem swapQ_swapQ (a : Q F) : swapQ (swapQ a) = a := by
  have h (p : A) := RingHom.congr_fun swapPoly_swapPoly p
  apply QuadraticAlgebra.ext <;> simp only [swapQ, qmap_re, qmap_im, mul_one] <;> apply h

theorem swapQ_origin : origin.comp swapQ = origin := by
  have h : originPoly.comp swapPoly = originPoly := by
    apply Polynomial.ringHom_ext
    · intro a
      have e : (originPoly.comp swapPoly).comp (C : k[X] →+* A) = originPoly.comp C := by
        apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, swapPoly_C]
        · change originPoly (swapPoly y₀) = originPoly y₀
          rw [swapPoly_y]
          simp [originPoly, x₀, y₀]
      exact RingHom.congr_fun e a
    · change originPoly (swapPoly x₀) = originPoly x₀
      rw [swapPoly_x]
      simp [originPoly, x₀, y₀]
  ext a : 1
  simp only [RingHom.comp_apply, origin, qeval_apply, mul_zero, add_zero, swapQ, qmap_re]
  exact RingHom.congr_fun h a.re

theorem swapQ_mem : S ≤ S.comap swapQ := by
  intro p hp
  change origin (swapQ p) ≠ 0
  rw [← RingHom.comp_apply, swapQ_origin]
  exact hp

def swapR : R →+* R := IsLocalization.map R swapQ swapQ_mem

theorem swapR_swapR : swapR.comp swapR = RingHom.id R := by
  apply IsLocalization.ringHom_ext S
  ext p : 1
  simp only [RingHom.comp_apply, RingHom.id_apply, swapR, IsLocalization.map_eq, swapQ_swapQ]

theorem swapR_surjective : Function.Surjective swapR :=
  fun x => ⟨swapR x, RingHom.congr_fun swapR_swapR x⟩

theorem swapR_x : swapR x = y := by
  change IsLocalization.map R swapQ swapQ_mem (algebraMap (Q F) R x₁) = _
  rw [IsLocalization.map_eq]
  congr 1
  apply QuadraticAlgebra.ext <;> simp [swapQ, x₁, y₁, swapPoly_x]

theorem swapR_y : swapR y = x := by
  change IsLocalization.map R swapQ swapQ_mem (algebraMap (Q F) R y₁) = _
  rw [IsLocalization.map_eq]
  congr 1
  apply QuadraticAlgebra.ext <;> simp [swapQ, x₁, y₁, swapPoly_y]

theorem swapR_z : swapR z = z := by
  change IsLocalization.map R swapQ swapQ_mem (algebraMap (Q F) R z₁) = _
  rw [IsLocalization.map_eq]
  congr 1
  apply QuadraticAlgebra.ext <;> simp [swapQ, z₁]

def rx : R →+* CY := ry.comp swapR

theorem rx_ft (h : @RingHom.FiniteType R CY _ _ ry) : @RingHom.FiniteType R CY _ _ rx :=
  h.comp (@RingHom.FiniteType.of_surjective R R _ _ swapR swapR_surjective)

end Model

universe v

theorem finiteness_of_two_charts {R B C : Type v} [CommRing R] [CommRing B] [CommRing C]
    {X : Scheme.{v}} (f : X ⟶ Spec (.of R))
    (j : Spec (.of B) ⟶ X) (k : Spec (.of C) ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k]
    (hcover : j.opensRange ⊔ k.opensRange = ⊤)
    (fy : R →+* B) (fx : R →+* C)
    (hjy : j ≫ f = Spec.map (CommRingCat.ofHom fy))
    (hkx : k ≫ f = Spec.map (CommRingCat.ofHom fx))
    (hfy : fy.FiniteType) (hfx : fx.FiniteType) :
    QuasiCompact f ∧ LocallyOfFiniteType f := by
  letI : CompactSpace X := by
    constructor
    have h : Set.range j ∪ Set.range k = Set.univ :=
      congrArg (fun U : X.Opens => (U : Set X)) hcover
    rw [← h]
    exact (isCompact_range j.continuous).union (isCompact_range k.continuous)
  let obj : Bool → Scheme.{v} := fun i => if i then Spec (.of C) else Spec (.of B)
  let maps : ∀ i, obj i ⟶ X
    | false => j
    | true => k
  let cov : X.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool obj maps (by
    intro x
    have hx : x ∈ j.opensRange ⊔ k.opensRange := by rw [hcover]; trivial
    rcases (show x ∈ Set.range j ∨ x ∈ Set.range k from hx) with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩) (by intro i; cases i <;> assumption)
  haveI (i : cov.I₀) : IsAffine (cov.X i) := by
    change IsAffine (obj i)
    cases i <;> exact inferInstanceAs (IsAffine (Spec _))
  refine ⟨inferInstance, HasRingHomProperty.of_source_openCover
    (P := @LocallyOfFiniteType) cov ?_⟩
  intro i
  cases i
  · change (j ≫ f).appTop.hom.FiniteType
    rw [hjy]
    exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
      (HasRingHomProperty.Spec_iff.mpr hfy)
  · change (k ≫ f).appTop.hom.FiniteType
    rw [hkx]
    exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
      (HasRingHomProperty.Spec_iff.mpr hfx)

end MO152100




noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open OMA.S_mo_152100 HomogeneousLocalization
open scoped nonZeroDivisors

namespace MO152100
section
variable {R : Type*} [CommRing R]
variable {I : Ideal R} {b : R} (hb : b ∈ I^1)
variable {K : Type*} [Field K] (f : R →+* K) (hf : Function.Injective f) (hb0 : b ≠ 0)

def reesEval : reesAlgebra I →+* K :=
  (eval₂RingHom f 1).comp (reesAlgebra I).val.toRingHom

@[simp] lemma reesEval_rt (n : ℕ) (v : R) (hv : v ∈ I^n) :
    reesEval (I := I) f (rt I n v hv) = f v := by
  simp [reesEval, rt_poly]

def awayEval : Away (reesGrade I) (rt I 1 b hb) →+* K :=
  (IsLocalization.Away.lift (S := Localization (Submonoid.powers (rt I 1 b hb)))
    (rt I 1 b hb) (g := reesEval f)
    (by rw [reesEval_rt]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hf).mpr hb0))).comp
    (algebraMap _ _)

set_option maxHeartbeats 800000 in
@[simp] lemma awayEval_mk (n : ℕ) (r : R) (hr : r ∈ I^n) :
    awayEval hb f hf hb0
      (Away.mk (reesGrade I) (rt_homogeneous I 1 b hb) n (rt I n r hr) (by
        simpa using rt_homogeneous I n r hr)) = f r / (f b)^n := by
  unfold awayEval IsLocalization.Away.lift
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  have hneq : f b ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ hf).mpr hb0)
  simp only [reesEval_rt, map_pow]
  field_simp

lemma awayEval_injective : Function.Injective (awayEval hb f hf hb0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (reesGrade I) (rt_homogeneous I 1 b hb) v
  have hp' : p ∈ reesGrade I n := by simpa using hp
  obtain ⟨r, hr, rfl⟩ : ∃ (r : R) (hr : r ∈ I^n), rt I n r hr = p :=
    ⟨_, _, (homog_eq_rt I hp').symm⟩
  rw [awayEval_mk] at hv
  have he : r = 0 := hf (by simpa [(map_ne_zero_iff _ hf).mpr hb0] using hv)
  subst r
  exact mk_eq_zero_of_num _ (by apply Subtype.ext; apply Subtype.ext; simp [rt_poly])

end


section Chart

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
variable {I : Ideal R} {b : R} (hb : b ∈ I^1) (f : R →+* B)
variable (hf : Function.Injective f) (hb0 : b ≠ 0)
variable (hI : Ideal.map f I ≤ Ideal.span {f b})

def chartFractionMap : R →+* FractionRing B := (algebraMap B _).comp f

include hf in
theorem chartFractionMap_inj : Function.Injective (chartFractionMap f) :=
  (IsFractionRing.injective B (FractionRing B)).comp hf

include hI in
theorem awayEval_mem_range (v : Away (reesGrade I) (rt I 1 b hb)) :
    awayEval hb (chartFractionMap f) (chartFractionMap_inj f hf) hb0 v ∈
      (algebraMap B (FractionRing B)).range := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (reesGrade I) (rt_homogeneous I 1 b hb) v
  have hp' : p ∈ reesGrade I n := by simpa using hp
  obtain ⟨r, hr, rfl⟩ : ∃ (r : R) (hr : r ∈ I^n), rt I n r hr = p :=
    ⟨_, _, (homog_eq_rt I hp').symm⟩
  rw [awayEval_mk]
  have hmem : f r ∈ Ideal.span {f b ^ n} := by
    rw [← Ideal.span_singleton_pow]
    apply (pow_le_pow_left' hI n)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨c, ?_⟩
  have hn : chartFractionMap f b ≠ 0 :=
    (map_ne_zero_iff (chartFractionMap f) (chartFractionMap_inj f hf)).mpr hb0
  apply (eq_div_iff (pow_ne_zero _ hn)).mpr
  change algebraMap B (FractionRing B) c * (algebraMap B (FractionRing B) (f b))^n =
    algebraMap B (FractionRing B) (f r)
  rw [hc, map_mul, map_pow, mul_comm]

def awayToChart : Away (reesGrade I) (rt I 1 b hb) →+* B :=
  ((RingEquiv.ofBijective (algebraMap B (FractionRing B)).rangeRestrict
    ⟨fun x y h => IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩).symm.toRingHom).comp
    ((awayEval hb (chartFractionMap f) (chartFractionMap_inj f hf) hb0).codRestrict _
      (awayEval_mem_range hb f hf hb0 hI))

end Chart

section ChartProperties

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
variable {I : Ideal R} {b : R} (hb : b ∈ I^1) (f : R →+* B)
variable (hf : Function.Injective f) (hb0 : b ≠ 0)
variable (hI : Ideal.map f I ≤ Ideal.span {f b})

theorem awayToChart_eval (v : Away (reesGrade I) (rt I 1 b hb)) :
    algebraMap B (FractionRing B) (awayToChart hb f hf hb0 hI v) =
      awayEval hb (chartFractionMap f) (chartFractionMap_inj f hf) hb0 v := by
  let e := RingEquiv.ofBijective (algebraMap B (FractionRing B)).rangeRestrict
    ⟨fun x y h => IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  change (e (e.symm ⟨_, awayEval_mem_range hb f hf hb0 hI v⟩)).val = _
  rw [e.apply_symm_apply]

def chartConst (r : R) : Away (reesGrade I) (rt I 1 b hb) :=
  fromZeroRingHom _ _ (reesConstants I r)

theorem awayToChart_const (r : R) : awayToChart hb f hf hb0 hI (chartConst hb r) = f r := by
  apply IsFractionRing.injective B (FractionRing B)
  rw [awayToChart_eval]
  have e : chartConst hb r = Away.mk (reesGrade I) (rt_homogeneous I 1 b hb) 0
      (rt I 0 r (by simp)) (by simpa using rt_homogeneous I 0 r (by simp)) := by
    congr 1
  rw [e, awayEval_mk, pow_zero, div_one]
  rfl

def chartRatio (a : R) (ha : a ∈ I^1) : Away (reesGrade I) (rt I 1 b hb) :=
  Away.isLocalizationElem (rt_homogeneous I 1 b hb) (rt_homogeneous I 1 a ha)

theorem awayToChart_ratio (a : R) (ha : a ∈ I^1) (c : B) (hc : f a = c * f b) :
    awayToChart hb f hf hb0 hI (chartRatio hb a ha) = c := by
  apply IsFractionRing.injective B (FractionRing B)
  rw [awayToChart_eval]
  have e : chartRatio hb a ha = Away.mk (reesGrade I) (rt_homogeneous I 1 b hb) 1
      (rt I 1 a ha) (by simpa using rt_homogeneous I 1 a ha) := by
    unfold chartRatio Away.isLocalizationElem
    simp only [pow_one]
  rw [e, awayEval_mk, pow_one]
  change algebraMap B (FractionRing B) (f a) / algebraMap B (FractionRing B) (f b) = _
  rw [hc, map_mul, mul_div_cancel_right₀]
  exact (map_ne_zero_iff (algebraMap B (FractionRing B)) (IsFractionRing.injective B _)).mpr
    ((map_ne_zero_iff f hf).mpr hb0)

theorem awayToChart_inj : Function.Injective (awayToChart hb f hf hb0 hI) := by
  intro x y h
  apply awayEval_injective hb (chartFractionMap f) (chartFractionMap_inj f hf) hb0
  rw [← awayToChart_eval hb f hf hb0 hI, ← awayToChart_eval hb f hf hb0 hI, h]

end ChartProperties

namespace Model

theorem CY_subring_top (D : Subring CY) (hR : ∀ r, ry r ∈ D) (ht : t ∈ D) (hw : w ∈ D) :
    D = ⊤ := by
  have hb : b ∈ D := ry_y ▸ hR y
  have hc (c : k) : liftY (algebraMap A (Q G) (C (C c))) ∈ D := by
    rw [← chartY_coeff]
    simpa only [liftY, ry, IsLocalization.map_eq] using
      hR (algebraMap (Q F) R (algebraMap A (Q F) (C (C c))))
  have hC (p : k[X]) : liftY (algebraMap A (Q G) (C p)) ∈ D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add]; exact D.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      exact D.mul_mem (hc c) (D.pow_mem hb _)
  have hA (p : A) : liftY (algebraMap A (Q G) p) ∈ D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact D.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      exact D.mul_mem (hC c) (D.pow_mem ht _)
  have hQ (v : Q G) : liftY v ∈ D := by
    have e : v = algebraMap A (Q G) v.re + algebraMap A (Q G) v.im * w₁ := by
      apply QuadraticAlgebra.ext <;> simp [w₁, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [e, map_add, map_mul]
    exact D.add_mem (hA _) (D.mul_mem (hA _) hw)
  apply top_unique
  intro v _
  obtain ⟨⟨q, s⟩, hv⟩ := IsLocalization.surj SY v
  obtain ⟨r, hr, he⟩ := s.property
  change chartY r = s.val at he
  let d := IsLocalization.mk' R 1 ⟨r, hr⟩
  have hd : d * algebraMap (Q F) R r = 1 := by
    simpa [d] using IsLocalization.mk'_spec R (1 : Q F) ⟨r, hr⟩
  have hds : ry d * liftY s.val = 1 := by
    rw [← he]
    have hrmap : ry (algebraMap (Q F) R r) = liftY (chartY r) := by
      exact IsLocalization.map_eq _ _
    rw [← hrmap]
    rw [← map_mul, hd, map_one]
  have e : v = liftY q * ry d := by
    change v * liftY s.val = liftY q at hv
    calc
      v = (v * liftY s.val) * ry d := by rw [mul_assoc, mul_comm (liftY _), hds, mul_one]
      _ = _ := by rw [hv]
  rw [e]
  exact D.mul_mem (hQ _) (hR _)

theorem w_sq : w ^ 2 = t^5 + t := by
  change liftY w₁ ^ 2 = liftY t₁ ^ 5 + liftY t₁
  rw [← map_pow, ← map_pow, ← map_add]
  congr 1
  have e : w₁ ^ 2 = algebraMap A (Q G) G := by
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> simp [w₁, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [e]
  change algebraMap A (Q G) (x₀ ^ 5 + x₀) = _
  rw [map_add, map_pow]
  rfl

theorem b_ne_zero : b ≠ 0 := by
  rw [← ry_y]
  exact (map_ne_zero_iff ry ry_inj).mpr y_ne_zero

end Model

end MO152100


noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace
open scoped nonZeroDivisors

namespace MO152100

universe v

def zeroPoint (A : Type v) [CommRing A] [IsDomain A] : Spec (.of A) :=
  ⟨⊥, Ideal.isPrime_bot⟩

theorem generic_field_factor {A K : Type v} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {Y : Scheme.{v}}
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] :
    ∃ k : Spec (.of K) ⟶ Spec (Y.residueField (j (zeroPoint A))),
      IsIso k ∧ k ≫ Y.fromSpecResidueField (j (zeroPoint A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ j := by
  haveI : (zeroPoint A).asIdeal.IsPrime := (zeroPoint A).isPrime
  let D := (zeroPoint A).asIdeal.ResidueField
  haveI : IsFractionRing A D := (inferInstance : IsFractionRing A (⊥ : Ideal A).ResidueField)
  let e : K ≃ₐ[A] D := IsLocalization.algEquiv A⁰ K D
  let m : CommRingCat.of D ⟶ CommRingCat.of K := CommRingCat.ofHom e.symm.toRingHom
  let i := Spec.map m
  let s := Spec.map (Scheme.Spec.residueFieldIso (.of A) (zeroPoint A)).hom
  let h := Spec.map (j.residueFieldMap (zeroPoint A))
  haveI : IsIso m := e.symm.toRingEquiv.toCommRingCatIso.isIso_hom
  haveI : IsIso i := by change IsIso (Spec.map m); infer_instance
  haveI : IsIso s := by dsimp [s]; infer_instance
  haveI : IsIso h := by dsimp [h]; infer_instance
  refine ⟨i ≫ s ≫ h, inferInstance, ?_⟩
  have he : i ≫ Spec.map (CommRingCat.ofHom (algebraMap A D)) =
      Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
    change Spec.map m ≫ _ = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext e.symm.commutes)
  have hs : s ≫ (Spec (.of A)).fromSpecResidueField (zeroPoint A) =
      Spec.map (CommRingCat.ofHom (algebraMap A D)) := by
    dsimp [s]
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    rw [← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hh : h ≫ Y.fromSpecResidueField (j (zeroPoint A)) =
      (Spec (.of A)).fromSpecResidueField (zeroPoint A) ≫ j :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j (zeroPoint A)
  calc
    (i ≫ s ≫ h) ≫ Y.fromSpecResidueField (j (zeroPoint A)) =
        (i ≫ s) ≫ (h ≫ Y.fromSpecResidueField (j (zeroPoint A))) := by simp only [Category.assoc]
    _ = (i ≫ s) ≫ ((Spec (.of A)).fromSpecResidueField (zeroPoint A) ≫ j) := by rw [hh]
    _ = _ := by rw [← Category.assoc, Category.assoc i, hs, he]

theorem appLE_top_iso {X Y : Scheme.{v}} (j : X ⟶ Y) [IsOpenImmersion j] (U : Y.Opens)
    (hU : j.opensRange = U) (h : ⊤ ≤ j ⁻¹ᵁ U) : IsIso (j.appLE U ⊤ h) := by
  haveI := j.isIso_app U hU.ge
  have e : j ⁻¹ᵁ U = ⊤ := top_le_iff.mp h
  unfold Scheme.Hom.appLE
  rw [show homOfLE h = eqToHom e.symm from Subsingleton.elim _ _]
  infer_instance

theorem affine_open_factor {A : Type v} [CommRing A] {Y : Scheme.{v}}
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] {U : Y.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ j ⁻¹ᵁ U) :
    Spec.map (j.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom) ≫ hU.fromSpec = j := by
  have e : Spec.map (Scheme.ΓSpecIso (.of A)).hom =
      (Spec (.of A)).toSpecΓ := by
    exact SpecMap_ΓSpecIso_hom (CommRingCat.of A)
  rw [Spec.map_comp, e]
  have eq := Scheme.Opens.toSpecΓ_SpecMap_appLE j U ⊤ h
  rw [Scheme.Opens.toSpecΓ_top, Category.assoc] at eq
  haveI : IsIso ((⊤ : (Spec (.of A)).Opens).ι) := (Scheme.topIso _).isIso_hom
  unfold IsAffineOpen.fromSpec
  rw [← cancel_epi ((⊤ : (Spec (.of A)).Opens).ι), ← Category.assoc, eq,
    Category.assoc, ← hU.isoSpec_hom, Iso.hom_inv_id_assoc,
    j.resLE_comp_ι h]

theorem normalize_rings {A B C D K : Type v}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Field K]
    [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra B K] [Algebra A K] [Algebra C D]
    [IsScalarTower A B K] [IsFractionRing B K] [Algebra.IsIntegral A B]
    (c : C ≃+* A) (d : D ≃+* K)
    (h : d.toRingHom.comp (algebraMap C D) = (algebraMap A K).comp c.toRingHom) :
    ∃ e : integralClosure C D ≃+* B,
      e.toRingHom.comp (algebraMap C (integralClosure C D)) = (algebraMap A B).comp c.toRingHom := by
  letI : Algebra A D := ((algebraMap C D).comp c.symm.toRingHom).toAlgebra
  have hc : (algebraMap A D).comp c.toRingHom = algebraMap C D := by
    ext x
    change algebraMap C D (c.symm (c x)) = _
    rw [c.symm_apply_apply]
  let dA : D ≃ₐ[A] K := by
    refine { d with commutes' := ?_ }
    intro x
    have hx := RingHom.congr_fun h (c.symm x)
    change d (algebraMap C D (c.symm x)) = algebraMap A K (c (c.symm x)) at hx
    change d (algebraMap C D (c.symm x)) = algebraMap A K x
    simpa only [c.apply_symm_apply] using hx
  have mem (v : D) : v ∈ integralClosure C D ↔ ∃ b : B, algebraMap B K b = d v := by
    change IsIntegral C v ↔ _
    rw [c.isIntegral_iff hc, ← isIntegral_algEquiv dA]
    exact IsIntegralClosure.isIntegral_iff (A := B) (R := A)
  let i : B →+* D := d.symm.toRingHom.comp (algebraMap B K)
  let bTo : B →+* integralClosure C D := i.codRestrict _ (fun b =>
    (mem _).mpr ⟨b, (d.apply_symm_apply _).symm⟩)
  have hi : Function.Injective i := d.symm.injective.comp (IsFractionRing.injective B K)
  have hb : Function.Bijective bTo := by
    refine ⟨fun x y eq => hi (congrArg Subtype.val eq), ?_⟩
    intro z
    obtain ⟨b, hb⟩ := (mem z.val).mp z.property
    exact ⟨b, Subtype.ext (d.injective ((d.apply_symm_apply _).trans hb))⟩
  let e := (RingEquiv.ofBijective bTo hb).symm
  refine ⟨e, RingHom.ext (fun x => ?_)⟩
  apply e.symm.injective
  change e.symm (e (algebraMap C (integralClosure C D) x)) = bTo (algebraMap A B (c x))
  rw [e.symm_apply_apply]
  apply Subtype.ext
  apply d.injective
  change d (algebraMap C D x) = d (d.symm (algebraMap B K (algebraMap A B (c x))))
  rw [d.apply_symm_apply, ← IsScalarTower.algebraMap_apply]
  exact RingHom.congr_fun h x


theorem normalized_affine_chart {A B K : Type v} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Field K]
    [Algebra A B] [Algebra B K] [Algebra A K] [IsScalarTower A B K]
    [IsFractionRing B K] [IsFractionRing A K] [Algebra.IsIntegral A B]
    {Y : Scheme.{v}} (x : Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (hx : j (zeroPoint A) = x) (U : Y.Opens) (hU : IsAffineOpen U)
    (hrange : j.opensRange = U)
    [QuasiCompact (Y.fromSpecResidueField x)] [QuasiSeparated (Y.fromSpecResidueField x)] :
    let g := Y.fromSpecResidueField x
    ∃ i : Spec (.of B) ⟶ g.normalization, ∃ hi : IsOpenImmersion i,
      (letI := hi; i.opensRange = g.fromNormalization ⁻¹ᵁ U) ∧
        i ≫ g.fromNormalization = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j := by
  subst x
  let g := Y.fromSpecResidueField (j (zeroPoint A))
  obtain ⟨k, hk, hkcomp⟩ := generic_field_factor (K := K) j
  letI := hk
  have hj : ⊤ ≤ j ⁻¹ᵁ U := by rw [← hrange, j.preimage_opensRange]
  have hxU : j (zeroPoint A) ∈ U := hj (Set.mem_univ _)
  let W := g ⁻¹ᵁ U
  have hW : W = ⊤ := top_unique fun s _ => by
    change g s ∈ U
    simpa [g] using hxU
  have hkW : k.opensRange = W := by rw [hW, k.opensRange_of_isIso]
  have hk' : ⊤ ≤ k ⁻¹ᵁ W := by rw [← hkW, k.preimage_opensRange]
  haveI := appLE_top_iso j U hrange hj
  haveI := appLE_top_iso k W hkW hk'
  let cIso := asIso (j.appLE U ⊤ hj) ≪≫ Scheme.ΓSpecIso (.of A)
  let dIso := asIso (k.appLE W ⊤ hk') ≪≫ Scheme.ΓSpecIso (.of K)
  letI : Algebra Γ(Y, U) Γ(Spec (Y.residueField (j (zeroPoint A))), W) :=
    (g.app U).hom.toAlgebra
  have hcomp : g.app U ≫ dIso.hom = cIso.hom ≫ CommRingCat.ofHom (algebraMap A K) := by
    let l := Spec.map (CommRingCat.ofHom (algebraMap A K))
    have e1 := k.appLE_comp_appLE g U W ⊤ le_rfl hk'
    have hl : ⊤ ≤ l ⁻¹ᵁ ⊤ := by simp
    have e2 := l.appLE_comp_appLE j U ⊤ ⊤ hj hl
    have eqLE (f₁ f₂ : Spec (.of K) ⟶ Y) (e : f₁ = f₂)
        (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ U) :
        f₁.appLE U ⊤ h₁ = f₂.appLE U ⊤ h₂ := by
      subst f₂
      rfl
    have e := e1.trans ((eqLE _ _ hkcomp _ _).trans e2.symm)
    have happ : l.appLE ⊤ ⊤ hl = l.appTop := (l.app_eq_appLE (U := ⊤)).symm
    rw [g.appLE_eq_app, happ] at e
    change g.app U ≫ (k.appLE W ⊤ hk' ≫ (Scheme.ΓSpecIso (.of K)).hom) = _
    rw [← Category.assoc, e, Category.assoc]
    change _ ≫ (Spec.map (CommRingCat.ofHom (algebraMap A K))).appTop ≫ _ = _
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  obtain ⟨e, he⟩ := normalize_rings (B := B) cIso.commRingCatIsoToRingEquiv
    dIso.commRingCatIsoToRingEquiv (congrArg CommRingCat.Hom.hom hcomp)
  let C := integralClosure Γ(Y, U) Γ(Spec (Y.residueField (j (zeroPoint A))), W)
  let m : CommRingCat.of C ⟶ CommRingCat.of B := CommRingCat.ofHom e.toRingHom
  let i₀ := Spec.map m
  haveI : IsIso m := e.toCommRingCatIso.isIso_hom
  haveI : IsIso i₀ := by change IsIso (Spec.map m); infer_instance
  let ι : Spec (.of C) ⟶ g.normalization := g.normalizationOpenCover.f ⟨U, hU⟩
  haveI : IsOpenImmersion ι := g.normalizationOpenCover.map_prop ⟨U, hU⟩
  let i := i₀ ≫ ι
  haveI : IsOpenImmersion i := IsOpenImmersion.comp _ _
  refine ⟨i, inferInstance, ?_, ?_⟩
  · exact (Scheme.Hom.opensRange_comp_of_isIso i₀ ι).trans (g.fromNormalization_preimage ⟨U, hU⟩).symm
  · let n : Γ(Y, U) ⟶ CommRingCat.of C := g.normalizationDiagramMap.app (Opposite.op U)
    have hnm : n ≫ m = cIso.hom ≫ CommRingCat.ofHom (algebraMap A B) :=
      CommRingCat.hom_ext he
    have hι : ι ≫ g.fromNormalization = Spec.map n ≫ hU.fromSpec :=
      g.ι_fromNormalization ⟨U, hU⟩
    have hc : Spec.map cIso.hom ≫ hU.fromSpec = j := affine_open_factor j hU hj
    change (Spec.map m ≫ ι) ≫ g.fromNormalization = _
    rw [Category.assoc, hι, ← Spec.map_comp_assoc, hnm, Spec.map_comp, Category.assoc, hc]

end MO152100


noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open OMA.S_mo_152100 HomogeneousLocalization
open scoped nonZeroDivisors

namespace MO152100

section ReesGeometry

universe v

variable {R : Type v} [CommRing R] [IsDomain R] {I : Ideal R}
variable {a b : R} (hb : b ∈ I^1)

abbrev reesOpen := Proj.basicOpen (reesGrade I) (rt I 1 b hb)
abbrev reesι := Proj.awayι (reesGrade I) (rt I 1 b hb) (rt_homogeneous I 1 b hb) Nat.one_pos

def chartConstHom : R →+* Away (reesGrade I) (rt I 1 b hb) :=
  (fromZeroRingHom (reesGrade I) (x := Submonoid.powers (rt I 1 b hb))).comp (reesConstants I)

theorem reesι_base :
    reesι hb ≫ blowupToSpec I = Spec.map (CommRingCat.ofHom (chartConstHom hb)) := by
  rw [blowupToSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem reesι_overlap (ha : a ∈ I^1) :
    reesι hb ⁻¹ᵁ reesOpen ha = PrimeSpectrum.basicOpen (chartRatio hb a ha) :=
  Proj.awayι_preimage_basicOpen (reesGrade I) (rt_homogeneous I 1 b hb) Nat.one_pos
    (rt_homogeneous I 1 a ha) Nat.one_pos

theorem reesι_generic (hI : I ≠ ⊥) [IsDomain (Away (reesGrade I) (rt I 1 b hb))] :
    reesι hb (zeroPoint (Away (reesGrade I) (rt I 1 b hb))) = reesGenericPoint I hI := by
  let j := reesι hb
  let o := zeroPoint (Away (reesGrade I) (rt I 1 b hb))
  let p := reesGenericPoint I hI
  have hp (q : ProjectiveSpectrum (reesGrade I)) : p ⤳ q := by
    apply specializes_iff_mem_closure.mpr
    apply (ProjectiveSpectrum.le_iff_mem_closure (reesGrade I) p q).mp
    rw [← ProjectiveSpectrum.as_ideal_le_as_ideal]
    exact bot_le
  have hpU : p ∈ j.opensRange := (hp (j o)).mem_open j.opensRange.2 ⟨o, rfl⟩
  obtain ⟨q, hq⟩ := hpU
  have hh : q ⤳ o := j.isOpenEmbedding.isInducing.specializes_iff.mp (by
    rw [hq]
    exact hp (j o))
  have hle : q.asIdeal ≤ o.asIdeal := (PrimeSpectrum.le_iff_specializes q o).mpr hh
  have he : q = o := by
    apply PrimeSpectrum.ext
    apply le_antisymm hle
    exact bot_le
  simpa only [he] using hq


section NormalizedRees

variable {B : Type v} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]

theorem normalized_rees_chart (I : Ideal R) (hI : I ≠ ⊥) {num den : R}
    (hnum : num ∈ I^1) (hden : den ∈ I^1)
    (ψ : Away (reesGrade I) (rt I 1 den hden) →+* B) (hψ : Function.Injective ψ)
    (hfrac : letI := ((algebraMap B (FractionRing B)).comp ψ).toAlgebra
      IsFractionRing (Away (reesGrade I) (rt I 1 den hden)) (FractionRing B))
    (hint : ψ.IsIntegral) (φ : R →+* B) (t : B)
    (hconst : ∀ r : R, ψ (chartConstHom hden r) = φ r)
    (hτ : ψ (chartRatio hden num hnum) = t) :
    let g := genericPointMap I hI
    ∃ j : Spec (.of B) ⟶ g.normalization, ∃ hj : IsOpenImmersion j,
      (letI := hj; j.opensRange = g.fromNormalization ⁻¹ᵁ reesOpen hden) ∧
      j ≫ normalizedBlowupMap I hI = Spec.map (CommRingCat.ofHom φ) ∧
      j ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ reesOpen hnum) =
        (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv t) := by
  let D := Away (reesGrade I) (rt I 1 den hden)
  let K := FractionRing B
  letI : IsDomain D := hψ.isDomain ψ
  letI : Algebra D B := ψ.toAlgebra
  letI : Algebra D K := ((algebraMap B K).comp ψ).toAlgebra
  letI hTower : @IsScalarTower D B K (inferInstance : Algebra D B).toSMul
      (inferInstance : Algebra B K).toSMul (inferInstance : Algebra D K).toSMul :=
    IsScalarTower.of_algebraMap_eq' (R := D) (S := B) (A := K) rfl
  haveI : IsFractionRing D K := hfrac
  haveI : Algebra.IsIntegral D B := (algebraMap_isIntegral_iff (R := D) (A := B)).mp hint
  have hU : IsAffineOpen (reesOpen hden) := Proj.isAffineOpen_basicOpen (reesGrade I)
    (rt I 1 den hden) (rt_homogeneous I 1 den hden) Nat.one_pos
  have hUrange : (reesι hden).opensRange = reesOpen hden := Proj.opensRange_awayι (reesGrade I)
    (rt I 1 den hden) (rt_homogeneous I 1 den hden) Nat.one_pos
  have hgen := reesι_generic hden hI
  haveI : QuasiCompact ((blowup I).fromSpecResidueField (reesGenericPoint I hI)) :=
    inferInstanceAs (QuasiCompact (genericPointMap I hI))
  haveI : QuasiSeparated ((blowup I).fromSpecResidueField (reesGenericPoint I hI)) :=
    inferInstanceAs (QuasiSeparated (genericPointMap I hI))
  obtain ⟨j, hj, hjrange, hcomp⟩ := normalized_affine_chart (A := D) (B := B) (K := K)
    (reesGenericPoint I hI) (reesι hden) hgen (reesOpen hden) hU hUrange
  letI := hj
  let g := genericPointMap I hI
  have hcomp' : j ≫ g.fromNormalization = Spec.map (CommRingCat.ofHom ψ) ≫ reesι hden := hcomp
  refine ⟨j, hj, hjrange, ?_, ?_⟩
  · let p : g.normalization ⟶ blowup I := g.fromNormalization
    let q := blowupToSpec I
    change j ≫ p ≫ q = _
    have he : ((CommRingCat.ofHom (chartConstHom hden)) ≫ CommRingCat.ofHom ψ) =
        CommRingCat.ofHom φ := CommRingCat.hom_ext (RingHom.ext hconst)
    calc
      j ≫ p ≫ q = (j ≫ p) ≫ q := (Category.assoc j p q).symm
      _ = (Spec.map (CommRingCat.ofHom ψ) ≫ reesι hden) ≫ q :=
        congrArg (fun k : Spec (.of B) ⟶ blowup I => k ≫ q) hcomp'
      _ = Spec.map (CommRingCat.ofHom ψ) ≫ reesι hden ≫ q := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (chartConstHom hden)) :=
        congrArg (fun k => Spec.map (CommRingCat.ofHom ψ) ≫ k) (reesι_base hden)
      _ = Spec.map (CommRingCat.ofHom φ) := (Spec.map_comp _ _).symm.trans (congrArg Spec.map he)
  · change j ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ reesOpen hnum) = _
    have hp : j ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ reesOpen hnum) =
        Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ (reesι hden ⁻¹ᵁ reesOpen hnum) :=
      congrArg (fun k : Spec (.of B) ⟶ blowup I => k ⁻¹ᵁ reesOpen hnum) hcomp'
    refine hp.trans ?_
    rw [reesι_overlap, SpecMap_preimage_basicOpen, basicOpen_eq_of_affine]
    exact congrArg PrimeSpectrum.basicOpen hτ

end NormalizedRees

end ReesGeometry

end MO152100

namespace MO152100.Model

universe u

set_option maxHeartbeats 1000000 in
theorem chart_section_obstruction {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) (I : Ideal A)
    (Ux Uy : Y.Opens) (U_cover : Uy ⊔ Ux = ⊤)
    (j : Spec (.of B) ⟶ Y) [IsOpenImmersion j] (bmap : A →+* B)
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom bmap))
    (hjrange : j.opensRange = Uy)
    (t c₀ d₀ : B) (hoverlap : j ⁻¹ᵁ Ux =
      (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv t))
    (r : A) (hr : r ∈ I) (hrel : t * c₀ = bmap r * d₀)
    (α β : B →+* T) (heq : α.comp bmap = β.comp bmap)
    (hkill : I ≤ RingHom.ker (α.comp bmap)) (hne : α c₀ ≠ β c₀) :
    ¬ Function.Surjective (restrictToDivisor f I) := by
  let U := j.opensFunctor.obj ⊤
  have eU : U = Uy := (j.image_top_eq_opensRange).trans hjrange
  have hU : (⊤ : (Spec (.of B)).Opens) ≤ j ⁻¹ᵁ U := (j.preimage_image_eq ⊤).ge
  let es := j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of B)
  let c : Γ(Y, U) := es.inv c₀
  let d : Γ(Y, U) := es.inv d₀
  let s : Γ(Y, U) := es.inv t
  have ht : Y.basicOpen s = U ⊓ Ux := by
    change Y.basicOpen ((j.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv t)) = _
    rw [← Scheme.image_basicOpen j, ← hoverlap, j.image_preimage_eq_opensRange_inf,
      ← j.image_top_eq_opensRange]
  have hjse : ∀ v : Γ(Y, U),
      es.hom v = (Scheme.ΓSpecIso (.of B)).hom (j.appLE U ⊤ hU v) := by
    intro v
    change (Scheme.ΓSpecIso (.of B)).hom ((j.appIso ⊤).hom v) = _
    rw [j.appIso_hom']
  have hconst : es.hom (f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of A)).inv r)) =
      bmap r := by
    rw [hjse]
    have hh := j.appLE_comp_appLE f ⊤ U ⊤ (by simp) hU
    have hcomp : (j ≫ f).appTop = (Spec.map (CommRingCat.ofHom bmap)).appTop :=
      congrArg Scheme.Hom.appTop hj
    have hh' := CategoryTheory.congr_fun hh ((Scheme.ΓSpecIso (.of A)).inv r)
    change j.appLE U ⊤ hU (f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of A)).inv r)) =
      (j ≫ f).appLE ⊤ ⊤ _ ((Scheme.ΓSpecIso (.of A)).inv r) at hh'
    rw [show (j ≫ f).appLE ⊤ ⊤ _ = (j ≫ f).appTop from
      ((j ≫ f).app_eq_appLE (U := ⊤)).symm, hcomp] at hh'
    rw [hh']
    exact spec_map_eval bmap r
  have hmul : s * c = f.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of A)).inv r) * d := by
    apply (ConcreteCategory.bijective_of_isIso es.hom).injective
    simp only [map_mul, hconst]
    change es.hom (es.inv t) * es.hom (es.inv c₀) = bmap r * es.hom (es.inv d₀)
    have he (v : B) : es.hom (es.inv v) = v := CategoryTheory.congr_fun es.inv_hom_id v
    simpa only [he] using hrel
  refine non_surj_on_two_charts f I U Ux (by rw [eU, U_cover]) s c d ht r hr
    hmul j hU bmap hj α β heq hkill ?_
  rw [← hjse]
  have he : es.hom c = c₀ := CategoryTheory.congr_fun es.inv_hom_id c₀
  rw [he]
  exact hne


theorem chart_divides {A B : Type*} [CommRing A] [CommRing B]
    (J : Ideal A) (num den : A) (φ : A →+* B) (t : B) (hI : J = Ideal.span {num, den})
    (hnum : φ num = t * φ den) : Ideal.map φ J ≤ Ideal.span {φ den} := by
  rw [hI, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, Ideal.span_le]
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · exact Ideal.mem_span_singleton'.mpr ⟨t, hnum.symm⟩
  · rw [Set.mem_singleton_iff.mp hr]
    exact Ideal.subset_span (Set.mem_singleton _)


end MO152100.Model

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open OMA.S_mo_152100 HomogeneousLocalization
open scoped nonZeroDivisors

namespace MO152100

universe u v

structure TwoChartData (R B T : Type u) [CommRing R] [CommRing B] [CommRing T] where
  a : R
  d : R
  t : B
  b : B
  w : B
  onY : R →+* B
  onX : R →+* B
  α : B →+* T
  β : B →+* T
  a_ne : a ≠ 0
  d_ne : d ≠ 0
  b_ne : b ≠ 0
  injectiveY : Function.Injective onY
  injectiveX : Function.Injective onX
  finiteTypeY : RingHom.FiniteType onY
  finiteTypeX : RingHom.FiniteType onX
  ratioY : onY a = t * onY d
  ratioX : onX d = t * onX a
  rangeX : RingHom.range onY ≤ RingHom.range onX
  b_mem : b ∈ RingHom.range onY
  bw_mem : b^3 * w ∈ RingHom.range onY
  w_sq : w ^ 2 = t ^ 5 + t
  subring_top : ∀ D : Subring B, (∀ r, onY r ∈ D) → t ∈ D → w ∈ D → D = ⊤
  relation : t * (b^2 * w) = onY d * w
  agree : RingHom.comp α onY = RingHom.comp β onY
  kill_a : α (onY a) = 0
  kill_d : α (onY d) = 0
  different : α (b^2 * w) ≠ β (b^2 * w)

namespace TwoChartData

variable {R B T : Type u} [CommRing R] [CommRing B] [CommRing T]

theorem injective_ulift {A C : Type u} [CommRing A] [CommRing C] (f : A →+* C)
    (hf : Function.Injective f) : Function.Injective (f.ulift.{v, v}) :=
  ULift.ringEquiv.symm.injective.comp (hf.comp ULift.ringEquiv.injective)

theorem finiteType_ulift {A C : Type u} [CommRing A] [CommRing C] (f : A →+* C)
    (hf : f.FiniteType) : (f.ulift.{v, v}).FiniteType := by
  let eA : ULift.{v} A ≃+* A := ULift.ringEquiv
  let eC : ULift.{v} C ≃+* C := ULift.ringEquiv
  exact (RingHom.FiniteType.of_surjective eC.symm.toRingHom eC.symm.surjective).comp
    (hf.comp (RingHom.FiniteType.of_surjective eA.toRingHom eA.surjective))

def ulift (m : TwoChartData R B T) : TwoChartData (ULift.{v} R) (ULift.{v} B) (ULift.{v} T) where
  a := ⟨m.a⟩
  d := ⟨m.d⟩
  t := ⟨m.t⟩
  b := ⟨m.b⟩
  w := ⟨m.w⟩
  onY := m.onY.ulift
  onX := m.onX.ulift
  α := m.α.ulift
  β := m.β.ulift
  a_ne h := m.a_ne (congrArg ULift.down h)
  d_ne h := m.d_ne (congrArg ULift.down h)
  b_ne h := m.b_ne (congrArg ULift.down h)
  injectiveY := injective_ulift m.onY m.injectiveY
  injectiveX := injective_ulift m.onX m.injectiveX
  finiteTypeY := finiteType_ulift m.onY m.finiteTypeY
  finiteTypeX := finiteType_ulift m.onX m.finiteTypeX
  ratioY := congrArg ULift.up m.ratioY
  ratioX := congrArg ULift.up m.ratioX
  rangeX := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨s, hs⟩ := m.rangeX (x := m.onY r.down) ⟨r.down, rfl⟩
    exact ⟨⟨s⟩, congrArg ULift.up hs⟩
  b_mem := by
    obtain ⟨r, hr⟩ := m.b_mem
    exact ⟨⟨r⟩, congrArg ULift.up hr⟩
  bw_mem := by
    obtain ⟨r, hr⟩ := m.bw_mem
    exact ⟨⟨r⟩, congrArg ULift.up hr⟩
  w_sq := congrArg ULift.up m.w_sq
  subring_top := by
    intro D hR ht hw
    let eB : ULift.{v} B ≃+* B := ULift.ringEquiv
    let P := D.comap eB.symm.toRingHom
    have hP : P = ⊤ := m.subring_top P (fun r => hR ⟨r⟩) ht hw
    apply top_unique
    intro x _
    change x.down ∈ P
    rw [hP]
    trivial
  relation := congrArg ULift.up m.relation
  agree := by
    ext r : 1
    exact congrArg ULift.up (RingHom.congr_fun m.agree r.down)
  kill_a := congrArg ULift.up m.kill_a
  kill_d := congrArg ULift.up m.kill_d
  different h := m.different (congrArg ULift.down h)

variable (m : TwoChartData R B T)

def ideal : Ideal R := Ideal.span {m.a, m.d}

theorem a_mem : m.a ∈ m.ideal := Ideal.subset_span (Set.mem_insert _ _)

theorem d_mem : m.d ∈ m.ideal := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem ideal_ne_bot : m.ideal ≠ ⊥ := fun h => m.a_ne (Ideal.mem_bot.mp (h ▸ m.a_mem))

section Normalize

variable {D : Type*} [CommRing D] (φ : D →+* B)

theorem chart_integral (hR : ∀ r : R, m.onY r ∈ φ.range)
    (ht : m.t ∈ φ.range) : φ.IsIntegral := by
  letI : Algebra D B := φ.toAlgebra
  apply (algebraMap_isIntegral_iff (R := D) (A := B)).mpr
  let S : Subring B := (integralClosure D B).toSubring
  have hm {a : B} (ha : a ∈ φ.range) : a ∈ S := by
    obtain ⟨x, rfl⟩ := ha
    exact (integralClosure D B).algebraMap_mem x
  obtain ⟨τ, hτ⟩ := ht
  have hw : m.w ∈ S := by
    change IsIntegral D m.w
    refine ⟨X^2 - C (τ^5 + τ), monic_X_pow_sub_C _ (by decide), ?_⟩
    let ev : D[X] →+* B := eval₂RingHom φ m.w
    have hex : ev X = m.w := eval₂_X _ _
    have hec : ev (C (τ^5 + τ)) = φ (τ^5 + τ) := eval₂_C _ _
    change ev (X^2 - C (τ^5 + τ)) = 0
    rw [map_sub ev, map_pow ev, hex, hec, map_add φ, map_pow φ, hτ, m.w_sq, sub_self]
  have hh := m.subring_top S (fun r => hm (hR r)) (hm ⟨τ, hτ⟩) hw
  exact ⟨fun v => by change v ∈ S; rw [hh]; trivial⟩

variable [IsDomain B]

theorem chart_fraction (hinj : Function.Injective φ)
    (hR : ∀ r : R, m.onY r ∈ φ.range) (ht : m.t ∈ φ.range) :
    letI : Algebra D (FractionRing B) := ((algebraMap B (FractionRing B)).comp φ).toAlgebra
    IsFractionRing D (FractionRing B) := by
  let K := FractionRing B
  let g : D →+* K := (algebraMap B K).comp φ
  letI : Algebra D K := g.toAlgebra
  have hg : Function.Injective g := (IsFractionRing.injective B K).comp hinj
  letI : IsDomain D := hinj.isDomain φ
  let l : FractionRing D →+* K := IsFractionRing.lift (K := FractionRing D) hg
  let S := l.fieldRange
  let P : Subring B := S.toSubring.comap (algebraMap B K)
  have hm {a : B} (ha : a ∈ φ.range) : a ∈ P := by
    obtain ⟨r, rfl⟩ := ha
    exact ⟨algebraMap D (FractionRing D) r, IsFractionRing.lift_algebraMap hg r⟩
  obtain ⟨y, hy⟩ := m.b_mem
  obtain ⟨z, hz⟩ := m.bw_mem
  have hb : m.b ∈ P := hm (hy ▸ hR y)
  have hbw : m.b^3 * m.w ∈ P := hm (hz ▸ hR z)
  have hbk : algebraMap B K m.b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr m.b_ne
  have hw : m.w ∈ P := by
    change algebraMap B K m.w ∈ S
    have h1 : algebraMap B K (m.b^3 * m.w) ∈ S := hbw
    have h2 : algebraMap B K (m.b^3) ∈ S := P.pow_mem hb _
    have h3 := S.div_mem h1 h2
    rwa [map_mul, map_pow, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hbk)] at h3
  have hP := m.subring_top P (fun r => hm (hR r)) (hm ht) hw
  have hmK (v : B) : algebraMap B K v ∈ S := by change v ∈ P; rw [hP]; trivial
  let e : FractionRing D ≃ₐ[D] K :=
    AlgEquiv.ofBijective
      { toRingHom := l
        commutes' := IsFractionRing.lift_algebraMap hg }
      ⟨l.injective, by
        intro v
        obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective B v
        exact S.div_mem (hmK x) (hmK y)⟩
  exact IsFractionRing.of_algEquiv e

end Normalize

section Geometry

variable [IsDomain R] [IsDomain B] [IsIntegrallyClosed B]

set_option maxHeartbeats 1000000 in
theorem chart
    (num den : R) (hnum : num ∈ m.ideal^1) (hden : den ∈ m.ideal^1) (hne : den ≠ 0)
    (φ : R →+* B) (hinj : Function.Injective φ)
    (hspan : m.ideal = Ideal.span {num, den}) (hratio : φ num = m.t * φ den)
    (hrange : m.onY.range ≤ φ.range) :
    let g := genericPointMap m.ideal m.ideal_ne_bot
    ∃ j : Spec (.of B) ⟶ g.normalization, ∃ hj : IsOpenImmersion j,
      (letI := hj; j.opensRange = g.fromNormalization ⁻¹ᵁ reesOpen hden) ∧
      j ≫ normalizedBlowupMap m.ideal m.ideal_ne_bot = Spec.map (CommRingCat.ofHom φ) ∧
      j ⁻¹ᵁ (g.fromNormalization ⁻¹ᵁ reesOpen hnum) =
        (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv m.t) := by
  let D := Away (reesGrade m.ideal) (rt m.ideal 1 den hden)
  have hI : Ideal.map φ m.ideal ≤ Ideal.span {φ den} :=
    Model.chart_divides m.ideal num den φ m.t hspan hratio
  let ψ : D →+* B := awayToChart hden φ hinj hne hI
  have hψ : Function.Injective ψ := awayToChart_inj hden φ hinj hne hI
  have hconst (r : R) : ψ (chartConstHom hden r) = φ r :=
    awayToChart_const hden φ hinj hne hI r
  have hτ : ψ (chartRatio hden num hnum) = m.t :=
    awayToChart_ratio hden φ hinj hne hI num hnum m.t hratio
  have hR (r : R) : m.onY r ∈ ψ.range := by
    obtain ⟨s, hs⟩ := hrange (x := m.onY r) ⟨r, rfl⟩
    exact ⟨chartConstHom hden s, (hconst s).trans hs⟩
  have ht : m.t ∈ ψ.range := ⟨chartRatio hden num hnum, hτ⟩
  exact normalized_rees_chart m.ideal m.ideal_ne_bot hnum hden ψ hψ
    (m.chart_fraction ψ hψ hR ht) (m.chart_integral ψ hR ht) φ m.t hconst hτ

set_option maxHeartbeats 1500000 in
theorem obstruction :
    let f := normalizedBlowupMap m.ideal m.ideal_ne_bot
    ¬ Function.Surjective (restrictToDivisor f m.ideal) ∧
      QuasiCompact f ∧ LocallyOfFiniteType f := by
  let g := genericPointMap m.ideal m.ideal_ne_bot
  let f := normalizedBlowupMap m.ideal m.ideal_ne_bot
  let p := g.fromNormalization
  have ha : m.a ∈ m.ideal^1 := by rw [pow_one]; exact m.a_mem
  have hd : m.d ∈ m.ideal^1 := by rw [pow_one]; exact m.d_mem
  have hspan : m.ideal = Ideal.span {m.d, m.a} := by
    unfold ideal
    rw [Set.pair_comm]
  obtain ⟨jy, hjy, hy_range, hy_base, hoverlap⟩ :=
    m.chart m.a m.d ha hd m.d_ne m.onY m.injectiveY rfl m.ratioY le_rfl
  obtain ⟨jx, hjx, hx_range, hx_base, _⟩ :=
    m.chart m.d m.a hd ha m.a_ne m.onX m.injectiveX hspan m.ratioX m.rangeX
  letI := hjy
  letI := hjx
  let Ux := p ⁻¹ᵁ reesOpen ha
  let Uy := p ⁻¹ᵁ reesOpen hd
  have hcover_base : reesOpen hd ⊔ reesOpen ha = ⊤ :=
    cover_pair m.d m.a m.ideal hspan hd ha
  have hcover : Uy ⊔ Ux = ⊤ := by
    change (p ⁻¹ᵁ reesOpen hd) ⊔ (p ⁻¹ᵁ reesOpen ha) = ⊤
    rw [← p.preimage_sup, hcover_base, p.preimage_top]
  have hjcover : jy.opensRange ⊔ jx.opensRange = ⊤ := by
    rw [hy_range, hx_range]
    exact hcover
  obtain ⟨hq, hf⟩ := finiteness_of_two_charts f jy jx hjcover
    m.onY m.onX hy_base hx_base m.finiteTypeY m.finiteTypeX
  have hkill : m.ideal ≤ RingHom.ker (m.α.comp m.onY) := by
    apply Ideal.span_le.mpr
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact m.kill_a
    · obtain rfl := Set.mem_singleton_iff.mp hr
      exact m.kill_d
  exact ⟨Model.chart_section_obstruction f m.ideal Ux Uy hcover jy m.onY hy_base hy_range
    m.t (m.b^2 * m.w) m.w hoverlap m.d m.d_mem m.relation m.α m.β m.agree hkill m.different,
    hq, hf⟩

end Geometry
end TwoChartData

namespace Model

theorem rx_x : rx x = b := by
  change ry (swapR x) = _
  rw [swapR_x, ry_y]

theorem rx_y : rx y = t * b := by
  change ry (swapR y) = _
  rw [swapR_y, ry_x]

set_option maxHeartbeats 800000 in
theorem rx_inj : Function.Injective rx := by
  intro r s h
  have h' : ry (swapR r) = ry (swapR s) := h
  have hs : swapR r = swapR s := ry_inj h'
  calc
    r = swapR (swapR r) := (RingHom.congr_fun swapR_swapR r).symm
    _ = swapR (swapR s) := congrArg (fun a : R => swapR a) hs
    _ = s := RingHom.congr_fun swapR_swapR s

set_option maxHeartbeats 1500000 in
def modelData : TwoChartData R CY T where
  a := aGen
  d := bGen
  t := t
  b := b
  w := w
  onY := ry
  onX := rx
  α := α
  β := β
  a_ne := pow_ne_zero _ x_ne_zero
  d_ne := mul_ne_zero x_ne_zero y_ne_zero
  b_ne := b_ne_zero
  injectiveY := ry_inj
  injectiveX := rx_inj
  finiteTypeY := ry_ft
  finiteTypeX := rx_ft ry_ft
  ratioY := by simp only [aGen, bGen, map_pow, map_mul, ry_x, ry_y]; ring
  ratioX := by simp only [aGen, bGen, map_pow, map_mul, rx_x, rx_y]; ring
  rangeX := by
    intro q hq
    obtain ⟨r, hr⟩ : ∃ r : R, ry r = q := hq
    obtain ⟨s, hs⟩ := swapR_surjective r
    have he : ry (swapR s) = ry r := congrArg (fun a : R => ry a) hs
    exact ⟨s, he.trans hr⟩
  b_mem := ⟨y, ry_y⟩
  bw_mem := ⟨z, ry_z⟩
  w_sq := w_sq
  subring_top := CY_subring_top
  relation := by simp only [bGen, map_mul, ry_x, ry_y]; ring
  agree := αβ_ry
  kill_a := α_kills aGen_mem
  kill_d := α_kills bGen_mem
  different := αβ_ne

end Model

end MO152100

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152100.main) := by
  intro h
  let A := ULift MO152100.Model.R
  let B := ULift MO152100.Model.CY
  let T := ULift MO152100.Model.T
  let m : MO152100.TwoChartData A B T := MO152100.Model.modelData.ulift
  let eA : A ≃+* MO152100.Model.R := ULift.ringEquiv
  let eB : B ≃+* MO152100.Model.CY := ULift.ringEquiv
  haveI : IsDomain A := eA.injective.isDomain eA
  haveI : IsDomain B := eB.injective.isDomain eB
  haveI : IsIntegrallyClosed A :=
    IsIntegrallyClosed.of_equiv (R := MO152100.Model.R) (S := A) eA.symm
  haveI : IsIntegrallyClosed B :=
    IsIntegrallyClosed.of_equiv (R := MO152100.Model.CY) (S := B) eB.symm
  haveI : IsNoetherianRing A := isNoetherianRing_of_ringEquiv MO152100.Model.R eA.symm
  haveI : IsLocalRing A := RingEquiv.isLocalRing (A := MO152100.Model.R) (B := A) eA.symm
  have h' := h (R := A) m.ideal m.ideal_ne_bot
  obtain ⟨hns, hqc, hft⟩ := m.obstruction
  obtain ⟨e, he⟩ := h' hqc hft
  apply hns
  rw [← he]
  exact e.surjective.comp Ideal.Quotient.mk_surjective
