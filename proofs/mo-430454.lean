-- sprint: S122
-- model: gpt-6.2-sol
-- The pinched-chart and localization lemmas in PinnedCore use code from
-- factory attempt da90fa735c0e45588f5d27e546a2c3f1.
import OMAStatements.S_mo_430454

open AlgebraicGeometry TopologicalSpace OMA.S_mo_430454

universe u v

namespace Cartier430454

noncomputable def fromEquations {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {I : Type v} (U : I → Opens X) (f : I → X.functionFieldˣ)
    (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hf : ∀ i j x, x ∈ U i → x ∈ U j → stalkClass X x (f i) = stalkClass X x (f j)) :
    CartierDivisor X := by
  classical
  refine ⟨fun x => stalkClass X x (f ((hU x).choose)), ?_⟩
  intro x
  refine ⟨U ((hU x).choose), (hU x).choose_spec, f ((hU x).choose), ?_⟩
  intro y hy
  exact hf _ _ _ (hU y).choose_spec hy

theorem fromEquations_eq {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {I : Type v} (U : I → Opens X) (f : I → X.functionFieldˣ)
    (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hf : ∀ i j x, x ∈ U i → x ∈ U j → stalkClass X x (f i) = stalkClass X x (f j))
    (i : I) (x : X) (hx : x ∈ U i) :
    (fromEquations U f hU hf).1 x = stalkClass X x (f i) :=
  hf _ _ _ (hU x).choose_spec hx

theorem obstruct {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (D : CartierDivisor X)
    (he : ∀ E : CartierDivisor X, IsEffective X E → ∀ x, E.1 x = 1)
    (hn : ¬ ∃ f : X.functionFieldˣ, ∀ x, D.1 x = stalkClass X x f) :
    ¬ ∃ E F : CartierDivisor X, IsEffective X E ∧ IsEffective X F ∧
        IsLinearlyEquivalentToDifference X D E F := by
  rintro ⟨E, F, hE, hF, f, hf⟩
  apply hn
  refine ⟨f, fun x => ?_⟩
  simpa [he E hE x, he F hF x] using hf x


abbrev Chart (k : Type u) [CommRing k] := MvPolynomial (Fin 3) k

noncomputable def branchZero (k : Type u) [CommRing k] :
    Chart k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, 0, 0]

noncomputable def branchOne (k : Type u) [CommRing k] :
    Chart k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X, Polynomial.X ^ 2 + 1]

noncomputable def separator (k : Type u) [CommRing k] : Chart k :=
  MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

noncomputable def parameter (k : Type u) [CommRing k] : Chart k :=
  (1 - separator k) * MvPolynomial.X 0 + separator k * MvPolynomial.X 1

@[simp] theorem branchZero_separator (k : Type u) [CommRing k] :
    branchZero k (separator k) = 0 := by
  simp [branchZero, separator]

@[simp] theorem branchOne_separator (k : Type u) [CommRing k] :
    branchOne k (separator k) = 1 := by
  simp [branchOne, separator]

@[simp] theorem branchZero_parameter (k : Type u) [CommRing k] :
    branchZero k (parameter k) = Polynomial.X := by
  simp only [parameter, map_add, map_mul, map_sub, map_one, branchZero_separator]
  simp [branchZero]

@[simp] theorem branchOne_parameter (k : Type u) [CommRing k] :
    branchOne k (parameter k) = Polynomial.X := by
  simp only [parameter, map_add, map_mul, map_sub, map_one, branchOne_separator]
  simp [branchOne]

noncomputable def pinchedChart (k : Type u) [CommRing k] : Subalgebra k (Chart k) :=
  (branchZero k).equalizer (branchOne k)

theorem splitChart {k : Type u} [CommRing k] (a : Chart k) :
    ∃ r s : pinchedChart k, (r : Chart k) + (s : Chart k) * separator k = a := by
  let σ : Polynomial k →ₐ[k] Chart k := Polynomial.aeval (parameter k)
  have σ₀ : (branchZero k).comp σ = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [σ]
  have σ₁ : (branchOne k).comp σ = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [σ]
  have h₀ (p : Polynomial k) : branchZero k (σ p) = p :=
    DFunLike.congr_fun σ₀ p
  have h₁ (p : Polynomial k) : branchOne k (σ p) = p :=
    DFunLike.congr_fun σ₁ p
  let s := σ (branchOne k a - branchZero k a)
  refine ⟨⟨a - s * separator k, ?_⟩, ⟨s, ?_⟩, ?_⟩
  · change branchZero k (a - s * separator k) = branchOne k (a - s * separator k)
    simp [s, h₀, h₁]
  · change branchZero k s = branchOne k s
    simp [s, h₀, h₁]
  · change a - s * separator k + s * separator k = a
    exact sub_add_cancel _ _

theorem constantOnBothCharts {k : Type u} [CommRing k]
    (p : (ℤ × ℕ × ℕ) →₀ k)
    (hleft : ∀ a ∈ p.support, 0 ≤ a.1)
    (hright : ∀ a ∈ p.support, a.1 + (a.2.1 : ℤ) + (a.2.2 : ℤ) ≤ 0) :
    p = Finsupp.single (0, 0, 0) (p (0, 0, 0)) := by
  classical
  ext a
  by_cases ha : a = (0, 0, 0)
  · subst a
    simp
  · have hs : a ∉ p.support := by
      intro h
      have hl := hleft a h
      have hr := hright a h
      rcases a with ⟨i, j, l⟩
      change 0 ≤ i at hl
      change i + (j : ℤ) + (l : ℤ) ≤ 0 at hr
      simp only [Prod.mk.injEq] at ha
      omega
    rw [Finsupp.single_eq_of_ne ha]
    exact Finsupp.notMem_support_iff.mp hs

theorem separatorObstructs {k : Type u} [CommRing k]
    (r s : pinchedChart k) (hs : branchZero k (s : Chart k) ≠ 0) :
    (r : Chart k) ≠ (1 + separator k) * (s : Chart k) := by
  intro h
  have hr' : branchZero k (r : Chart k) = branchOne k (r : Chart k) := r.property
  have hs' : branchZero k (s : Chart k) = branchOne k (s : Chart k) := s.property
  rw [h] at hr'
  simp only [map_mul, map_add, map_one, branchZero_separator, branchOne_separator,
    add_zero, one_mul, ← hs'] at hr'
  have hh : branchZero k (s : Chart k) + 0 =
      branchZero k (s : Chart k) + branchZero k (s : Chart k) := by
    simpa [add_mul] using hr'
  exact hs (add_left_cancel hh).symm

theorem pinchedWitness {k : Type u} [Field k] [CharZero k] :
    ∃ r : pinchedChart k, (r : Chart k) =
        (1 + separator k) * (1 - MvPolynomial.C ((2 : k)⁻¹) * separator k) ∧
        branchZero k (r : Chart k) = 1 := by
  let a := (1 + separator k) * (1 - MvPolynomial.C ((2 : k)⁻¹) * separator k)
  have h₀ : branchZero k a = 1 := by
    simp [a]
  have h₁ : branchOne k a = 1 := by
    simp only [a, map_mul, map_add, map_sub, map_one, branchOne_separator, mul_one]
    rw [show branchOne k (MvPolynomial.C ((2 : k)⁻¹)) = Polynomial.C ((2 : k)⁻¹) by
      exact (branchOne k).commutes _]
    have hh : (1 + 1 : k) * (1 - (2 : k)⁻¹) = 1 := by
      field_simp
      ring
    simpa using congrArg (Polynomial.C : k →+* Polynomial k) hh
  exact ⟨⟨a, h₀.trans h₁.symm⟩, rfl, h₀⟩


noncomputable def chartBase (k : Type u) [CommRing k] : Chart k :=
  MvPolynomial.X 0

abbrev ChartAway (k : Type u) [CommRing k] :=
  Localization.Away (chartBase k)

abbrev CurveAway (k : Type u) [CommRing k] :=
  Localization.Away (Polynomial.X : Polynomial k)

noncomputable def branchZeroAway (k : Type u) [CommRing k] :
    ChartAway k →+* CurveAway k :=
  IsLocalization.Away.lift (chartBase k)
    (g := (algebraMap (Polynomial k) (CurveAway k)).comp (branchZero k).toRingHom)
    (by simpa [branchZero, chartBase] using
      (IsLocalization.Away.algebraMap_isUnit (S := CurveAway k) (Polynomial.X : Polynomial k)))

noncomputable def branchOneAway (k : Type u) [CommRing k] :
    ChartAway k →+* CurveAway k :=
  IsLocalization.Away.lift (chartBase k)
    (g := (algebraMap (Polynomial k) (CurveAway k)).comp (branchOne k).toRingHom)
    (by simpa [branchOne, chartBase] using
      (IsLocalization.Away.algebraMap_pow_isUnit (S := CurveAway k) (Polynomial.X : Polynomial k) 2))

@[simp] theorem evalZeroAway {k : Type u} [CommRing k] (a : Chart k) :
    branchZeroAway k (algebraMap (Chart k) (ChartAway k) a) =
      algebraMap (Polynomial k) (CurveAway k) (branchZero k a) :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem evalOneAway {k : Type u} [CommRing k] (a : Chart k) :
    branchOneAway k (algebraMap (Chart k) (ChartAway k) a) =
      algebraMap (Polynomial k) (CurveAway k) (branchOne k a) :=
  IsLocalization.Away.lift_eq _ _ _

noncomputable def pinchedOverlap (k : Type u) [CommRing k] : Subring (ChartAway k) :=
  (branchZeroAway k).eqLocus (branchOneAway k)

noncomputable def toPinchedOverlap (k : Type u) [CommRing k] :
    pinchedChart k →+* pinchedOverlap k where
  toFun a := ⟨algebraMap (Chart k) (ChartAway k) a, by
    change branchZeroAway k (algebraMap (Chart k) (ChartAway k) a) =
      branchOneAway k (algebraMap (Chart k) (ChartAway k) a)
    rw [evalZeroAway, evalOneAway]
    exact congrArg (algebraMap (Polynomial k) (CurveAway k)) a.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ (a : Chart k) (b : Chart k))
  map_mul' a b := Subtype.ext (map_mul _ (a : Chart k) (b : Chart k))

theorem clearOverlap {k : Type u} [Field k]
    (r : pinchedChart k) (hdiv : chartBase k ∣ (r : Chart k)) (x : pinchedOverlap k) :
    ∃ (b : pinchedChart k) (n : ℕ),
      toPinchedOverlap k b = x * toPinchedOverlap k r ^ n := by
  obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (chartBase k)) (x : ChartAway k)
  obtain ⟨n, hn⟩ := d.property
  obtain ⟨q, hq⟩ := hdiv
  let m := algebraMap (Chart k) (ChartAway k)
  have he : m (a * q ^ n) = (x : ChartAway k) * m (r : Chart k) ^ n := by
    change (x : ChartAway k) * m (d : Chart k) = m a at ha
    rw [map_mul, ← ha, hq, map_mul, mul_pow, ← hn, map_pow, mul_assoc]
    rw [map_pow]
  have hinj : Function.Injective (algebraMap (Polynomial k) (CurveAway k)) :=
    IsLocalization.injective _ (M := Submonoid.powers (Polynomial.X : Polynomial k)) (by
      intro c hc
      obtain ⟨i, rfl⟩ := hc
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero i Polynomial.X_ne_zero))
  have hr : branchZeroAway k (m (r : Chart k)) = branchOneAway k (m (r : Chart k)) :=
    (toPinchedOverlap k r).property
  have hx : branchZeroAway k (x : ChartAway k) = branchOneAway k (x : ChartAway k) := x.property
  have hb : branchZero k (a * q ^ n) = branchOne k (a * q ^ n) := by
    apply hinj
    rw [← evalZeroAway, ← evalOneAway, he, map_mul, map_mul, map_pow, map_pow, hr, hx]
  exact ⟨⟨a * q ^ n, hb⟩, n, Subtype.ext he⟩

theorem awayOfClear {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (r : R)
    (hclear : ∀ x : S, ∃ (a : R) (n : ℕ), f a = x * f r ^ n) :
    letI : Algebra R (Localization.Away (f r)) :=
      ((algebraMap S (Localization.Away (f r))).comp f).toAlgebra
    IsLocalization.Away r (Localization.Away (f r)) := by
  let T := Localization.Away (f r)
  let m := algebraMap S T
  letI : Algebra R T := (m.comp f).toAlgebra
  have hm (a : R) : algebraMap R T a = m (f a) := rfl
  change IsLocalization.Away r T
  refine ⟨?_, ?_, ?_⟩
  · intro d
    obtain ⟨i, hi⟩ := d.property
    rw [hm, ← hi, map_pow, map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit (S := T) (f r) i
  · intro z
    obtain ⟨⟨s, d⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (f r)) z
    obtain ⟨i, hi⟩ := d.property
    change z * m ↑d = m s at hz
    rw [← hi, map_pow] at hz
    obtain ⟨a, j, ha⟩ := hclear s
    have ha' : m (f a) = m s * m (f r) ^ j := by
      rw [ha, map_mul, map_pow]
    refine ⟨(a, ⟨r ^ (i + j), ⟨i + j, rfl⟩⟩), ?_⟩
    change z * m (f (r ^ (i + j))) = m (f a)
    rw [map_pow, map_pow, pow_add, ← mul_assoc, hz, ha']
  · intro a b hab
    obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (f r)) (by
      simpa only [hm] using hab : m (f a) = m (f b))
    obtain ⟨i, hi⟩ := d.property
    refine ⟨⟨r ^ i, ⟨i, rfl⟩⟩, hf ?_⟩
    change f r ^ i = (d : S) at hi
    simpa only [map_mul, map_pow, hi] using hd

theorem powerCoverRelation {A : Type*} [CommRing A] (t i e : A) (hti : t * i = 1) :
    (1 - (t ^ 2 * (1 - e) + t * e) * (i ^ 2 * (1 - e) + i * e)) ^ 2 =
      (t * (e * (e - 1))) * (i * (e * (e - 1)) * (t + i - 2) ^ 2) := by
  have h : (t ^ 2 * (1 - e) + t * e) * (i ^ 2 * (1 - e) + i * e) =
      1 - e * (e - 1) * (t + i - 2) := by
    calc
      _ = (t * i) ^ 2 * (1 - e) ^ 2 + (t * i) * e * (1 - e) * (t + i) +
          (t * i) * e ^ 2 := by ring
      _ = _ := by rw [hti]; ring
  rw [h]
  calc
    _ = (e * (e - 1)) ^ 2 * (t + i - 2) ^ 2 := by ring
    _ = (t * i) * (e * (e - 1)) ^ 2 * (t + i - 2) ^ 2 := by rw [hti, one_mul]
    _ = _ := by ring


theorem overlapMapInjective {k : Type u} [Field k] :
    Function.Injective (toPinchedOverlap k) := by
  intro a b h
  apply Subtype.ext
  apply IsLocalization.injective (ChartAway k) (M := Submonoid.powers (chartBase k)) (by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero i (MvPolynomial.X_ne_zero _)))
  exact congrArg Subtype.val h

theorem overlapAfterInverting {k : Type u} [Field k] (r : pinchedChart k)
    (hr : chartBase k ∣ (r : Chart k)) :
    letI : Algebra (pinchedChart k) (Localization.Away (toPinchedOverlap k r)) :=
      ((algebraMap (pinchedOverlap k) (Localization.Away (toPinchedOverlap k r))).comp
        (toPinchedOverlap k)).toAlgebra
    IsLocalization.Away r (Localization.Away (toPinchedOverlap k r)) :=
  awayOfClear (toPinchedOverlap k) overlapMapInjective r (clearOverlap r hr)

end Cartier430454


open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Cartier430454



theorem finitePinchedChart (k : Type u) [CommRing k] :
    Module.Finite (pinchedChart k) (Chart k) := by
  let R := pinchedChart k
  let m₁ : R →ₗ[R] Chart k := (LinearMap.id : R →ₗ[R] R).smulRight (1 : Chart k)
  let m₂ : R →ₗ[R] Chart k := (LinearMap.id : R →ₗ[R] R).smulRight (separator k)
  let m := m₁.coprod m₂
  apply Module.Finite.of_surjective m
  intro a
  obtain ⟨r, s, h⟩ := splitChart a
  refine ⟨(r, s), ?_⟩
  change r • (1 : Chart k) + s • separator k = a
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  exact h

theorem pinchedChartNoetherian (k : Type u) [Field k] : IsNoetherianRing (pinchedChart k) := by
  classical
  letI : Module.Finite (pinchedChart k) (Chart k) := finitePinchedChart k
  have hc : (⊤ : Subalgebra k (Chart k)).FG := by
    refine ⟨Finset.univ.image MvPolynomial.X, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact MvPolynomial.adjoin_range_X
  exact isNoetherianRing_of_fg ((pinchedChart k).fg_top.mp
    (fg_of_fg_of_fg k (pinchedChart k) (Chart k) hc Module.Finite.fg_top Subtype.val_injective))

noncomputable def coverElement₀ (k : Type u) [CommRing k] : pinchedChart k := by
  refine ⟨chartBase k ^ 2 * (1 - separator k) + chartBase k * separator k, ?_⟩
  change branchZero k _ = branchOne k _
  simp only [map_add, map_mul, map_pow, map_sub, map_one, branchZero_separator,
    branchOne_separator, sub_zero, sub_self, mul_one, mul_zero, add_zero, zero_add]
  simp [branchZero, branchOne, chartBase]

noncomputable def coverElement₁ (k : Type u) [CommRing k] : pinchedChart k := by
  refine ⟨chartBase k * (separator k * (separator k - 1)), ?_⟩
  change branchZero k _ = branchOne k _
  simp

theorem coverElement₀_dvd (k : Type u) [CommRing k] :
    chartBase k ∣ (coverElement₀ k : Chart k) := by
  refine ⟨chartBase k * (1 - separator k) + separator k, ?_⟩
  change chartBase k ^ 2 * (1 - separator k) + chartBase k * separator k = _
  ring

theorem coverElement₁_dvd (k : Type u) [CommRing k] :
    chartBase k ∣ (coverElement₁ k : Chart k) :=
  ⟨_, rfl⟩

noncomputable abbrev sepAway (k : Type u) [CommRing k] : ChartAway k :=
  algebraMap (Chart k) (ChartAway k) (separator k)

noncomputable abbrev tAway (k : Type u) [CommRing k] : ChartAway k :=
  algebraMap (Chart k) (ChartAway k) (chartBase k)

noncomputable abbrev invTAway (k : Type u) [CommRing k] : ChartAway k :=
  IsLocalization.Away.invSelf (chartBase k)

noncomputable abbrev zAway (k : Type u) [CommRing k] : CurveAway k :=
  algebraMap (Polynomial k) (CurveAway k) Polynomial.X

noncomputable abbrev invZAway (k : Type u) [CommRing k] : CurveAway k :=
  IsLocalization.Away.invSelf (Polynomial.X : Polynomial k)

theorem inv_unique {A : Type*} [CommMonoid A] {a b c : A}
    (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  calc
    b = b * (a * c) := by rw [hc, mul_one]
    _ = (a * b) * c := by ac_rfl
    _ = c := by rw [hb, one_mul]

theorem branchZero_invTAway (k : Type u) [CommRing k] :
    branchZeroAway k (invTAway k) = invZAway k := by
  apply inv_unique (a := zAway k)
  · have h := congrArg (branchZeroAway k)
      (IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k))
    simpa [evalZeroAway, branchZero, chartBase, invTAway, zAway] using h
  · exact IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial k)

theorem branchOne_invTAway (k : Type u) [CommRing k] :
    branchOneAway k (invTAway k) = invZAway k ^ 2 := by
  apply inv_unique (a := zAway k ^ 2)
  · have h := congrArg (branchOneAway k)
      (IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k))
    simpa [evalOneAway, branchOne, chartBase, invTAway, zAway] using h
  · rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

noncomputable def coverInverse₀ (k : Type u) [CommRing k] : pinchedOverlap k := by
  refine ⟨invTAway k ^ 2 * (1 - sepAway k) + invTAway k * sepAway k, ?_⟩
  change branchZeroAway k _ = branchOneAway k _
  simp [branchZero_invTAway, branchOne_invTAway]

noncomputable def coverComplement (k : Type u) [CommRing k] : pinchedOverlap k := by
  refine ⟨invTAway k * (sepAway k * (sepAway k - 1)) * (tAway k + invTAway k - 2) ^ 2, ?_⟩
  change branchZeroAway k _ = branchOneAway k _
  simp

theorem pinchedOverlapCovered (k : Type u) [CommRing k] :
    Ideal.span ({toPinchedOverlap k (coverElement₀ k), toPinchedOverlap k (coverElement₁ k)} :
      Set (pinchedOverlap k)) = ⊤ := by
  let a := toPinchedOverlap k (coverElement₀ k)
  let b := toPinchedOverlap k (coverElement₁ k)
  let J := Ideal.span ({a, b} : Set (pinchedOverlap k))
  have ha : a ∈ J := Ideal.subset_span (by simp)
  have hb : b ∈ J := Ideal.subset_span (by simp)
  have h : (1 - a * coverInverse₀ k) ^ 2 = b * coverComplement k := by
    apply Subtype.ext
    have hrel := powerCoverRelation (tAway k) (invTAway k) (sepAway k)
      (IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k))
    change (1 - algebraMap (Chart k) (ChartAway k)
      (chartBase k ^ 2 * (1 - separator k) + chartBase k * separator k) *
      (invTAway k ^ 2 * (1 - sepAway k) + invTAway k * sepAway k)) ^ 2 =
      algebraMap (Chart k) (ChartAway k) (chartBase k * (separator k * (separator k - 1))) *
        (invTAway k * (sepAway k * (sepAway k - 1)) * (tAway k + invTAway k - 2) ^ 2)
    simpa only [map_mul, map_add, map_sub, map_pow, map_one] using hrel
  have h₁ : (1 - a * coverInverse₀ k) ^ 2 ∈ J := by
    rw [h, mul_comm]
    exact J.mul_mem_left _ hb
  have h₂ : (a * coverInverse₀ k) * (2 - a * coverInverse₀ k) ∈ J := by
    rw [mul_comm, mul_comm a]
    exact J.mul_mem_left _ (J.mul_mem_left _ ha)
  apply (Ideal.eq_top_iff_one J).mpr
  convert J.add_mem h₁ h₂ using 1
  ring

end Cartier430454

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Cartier430454



/-- An affine map that is a localization on principal opens covering its source
and on the corresponding target opens is an open immersion. -/
theorem openImmersion_of_localizations {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {ι : Type v} (r : ι → R)
    (hcover : Ideal.span (Set.range fun i => f (r i)) = ⊤)
    (h : ∀ i, letI : Algebra R (Localization.Away (f (r i))) :=
      ((algebraMap S (Localization.Away (f (r i)))).comp f).toAlgebra
      IsLocalization.Away (r i) (Localization.Away (f (r i)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  let F := Spec.map (CommRingCat.ofHom f)
  let T (i : ι) := Localization.Away (f (r i))
  let j (i : ι) : Spec (CommRingCat.of (T i)) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (T i)))
  have hj (i : ι) : IsOpenImmersion (j i) :=
    IsOpenImmersion.of_isLocalization (f (r i))
  have hjF (i : ι) : IsOpenImmersion (j i ≫ F) := by
    letI : Algebra R (T i) := ((algebraMap S (T i)).comp f).toAlgebra
    letI : IsLocalization.Away (r i) (T i) := h i
    rw [← Spec.map_comp]
    exact IsOpenImmersion.of_isLocalization (r i)
  have range_j (i : ι) : Set.range (j i) = (PrimeSpectrum.basicOpen (f (r i)) : Set (PrimeSpectrum S)) :=
    PrimeSpectrum.localization_away_comap_range (T i) (f (r i))
  have htop : (⨆ i, PrimeSpectrum.basicOpen (f (r i))) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hcover
  have hc (z : Spec (CommRingCat.of S)) : ∃ i, z ∈ Set.range (j i) := by
    have hz : z ∈ ⨆ i, PrimeSpectrum.basicOpen (f (r i)) := by rw [htop]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    exact ⟨i, (range_j i).symm ▸ hi⟩
  apply IsOpenImmersion.of_forall_source_exists F
  · intro x y heq
    obtain ⟨i, hxi⟩ := hc x
    have hyi : y ∈ Set.range (j i) := by
      rw [range_j] at hxi ⊢
      change r i ∉ (F x : PrimeSpectrum R).asIdeal at hxi
      change r i ∉ (F y : PrimeSpectrum R).asIdeal
      exact heq ▸ hxi
    obtain ⟨x', rfl⟩ := hxi
    obtain ⟨y', rfl⟩ := hyi
    haveI : IsOpenImmersion (j i ≫ F) := hjF i
    have hxy : x' = y' := (j i ≫ F).isOpenEmbedding.injective
      (by simpa only [Scheme.Hom.comp_apply] using heq)
    exact congrArg (j i) hxy
  · intro x
    obtain ⟨i, hxi⟩ := hc x
    exact ⟨_, j i, hj i, hxi, hjF i⟩

noncomputable def overlapElement (k : Type u) [CommRing k] (i : Fin 2) : pinchedChart k :=
  if i = 0 then coverElement₀ k else coverElement₁ k

theorem overlapOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (toPinchedOverlap k))) := by
  apply openImmersion_of_localizations (toPinchedOverlap k) (overlapElement k)
  · have hh : Set.range (fun i => toPinchedOverlap k (overlapElement k i)) =
        {toPinchedOverlap k (coverElement₀ k), toPinchedOverlap k (coverElement₁ k)} := by
      ext t
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [overlapElement]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0, by simp [overlapElement]⟩
        · exact ⟨1, by simp [overlapElement]⟩
    rw [hh]
    exact pinchedOverlapCovered k
  · intro i
    apply overlapAfterInverting
    fin_cases i
    · simpa [overlapElement] using coverElement₀_dvd k
    · simpa [overlapElement] using coverElement₁_dvd k

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Cartier430454



variable (k : Type u) [CommRing k]

noncomputable abbrev XAway (i : Fin 3) : ChartAway k :=
  algebraMap (Chart k) (ChartAway k) (MvPolynomial.X i)

noncomputable def flippedVariables : Fin 3 → ChartAway k :=
  ![invTAway k, XAway k 1 * invTAway k, XAway k 2 * invTAway k]

theorem invTAway_unit : IsUnit (invTAway k) := by
  apply IsUnit.of_mul_eq_one (tAway k)
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k)

noncomputable def flipChart : ChartAway k →+* ChartAway k :=
  IsLocalization.Away.lift (chartBase k)
    (g := (MvPolynomial.aeval (flippedVariables k)).toRingHom)
    (by simpa [chartBase, flippedVariables] using invTAway_unit k)

@[simp] theorem flipChart_polynomial (a : Chart k) :
    flipChart k (algebraMap (Chart k) (ChartAway k) a) =
      (MvPolynomial.aeval (flippedVariables k)) a :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem flipChart_t : flipChart k (tAway k) = invTAway k := by
  simp [chartBase, flippedVariables]

@[simp] theorem flipChart_inv : flipChart k (invTAway k) = tAway k := by
  apply inv_unique (a := invTAway k)
  · have h := congrArg (flipChart k)
      (IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k))
    rw [map_mul, map_one, flipChart_t] at h
    exact h
  · rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k)

@[simp] theorem flipChart_x : flipChart k (XAway k 1) = XAway k 1 * invTAway k := by
  simp [flippedVariables]

@[simp] theorem flipChart_y : flipChart k (XAway k 2) = XAway k 2 * invTAway k := by
  simp [flippedVariables]

@[simp] theorem flipChart_C (r : k) :
    flipChart k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r)) =
      algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r) := by
  simp only [flipChart_polynomial, MvPolynomial.aeval_C]
  exact IsScalarTower.algebraMap_apply k (Chart k) (ChartAway k) r

theorem flipChart_involutive : Function.Involutive (flipChart k) := by
  have hh : (flipChart k).comp (flipChart k) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartBase k))
    apply MvPolynomial.ringHom_ext
    · intro r
      change flipChart k (flipChart k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r))) = _
      rw [flipChart_C, flipChart_C]
      rfl
    · intro i
      fin_cases i
      · change flipChart k (flipChart k (tAway k)) = tAway k
        rw [flipChart_t, flipChart_inv]
      · change flipChart k (flipChart k (XAway k 1)) = XAway k 1
        rw [flipChart_x, map_mul, flipChart_x, flipChart_inv, mul_assoc, mul_comm (invTAway k),
          IsLocalization.Away.mul_invSelf, mul_one]
      · change flipChart k (flipChart k (XAway k 2)) = XAway k 2
        rw [flipChart_y, map_mul, flipChart_y, flipChart_inv, mul_assoc, mul_comm (invTAway k),
          IsLocalization.Away.mul_invSelf, mul_one]
  exact DFunLike.congr_fun hh

theorem invZAway_unit : IsUnit (invZAway k) := by
  apply IsUnit.of_mul_eq_one (zAway k)
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (S := CurveAway k) (Polynomial.X : Polynomial k)

noncomputable def flipCurve : CurveAway k →+* CurveAway k :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial k)
    (g := (Polynomial.aeval (invZAway k)).toRingHom)
    (by simpa using invZAway_unit k)

@[simp] theorem flipCurve_polynomial (a : Polynomial k) :
    flipCurve k (algebraMap (Polynomial k) (CurveAway k) a) =
      (Polynomial.aeval (invZAway k)) a :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem flipCurve_z : flipCurve k (zAway k) = invZAway k := by simp

theorem branchZero_flip :
    (branchZeroAway k).comp (flipChart k) = (flipCurve k).comp (branchZeroAway k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartBase k))
  apply MvPolynomial.ringHom_ext
  · intro r
    change branchZeroAway k (flipChart k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r))) =
      flipCurve k (branchZeroAway k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r)))
    rw [flipChart_C, evalZeroAway,
      show branchZero k (MvPolynomial.C r) = Polynomial.C r from (branchZero k).commutes r]
    change algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r) =
      flipCurve k (algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r))
    rw [flipCurve_polynomial, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) (CurveAway k) r
  · intro i
    fin_cases i
    · change branchZeroAway k (flipChart k (tAway k)) = flipCurve k (branchZeroAway k (tAway k))
      have ht : branchZeroAway k (tAway k) = zAway k := by simp [chartBase, branchZero]
      rw [flipChart_t, branchZero_invTAway, ht, flipCurve_z]
    · change branchZeroAway k (flipChart k (XAway k 1)) = flipCurve k (branchZeroAway k (XAway k 1))
      have hx : branchZeroAway k (XAway k 1) = 0 := by simp [branchZero]
      rw [flipChart_x, map_mul, hx, zero_mul, map_zero]
    · change branchZeroAway k (flipChart k (XAway k 2)) = flipCurve k (branchZeroAway k (XAway k 2))
      have hx : branchZeroAway k (XAway k 2) = 0 := by simp [branchZero]
      rw [flipChart_y, map_mul, hx, zero_mul, map_zero]

theorem branchOne_flip :
    (branchOneAway k).comp (flipChart k) = (flipCurve k).comp (branchOneAway k) := by
  have hinv : zAway k * invZAway k = 1 :=
    IsLocalization.Away.mul_invSelf (S := CurveAway k) (Polynomial.X : Polynomial k)
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartBase k))
  apply MvPolynomial.ringHom_ext
  · intro r
    change branchOneAway k (flipChart k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r))) =
      flipCurve k (branchOneAway k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r)))
    rw [flipChart_C, evalOneAway,
      show branchOne k (MvPolynomial.C r) = Polynomial.C r from (branchOne k).commutes r]
    change algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r) =
      flipCurve k (algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r))
    rw [flipCurve_polynomial, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) (CurveAway k) r
  · intro i
    fin_cases i
    · change branchOneAway k (flipChart k (tAway k)) = flipCurve k (branchOneAway k (tAway k))
      have ht : branchOneAway k (tAway k) = zAway k ^ 2 := by simp [chartBase, branchOne, zAway]
      rw [flipChart_t, branchOne_invTAway, ht, map_pow, flipCurve_z]
    · change branchOneAway k (flipChart k (XAway k 1)) = flipCurve k (branchOneAway k (XAway k 1))
      simp only [flipChart_x, map_mul, branchOne_invTAway]
      change branchOneAway k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.X 1)) *
        invZAway k ^ 2 = flipCurve k (branchOneAway k (XAway k 1))
      have hx : branchOneAway k (XAway k 1) = zAway k := by simp [branchOne]
      rw [hx, flipCurve_z, pow_two, ← mul_assoc, hinv, one_mul]
    · change branchOneAway k (flipChart k (XAway k 2)) = flipCurve k (branchOneAway k (XAway k 2))
      have hy : branchOneAway k (XAway k 2) = zAway k ^ 2 + 1 := by simp [branchOne, zAway]
      rw [flipChart_y, map_mul, hy, branchOne_invTAway, map_add, map_pow, flipCurve_z, map_one,
        add_mul, one_mul, ← mul_pow, hinv, one_pow, add_comm]

noncomputable def flipPinchedHom : pinchedOverlap k →+* pinchedOverlap k where
  toFun x := ⟨flipChart k x.val, by
    have hz := DFunLike.congr_fun (branchZero_flip k) x.val
    have ho := DFunLike.congr_fun (branchOne_flip k) x.val
    change branchZeroAway k (flipChart k x.val) = branchOneAway k (flipChart k x.val)
    exact hz.trans ((congrArg (flipCurve k) x.property).trans ho.symm)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

noncomputable def flipPinched : pinchedOverlap k ≃+* pinchedOverlap k :=
  RingEquiv.ofBijective (flipPinchedHom k) (Function.Involutive.bijective
    (fun x => Subtype.ext (flipChart_involutive k x.val)))

end Cartier430454

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Cartier430454



section TwoCharts

variable {W V : Scheme.{u}} (m : Bool → (W ⟶ V))

noncomputable abbrev chartDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan W (fun _ => V) m

variable [∀ b, IsOpenImmersion (m b)]

instance chartDiagram_open {i j : WidePushoutShape Bool} (g : i ⟶ j) :
    IsOpenImmersion ((chartDiagram m).map g) := by
  change WidePushoutShape.Hom i j at g
  cases g
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · exact inferInstanceAs (IsOpenImmersion (m _))

noncomputable abbrev gluedCharts : Scheme.{u} :=
  colimit (chartDiagram m)

noncomputable abbrev chartInclusion (b : Bool) : V ⟶ gluedCharts m :=
  colimit.ι (chartDiagram m) (some b)

instance chartInclusion_open (b : Bool) : IsOpenImmersion (chartInclusion m b) := by
  change IsOpenImmersion (colimit.ι (chartDiagram m) (some b : WidePushoutShape Bool))
  infer_instance

theorem overlap_agree (i j : Bool) : m i ≫ chartInclusion m i = m j ≫ chartInclusion m j :=
  (colimit.w (chartDiagram m) (WidePushoutShape.Hom.init i)).trans
    (colimit.w (chartDiagram m) (WidePushoutShape.Hom.init j)).symm

theorem chartInclusion_covers (x : gluedCharts m) :
    ∃ b, ∃ y : V, chartInclusion m b y = x := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (chartDiagram m) x
  cases i with
  | none =>
    let y₀ : W := y
    have hh : m false ≫ chartInclusion m false = colimit.ι (chartDiagram m) none :=
      colimit.w (chartDiagram m) (WidePushoutShape.Hom.init false)
    have h₀ : (m false ≫ chartInclusion m false) y₀ = x :=
      (congrArg (fun f : W ⟶ gluedCharts m => f y₀) hh).trans hy
    exact ⟨false, m false y₀, by simpa only [Scheme.Hom.comp_apply] using h₀⟩
  | some i => exact ⟨i, y, hy⟩

noncomputable def gluedChartCover : Scheme.OpenCover.{0, u} (gluedCharts m) where
  I₀ := Bool
  X := fun _ => V
  f := chartInclusion m
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨chartInclusion_covers m, inferInstance⟩

theorem chartInclusion_cross {i j : Bool} (hij : i ≠ j) (x y : V)
    (h : chartInclusion m i x = chartInclusion m j y) :
    ∃ w : W, m i w = x ∧ m j w = y := by
  obtain ⟨k, fi, fj, w, hw₁, hw₂⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (chartDiagram m)).mp h
  cases k with
  | none =>
    have hfi : fi = WidePushoutShape.Hom.init i := Subsingleton.elim _ _
    have hfj : fj = WidePushoutShape.Hom.init j := Subsingleton.elim _ _
    subst fi
    subst fj
    exact ⟨w, hw₁, hw₂⟩
  | some k =>
    change WidePushoutShape.Hom (some k) (some i) at fi
    change WidePushoutShape.Hom (some k) (some j) at fj
    cases fi
    cases fj
    exact False.elim (hij rfl)

theorem gluedCharts_noetherian [IsAffine V] [IsNoetherianRing Γ(V, ⊤)] :
    AlgebraicGeometry.IsNoetherian (gluedCharts m) := by
  letI : Finite (gluedChartCover m).I₀ := inferInstanceAs (Finite Bool)
  letI : ∀ i, IsAffine ((gluedChartCover m).X i) := fun _ => inferInstanceAs (IsAffine V)
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := gluedChartCover m)).2
  intro i
  exact inferInstanceAs (IsNoetherianRing Γ(V, ⊤))

theorem gluedCharts_integral [IsIntegral V] [Nonempty W] : IsIntegral (gluedCharts m) := by
  let C := gluedChartCover m
  haveI : ∀ i, AlgebraicGeometry.IsReduced (C.X i) := fun _ => inferInstanceAs (AlgebraicGeometry.IsReduced V)
  haveI : AlgebraicGeometry.IsReduced (gluedCharts m) := AlgebraicGeometry.IsReduced.of_openCover (gluedCharts m) C
  haveI : Nonempty (gluedCharts m) := Nonempty.map (chartInclusion m false) inferInstance
  have hp : PreirreducibleSpace (gluedCharts m) := by
    refine PreirreducibleSpace.of_isOpenCover (U := fun b => (chartInclusion m b).opensRange)
      ?_ C.isOpenCover_opensRange ?_
    · intro i j _ hd
      obtain ⟨w⟩ := (inferInstance : Nonempty W)
      have hh := congrArg (fun f : W ⟶ gluedCharts m => f w) (overlap_agree m i j)
      have hxy : chartInclusion m i (m i w) = chartInclusion m j (m j w) := by
        simpa only [Scheme.Hom.comp_apply] using hh
      have hmem : chartInclusion m i (m i w) ∈ (chartInclusion m i).opensRange ⊓
          (chartInclusion m j).opensRange := ⟨⟨_, rfl⟩, ⟨_, hxy.symm⟩⟩
      rw [disjoint_iff.mp hd] at hmem
      exact hmem
    · intro i
      apply isPreirreducible_iff_preirreducibleSpace.mp
      change IsPreirreducible (Set.range (chartInclusion m i))
      rw [← Set.image_univ]
      exact (PreirreducibleSpace.isPreirreducible_univ (X := V)).image _ (chartInclusion m i).continuous.continuousOn
  letI : IrreducibleSpace (gluedCharts m) := { toPreirreducibleSpace := hp, toNonempty := inferInstance }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TwoCharts

variable (k : Type u) [Field k]

noncomputable abbrev pinchedAffine : Scheme.{u} := Spec (CommRingCat.of (pinchedChart k))
noncomputable abbrev overlapAffine : Scheme.{u} := Spec (CommRingCat.of (pinchedOverlap k))

noncomputable def pinchMap (i : Bool) : overlapAffine k ⟶ pinchedAffine k :=
  if i then Spec.map (CommRingCat.ofHom (flipPinched k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (toPinchedOverlap k))
  else Spec.map (CommRingCat.ofHom (toPinchedOverlap k))

instance pinchMap_open (i : Bool) : IsOpenImmersion (pinchMap k i) := by
  letI := overlapOpenImmersion k
  cases i
  · simpa [pinchMap] using overlapOpenImmersion k
  · simp only [pinchMap, if_true]
    letI : IsIso (CommRingCat.ofHom (flipPinched k).toRingHom) :=
      (flipPinched k).toCommRingCatIso.isIso_hom
    infer_instance

noncomputable abbrev pinchedScheme : Scheme.{u} := gluedCharts (pinchMap k)

theorem pinchedScheme_noetherian : AlgebraicGeometry.IsNoetherian (pinchedScheme k) := by
  letI := pinchedChartNoetherian k
  letI : IsNoetherianRing Γ(pinchedAffine k, ⊤) :=
    isNoetherianRing_of_ringEquiv (pinchedChart k)
      (Scheme.ΓSpecIso (CommRingCat.of (pinchedChart k))).symm.commRingCatIsoToRingEquiv
  exact gluedCharts_noetherian (pinchMap k)

theorem pinchedScheme_integral : IsIntegral (pinchedScheme k) := by
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  haveI : Nonempty (overlapAffine k) := inferInstanceAs (Nonempty (PrimeSpectrum (pinchedOverlap k)))
  exact gluedCharts_integral (pinchMap k)

end Cartier430454

open Algebra AddMonoidAlgebra

namespace Cartier430454



abbrev ChartExponents := ℤ × ℕ × ℕ

def encodeExponent : (Fin 3 →₀ ℕ) →+ ChartExponents where
  toFun e := (e 0, e 1, e 2)
  map_zero' := rfl
  map_add' a b := by simp

def encodeFlippedExponent : (Fin 3 →₀ ℕ) →+ ChartExponents where
  toFun e := (-((e 0 : ℤ) + (e 1 : ℤ) + (e 2 : ℤ)), e 1, e 2)
  map_zero' := by simp
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(((a + b) 0 : ℕ) + ((a + b) 1 : ℕ) + ((a + b) 2 : ℕ) : ℤ) =
        -((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) -
          ((b 0 : ℤ) + (b 1 : ℤ) + (b 2 : ℤ))
      change -((a 0 + b 0 + (a 1 + b 1) + (a 2 + b 2) : ℕ) : ℤ) =
        -((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) -
          ((b 0 : ℤ) + (b 1 : ℤ) + (b 2 : ℤ))
      push_cast
      ring
    · rfl
    · rfl

theorem encodeExponent_injective : Function.Injective encodeExponent := by
  intro a b h
  have h₀ : (a 0 : ℤ) = (b 0 : ℤ) := congrArg Prod.fst h
  have h₁ : a 1 = b 1 := congrArg (fun p : ChartExponents => p.2.1) h
  have h₂ : a 2 = b 2 := congrArg (fun p : ChartExponents => p.2.2) h
  ext i
  fin_cases i
  · exact_mod_cast h₀
  · exact h₁
  · exact h₂

theorem encodeFlippedExponent_injective : Function.Injective encodeFlippedExponent := by
  intro a b h
  have h₀ : -((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) =
    -((b 0 : ℤ) + (b 1 : ℤ) + (b 2 : ℤ)) := congrArg Prod.fst h
  have h₁ : a 1 = b 1 := congrArg (fun p : ChartExponents => p.2.1) h
  have h₂ : a 2 = b 2 := congrArg (fun p : ChartExponents => p.2.2) h
  ext i
  fin_cases i
  · change a 0 = b 0
    omega
  · exact h₁
  · exact h₂

variable (k : Type u) [CommRing k]

abbrev MonomialChart := AddMonoidAlgebra k ChartExponents

noncomputable abbrev encodeChart : Chart k →+* MonomialChart k :=
  AddMonoidAlgebra.mapDomainRingHom k encodeExponent

noncomputable abbrev encodeFlippedChart : Chart k →+* MonomialChart k :=
  AddMonoidAlgebra.mapDomainRingHom k encodeFlippedExponent

theorem encodeChart_X (i : Fin 3) : encodeChart k (MvPolynomial.X i) =
    AddMonoidAlgebra.single (encodeExponent (Finsupp.single i 1)) 1 := by
  change AddMonoidAlgebra.mapDomain encodeExponent (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : k)) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem encodeFlippedChart_X (i : Fin 3) : encodeFlippedChart k (MvPolynomial.X i) =
    AddMonoidAlgebra.single (encodeFlippedExponent (Finsupp.single i 1)) 1 := by
  change AddMonoidAlgebra.mapDomain encodeFlippedExponent (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : k)) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem encodeChart_t : encodeChart k (chartBase k) = AddMonoidAlgebra.single (1, 0, 0) 1 := by
  rw [chartBase, encodeChart_X]
  simp [encodeExponent, Finsupp.single_apply]

theorem monomial_t_mul_inv :
    (AddMonoidAlgebra.single (1, 0, 0) 1 : MonomialChart k) *
      AddMonoidAlgebra.single (-1, 0, 0) 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single]
  change AddMonoidAlgebra.single (((1 : ℤ), (0 : ℕ), (0 : ℕ)) + (-1, 0, 0)) ((1 : k) * 1) = _
  rw [show (((1 : ℤ), (0 : ℕ), (0 : ℕ)) + (-1, 0, 0)) = 0 by decide, one_mul]
  rfl

noncomputable def encodeChartAway : ChartAway k →+* MonomialChart k :=
  IsLocalization.Away.lift (chartBase k) (g := encodeChart k)
    (by rw [encodeChart_t]; exact IsUnit.of_mul_eq_one _ (monomial_t_mul_inv k))

@[simp] theorem encodeChartAway_map (a : Chart k) :
    encodeChartAway k (algebraMap (Chart k) (ChartAway k) a) = encodeChart k a :=
  IsLocalization.Away.lift_eq _ _ _

theorem encodeChartAway_invT : encodeChartAway k (invTAway k) = AddMonoidAlgebra.single (-1, 0, 0) 1 := by
  apply inv_unique (a := (AddMonoidAlgebra.single (1, 0, 0) 1 : MonomialChart k))
  · have h := congrArg (encodeChartAway k)
      (IsLocalization.Away.mul_invSelf (S := ChartAway k) (chartBase k))
    rwa [map_mul, map_one, encodeChartAway_map, encodeChart_t] at h
  · exact monomial_t_mul_inv k

theorem encodeChartAway_flip (a : Chart k) :
    encodeChartAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) =
      encodeFlippedChart k a := by
  have h : ((encodeChartAway k).comp (flipChart k)).comp (algebraMap _ _) = encodeFlippedChart k := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change encodeChartAway k (flipChart k (algebraMap (Chart k) (ChartAway k) (MvPolynomial.C r))) = _
      rw [flipChart_C, encodeChartAway_map]
      change AddMonoidAlgebra.mapDomain encodeExponent (AddMonoidAlgebra.single 0 r) =
        AddMonoidAlgebra.mapDomain encodeFlippedExponent (AddMonoidAlgebra.single 0 r)
      simp
    · intro i
      fin_cases i
      · change encodeChartAway k (flipChart k (tAway k)) = encodeFlippedChart k (MvPolynomial.X 0)
        rw [flipChart_t, encodeChartAway_invT, encodeFlippedChart_X]
        simp [encodeFlippedExponent, Finsupp.single_apply]
      · change encodeChartAway k (flipChart k (XAway k 1)) = encodeFlippedChart k (MvPolynomial.X 1)
        rw [flipChart_x, map_mul, encodeChartAway_map, encodeChartAway_invT, encodeChart_X,
          encodeFlippedChart_X, AddMonoidAlgebra.single_mul_single]
        simp [encodeExponent, encodeFlippedExponent, Finsupp.single_apply]
      · change encodeChartAway k (flipChart k (XAway k 2)) = encodeFlippedChart k (MvPolynomial.X 2)
        rw [flipChart_y, map_mul, encodeChartAway_map, encodeChartAway_invT, encodeChart_X,
          encodeFlippedChart_X, AddMonoidAlgebra.single_mul_single]
        simp [encodeExponent, encodeFlippedExponent, Finsupp.single_apply]
  exact DFunLike.congr_fun h a

/-- A function regular in both normalized charts is constant. -/
theorem commonChartSections (a b : Chart k)
    (h : algebraMap (Chart k) (ChartAway k) a = flipChart k (algebraMap (Chart k) (ChartAway k) b)) :
    ∃ c : k, a = MvPolynomial.C c ∧ b = MvPolynomial.C c := by
  have he := congrArg (encodeChartAway k) h
  rw [encodeChartAway_map, encodeChartAway_flip] at he
  have hes : Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff a) =
      Finsupp.mapDomain encodeFlippedExponent (AddMonoidAlgebra.coeff b) := congrArg AddMonoidAlgebra.coeff he
  have hl (e : ChartExponents) (hm : e ∈ (Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff a)).support) :
      0 ≤ e.1 := by
    obtain ⟨d, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hm)
    exact Int.ofNat_nonneg _
  have hr (e : ChartExponents) (hm : e ∈ (Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff a)).support) :
      e.1 + (e.2.1 : ℤ) + (e.2.2 : ℤ) ≤ 0 := by
    rw [hes] at hm
    obtain ⟨d, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hm)
    change -((d 0 : ℤ) + (d 1 : ℤ) + (d 2 : ℤ)) + (d 1 : ℤ) + (d 2 : ℤ) ≤ 0
    omega
  have hz := constantOnBothCharts _ hl hr
  let c := (Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff a)) (0, 0, 0)
  have hc : Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff a) = Finsupp.single 0 c := hz
  have hCA : Finsupp.mapDomain encodeExponent (AddMonoidAlgebra.coeff (MvPolynomial.C c : Chart k)) =
      Finsupp.single 0 c := by
    change Finsupp.mapDomain encodeExponent (Finsupp.single 0 c) = _
    rw [Finsupp.mapDomain_single, map_zero]
  have hCB : Finsupp.mapDomain encodeFlippedExponent (AddMonoidAlgebra.coeff (MvPolynomial.C c : Chart k)) =
      Finsupp.single 0 c := by
    change Finsupp.mapDomain encodeFlippedExponent (Finsupp.single 0 c) = _
    rw [Finsupp.mapDomain_single, map_zero]
  refine ⟨c, AddMonoidAlgebra.coeff_injective ?_, AddMonoidAlgebra.coeff_injective ?_⟩
  · exact Finsupp.mapDomain_injective encodeExponent_injective (hc.trans hCA.symm)
  · exact Finsupp.mapDomain_injective encodeFlippedExponent_injective (hes.symm.trans (hc.trans hCB.symm))

end Cartier430454

open Algebra

namespace Cartier430454



variable (k : Type u) [Field k]

theorem chartAway_injective : Function.Injective (algebraMap (Chart k) (ChartAway k)) :=
  IsLocalization.injective _ (M := Submonoid.powers (chartBase k)) (by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (MvPolynomial.X_ne_zero _)))

theorem curveAway_injective : Function.Injective (algebraMap (Polynomial k) (CurveAway k)) :=
  IsLocalization.injective _ (M := Submonoid.powers (Polynomial.X : Polynomial k)) (by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n Polynomial.X_ne_zero))

theorem chartAway_num (a : ChartAway k) :
    ∃ (b : Chart k) (i : ℕ), a * tAway k ^ i = algebraMap (Chart k) (ChartAway k) b := by
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (chartBase k)) a
  obtain ⟨i, hi⟩ := s.property
  refine ⟨b, i, ?_⟩
  change (chartBase k) ^ i = s.val at hi
  rwa [← hi, map_pow] at hb

/-- A unit on the normalized overlap is a scalar times a Laurent power of t. -/
theorem chartAway_unit (a : ChartAway k) (ha : IsUnit a) :
    ∃ (c : k) (_ : IsUnit c) (i j : ℕ), a =
      algebraMap (Chart k) (ChartAway k) (MvPolynomial.C c) * tAway k ^ i * invTAway k ^ j := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨b, j, hb⟩ := chartAway_num k (u : ChartAway k)
  obtain ⟨d, l, hd⟩ := chartAway_num k (↑(u⁻¹) : ChartAway k)
  let m := algebraMap (Chart k) (ChartAway k)
  have he : b * d = chartBase k ^ (j + l) := by
    apply chartAway_injective k
    change m (b * d) = m (chartBase k ^ (j + l))
    rw [map_mul, ← hb, ← hd, map_pow, pow_add]
    calc
      ((u : ChartAway k) * tAway k ^ j) * (↑(u⁻¹) * tAway k ^ l)
          = (↑u * ↑(u⁻¹)) * (tAway k ^ j * tAway k ^ l) := by ac_rfl
      _ = _ := by simp [m]
  have ht : Prime (chartBase k) := MvPolynomial.X_prime
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow ht (j + l)).mp ⟨d, he.symm⟩
  obtain ⟨v, hv⟩ := hi.symm
  obtain ⟨c, hc, hcv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  refine ⟨c, hc, i, j, ?_⟩
  have hmb : m b = m (MvPolynomial.C c) * tAway k ^ i := by
    rw [← hv, map_mul, map_pow, hcv, mul_comm]
  calc
    (u : ChartAway k) = (↑u * tAway k ^ j) * invTAway k ^ j := by
      rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    _ = _ := by rw [hb, hmb]

/-- If the restrictions of an overlap unit to the two branches differ by a scalar,
then its Laurent exponent is zero. -/
theorem chartAway_unit_of_branch_scalar (a : ChartAway k) (ha : IsUnit a)
    (γ : k) (hγ : IsUnit γ)
    (h : branchZeroAway k a =
      algebraMap (Polynomial k) (CurveAway k) (Polynomial.C γ) * branchOneAway k a) :
    ∃ c : k, IsUnit c ∧ a = algebraMap (Chart k) (ChartAway k) (MvPolynomial.C c) := by
  obtain ⟨c, hc, i, j, hform⟩ := chartAway_unit k a ha
  let m := algebraMap (Polynomial k) (CurveAway k)
  have ht₀ : branchZeroAway k (tAway k) = zAway k := by simp [chartBase, branchZero]
  have ht₁ : branchOneAway k (tAway k) = zAway k ^ 2 := by simp [chartBase, branchOne, zAway]
  have hzero : branchZero k (MvPolynomial.C c) = Polynomial.C c := (branchZero k).commutes c
  have hone : branchOne k (MvPolynomial.C c) = Polynomial.C c := (branchOne k).commutes c
  rw [hform, map_mul, map_mul, map_pow, map_pow, evalZeroAway, hzero, ht₀,
    branchZero_invTAway, map_mul, map_mul, map_pow, map_pow, evalOneAway, hone,
    ht₁, branchOne_invTAway, ← pow_mul, ← pow_mul] at h
  have hzi : zAway k * invZAway k = 1 :=
    IsLocalization.Away.mul_invSelf (S := CurveAway k) (Polynomial.X : Polynomial k)
  have hpair (n : ℕ) : zAway k ^ n * invZAway k ^ n = 1 := by rw [← mul_pow, hzi, one_pow]
  have hpoly : Polynomial.C c * Polynomial.X ^ (i + j) =
      Polynomial.C (γ * c) * Polynomial.X ^ (2 * i) := by
    apply curveAway_injective k
    simp only [map_mul, map_pow, Polynomial.C_mul]
    change m (Polynomial.C c) * zAway k ^ (i + j) =
      m (Polynomial.C γ) * m (Polynomial.C c) * zAway k ^ (2 * i)
    calc
      _ = (m (Polynomial.C c) * zAway k ^ i * invZAway k ^ j) *
          zAway k ^ (2 * j) := by
        rw [show 2 * j = j + j by omega, pow_add, pow_add]
        calc
          _ = (m (Polynomial.C c) * (zAway k ^ i * zAway k ^ j)) * 1 := by rw [mul_one]
          _ = _ := by nth_rw 1 [← hpair j]; ac_rfl
      _ = m (Polynomial.C γ) * (m (Polynomial.C c) * zAway k ^ (2 * i) * invZAway k ^ (2 * j)) *
          zAway k ^ (2 * j) := congrArg (fun x : CurveAway k => x * zAway k ^ (2 * j)) h
      _ = _ := by
        calc
          _ = (m (Polynomial.C γ) * m (Polynomial.C c) * zAway k ^ (2 * i)) *
              (zAway k ^ (2 * j) * invZAway k ^ (2 * j)) := by ac_rfl
          _ = _ := by rw [hpair, mul_one]
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_C_mul_X_pow _ _ hc.ne_zero, Polynomial.natDegree_C_mul_X_pow _ _
    (mul_ne_zero hγ.ne_zero hc.ne_zero)] at hdeg
  have hij : i = j := by omega
  refine ⟨c, hc, ?_⟩
  rw [hform, hij, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Cartier430454

open Algebra

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

noncomputable def conductorElement : pinchedChart k := by
  refine ⟨separator k * (separator k - 1), ?_⟩
  change branchZero k _ = branchOne k _
  simp

@[simp] theorem conductor_zero : branchZero k (conductorElement k : Chart k) = 0 := by
  change branchZero k (separator k * (separator k - 1)) = 0
  simp

@[simp] theorem conductor_one : branchOne k (conductorElement k : Chart k) = 0 := by
  change branchOne k (separator k * (separator k - 1)) = 0
  simp

theorem conductor_ne_zero : (conductorElement k : Chart k) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.aeval (R := k) ![(0 : k), 0, 2]) h
  change (MvPolynomial.aeval ![(0 : k), 0, 2]) (separator k * (separator k - 1)) =
    (MvPolynomial.aeval ![(0 : k), 0, 2]) 0 at hh
  norm_num [separator] at hh
  change (2 : k) = 0 ∨ 2 - 1 = 0 at hh
  norm_num at hh

noncomputable def mulConductor (a : Chart k) : pinchedChart k :=
  ⟨(conductorElement k : Chart k) * a, by
    change branchZero k (_ * a) = branchOne k (_ * a)
    simp⟩

noncomputable def chartEquation : Chart k := 1 + separator k

noncomputable def reciprocalNumerator : Chart k :=
  1 - MvPolynomial.C ((2 : k)⁻¹) * separator k

noncomputable def equationProduct : pinchedChart k :=
  1 - algebraMap k (pinchedChart k) ((2 : k)⁻¹) * conductorElement k

@[simp] theorem equation_zero : branchZero k (chartEquation k) = 1 := by simp [chartEquation]
@[simp] theorem equation_one : branchOne k (chartEquation k) = 2 := by simp [chartEquation, one_add_one_eq_two]
@[simp] theorem reciprocal_zero : branchZero k (reciprocalNumerator k) = 1 := by simp [reciprocalNumerator]
@[simp] theorem reciprocal_one : branchOne k (reciprocalNumerator k) = Polynomial.C ((2 : k)⁻¹) := by
  simp only [reciprocalNumerator, map_sub, map_one, map_mul, branchOne_separator, mul_one]
  rw [show branchOne k (MvPolynomial.C ((2 : k)⁻¹)) = Polynomial.C ((2 : k)⁻¹) from
    (branchOne k).commutes _]
  rw [← Polynomial.C_1, ← Polynomial.C_sub]
  congr 1
  field_simp
  ring

theorem equationProduct_eq : (equationProduct k : Chart k) = chartEquation k * reciprocalNumerator k := by
  change 1 - MvPolynomial.C ((2 : k)⁻¹) * (separator k * (separator k - 1)) =
    (1 + separator k) * (1 - MvPolynomial.C ((2 : k)⁻¹) * separator k)
  have hc : MvPolynomial.C ((2 : k)⁻¹) + MvPolynomial.C ((2 : k)⁻¹) = (1 : Chart k) := by
    rw [← map_add, ← MvPolynomial.C_1]
    congr 1
    field_simp
    ring
  linear_combination (separator k) * hc

theorem conductor_cover :
    Ideal.span ({conductorElement k, equationProduct k} : Set (pinchedChart k)) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  let J := Ideal.span ({conductorElement k, equationProduct k} : Set (pinchedChart k))
  have ha : conductorElement k ∈ J := Ideal.subset_span (by simp)
  have hb : equationProduct k ∈ J := Ideal.subset_span (by simp)
  have hh : algebraMap k (pinchedChart k) ((2 : k)⁻¹) * conductorElement k ∈ J :=
    J.mul_mem_left _ ha
  have hh' := J.add_mem hb hh
  change 1 - algebraMap k (pinchedChart k) ((2 : k)⁻¹) * conductorElement k +
      algebraMap k (pinchedChart k) ((2 : k)⁻¹) * conductorElement k ∈ J at hh'
  rwa [sub_add_cancel] at hh'

theorem equation_not_regular_at_pinch
    (r s : pinchedChart k) (hs : Polynomial.eval 0 (branchZero k (s : Chart k)) ≠ 0) :
    (r : Chart k) ≠ chartEquation k * (s : Chart k) := by
  apply separatorObstructs
  intro hz
  exact hs (by simp [hz])

/-- Extending a ring map by clearing denominators with the conductor. -/
noncomputable def normalizedChartIntoField {K : Type*} [Field K]
    (f : pinchedChart k →+* K) (hf : Function.Injective f) : Chart k →+* K := by
  let g := f (conductorElement k)
  have hg : g ≠ 0 := by
    intro hz
    exact conductor_ne_zero k
      (congrArg Subtype.val (hf (hz.trans (map_zero f).symm)))
  refine
    { toFun := fun a => f (mulConductor k a) / g
      map_zero' := by
        have h : mulConductor k 0 = 0 := Subtype.ext (mul_zero _)
        rw [h, map_zero, zero_div]
      map_one' := by
        have h : mulConductor k 1 = conductorElement k := Subtype.ext (mul_one _)
        rw [h, div_self (show f (conductorElement k) ≠ 0 from hg)]
      map_add' := fun a b => by
        have h : mulConductor k (a + b) = mulConductor k a + mulConductor k b :=
          Subtype.ext (mul_add _ _ _)
        rw [h, map_add, add_div]
      map_mul' := fun a b => by
        have h : mulConductor k (a * b) * conductorElement k =
            mulConductor k a * mulConductor k b :=
          Subtype.ext (by
            change (conductorElement k : Chart k) * (a * b) * (conductorElement k : Chart k) =
              (conductorElement k : Chart k) * a * ((conductorElement k : Chart k) * b)
            ring)
        field_simp [hg]
        exact ((map_mul f _ _).symm.trans ((congrArg f h).trans (map_mul f _ _))) }

theorem normalizedChartIntoField_extends {K : Type*} [Field K]
    (f : pinchedChart k →+* K) (hf : Function.Injective f) (r : pinchedChart k) :
    normalizedChartIntoField k f hf (r : Chart k) = f r := by
  have hg : f (conductorElement k) ≠ 0 := by
    intro hz
    exact conductor_ne_zero k (congrArg Subtype.val (hf (hz.trans (map_zero f).symm)))
  change f (mulConductor k (r : Chart k)) / f (conductorElement k) = f r
  have h : mulConductor k (r : Chart k) = conductorElement k * r := Subtype.ext rfl
  rw [h, map_mul, mul_div_cancel_left₀ _ hg]

theorem normalizedChartIntoField_injective {K : Type*} [Field K]
    (f : pinchedChart k →+* K) (hf : Function.Injective f) :
    Function.Injective (normalizedChartIntoField k f hf) := by
  intro a b hab
  have hg : f (conductorElement k) ≠ 0 := by
    intro hz
    exact conductor_ne_zero k (congrArg Subtype.val (hf (hz.trans (map_zero f).symm)))
  change f (mulConductor k a) / f (conductorElement k) =
    f (mulConductor k b) / f (conductorElement k) at hab
  have hm := (div_eq_div_iff hg hg).mp hab
  have hs : mulConductor k a = mulConductor k b := hf (mul_right_cancel₀ hg hm)
  exact mul_left_cancel₀ (conductor_ne_zero k) (congrArg Subtype.val hs)

end Cartier430454

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

noncomputable def chartToOverlap (i : Bool) : Chart k →+* ChartAway k :=
  if i then (flipChart k).comp (algebraMap (Chart k) (ChartAway k))
  else algebraMap (Chart k) (ChartAway k)

noncomputable def pinchedToOverlap (i : Bool) : pinchedChart k →+* pinchedOverlap k :=
  if i then (flipPinched k).toRingHom.comp (toPinchedOverlap k)
  else toPinchedOverlap k

theorem chartToOverlap_pinched (i : Bool) (a : pinchedChart k) :
    chartToOverlap k i a.val = (pinchedToOverlap k i a).val := by
  cases i <;> rfl

theorem branchZero_chartToOverlap_const (i : Bool) {a : Chart k} {r : k}
    (h : branchZero k a = Polynomial.C r) :
    branchZeroAway k (chartToOverlap k i a) = algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r) := by
  cases i
  · exact (evalZeroAway a).trans (congrArg _ h)
  · change branchZeroAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) = _
    rw [show branchZeroAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) =
      flipCurve k (branchZeroAway k (algebraMap (Chart k) (ChartAway k) a)) from
        DFunLike.congr_fun (branchZero_flip k) _]
    rw [evalZeroAway, h, flipCurve_polynomial, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) (CurveAway k) r

theorem branchOne_chartToOverlap_const (i : Bool) {a : Chart k} {r : k}
    (h : branchOne k a = Polynomial.C r) :
    branchOneAway k (chartToOverlap k i a) = algebraMap (Polynomial k) (CurveAway k) (Polynomial.C r) := by
  cases i
  · exact (evalOneAway a).trans (congrArg _ h)
  · change branchOneAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) = _
    rw [show branchOneAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) =
      flipCurve k (branchOneAway k (algebraMap (Chart k) (ChartAway k) a)) from
        DFunLike.congr_fun (branchOne_flip k) _]
    rw [evalOneAway, h, flipCurve_polynomial, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) (CurveAway k) r

noncomputable def comparisonNumerator (i j : Bool) : pinchedOverlap k :=
  ⟨chartToOverlap k i (chartEquation k) * chartToOverlap k j (reciprocalNumerator k), by
    change branchZeroAway k (_ * _) = branchOneAway k (_ * _)
    rw [map_mul, map_mul, branchZero_chartToOverlap_const k i ((equation_zero k).trans Polynomial.C_1.symm),
      branchZero_chartToOverlap_const k j ((reciprocal_zero k).trans Polynomial.C_1.symm),
      branchOne_chartToOverlap_const k i ((equation_one k).trans (map_ofNat Polynomial.C 2).symm),
      branchOne_chartToOverlap_const k j (reciprocal_one k), Polynomial.C_1, map_one, one_mul,
      ← map_mul, ← map_mul, mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0), Polynomial.C_1, map_one]⟩

theorem comparisonNumerator_mul (i j : Bool) :
    comparisonNumerator k i j * comparisonNumerator k j i =
      pinchedToOverlap k i (equationProduct k) * pinchedToOverlap k j (equationProduct k) := by
  apply Subtype.ext
  change (chartToOverlap k i (chartEquation k) * chartToOverlap k j (reciprocalNumerator k)) *
    (chartToOverlap k j (chartEquation k) * chartToOverlap k i (reciprocalNumerator k)) = _
  change _ = (pinchedToOverlap k i (equationProduct k)).val * (pinchedToOverlap k j (equationProduct k)).val
  rw [← chartToOverlap_pinched, ← chartToOverlap_pinched, equationProduct_eq, map_mul, map_mul]
  ac_rfl

noncomputable def mixedNumerator (i j : Bool) (a : Chart k) : pinchedOverlap k :=
  ⟨chartToOverlap k i (conductorElement k).val * chartToOverlap k j a, by
    change branchZeroAway k (_ * _) = branchOneAway k (_ * _)
    rw [map_mul, map_mul,
      branchZero_chartToOverlap_const k i ((conductor_zero k).trans Polynomial.C_0.symm),
      branchOne_chartToOverlap_const k i ((conductor_one k).trans Polynomial.C_0.symm),
      Polynomial.C_0, map_zero, zero_mul, zero_mul]⟩

theorem mixedNumerator_mul (i j : Bool) :
    mixedNumerator k i j (chartEquation k) * mixedNumerator k i j (reciprocalNumerator k) =
      pinchedToOverlap k i (conductorElement k) ^ 2 * pinchedToOverlap k j (equationProduct k) := by
  apply Subtype.ext
  change (chartToOverlap k i (conductorElement k).val * chartToOverlap k j (chartEquation k)) *
    (chartToOverlap k i (conductorElement k).val * chartToOverlap k j (reciprocalNumerator k)) =
    (pinchedToOverlap k i (conductorElement k)).val ^ 2 * (pinchedToOverlap k j (equationProduct k)).val
  rw [← chartToOverlap_pinched, ← chartToOverlap_pinched, equationProduct_eq, map_mul, pow_two]
  ac_rfl

end Cartier430454

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Cartier430454



section Affine


variable {R : CommRingCat.{u}} [Nontrivial R] {X : Scheme.{u}} [IsIntegral X]
variable (f : Spec R ⟶ X) [IsOpenImmersion f]

instance affineImage_nonempty : Nonempty (f ''ᵁ ⊤ : X.Opens) := by
  obtain ⟨p⟩ := (show Nonempty (PrimeSpectrum R) from inferInstance)
  exact ⟨⟨f p, ⟨p, trivial, rfl⟩⟩⟩

noncomputable def affineSections : R ≅ Γ(X, f ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso R).symm ≪≫ (f.appIso ⊤).symm

noncomputable def affineField : R →+* X.functionField :=
  ((affineSections f).hom ≫ X.germToFunctionField (f ''ᵁ ⊤)).hom

theorem affineField_injective : Function.Injective (affineField f) := by
  change Function.Injective ((affineSections f).hom ≫ X.germToFunctionField (f ''ᵁ ⊤))
  exact (X.germToFunctionField_injective _).comp
    ((ConcreteCategory.isIso_iff_bijective (affineSections f).hom).mp inferInstance).1

noncomputable def affineStalk (p : PrimeSpectrum R) :
    X.presheaf.stalk (f p) ≅ CommRingCat.of (Localization.AtPrime p.asIdeal) :=
  asIso (f.stalkMap (show Spec R from p)) ≪≫ Spec.stalkIso R p

theorem affineStalk_germ (p : PrimeSpectrum R) :
    (affineSections f).hom ≫ X.presheaf.germ (f ''ᵁ ⊤) (f p) (by exact ⟨p, trivial, rfl⟩) ≫
      (affineStalk f p).hom =
      CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal)) := by
  let p' : Spec R := p
  let hx : f p' ∈ (f ''ᵁ ⊤ : X.Opens) := ⟨p', trivial, rfl⟩
  let e := (f.preimage_image_eq (⊤ : (Spec R).Opens))
  simp only [affineSections, affineStalk, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  change (Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv ≫ X.presheaf.germ _ (f p') hx ≫
    f.stalkMap p' ≫ (Spec.stalkIso R p).hom = _
  rw [Scheme.Hom.germ_stalkMap_assoc f _ p' hx, Scheme.Hom.appIso_inv_app_assoc]
  have hg : (Spec R).presheaf.map (eqToHom e).op ≫
      (Spec R).presheaf.germ (f ⁻¹ᵁ (f ''ᵁ ⊤)) p' hx =
      (Spec R).presheaf.germ ⊤ p' trivial := by
    exact (Spec R).presheaf.germ_res (eqToHom e) p' hx
  rw [← Category.assoc _ _ (Spec.stalkIso R p).hom, hg, Spec.germ_stalkMapIso_hom,
    Iso.inv_hom_id_assoc]

noncomputable def affineLocalField (p : PrimeSpectrum R) :
    Localization.AtPrime p.asIdeal →+* X.functionField :=
  (algebraMap (X.presheaf.stalk (f p)) X.functionField).comp (affineStalk f p).inv.hom

theorem affineLocalField_algebraMap (p : PrimeSpectrum R) (r : R) :
    affineLocalField f p (algebraMap R (Localization.AtPrime p.asIdeal) r) = affineField f r := by
  have hx : f p ∈ (f ''ᵁ ⊤ : X.Opens) := ⟨p, trivial, rfl⟩
  have h := ConcreteCategory.congr_hom (affineStalk_germ f p) r
  change (affineStalk f p).hom
    (X.presheaf.germ _ _ hx ((affineSections f).hom r)) =
      algebraMap R (Localization.AtPrime p.asIdeal) r at h
  change algebraMap (X.presheaf.stalk (f p)) X.functionField
    ((affineStalk f p).inv (algebraMap R (Localization.AtPrime p.asIdeal) r)) =
      X.germToFunctionField _ ((affineSections f).hom r)
  rw [← h, Iso.hom_inv_id_apply, Scheme.algebraMap_germ_eq_germToFunctionField]

theorem affineField_comp {S : CommRingCat.{u}} [Nontrivial S] (g : R ⟶ S)
    [IsOpenImmersion (Spec.map g)] :
    (affineField (Spec.map g ≫ f)).comp g.hom = affineField f := by
  let e := Spec.map g ≫ f
  let V : X.Opens := f ''ᵁ ⊤
  let U : X.Opens := e ''ᵁ ⊤
  have hUV : U ≤ V := by
    rintro x ⟨y, _, rfl⟩
    exact ⟨Spec.map g y, trivial, rfl⟩
  have hcomp : (f.appIso ⊤).inv ≫ X.presheaf.map (homOfLE hUV).op ≫ (e.appIso ⊤).hom =
      (Spec.map g).appTop := by
    rw [e.appIso_hom', Scheme.Hom.map_appLE]
    change (f.appIso ⊤).inv ≫ (Spec.map g ≫ f).appLE V ⊤ _ = _
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map g) f V ⊤ ⊤ (f.preimage_image_eq ⊤).ge (by simp)]
    rw [← f.appIso_hom', Iso.inv_hom_id_assoc]
    rfl
  have hsec : (affineSections f).hom ≫ X.presheaf.map (homOfLE hUV).op =
      g ≫ (affineSections e).hom := by
    rw [← cancel_mono (e.appIso ⊤).hom]
    change (Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv ≫ X.presheaf.map (homOfLE hUV).op ≫
      (e.appIso ⊤).hom = g ≫ (Scheme.ΓSpecIso S).inv ≫ (e.appIso ⊤).inv ≫ (e.appIso ⊤).hom
    rw [hcomp, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext_iff.mp
  change g ≫ (affineSections e).hom ≫ X.germToFunctionField U =
      (affineSections f).hom ≫ X.germToFunctionField V
  rw [← Category.assoc, ← hsec, Category.assoc]
  exact congrArg ((affineSections f).hom ≫ ·) (X.presheaf.germ_res (homOfLE hUV) _ _)

end Affine

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

noncomputable abbrev pinchedInclusion (i : Bool) : pinchedAffine k ⟶ pinchedScheme k :=
  chartInclusion (pinchMap k) i

noncomputable abbrev overlapInclusion : overlapAffine k ⟶ pinchedScheme k :=
  pinchMap k false ≫ pinchedInclusion k false

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

noncomputable abbrev PinchedField := (pinchedScheme k).functionField

noncomputable abbrev pinchedIntoField (i : Bool) : pinchedChart k →+* PinchedField k :=
  affineField (pinchedInclusion k i)

noncomputable abbrev pinchedOverlapIntoField : pinchedOverlap k →+* PinchedField k :=
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  affineField (overlapInclusion k)

theorem overlapInclusion_eq (i : Bool) : overlapInclusion k = pinchMap k i ≫ pinchedInclusion k i :=
  overlap_agree (pinchMap k) false i

theorem pinchMap_eq (i : Bool) :
    pinchMap k i = Spec.map (CommRingCat.ofHom (pinchedToOverlap k i)) := by
  cases i
  · rfl
  · simp only [pinchMap, pinchedToOverlap, if_true]
    rw [← Spec.map_comp]
    rfl

theorem pinchedIntoField_eq (i : Bool) (a : pinchedChart k) :
    pinchedOverlapIntoField k (pinchedToOverlap k i a) = pinchedIntoField k i a := by
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  let g := CommRingCat.ofHom (pinchedToOverlap k i)
  have he : overlapInclusion k = Spec.map g ≫ pinchedInclusion k i :=
    (overlapInclusion_eq k i).trans (congrArg (· ≫ pinchedInclusion k i) (pinchMap_eq k i))
  haveI : IsOpenImmersion (Spec.map g) := (pinchMap_eq k i) ▸ pinchMap_open k i
  have hh : affineField (overlapInclusion k) = affineField (Spec.map g ≫ pinchedInclusion k i) := by
    congr 1
  change affineField (overlapInclusion k) (g a) = _
  rw [hh]
  exact DFunLike.congr_fun (affineField_comp (pinchedInclusion k i) g) a

noncomputable abbrev normIntoField (i : Bool) : Chart k →+* PinchedField k :=
  normalizedChartIntoField k (pinchedIntoField k i) (affineField_injective (pinchedInclusion k i))

noncomputable def normOverlapIntoField : ChartAway k →+* PinchedField k :=
  IsLocalization.Away.lift (chartBase k) (g := normIntoField k false)
    (isUnit_iff_ne_zero.mpr (fun h => MvPolynomial.X_ne_zero _
      ((normalizedChartIntoField_injective k _ (affineField_injective (pinchedInclusion k false)))
        (h.trans (map_zero _).symm))))

theorem normOverlapIntoField_localization (a : Chart k) :
    normOverlapIntoField k (algebraMap (Chart k) (ChartAway k) a) = normIntoField k false a :=
  IsLocalization.Away.lift_eq _ _ _

theorem normOverlapIntoField_extends (x : pinchedOverlap k) :
    normOverlapIntoField k x.val = pinchedOverlapIntoField k x := by
  let r := coverElement₁ k
  obtain ⟨b, n, hb⟩ := clearOverlap r (coverElement₁_dvd k) x
  have h₁ (a : pinchedChart k) : normOverlapIntoField k (toPinchedOverlap k a).val =
      pinchedIntoField k false a := by
    rw [show (toPinchedOverlap k a).val = algebraMap (Chart k) (ChartAway k) a.val from rfl,
      normOverlapIntoField_localization, normalizedChartIntoField_extends]
  have hr : r ≠ 0 := by
    intro hz
    have hz' : chartBase k * (conductorElement k).val = 0 := congrArg Subtype.val hz
    exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (conductor_ne_zero k)) hz'
  have hf : pinchedIntoField k false r ≠ 0 := by
    intro hz
    exact hr ((affineField_injective (pinchedInclusion k false)) (hz.trans (map_zero _).symm))
  have hb₁ := congrArg (fun y : pinchedOverlap k => normOverlapIntoField k y.val) hb
  have hb₂ := congrArg (pinchedOverlapIntoField k) hb
  change normOverlapIntoField k (toPinchedOverlap k b).val =
    normOverlapIntoField k (x.val * (toPinchedOverlap k r).val ^ n) at hb₁
  rw [h₁, map_mul, map_pow, h₁] at hb₁
  change pinchedOverlapIntoField k (pinchedToOverlap k false b) =
    pinchedOverlapIntoField k (x * pinchedToOverlap k false r ^ n) at hb₂
  rw [pinchedIntoField_eq, map_mul, map_pow, pinchedIntoField_eq] at hb₂
  exact mul_right_cancel₀ (pow_ne_zero n hf) (hb₁.symm.trans hb₂)

theorem normOverlapIntoField_chartToOverlap (i : Bool) (a : Chart k) :
    normOverlapIntoField k (chartToOverlap k i a) = normIntoField k i a := by
  let A := (normOverlapIntoField k).comp (chartToOverlap k i)
  let B := normIntoField k i
  have h (r : pinchedChart k) : A r.val = B r.val := by
    change normOverlapIntoField k (chartToOverlap k i r.val) = normIntoField k i r.val
    rw [chartToOverlap_pinched, normOverlapIntoField_extends, pinchedIntoField_eq,
      normalizedChartIntoField_extends]
  have hc : B (conductorElement k).val ≠ 0 := by
    intro hz
    exact conductor_ne_zero k
      ((normalizedChartIntoField_injective k _ (affineField_injective (pinchedInclusion k i)))
        (hz.trans (map_zero _).symm))
  change A a = B a
  apply mul_left_cancel₀ hc
  calc
    B (conductorElement k).val * A a = A (conductorElement k).val * A a := by
      rw [h (conductorElement k)]
    _ = A (mulConductor k a).val := (map_mul A _ _).symm
    _ = B (mulConductor k a).val := h _
    _ = B (conductorElement k).val * B a := map_mul B _ _

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454



section LocalEquations


variable {R : CommRingCat.{u}} [Nontrivial R] {X : Scheme.{u}} [IsIntegral X]
variable (f : Spec R ⟶ X) [IsOpenImmersion f]

theorem stalkClass_div_eq (x : X) (a b : X.functionFieldˣ)
    (w : (X.presheaf.stalk x)ˣ)
    (hw : algebraMap (X.presheaf.stalk x) X.functionField w.val =
      a.val / b.val) : stalkClass X x a = stalkClass X x b := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  use w, Subgroup.mem_top _
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  exact hw

theorem affine_stalkClass_div_eq (p : PrimeSpectrum R) (a b : X.functionFieldˣ)
    (n d m e : R) (hd : d ∉ p.asIdeal) (he : e ∉ p.asIdeal)
    (hprod : n * m = d * e)
    (hab : (a.val / b.val) * affineField f d = affineField f n) :
    stalkClass X (f p) a = stalkClass X (f p) b := by
  let L := Localization.AtPrime p.asIdeal
  let alg : R →+* L := algebraMap R L
  let l := affineLocalField f p
  have hn : n ∉ p.asIdeal := by
    intro hn
    have hm := p.asIdeal.mul_mem_right m hn
    rw [hprod] at hm
    exact (p.isPrime.mem_or_mem hm).elim hd he
  let v : Lˣ := (IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal n).mpr hn |>.unit
  let w : Lˣ := (IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal d).mpr hd |>.unit
  let s := Units.map (affineStalk f p).inv.hom.toMonoidHom (v / w)
  apply stalkClass_div_eq (f p) a b s
  change l ((v / w).val) = a.val / b.val
  have hwd : w.val = alg d := IsUnit.unit_spec _
  have hvn : v.val = alg n := IsUnit.unit_spec _
  have hw : l w.val = affineField f d := hwd ▸ affineLocalField_algebraMap f p d
  have hv : l v.val = affineField f n := hvn ▸ affineLocalField_algebraMap f p n
  apply mul_right_cancel₀ ((w.isUnit.map l).ne_zero)
  rw [← map_mul, show (v / w).val * w.val = v.val from congrArg Units.val (div_mul_cancel v w),
    hv, hw, hab]

theorem affine_not_in_local (p : PrimeSpectrum R) (v : X.functionField)
    (h : ∀ r s : R, s ∉ p.asIdeal → v * affineField f s ≠ affineField f r) :
    v ∉ Set.range (algebraMap (X.presheaf.stalk (f p)) X.functionField) := by
  rintro ⟨z, rfl⟩
  let L := Localization.AtPrime p.asIdeal
  let z' : L := (affineStalk f p).hom z
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.asIdeal.primeCompl z'
  have hh := congrArg (affineLocalField f p) hrs
  rw [map_mul, affineLocalField_algebraMap, affineLocalField_algebraMap] at hh
  have hz : affineLocalField f p z' = algebraMap (X.presheaf.stalk (f p)) X.functionField z := by
    change algebraMap _ _ ((affineStalk f p).inv ((affineStalk f p).hom z)) = _
    rw [Iso.hom_inv_id_apply]
  rw [hz] at hh
  exact h r s.val s.property hh

end LocalEquations

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454



noncomputable def patchCartier {X : Scheme.{u}} [IsIntegral X] {I : Type*}
    (U : I → X.Opens) (eqn : I → X.functionFieldˣ)
    (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → stalkClass X x (eqn i) = stalkClass X x (eqn j)) :
    CartierDivisor X := by
  let c : X → I := fun x => (hcover x).choose
  exact ⟨fun x => stalkClass X x (eqn (c x)), fun x =>
    ⟨U (c x), (hcover x).choose_spec, eqn (c x), fun y hy =>
      hcompat (c y) (c x) y (hcover y).choose_spec hy⟩⟩

theorem patchCartier_apply {X : Scheme.{u}} [IsIntegral X] {I : Type*}
    (U : I → X.Opens) (eqn : I → X.functionFieldˣ)
    (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → stalkClass X x (eqn i) = stalkClass X x (eqn j))
    (i : I) (x : X) (hx : x ∈ U i) :
    (patchCartier U eqn hcover hcompat).val x = stalkClass X x (eqn i) :=
  hcompat _ _ _ (hcover x).choose_spec hx

variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

noncomputable def eqnUnit (i : Bool) : (PinchedField k)ˣ :=
  Units.mk0 (normIntoField k i (chartEquation k)) (by
    intro hz
    have h := (normalizedChartIntoField_injective k _ (affineField_injective (pinchedInclusion k i)))
      (hz.trans (map_zero (normIntoField k i)).symm)
    have hh := congrArg (branchZero k) h
    simpa using hh)

noncomputable def patchElement (useEquation : Bool) : pinchedChart k :=
  if useEquation then equationProduct k else conductorElement k

noncomputable def patchOpen (i : Bool × Bool) : (pinchedScheme k).Opens :=
  (pinchedInclusion k i.1) ''ᵁ PrimeSpectrum.basicOpen (patchElement k i.2)

noncomputable def patchEquation (i : Bool × Bool) : (PinchedField k)ˣ :=
  if i.2 then eqnUnit k i.1 else 1

theorem patchOpen_covers (x : pinchedScheme k) : ∃ i, x ∈ patchOpen k i := by
  obtain ⟨i, p, rfl⟩ := chartInclusion_covers (pinchMap k) x
  by_cases hh : equationProduct k ∈ (p : PrimeSpectrum (pinchedChart k)).asIdeal
  · have hc : conductorElement k ∉ (p : PrimeSpectrum (pinchedChart k)).asIdeal := by
      intro hc
      have h := (Ideal.span_le (I := (p : PrimeSpectrum (pinchedChart k)).asIdeal)).mpr
        (show ({conductorElement k, equationProduct k} : Set (pinchedChart k)) ⊆
          (p : PrimeSpectrum (pinchedChart k)).asIdeal from by
            rw [Set.insert_subset_iff, Set.singleton_subset_iff]
            exact ⟨hc, hh⟩)
      rw [conductor_cover] at h
      exact (p : PrimeSpectrum (pinchedChart k)).isPrime.ne_top (top_le_iff.mp h)
    exact ⟨⟨i, false⟩, ⟨p, hc, rfl⟩⟩
  · exact ⟨⟨i, true⟩, ⟨p, hh, rfl⟩⟩

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k


theorem eqnUnit_val (i : Bool) : (eqnUnit k i).val = normIntoField k i (chartEquation k) := rfl

theorem normIntoField_chart_mixed (i : Bool) (p : PrimeSpectrum (pinchedChart k))
    (hc : conductorElement k ∉ p.asIdeal) (hh : equationProduct k ∉ p.asIdeal) :
    stalkClass (pinchedScheme k) (pinchedInclusion k i p) (eqnUnit k i) =
      stalkClass (pinchedScheme k) (pinchedInclusion k i p) 1 := by
  let c := conductorElement k
  let h := equationProduct k
  let n := mulConductor k (chartEquation k)
  let m := mulConductor k (reciprocalNumerator k)
  refine affine_stalkClass_div_eq (pinchedInclusion k i) p _ _ n c m (c * h) hc
    (fun h => (p.isPrime.mem_or_mem h).elim hc hh) ?_ ?_
  · apply Subtype.ext
    change (c.val * chartEquation k) * (c.val * reciprocalNumerator k) = c.val * (c.val * h.val)
    rw [equationProduct_eq]
    ac_rfl
  · change (eqnUnit k i).val / (1 : (PinchedField k)ˣ).val * pinchedIntoField k i c =
      pinchedIntoField k i n
    rw [Units.val_one, div_one, eqnUnit_val, ← normalizedChartIntoField_extends k _ _ c,
      ← normalizedChartIntoField_extends k _ _ n, ← map_mul] <;>
      try exact affineField_injective (pinchedInclusion k i)
    exact congrArg (normIntoField k i) (mul_comm _ _)

theorem overlap_point_not_mem (i : Bool) (w : PrimeSpectrum (pinchedOverlap k))
    (a : pinchedChart k) :
    pinchedToOverlap k i a ∉ w.asIdeal ↔
      a ∉ (show PrimeSpectrum (pinchedChart k) from pinchMap k i w).asIdeal := by
  rw [pinchMap_eq]
  rfl

theorem overlap_eqn_eqn (i j : Bool) (w : PrimeSpectrum (pinchedOverlap k))
    (hi : pinchedToOverlap k i (equationProduct k) ∉ w.asIdeal)
    (hj : pinchedToOverlap k j (equationProduct k) ∉ w.asIdeal) :
    stalkClass (pinchedScheme k) (overlapInclusion k w) (eqnUnit k i) =
      stalkClass (pinchedScheme k) (overlapInclusion k w) (eqnUnit k j) := by
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  refine affine_stalkClass_div_eq (overlapInclusion k) w _ _ (comparisonNumerator k i j)
    (pinchedToOverlap k j (equationProduct k)) (comparisonNumerator k j i)
    (pinchedToOverlap k i (equationProduct k)) hj hi
    ((comparisonNumerator_mul k i j).trans (mul_comm _ _)) ?_
  change (eqnUnit k i).val / (eqnUnit k j).val *
    pinchedOverlapIntoField k (pinchedToOverlap k j (equationProduct k)) =
    pinchedOverlapIntoField k (comparisonNumerator k i j)
  rw [← normOverlapIntoField_extends, ← normOverlapIntoField_extends, ← chartToOverlap_pinched, equationProduct_eq]
  change (eqnUnit k i).val / (eqnUnit k j).val *
    normOverlapIntoField k (chartToOverlap k j (chartEquation k * reciprocalNumerator k)) =
      normOverlapIntoField k (chartToOverlap k i (chartEquation k) * chartToOverlap k j (reciprocalNumerator k))
  simp only [map_mul, normOverlapIntoField_chartToOverlap, ← eqnUnit_val]
  rw [← mul_assoc, div_mul_cancel₀ _ (eqnUnit k j).ne_zero]

theorem overlap_eqn_one (i j : Bool) (w : PrimeSpectrum (pinchedOverlap k))
    (hi : pinchedToOverlap k i (equationProduct k) ∉ w.asIdeal)
    (hj : pinchedToOverlap k j (conductorElement k) ∉ w.asIdeal) :
    stalkClass (pinchedScheme k) (overlapInclusion k w) (eqnUnit k i) =
      stalkClass (pinchedScheme k) (overlapInclusion k w) 1 := by
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  let c := pinchedToOverlap k j (conductorElement k)
  let h := pinchedToOverlap k i (equationProduct k)
  refine affine_stalkClass_div_eq (overlapInclusion k) w _ _ (mixedNumerator k j i (chartEquation k))
    c (mixedNumerator k j i (reciprocalNumerator k)) (c * h) hj
    (fun he => (w.isPrime.mem_or_mem he).elim hj hi) ?_ ?_
  · rw [mixedNumerator_mul]
    change c ^ 2 * h = c * (c * h)
    rw [pow_two, mul_assoc]
  · change (eqnUnit k i).val / (1 : (PinchedField k)ˣ).val * pinchedOverlapIntoField k c =
      pinchedOverlapIntoField k (mixedNumerator k j i (chartEquation k))
    rw [Units.val_one, div_one, ← normOverlapIntoField_extends, ← normOverlapIntoField_extends]
    change (eqnUnit k i).val * normOverlapIntoField k c.val =
      normOverlapIntoField k (chartToOverlap k j (conductorElement k).val *
        chartToOverlap k i (chartEquation k))
    rw [map_mul, chartToOverlap_pinched, normOverlapIntoField_chartToOverlap, ← eqnUnit_val]
    exact mul_comm _ _

theorem patchOpen_compat (a b : Bool × Bool) (x : pinchedScheme k)
    (ha : x ∈ patchOpen k a) (hb : x ∈ patchOpen k b) :
    stalkClass (pinchedScheme k) x (patchEquation k a) =
      stalkClass (pinchedScheme k) x (patchEquation k b) := by
  obtain ⟨i, e⟩ := a
  obtain ⟨j, f⟩ := b
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, hqp⟩ := hb
  have hp' : patchElement k e ∉ (show PrimeSpectrum (pinchedChart k) from p).asIdeal := hp
  have hq' : patchElement k f ∉ (show PrimeSpectrum (pinchedChart k) from q).asIdeal := hq
  by_cases hij : i = j
  · subst j
    have hpq : q = p := (pinchedInclusion k i).isOpenEmbedding.injective hqp
    subst q
    cases e <;> cases f
    · rfl
    · exact (normIntoField_chart_mixed k i p hp' hq').symm
    · exact normIntoField_chart_mixed k i p hq' hp'
    · rfl
  · obtain ⟨w, hw₁, hw₂⟩ := chartInclusion_cross (pinchMap k) hij p q hqp.symm
    have hw : overlapInclusion k w = pinchedInclusion k i p := by
      rw [overlapInclusion_eq k i, Scheme.Hom.comp_apply, hw₁]
    have hi : pinchedToOverlap k i (patchElement k e) ∉
        (show PrimeSpectrum (pinchedOverlap k) from w).asIdeal :=
      (overlap_point_not_mem k i w _).mpr (hw₁ ▸ hp')
    have hj : pinchedToOverlap k j (patchElement k f) ∉
        (show PrimeSpectrum (pinchedOverlap k) from w).asIdeal :=
      (overlap_point_not_mem k j w _).mpr (hw₂ ▸ hq')
    change stalkClass (pinchedScheme k) (pinchedInclusion k i p) (patchEquation k (i, e)) =
      stalkClass (pinchedScheme k) (pinchedInclusion k i p) (patchEquation k (j, f))
    rw [← hw]
    cases e <;> cases f
    · rfl
    · exact (overlap_eqn_one k j i w hj hi).symm
    · exact overlap_eqn_one k i j w hi hj
    · exact overlap_eqn_eqn k i j w hi hj

noncomputable def exceptionalCartier : CartierDivisor (pinchedScheme k) :=
  patchCartier (patchOpen k) (patchEquation k) (patchOpen_covers k) (patchOpen_compat k)

theorem exceptionalCartier_patch (i : Bool) (e : Bool) (p : PrimeSpectrum (pinchedChart k))
    (hp : patchElement k e ∉ p.asIdeal) :
    (exceptionalCartier k).val (pinchedInclusion k i p) =
      stalkClass (pinchedScheme k) (pinchedInclusion k i p) (patchEquation k (i, e)) :=
  patchCartier_apply _ _ _ _ (i, e) _ ⟨p, hp, rfl⟩

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454




theorem mem_range_of_local_denominators {A K : Type*} [CommRing A] [Field K]
    (F : A →+* K) (z : K)
    (h : ∀ p : PrimeSpectrum A, ∃ r s : A, s ∉ p.asIdeal ∧ z * F s = F r) :
    z ∈ Set.range F := by
  let I : Ideal A :=
    { carrier := {s | ∃ r, z * F s = F r}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro s t ⟨r, hr⟩ ⟨q, hq⟩
        exact ⟨r + q, by rw [map_add, mul_add, hr, hq, map_add]⟩
      smul_mem' := by
        rintro a s ⟨r, hr⟩
        exact ⟨a * r, by
          change z * F (a * s) = F (a * r)
          rw [map_mul, map_mul, ← mul_left_comm, hr]⟩ }
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hn
    obtain ⟨r, s, hs, hsr⟩ := h ⟨M, hM.isPrime⟩
    exact hs (hIM (show s ∈ I from ⟨r, hsr⟩))
  obtain ⟨r, hr⟩ := (show 1 ∈ I by rw [hI]; exact Submodule.mem_top)
  exact ⟨r, by simpa using hr.symm⟩

theorem affine_stalkClass_denominator {R : CommRingCat.{u}} [Nontrivial R]
    {X : Scheme.{u}} [IsIntegral X] (f : Spec R ⟶ X) [IsOpenImmersion f]
    (p : PrimeSpectrum R) (u v : X.functionFieldˣ)
    (h : stalkClass X (f p) u = stalkClass X (f p) v) :
    ∃ r s : R, s ∉ p.asIdeal ∧ u.val * affineField f s = v.val * affineField f r := by
  obtain ⟨w, _, hw⟩ := QuotientGroup.eq_iff_div_mem.mp h
  have hw' : algebraMap (X.presheaf.stalk (f p)) X.functionField w.val = u.val / v.val := by
    have hh := congrArg Units.val hw
    rw [Units.val_div_eq_div_val] at hh
    exact hh
  let z : Localization.AtPrime p.asIdeal := (affineStalk f p).hom w.val
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.asIdeal.primeCompl z
  have hh := congrArg (affineLocalField f p) hrs
  rw [map_mul, affineLocalField_algebraMap, affineLocalField_algebraMap] at hh
  have hz : affineLocalField f p z = u.val / v.val := by
    change algebraMap _ _ ((affineStalk f p).inv ((affineStalk f p).hom w.val)) = _
    rw [Iso.hom_inv_id_apply, hw']
  rw [hz] at hh
  refine ⟨r, s.val, s.property, ?_⟩
  have hh' := congrArg (v.val * ·) hh
  rw [← mul_assoc, mul_div_cancel₀ _ v.ne_zero] at hh'
  exact hh'

variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

noncomputable def pinchPoint : PrimeSpectrum (pinchedChart k) :=
  ⟨RingHom.ker (((Polynomial.evalRingHom (0 : k)).comp (branchZero k).toRingHom).comp
    (pinchedChart k).val.toRingHom), RingHom.ker_isPrime _⟩

theorem equationProduct_not_mem_pinchPoint : equationProduct k ∉ (pinchPoint k).asIdeal := by
  intro h
  change Polynomial.eval 0 (branchZero k (equationProduct k).val) = 0 at h
  simp [equationProduct_eq] at h

theorem chartEquation_not_regular :
    (eqnUnit k false).val ∉ Set.range
      (algebraMap ((pinchedScheme k).presheaf.stalk (pinchedInclusion k false (pinchPoint k)))
        (PinchedField k)) := by
  apply affine_not_in_local (pinchedInclusion k false) (pinchPoint k)
  intro r s hs hh
  have hh' : normIntoField k false (chartEquation k) * normIntoField k false s.val =
      normIntoField k false r.val := by
    rw [normalizedChartIntoField_extends, normalizedChartIntoField_extends]
    exact hh
  rw [← map_mul] at hh'
  exact equation_not_regular_at_pinch k r s hs
    ((normalizedChartIntoField_injective k _ (affineField_injective (pinchedInclusion k false))) hh').symm

theorem normOverlapIntoField_injective : Function.Injective (normOverlapIntoField k) := by
  letI : Nontrivial (ChartAway k) := (chartAway_injective k).nontrivial
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (chartBase k)) z
  change z * algebraMap (Chart k) (ChartAway k) s.val = algebraMap (Chart k) (ChartAway k) a at hs
  have h := congrArg (normOverlapIntoField k) hs
  rw [map_mul, hz, zero_mul, normOverlapIntoField_localization] at h
  have ha := normalizedChartIntoField_injective k _ (affineField_injective (pinchedInclusion k false))
    (h.symm.trans (map_zero _).symm)
  rw [ha, map_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_right (IsLocalization.map_units (ChartAway k) s).ne_zero

theorem principal_exceptional_normalized (u : (PinchedField k)ˣ)
    (hu : ∀ x : pinchedScheme k, (exceptionalCartier k).val x = stalkClass (pinchedScheme k) x u)
    (i : Bool) : u.val ∈ Set.range (normIntoField k i) := by
  apply mem_range_of_local_denominators
  intro q
  let p := q.comap (pinchedChart k).val.toRingHom
  have he : ∃ e : Bool, patchElement k e ∉ p.asIdeal := by
    by_contra! h'
    have hI : Ideal.span ({conductorElement k, equationProduct k} : Set (pinchedChart k)) ≤ p.asIdeal :=
      Ideal.span_le.mpr (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨h' false, h' true⟩)
    exact p.isPrime.ne_top (top_le_iff.mp ((conductor_cover k) ▸ hI))
  obtain ⟨e, he⟩ := he
  let v := patchEquation k (i, e)
  have hc : stalkClass (pinchedScheme k) (pinchedInclusion k i p) u =
      stalkClass (pinchedScheme k) (pinchedInclusion k i p) v :=
    (hu _).symm.trans (exceptionalCartier_patch k i e p he)
  obtain ⟨r, s, hs, hrs⟩ := affine_stalkClass_denominator (pinchedInclusion k i) p u v hc
  obtain ⟨a, ha⟩ : ∃ a : Chart k, normIntoField k i a = v.val := by
    cases e
    · exact ⟨1, map_one _⟩
    · exact ⟨chartEquation k, (eqnUnit_val k i).symm⟩
  refine ⟨a * r.val, s.val, hs, ?_⟩
  rw [map_mul, ha, normalizedChartIntoField_extends, normalizedChartIntoField_extends]
  exact hrs

end Cartier430454

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k


theorem exceptional_not_principal :
    ¬ ∃ u : (PinchedField k)ˣ, ∀ x : pinchedScheme k,
      (exceptionalCartier k).val x = stalkClass (pinchedScheme k) x u := by
  rintro ⟨u, hu⟩
  obtain ⟨a, ha⟩ := principal_exceptional_normalized k u hu false
  obtain ⟨b, hb⟩ := principal_exceptional_normalized k u hu true
  have he : chartToOverlap k false a = chartToOverlap k true b := by
    apply normOverlapIntoField_injective k
    rw [normOverlapIntoField_chartToOverlap, normOverlapIntoField_chartToOverlap, ha, hb]
  obtain ⟨c, hc, _⟩ := commonChartSections k a b he
  let r : pinchedChart k := algebraMap k (pinchedChart k) c
  have hscalar : pinchedIntoField k false r = u.val := by
    rw [← normalizedChartIntoField_extends k _ (affineField_injective (pinchedInclusion k false)) r]
    change normIntoField k false (MvPolynomial.C c) = u.val
    rwa [hc] at ha
  let p := pinchPoint k
  let f := pinchedInclusion k false
  let x := f p
  let alg := algebraMap ((pinchedScheme k).presheaf.stalk x) (PinchedField k)
  have heq : stalkClass (pinchedScheme k) x (eqnUnit k false) = stalkClass (pinchedScheme k) x u :=
    (exceptionalCartier_patch k false true p (equationProduct_not_mem_pinchPoint k)).symm.trans (hu x)
  obtain ⟨w, _, hw⟩ := QuotientGroup.eq_iff_div_mem.mp heq
  have hw' : alg w.val = (eqnUnit k false).val / u.val := by
    have hh := congrArg Units.val hw
    rw [Units.val_div_eq_div_val] at hh
    exact hh
  have hx : x ∈ f ''ᵁ ⊤ := ⟨p, trivial, rfl⟩
  let z := (pinchedScheme k).presheaf.germ (f ''ᵁ ⊤) x hx ((affineSections f).hom r)
  have hz : alg z = u.val :=
    (Scheme.algebraMap_germ_eq_germToFunctionField (pinchedScheme k) hx _).trans hscalar
  apply chartEquation_not_regular k
  use w.val * z
  change alg (w.val * z) = _
  rw [map_mul, hw', hz, div_mul_cancel₀ _ u.ne_zero]

theorem exact_of_effective_trivial
    (h : ∀ E : CartierDivisor (pinchedScheme k),
      IsEffective (pinchedScheme k) E → ∀ x, E.val x = 1) :
    ∃ X : Scheme.{u}, AlgebraicGeometry.IsNoetherian X ∧
      ∃ _ : IsIntegral X, ∃ D : CartierDivisor X,
        ¬ (∃ E F : CartierDivisor X,
          IsEffective X E ∧ IsEffective X F ∧ IsLinearlyEquivalentToDifference X D E F) := by
  refine ⟨pinchedScheme k, pinchedScheme_noetherian k, pinchedScheme_integral k, exceptionalCartier k, ?_⟩
  rintro ⟨E, F, hE, hF, f, hf⟩
  apply exceptional_not_principal k
  use f
  intro x
  have hx := hf x
  rw [h E hE x, h F hF x, div_one] at hx
  exact hx.trans (mul_one (stalkClass (pinchedScheme k) x f))

end Cartier430454

open UniqueFactorizationMonoid

namespace Cartier430454

theorem exists_prime_factor_in_prime_ideal {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [NormalizationMonoid A]
    (p : PrimeSpectrum A) {d : A} (hd : d ≠ 0) (hdp : d ∈ p.asIdeal) :
    ∃ r : A, Prime r ∧ r ∈ p.asIdeal ∧ r ∣ d := by
  obtain ⟨u, hu⟩ := prod_normalizedFactors hd
  have hp : (normalizedFactors d).prod ∈ p.asIdeal := by
    have hm := p.asIdeal.mul_mem_right (↑(u⁻¹) : A) hdp
    rw [← hu, mul_assoc, Units.mul_inv, mul_one] at hm
    exact hm
  obtain ⟨r, hr, hrp⟩ := (p.isPrime.multiset_prod_mem_iff_exists_mem _).mp hp
  exact ⟨r, prime_of_normalized_factor _ hr, hrp, dvd_of_mem_normalizedFactors hr⟩

/-- A local generator selected from a finite family agrees with its gcd up to a local unit. -/
theorem gcd_agrees_at_prime {A I : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [NormalizedGCDMonoid A]
    (p : PrimeSpectrum A) (S : Finset I) (b : I → A) {j : I} (hj : j ∈ S) (h0 : b j ≠ 0)
    (hdiv : ∀ i ∈ S, ∃ s : A, s ∉ p.asIdeal ∧ b j ∣ b i * s) :
    ∃ d : A, d ∉ p.asIdeal ∧ b j = S.gcd b * d := by
  let g := S.gcd b
  obtain ⟨d, hd⟩ := S.gcd_dvd (f := b) hj
  have hg : g ≠ 0 := by
    intro hz
    exact h0 (by rw [hd, show S.gcd b = 0 from hz, zero_mul])
  have hd0 : d ≠ 0 := by
    intro hz
    exact h0 (by rw [hd, hz, mul_zero])
  refine ⟨d, ?_, hd⟩
  intro hdp
  obtain ⟨r, hr, hrp, hrd⟩ := exists_prime_factor_in_prime_ideal p hd0 hdp
  have hrg : g * r ∣ g := S.dvd_gcd (f := b) (by
    intro i hi
    obtain ⟨c, hc⟩ := S.gcd_dvd (f := b) hi
    obtain ⟨s, hs, hsi⟩ := hdiv i hi
    have hdc : d ∣ c * s := by
      obtain ⟨v, hv⟩ := hsi
      rw [hd, hc, mul_assoc, mul_assoc] at hv
      exact ⟨v, mul_left_cancel₀ hg hv⟩
    have hrcs := hrd.trans hdc
    have hrs : ¬r ∣ s := by
      rintro ⟨v, rfl⟩
      exact hs (p.asIdeal.mul_mem_right v hrp)
    obtain ⟨w, hw⟩ := (hr.dvd_mul.mp hrcs).resolve_right hrs
    exact ⟨w, by rw [hc, hw, mul_assoc]⟩)
  obtain ⟨w, hw⟩ := hrg
  have hw' : g * 1 = g * (r * w) := calc
    g * 1 = g := mul_one _
    _ = (g * r) * w := hw
    _ = g * (r * w) := mul_assoc _ _ _
  exact hr.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hg hw').symm)

end Cartier430454

open UniqueFactorizationMonoid

namespace Cartier430454

theorem dvd_mul_pow_of_dvd_on_basic {A : Type*} [CommRing A] (a b s : A)
    (h : ∀ p : PrimeSpectrum A, s ∉ p.asIdeal →
      ∃ d : A, d ∉ p.asIdeal ∧ b ∣ a * d) :
    ∃ n : ℕ, b ∣ a * s ^ n := by
  let J : Ideal A := (Ideal.span {b}).colon {a}
  have he (d : A) : d ∈ J ↔ b ∣ a * d := by
    rw [show J = (Ideal.span {b}).colon {a} from rfl, Submodule.mem_colon_singleton, smul_eq_mul,
      mul_comm d a, Ideal.mem_span_singleton]
  have hr : s ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    by_contra hs
    obtain ⟨d, hd, hab⟩ := h ⟨p, hp.2⟩ hs
    exact hd (hp.1 ((he d).mpr hab))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨n, (he _).mp hn⟩

/-- Compatible principal ideals on a finite basic-open cover of an affine UFD
have a single generator. The equalities use denominators that avoid the prime. -/
theorem affine_factor_patches {A I : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [NormalizedGCDMonoid A] [Fintype I]
    (a s : I → A) (ha : ∀ i, a i ≠ 0)
    (hc : ∀ p : PrimeSpectrum A, ∃ i, s i ∉ p.asIdeal)
    (h : ∀ i j (p : PrimeSpectrum A), s i ∉ p.asIdeal → s j ∉ p.asIdeal →
      ∃ d : A, d ∉ p.asIdeal ∧ a j ∣ a i * d) :
    ∃ g : A, g ≠ 0 ∧ ∀ j (p : PrimeSpectrum A), s j ∉ p.asIdeal →
      ∃ n d : A, n ∉ p.asIdeal ∧ d ∉ p.asIdeal ∧ g * d = a j * n := by
  classical
  have hn (ij : I × I) : ∃ n : ℕ, a ij.2 ∣ a ij.1 * (s ij.1 * s ij.2) ^ n := by
    apply dvd_mul_pow_of_dvd_on_basic
    intro p hp
    apply h ij.1 ij.2 p
    · exact fun hz => hp (p.asIdeal.mul_mem_right _ hz)
    · exact fun hz => hp (p.asIdeal.mul_mem_left _ hz)
  let N := Finset.univ.sup (fun ij : I × I => (hn ij).choose)
  have hN (i j : I) : a j ∣ a i * (s i * s j) ^ N :=
    (hn (i, j)).choose_spec.trans (mul_dvd_mul_left _
      (pow_dvd_pow _ (Finset.le_sup (f := fun ij => (hn ij).choose) (Finset.mem_univ (i,j)))))
  let b : I → A := fun i => a i * s i ^ N
  let g := Finset.univ.gcd b
  have hnz (i : I) (p : PrimeSpectrum A) (hs : s i ∉ p.asIdeal) : b i ≠ 0 := by
    exact mul_ne_zero (ha _) (pow_ne_zero _ (fun hz => hs (hz ▸ p.asIdeal.zero_mem)))
  have hg : g ≠ 0 := by
    let p : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨i, hi⟩ := hc p
    obtain ⟨d, hd⟩ := Finset.gcd_dvd (f := b) (Finset.mem_univ i)
    intro hz
    exact hnz i p hi (by rw [hd, show Finset.univ.gcd b = 0 from hz, zero_mul])
  refine ⟨g, hg, ?_⟩
  intro j p hj
  have hsp : s j ^ N ∉ p.asIdeal := fun hz => hj (p.isPrime.mem_of_pow_mem _ hz)
  have hlocal (i : I) (_ : i ∈ Finset.univ) : ∃ q : A, q ∉ p.asIdeal ∧ b j ∣ b i * q := by
    refine ⟨s j ^ N * s j ^ N, fun hz => (p.isPrime.mem_or_mem hz).elim hsp hsp, ?_⟩
    obtain ⟨r, hr⟩ := hN i j
    use r
    calc
      b i * (s j ^ N * s j ^ N) = (a i * (s i * s j) ^ N) * s j ^ N := by
        dsimp [b]
        rw [mul_pow]
        ring
      _ = b j * r := by
        rw [hr]
        dsimp [b]
        ac_rfl
  obtain ⟨d, hd, hgd⟩ := gcd_agrees_at_prime p Finset.univ b (Finset.mem_univ j) (hnz j p hj) hlocal
  exact ⟨s j ^ N, d, hsp, hd, hgd.symm⟩

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454 TopologicalSpace

namespace Cartier430454



section AffineEffective


variable {R : CommRingCat.{u}} [Nontrivial R] {X : Scheme.{u}} [IsIntegral X]
variable (f : Spec R ⟶ X) [IsOpenImmersion f]

noncomputable def regularUnit (a : R) (ha : a ≠ 0) : X.functionFieldˣ :=
  Units.mk0 (affineField f a) (fun hz => ha (affineField_injective f (hz.trans (map_zero _).symm)))

theorem affine_regular_denominator (p : PrimeSpectrum R) (v : X.functionField)
    (hv : v ∈ Set.range (algebraMap (X.presheaf.stalk (f p)) X.functionField)) :
    ∃ r s : R, s ∉ p.asIdeal ∧ v * affineField f s = affineField f r := by
  obtain ⟨z, rfl⟩ := hv
  let z' : Localization.AtPrime p.asIdeal := (affineStalk f p).hom z
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.asIdeal.primeCompl z'
  have hh := congrArg (affineLocalField f p) hrs
  rw [map_mul, affineLocalField_algebraMap, affineLocalField_algebraMap] at hh
  have hz : affineLocalField f p z' = algebraMap (X.presheaf.stalk (f p)) X.functionField z := by
    change algebraMap _ _ ((affineStalk f p).inv ((affineStalk f p).hom z)) = _
    rw [Iso.hom_inv_id_apply]
  rw [hz] at hh
  exact ⟨r, s.val, s.property, hh⟩

theorem basic_effective_equation (E : CartierDivisor X) (hE : IsEffective X E)
    (p : PrimeSpectrum R) : ∃ (s a : R) (ha : a ≠ 0), s ∉ p.asIdeal ∧
      ∀ q : PrimeSpectrum R, s ∉ q.asIdeal →
        E.val (f q) = stalkClass X (f q) (regularUnit f a ha) := by
  obtain ⟨U, hp, w, hw⟩ := E.property (f p)
  obtain ⟨v, hv, hreg⟩ := hE (f p)
  obtain ⟨n, d, hd, hwd⟩ := affine_stalkClass_denominator f p w v ((hw _ hp).symm.trans hv)
  obtain ⟨b, c, hc, hvc⟩ := affine_regular_denominator f p v.val hreg
  let a := b * n
  have H : w.val * affineField f (d * c) = affineField f a := by
    rw [map_mul, ← mul_assoc, hwd, mul_right_comm, hvc, map_mul]
  have hdc : d * c ∉ p.asIdeal := fun hz => (p.isPrime.mem_or_mem hz).elim hd hc
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at H
    have he := (mul_eq_zero.mp H).resolve_left w.ne_zero
    have he' : d*c = 0 := affineField_injective f (he.trans (map_zero _).symm)
    exact hdc (he' ▸ p.asIdeal.zero_mem)
  have hOpen : IsOpen (f ⁻¹' (U : Set X)) := U.isOpen.preimage f.continuous
  let V : Opens (PrimeSpectrum R) := ⟨f ⁻¹' (U : Set X), hOpen⟩
  obtain ⟨_, ⟨s, rfl⟩, hs, hsu⟩ := (Opens.isBasis_iff_nbhd.mp
    PrimeSpectrum.isBasis_basic_opens) (show p ∈ V from hp)
  refine ⟨s * (d*c), a, ha, fun hz => (p.isPrime.mem_or_mem hz).elim hs hdc, ?_⟩
  intro q hq
  have hs' : s ∉ q.asIdeal := fun hz => hq (q.asIdeal.mul_mem_right _ hz)
  have hdc' : d*c ∉ q.asIdeal := fun hz => hq (q.asIdeal.mul_mem_left _ hz)
  rw [hw _ (hsu hs')]
  apply affine_stalkClass_div_eq f q w (regularUnit f a ha) 1 (d*c) (d*c) 1 hdc'
    (Ideal.IsPrime.one_notMem q.isPrime) (by simp)
  rw [map_one, div_mul_eq_mul_div, H]
  exact div_self (regularUnit f a ha).ne_zero

structure EffectivePatches (E : CartierDivisor X) where
  I : Type u
  finite : Fintype I
  s : I → R
  a : I → R
  nz : ∀ j, a j ≠ 0
  covers : ∀ p : PrimeSpectrum R, ∃ j, s j ∉ p.asIdeal
  equations : ∀ j (p : PrimeSpectrum R), s j ∉ p.asIdeal →
    E.val (f p) = stalkClass X (f p) (regularUnit f (a j) (nz j))

noncomputable def finiteEffectivePatches (E : CartierDivisor X) (hE : IsEffective X E) :
    EffectivePatches f E := by
  classical
  choose s a ha hp he using basic_effective_equation f E hE
  let U (p : PrimeSpectrum R) := PrimeSpectrum.basicOpen (s p)
  let hCover := isCompact_univ.elim_finite_subcover (fun p => (U p : Set _))
    (fun p => (U p).isOpen) (fun p _ =>
      show p ∈ ⋃ i, (U i : Set (PrimeSpectrum R)) from Set.mem_iUnion.mpr ⟨p, hp p⟩)
  let T := hCover.choose
  have hT := hCover.choose_spec
  refine ⟨{p // p ∈ T}, inferInstance, fun j => s j, fun j => a j,
    fun j => ha j, ?_, fun j => he j⟩
  intro p
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ p))
  obtain ⟨hqT, hqU⟩ := Set.mem_iUnion.mp hq
  exact ⟨⟨q,hqT⟩, hqU⟩

variable {f} in
theorem EffectivePatches.local_dvd {E : CartierDivisor X} (P : EffectivePatches f E)
    (i j : P.I) (p : PrimeSpectrum R) (hi : P.s i ∉ p.asIdeal) (hj : P.s j ∉ p.asIdeal) :
    ∃ d : R, d ∉ p.asIdeal ∧ P.a j ∣ P.a i * d := by
  obtain ⟨n,d,hd,hn⟩ := affine_stalkClass_denominator f p
    (regularUnit f (P.a i) (P.nz i)) (regularUnit f (P.a j) (P.nz j))
    ((P.equations i p hi).symm.trans (P.equations j p hj))
  change affineField f (P.a i) * affineField f d = affineField f (P.a j) * affineField f n at hn
  exact ⟨d,hd,n,affineField_injective f (by simpa only [map_mul] using hn)⟩

end AffineEffective

variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

abbrev PinchedPatches (i : Bool) (E : CartierDivisor (pinchedScheme k)) :=
  EffectivePatches (pinchedInclusion k i) E

noncomputable abbrev chartSubtype : pinchedChart k →+* Chart k := (pinchedChart k).val.toRingHom

theorem normalized_effective_generator {i : Bool} {E : CartierDivisor (pinchedScheme k)}
    (P : PinchedPatches k i E) : ∃ g : Chart k, g ≠ 0 ∧
      ∀ j (p : PrimeSpectrum (Chart k)), (P.s j).val ∉ p.asIdeal →
        ∃ n d : Chart k, n ∉ p.asIdeal ∧ d ∉ p.asIdeal ∧ g * d = (P.a j).val * n := by
  letI := P.finite
  letI : StrongNormalizationMonoid (Chart k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (Chart k)
  apply affine_factor_patches (fun j => (P.a j).val) (fun j => (P.s j).val)
    (fun j hz => P.nz j (Subtype.ext hz))
  · intro p
    exact P.covers (PrimeSpectrum.comap (chartSubtype k) p)
  · intro a b p ha hb
    obtain ⟨d,hd,n,hn⟩ := P.local_dvd a b (PrimeSpectrum.comap (chartSubtype k) p) ha hb
    exact ⟨d.val, hd, n.val, congrArg (chartSubtype k) hn⟩

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454

namespace Cartier430454

theorem ringMap_ne_zero {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {a : A} (ha : a ≠ 0) : f a ≠ 0 :=
  fun h => ha (hf (h.trans (map_zero f).symm))

structure BasicRatio {A : Type*} [CommRing A] (g a s : A) where
  exponent : ℕ
  numerator : A
  equation : g * s ^ exponent = a * numerator
  reverseExponent : ℕ
  reverseNumerator : A
  reverseEquation : a * s ^ reverseExponent = g * reverseNumerator

theorem BasicRatio.product_eq {A : Type*} [CommRing A] [IsDomain A] {g a s : A}
    (B : BasicRatio g a s) (hg : g ≠ 0) :
    B.numerator * B.reverseNumerator = s ^ (B.exponent + B.reverseExponent) := by
  apply mul_left_cancel₀ hg
  calc
    g * (B.numerator * B.reverseNumerator) = (g * B.reverseNumerator) * B.numerator := by ac_rfl
    _ = (a * s ^ B.reverseExponent) * B.numerator := by rw [B.reverseEquation]
    _ = (a * B.numerator) * s ^ B.reverseExponent := by ac_rfl
    _ = g * s ^ (B.exponent + B.reverseExponent) := by rw [← B.equation, pow_add, mul_assoc]

theorem BasicRatio.numerator_notMem {A : Type*} [CommRing A] [IsDomain A] {g a s : A}
    (B : BasicRatio g a s) (hg : g ≠ 0) {D : Type*} [CommRing D]
    (f : A →+* D) (p : PrimeSpectrum D) (hs : f s ∉ p.asIdeal) : f B.numerator ∉ p.asIdeal := by
  intro hn
  have hm := p.asIdeal.mul_mem_right (f B.reverseNumerator) hn
  rw [← map_mul, B.product_eq hg, map_pow] at hm
  exact hs (p.isPrime.mem_of_pow_mem _ hm)

noncomputable def basicRatioFromLocal {A : Type*} [CommRing A] [IsDomain A] (g a s : A)
    (h : ∀ p : PrimeSpectrum A, s ∉ p.asIdeal →
      ∃ n d : A, n ∉ p.asIdeal ∧ d ∉ p.asIdeal ∧ g * d = a * n) : BasicRatio g a s := by
  let H := dvd_mul_pow_of_dvd_on_basic g a s (fun p hp => by
    obtain ⟨n,d,hn,hd,he⟩ := h p hp
    exact ⟨d,hd,n,he⟩)
  let H' := dvd_mul_pow_of_dvd_on_basic a g s (fun p hp => by
    obtain ⟨n,d,hn,hd,he⟩ := h p hp
    exact ⟨n,hn,d,he.symm⟩)
  exact ⟨H.choose, H.choose_spec.choose, H.choose_spec.choose_spec,
    H'.choose, H'.choose_spec.choose, H'.choose_spec.choose_spec⟩

theorem multiply_ratio_equations {A : Type*} [CommRing A] [IsDomain A]
    {g₀ g₁ a₀ a₁ d₀ d₁ r₀ r₁ h j : A} (ha₁ : a₁ ≠ 0)
    (E₀ : g₀ * d₀ = a₀ * r₀) (E₁ : g₁ * d₁ = a₁ * r₁) (E : a₀ * h = a₁ * j) :
    g₀ * (r₁ * d₀ * h) = g₁ * (r₀ * d₁ * j) := by
  apply mul_left_cancel₀ ha₁
  calc
    a₁ * (g₀ * (r₁ * d₀ * h)) = (g₀ * d₀) * h * (a₁ * r₁) := by ac_rfl
    _ = (a₀ * r₀) * h * (g₁ * d₁) := by rw [E₀, E₁]
    _ = (a₀ * h) * (r₀ * (g₁ * d₁)) := by ac_rfl
    _ = a₁ * (g₁ * (r₀ * d₁ * j)) := by rw [E]; ac_rfl

theorem equal_branch_ratios {A D : Type*} [CommRing A] [CommRing D] [IsDomain D]
    (e₀ e₁ : A →+* D) {r₀ r₁ d j : A} (h : r₁ * d = r₀ * j)
    (hd : e₀ d = e₁ d) (hj : e₀ j = e₁ j) (hnz : e₀ d ≠ 0) :
    e₀ r₀ * e₁ r₁ = e₀ r₁ * e₁ r₀ := by
  have h₀ : e₀ r₁ * e₀ d = e₀ r₀ * e₀ j := by simpa only [map_mul] using congrArg e₀ h
  have h₁ : e₁ r₁ * e₀ d = e₁ r₀ * e₀ j := by simpa only [map_mul, ← hd, ← hj] using congrArg e₁ h
  apply mul_right_cancel₀ hnz
  calc
    (e₀ r₀ * e₁ r₁) * e₀ d = e₀ r₀ * (e₁ r₁ * e₀ d) := by ac_rfl
    _ = (e₀ r₀ * e₀ j) * e₁ r₀ := by rw [h₁]; ac_rfl
    _ = (e₀ r₁ * e₁ r₀) * e₀ d := by rw [← h₀]; ac_rfl

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

structure NormalizedPatches {i : Bool} {E : CartierDivisor (pinchedScheme k)}
    (P : PinchedPatches k i E) where
  g : Chart k
  nz : g ≠ 0
  ratio : ∀ j, BasicRatio g (P.a j).val (P.s j).val

noncomputable def makeNormalizedPatches {i : Bool} {E : CartierDivisor (pinchedScheme k)}
    (P : PinchedPatches k i E) : NormalizedPatches k P :=
  let H := normalized_effective_generator k P
  ⟨H.choose, H.choose_spec.1, fun j =>
    basicRatioFromLocal H.choose (P.a j).val (P.s j).val (H.choose_spec.2 j)⟩

variable {k} {i : Bool} {E : CartierDivisor (pinchedScheme k)} {P : PinchedPatches k i E}
variable (G : NormalizedPatches k P)

abbrev curveField (k : Type u) [Field k] := FractionRing (Polynomial k)

noncomputable abbrev intoCurveField (k : Type u) [Field k] :=
  algebraMap (Polynomial k) (curveField k)

noncomputable def NormalizedPatches.branchRatio (j : P.I) : curveField k :=
  intoCurveField k (branchZero k (G.ratio j).numerator) /
    intoCurveField k (branchOne k (G.ratio j).numerator)

theorem NormalizedPatches.branch_numerator_notMem (p : PrimeSpectrum (Polynomial k)) (j : P.I)
    (hs : branchZero k (P.s j).val ∉ p.asIdeal) :
    branchZero k (G.ratio j).numerator ∉ p.asIdeal ∧
      branchOne k (G.ratio j).numerator ∉ p.asIdeal :=
  ⟨(G.ratio j).numerator_notMem G.nz (branchZero k).toRingHom p hs,
    (G.ratio j).numerator_notMem G.nz (branchOne k).toRingHom p ((P.s j).property ▸ hs)⟩

theorem NormalizedPatches.branch_numerator_ne_zero (j : P.I)
    (hs : branchZero k (P.s j).val ≠ 0) :
    branchZero k (G.ratio j).numerator ≠ 0 ∧ branchOne k (G.ratio j).numerator ≠ 0 :=
  G.branch_numerator_notMem ⟨⊥, Ideal.isPrime_bot⟩ j hs

theorem NormalizedPatches.branchRatio_eq (j l : P.I)
    (hj : branchZero k (P.s j).val ≠ 0) (hl : branchZero k (P.s l).val ≠ 0) :
    G.branchRatio j = G.branchRatio l := by
  obtain ⟨m, c, hc⟩ := dvd_mul_pow_of_dvd_on_basic (P.a j) (P.a l) (P.s j * P.s l) (by
    intro p hp
    exact P.local_dvd j l p
      (fun h => hp (p.asIdeal.mul_mem_right _ h)) (fun h => hp (p.asIdeal.mul_mem_left _ h)))
  let B := G.ratio j
  let B' := G.ratio l
  let d : pinchedChart k := P.s j ^ B.exponent * (P.s j * P.s l)^m
  let t : pinchedChart k := P.s l ^ B'.exponent * c
  have he : B'.numerator * d.val = B.numerator * t.val := by
    have H := multiply_ratio_equations (fun hz => P.nz l (Subtype.ext hz))
      B.equation B'.equation (congrArg (chartSubtype k) hc)
    have H' := mul_left_cancel₀ G.nz H
    simpa [d, t, map_mul, map_pow, mul_assoc] using H'
  have hd : branchZero k d.val ≠ 0 := by
    change branchZero k (chartSubtype k (P.s j ^ B.exponent * (P.s j * P.s l)^m)) ≠ 0
    simp only [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hj) (pow_ne_zero _ (mul_ne_zero hj hl))
  have h := equal_branch_ratios (branchZero k).toRingHom (branchOne k).toRingHom he
    d.property t.property hd
  have hj' := (G.branch_numerator_ne_zero j hj).2
  have hl' := (G.branch_numerator_ne_zero l hl).2
  unfold NormalizedPatches.branchRatio
  apply (div_eq_div_iff (ringMap_ne_zero (intoCurveField k) (IsFractionRing.injective _ _) hj')
    (ringMap_ne_zero (intoCurveField k) (IsFractionRing.injective _ _) hl')).mpr
  change branchZero k (G.ratio j).numerator * branchOne k (G.ratio l).numerator =
    branchZero k (G.ratio l).numerator * branchOne k (G.ratio j).numerator at h
  have H := congrArg (intoCurveField k) h
  rw [map_mul, map_mul] at H
  exact H

theorem NormalizedPatches.branchRatio_scalar : ∃ c : k, IsUnit c ∧
    ∀ j : P.I, branchZero k (P.s j).val ≠ 0 →
      branchZero k (G.ratio j).numerator = Polynomial.C c * branchOne k (G.ratio j).numerator := by
  let e := (branchZero k).toRingHom.comp (chartSubtype k)
  obtain ⟨j₀, hj₀⟩ := P.covers (PrimeSpectrum.comap e ⟨⊥, Ideal.isPrime_bot⟩)
  change branchZero k (P.s j₀).val ≠ 0 at hj₀
  let ρ := G.branchRatio j₀
  let F := intoCurveField k
  have hFinj : Function.Injective F := IsFractionRing.injective _ _
  have H (p : PrimeSpectrum (Polynomial k)) : ∃ j : P.I, G.branchRatio j = ρ ∧
      branchZero k (G.ratio j).numerator ∉ p.asIdeal ∧
      branchOne k (G.ratio j).numerator ∉ p.asIdeal := by
    obtain ⟨j, hj⟩ := P.covers (PrimeSpectrum.comap e p)
    change branchZero k (P.s j).val ∉ p.asIdeal at hj
    exact ⟨j, G.branchRatio_eq j j₀ (fun hz => hj (hz ▸ p.asIdeal.zero_mem)) hj₀,
      G.branch_numerator_notMem p j hj⟩
  obtain ⟨r, hr⟩ := mem_range_of_local_denominators F ρ (by
    intro p
    obtain ⟨j, hj, h₀, h₁⟩ := H p
    refine ⟨branchZero k (G.ratio j).numerator, branchOne k (G.ratio j).numerator, h₁, ?_⟩
    rw [← hj]
    exact div_mul_cancel₀ _ (ringMap_ne_zero F hFinj (fun hz => h₁ (hz ▸ p.asIdeal.zero_mem))))
  obtain ⟨s, hs⟩ := mem_range_of_local_denominators F ρ⁻¹ (by
    intro p
    obtain ⟨j, hj, h₀, h₁⟩ := H p
    refine ⟨branchOne k (G.ratio j).numerator, branchZero k (G.ratio j).numerator, h₀, ?_⟩
    rw [← hj, NormalizedPatches.branchRatio, inv_div]
    exact div_mul_cancel₀ _ (ringMap_ne_zero F hFinj (fun hz => h₀ (hz ▸ p.asIdeal.zero_mem))))
  have hρ : ρ ≠ 0 := div_ne_zero
    (ringMap_ne_zero F hFinj (G.branch_numerator_ne_zero j₀ hj₀).1)
    (ringMap_ne_zero F hFinj (G.branch_numerator_ne_zero j₀ hj₀).2)
  have hrs : r * s = 1 := hFinj (by rw [map_mul, map_one, hr, hs, mul_inv_cancel₀ hρ])
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hrs)
  refine ⟨c, hc, fun j hj => hFinj ?_⟩
  have hEq := G.branchRatio_eq j j₀ hj hj₀
  change G.branchRatio j = ρ at hEq
  rw [← hr, ← hcr, NormalizedPatches.branchRatio] at hEq
  rw [map_mul, ← hEq]
  change F (branchZero k (G.ratio j).numerator) =
    (F (branchZero k (G.ratio j).numerator) / F (branchOne k (G.ratio j).numerator)) *
      F (branchOne k (G.ratio j).numerator)
  exact (div_mul_cancel₀ _ (ringMap_ne_zero F hFinj (G.branch_numerator_ne_zero j hj).2)).symm

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454

namespace Cartier430454



section AffineUnitFraction

variable {R : CommRingCat.{u}} [Nontrivial R] {X : Scheme.{u}} [IsIntegral X]
variable (f : Spec R ⟶ X) [IsOpenImmersion f]

theorem affine_stalkClass_unit_fraction (p : PrimeSpectrum R) (u v : X.functionFieldˣ)
    (h : stalkClass X (f p) u = stalkClass X (f p) v) :
    ∃ r s : R, r ∉ p.asIdeal ∧ s ∉ p.asIdeal ∧
      u.val * affineField f s = v.val * affineField f r := by
  obtain ⟨w, _, hw⟩ := QuotientGroup.eq_iff_div_mem.mp h
  have hw' : algebraMap (X.presheaf.stalk (f p)) X.functionField w.val = u.val / v.val := by
    have hh := congrArg Units.val hw
    rw [Units.val_div_eq_div_val] at hh
    exact hh
  let L := Localization.AtPrime p.asIdeal
  let z : L := (affineStalk f p).hom w.val
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.asIdeal.primeCompl z
  have hir : IsUnit (algebraMap R L r) := by
    rw [← hrs]
    exact (w.isUnit.map (affineStalk f p).hom.hom).mul
      ((IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal s.val).mpr s.property)
  have hr := (IsLocalization.AtPrime.isUnit_to_map_iff L p.asIdeal r).mp hir
  have hh := congrArg (affineLocalField f p) hrs
  rw [map_mul, affineLocalField_algebraMap, affineLocalField_algebraMap] at hh
  have hz : affineLocalField f p z = u.val / v.val := by
    change algebraMap _ _ ((affineStalk f p).inv ((affineStalk f p).hom w.val)) = _
    rw [Iso.hom_inv_id_apply, hw']
  rw [hz] at hh
  refine ⟨r, s.val, hr, s.property, ?_⟩
  have hh' := congrArg (v.val * ·) hh
  rw [← mul_assoc, mul_div_cancel₀ _ v.ne_zero] at hh'
  exact hh'

end AffineUnitFraction

variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

instance chartAwayIsDomain : IsDomain (ChartAway k) :=
  Localization.Away.isDomain (MvPolynomial.X_ne_zero (0 : Fin 3))

instance curveAwayIsDomain : IsDomain (CurveAway k) :=
  Localization.Away.isDomain Polynomial.X_ne_zero

noncomputable abbrev overlapSubtype : pinchedOverlap k →+* ChartAway k := (pinchedOverlap k).subtype

theorem chartToOverlap_injective (i : Bool) : Function.Injective (chartToOverlap k i) := by
  cases i
  · exact chartAway_injective k
  · exact (flipChart_involutive k).injective.comp (chartAway_injective k)

theorem overlap_point_eq_chart (i : Bool) (p : PrimeSpectrum (pinchedOverlap k)) :
    overlapInclusion k p = pinchedInclusion k i (PrimeSpectrum.comap (pinchedToOverlap k i) p) := by
  let p' : overlapAffine k := p
  change overlapInclusion k p' = _
  rw [overlapInclusion_eq k i, Scheme.Hom.comp_apply, pinchMap_eq]
  rfl

variable {E : CartierDivisor (pinchedScheme k)}
variable (P₀ : PinchedPatches k false E) (P₁ : PinchedPatches k true E)

theorem local_overlap_equation (q : PrimeSpectrum (ChartAway k)) :
    ∃ (j₀ : P₀.I) (j₁ : P₁.I) (d n : pinchedOverlap k),
      chartToOverlap k false (P₀.s j₀).val ∉ q.asIdeal ∧
      chartToOverlap k true (P₁.s j₁).val ∉ q.asIdeal ∧
      d.val ∉ q.asIdeal ∧ n.val ∉ q.asIdeal ∧
      chartToOverlap k false (P₀.a j₀).val * d.val = chartToOverlap k true (P₁.a j₁).val * n.val := by
  letI : Nontrivial (pinchedOverlap k) := (overlapMapInjective (k := k)).nontrivial
  let p := PrimeSpectrum.comap (overlapSubtype k) q
  let p₀ := PrimeSpectrum.comap (pinchedToOverlap k false) p
  let p₁ := PrimeSpectrum.comap (pinchedToOverlap k true) p
  obtain ⟨j₀, hj₀⟩ := P₀.covers p₀
  obtain ⟨j₁, hj₁⟩ := P₁.covers p₁
  let a₀ := regularUnit (pinchedInclusion k false) (P₀.a j₀) (P₀.nz j₀)
  let a₁ := regularUnit (pinchedInclusion k true) (P₁.a j₁) (P₁.nz j₁)
  have h₀ : E.val (overlapInclusion k p) = stalkClass _ (overlapInclusion k p) a₀ := by
    rw [overlap_point_eq_chart k false p]
    exact P₀.equations j₀ p₀ hj₀
  have h₁ : E.val (overlapInclusion k p) = stalkClass _ (overlapInclusion k p) a₁ := by
    rw [overlap_point_eq_chart k true p]
    exact P₁.equations j₁ p₁ hj₁
  obtain ⟨n,d,hn,hd,h⟩ := affine_stalkClass_unit_fraction (overlapInclusion k) p a₀ a₁ (h₀.symm.trans h₁)
  refine ⟨j₀,j₁,d,n,?_,?_,hd,hn,?_⟩
  · rwa [chartToOverlap_pinched]
  · rwa [chartToOverlap_pinched]
  apply normOverlapIntoField_injective k
  rw [map_mul, map_mul, normOverlapIntoField_chartToOverlap, normOverlapIntoField_chartToOverlap,
    normOverlapIntoField_extends, normOverlapIntoField_extends, normalizedChartIntoField_extends,
    normalizedChartIntoField_extends]
  exact h

variable {P₀ P₁}
variable (G₀ : NormalizedPatches k P₀) (G₁ : NormalizedPatches k P₁)

theorem normalized_overlap_ratio_eq (j₀ : P₀.I) (j₁ : P₁.I) (d n : pinchedOverlap k)
    (h : chartToOverlap k false (P₀.a j₀).val * d.val = chartToOverlap k true (P₁.a j₁).val * n.val) :
    chartToOverlap k false G₀.g *
      (chartToOverlap k true (G₁.ratio j₁).numerator *
        chartToOverlap k false (P₀.s j₀).val ^ (G₀.ratio j₀).exponent * d.val) =
    chartToOverlap k true G₁.g *
      (chartToOverlap k false (G₀.ratio j₀).numerator *
        chartToOverlap k true (P₁.s j₁).val ^ (G₁.ratio j₁).exponent * n.val) := by
  apply multiply_ratio_equations
  · exact ringMap_ne_zero (chartToOverlap k true) (chartToOverlap_injective k true) (fun hz => P₁.nz j₁ (Subtype.ext hz))
  · simpa only [map_mul, map_pow] using congrArg (chartToOverlap k false) (G₀.ratio j₀).equation
  · simpa only [map_mul, map_pow] using congrArg (chartToOverlap k true) (G₁.ratio j₁).equation
  · exact h

theorem overlap_ratio_at_prime (q : PrimeSpectrum (ChartAway k)) :
    ∃ n d : ChartAway k, n ∉ q.asIdeal ∧ d ∉ q.asIdeal ∧
      chartToOverlap k false G₀.g * d = chartToOverlap k true G₁.g * n := by
  obtain ⟨j₀,j₁,d,n,hs₀,hs₁,hd,hn,h⟩ := local_overlap_equation k P₀ P₁ q
  have hr₀ := (G₀.ratio j₀).numerator_notMem G₀.nz (chartToOverlap k false) q hs₀
  have hr₁ := (G₁.ratio j₁).numerator_notMem G₁.nz (chartToOverlap k true) q hs₁
  have hm {a b : ChartAway k} (ha : a ∉ q.asIdeal) (hb : b ∉ q.asIdeal) : a*b ∉ q.asIdeal :=
    fun hz => (q.isPrime.mem_or_mem hz).elim ha hb
  have hp {a : ChartAway k} (ha : a ∉ q.asIdeal) (m : ℕ) : a ^ m ∉ q.asIdeal :=
    fun hz => ha (q.isPrime.mem_of_pow_mem _ hz)
  exact ⟨_, _, hm (hm hr₀ (hp hs₁ _)) hn, hm (hm hr₁ (hp hs₀ _)) hd,
    normalized_overlap_ratio_eq k G₀ G₁ j₀ j₁ d n h⟩

theorem normalized_overlap_unit : ∃ θ : ChartAway k, IsUnit θ ∧
    chartToOverlap k false G₀.g = θ * chartToOverlap k true G₁.g := by
  let F := normOverlapIntoField k
  have hF : Function.Injective F := normOverlapIntoField_injective k
  let a := chartToOverlap k false G₀.g
  let b := chartToOverlap k true G₁.g
  have ha := ringMap_ne_zero F hF (ringMap_ne_zero (chartToOverlap k false) (chartToOverlap_injective k false) G₀.nz)
  have hb := ringMap_ne_zero F hF (ringMap_ne_zero (chartToOverlap k true) (chartToOverlap_injective k true) G₁.nz)
  let z := F a / F b
  obtain ⟨θ, hθ⟩ := mem_range_of_local_denominators F z (by
    intro q
    obtain ⟨n,d,hn,hd,he⟩ := overlap_ratio_at_prime k G₀ G₁ q
    refine ⟨n,d,hd,?_⟩
    change (F a / F b) * F d = F n
    rw [div_mul_eq_mul_div, ← map_mul, he, map_mul, mul_div_cancel_left₀ _ hb])
  obtain ⟨η, hη⟩ := mem_range_of_local_denominators F z⁻¹ (by
    intro q
    obtain ⟨n,d,hn,hd,he⟩ := overlap_ratio_at_prime k G₀ G₁ q
    refine ⟨d,n,hn,?_⟩
    change (F a / F b)⁻¹ * F n = F d
    rw [inv_div, div_mul_eq_mul_div, ← map_mul, ← he, map_mul, mul_div_cancel_left₀ _ ha])
  have he : θ * η = 1 := hF (by rw [map_mul, map_one, hθ, hη, mul_inv_cancel₀ (div_ne_zero ha hb)])
  refine ⟨θ, IsUnit.of_mul_eq_one _ he, hF ?_⟩
  rw [map_mul, hθ]
  exact (div_mul_cancel₀ _ hb).symm

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

noncomputable def evalOnOverlap (i : Bool) : Polynomial k →+* CurveAway k :=
  if i then (flipCurve k).comp (algebraMap (Polynomial k) (CurveAway k))
  else algebraMap (Polynomial k) (CurveAway k)

theorem evalOnOverlap_C (i : Bool) (c : k) :
    evalOnOverlap k i (Polynomial.C c) = algebraMap (Polynomial k) (CurveAway k) (Polynomial.C c) := by
  cases i
  · rfl
  · change flipCurve k (algebraMap (Polynomial k) (CurveAway k) (Polynomial.C c)) = _
    rw [flipCurve_polynomial, Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) (CurveAway k) c

theorem branchZero_chartToOverlap (i : Bool) (a : Chart k) :
    branchZeroAway k (chartToOverlap k i a) = evalOnOverlap k i (branchZero k a) := by
  cases i
  · exact evalZeroAway a
  · change branchZeroAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) = _
    rw [show branchZeroAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) =
      flipCurve k (branchZeroAway k (algebraMap (Chart k) (ChartAway k) a)) from
        DFunLike.congr_fun (branchZero_flip k) _, evalZeroAway]
    rfl

theorem branchOne_chartToOverlap (i : Bool) (a : Chart k) :
    branchOneAway k (chartToOverlap k i a) = evalOnOverlap k i (branchOne k a) := by
  cases i
  · exact evalOneAway a
  · change branchOneAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) = _
    rw [show branchOneAway k (flipChart k (algebraMap (Chart k) (ChartAway k) a)) =
      flipCurve k (branchOneAway k (algebraMap (Chart k) (ChartAway k) a)) from
        DFunLike.congr_fun (branchOne_flip k) _, evalOneAway]
    rfl

theorem compare_scaled_branch_values {A : Type*} [CommRing A] [IsDomain A]
    {t₀ t₁ r₀ r₁ u₀ u₁ d n c₀ c₁ : A}
    (h₀ : t₀ * (r₁ * d) = r₀ * n) (h₁ : t₁ * (u₁ * d) = u₀ * n)
    (hr₀ : r₀ = c₀ * u₀) (hr₁ : r₁ = c₁ * u₁) (hnz : u₁ * d ≠ 0) :
    t₀ * c₁ = c₀ * t₁ := by
  apply mul_right_cancel₀ hnz
  calc
    (t₀ * c₁) * (u₁ * d) = t₀ * ((c₁ * u₁) * d) := by ac_rfl
    _ = r₀ * n := by rw [← hr₁, h₀]
    _ = c₀ * (u₀ * n) := by rw [hr₀, mul_assoc]
    _ = (c₀ * t₁) * (u₁ * d) := by rw [← h₁, mul_assoc]

variable {E : CartierDivisor (pinchedScheme k)}
variable {P₀ : PinchedPatches k false E} {P₁ : PinchedPatches k true E}
variable (G₀ : NormalizedPatches k P₀) (G₁ : NormalizedPatches k P₁)

theorem overlap_unit_branch_scalar (θ : ChartAway k)
    (hθ : chartToOverlap k false G₀.g = θ * chartToOverlap k true G₁.g) :
    ∃ c : k, IsUnit c ∧
      branchZeroAway k θ = algebraMap (Polynomial k) (CurveAway k) (Polynomial.C c) * branchOneAway k θ := by
  let e₀ := branchZeroAway k
  let e₁ := branchOneAway k
  let m := algebraMap (Polynomial k) (CurveAway k)
  let q : PrimeSpectrum (ChartAway k) := PrimeSpectrum.comap e₀ ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨j₀,j₁,d,n,hs₀,hs₁,hd,hn,he⟩ := local_overlap_equation k P₀ P₁ q
  have hw₀ : branchZero k (P₀.s j₀).val ≠ 0 := by
    intro hz
    apply hs₀
    change e₀ (chartToOverlap k false (P₀.s j₀).val) = 0
    rw [show e₀ = branchZeroAway k from rfl, branchZero_chartToOverlap, hz, map_zero]
  have hw₁ : branchZero k (P₁.s j₁).val ≠ 0 := by
    intro hz
    apply hs₁
    change e₀ (chartToOverlap k true (P₁.s j₁).val) = 0
    rw [show e₀ = branchZeroAway k from rfl, branchZero_chartToOverlap, hz, map_zero]
  obtain ⟨c₀,hc₀,hc₀'⟩ := G₀.branchRatio_scalar
  obtain ⟨c₁,hc₁,hc₁'⟩ := G₁.branchRatio_scalar
  let r₀ := chartToOverlap k false (G₀.ratio j₀).numerator
  let r₁ := chartToOverlap k true (G₁.ratio j₁).numerator
  have h₀ : e₀ r₀ = m (Polynomial.C c₀) * e₁ r₀ := by
    change branchZeroAway k (chartToOverlap k false (G₀.ratio j₀).numerator) =
      m (Polynomial.C c₀) * branchOneAway k (chartToOverlap k false (G₀.ratio j₀).numerator)
    rw [branchZero_chartToOverlap, branchOne_chartToOverlap, hc₀' j₀ hw₀, map_mul, evalOnOverlap_C]
  have h₁ : e₀ r₁ = m (Polynomial.C c₁) * e₁ r₁ := by
    change branchZeroAway k (chartToOverlap k true (G₁.ratio j₁).numerator) =
      m (Polynomial.C c₁) * branchOneAway k (chartToOverlap k true (G₁.ratio j₁).numerator)
    rw [branchZero_chartToOverlap, branchOne_chartToOverlap, hc₁' j₁ hw₁, map_mul, evalOnOverlap_C]
  have hnr₁ : e₁ r₁ ≠ 0 := by
    have H : e₀ r₁ ≠ 0 := (G₁.ratio j₁).numerator_notMem G₁.nz (chartToOverlap k true) q hs₁
    intro hz
    exact H (by rw [h₁, hz, mul_zero])
  let d' : pinchedOverlap k := pinchedToOverlap k false (P₀.s j₀) ^ (G₀.ratio j₀).exponent * d
  let n' : pinchedOverlap k := pinchedToOverlap k true (P₁.s j₁) ^ (G₁.ratio j₁).exponent * n
  have hnd' : e₀ d'.val ≠ 0 := by
    change e₀ ((pinchedToOverlap k false (P₀.s j₀)).val ^ (G₀.ratio j₀).exponent * d.val) ≠ 0
    rw [map_mul, map_pow, ← chartToOverlap_pinched]
    exact mul_ne_zero (pow_ne_zero _ (show e₀ (chartToOverlap k false (P₀.s j₀).val) ≠ 0 from hs₀))
      (show e₀ d.val ≠ 0 from hd)
  have H := normalized_overlap_ratio_eq k G₀ G₁ j₀ j₁ d n he
  have H' : θ * (r₁ * d'.val) = r₀ * n'.val := by
    have hg : chartToOverlap k true G₁.g ≠ 0 := ringMap_ne_zero (chartToOverlap k true) (chartToOverlap_injective k true) G₁.nz
    apply mul_left_cancel₀ hg
    rw [hθ] at H
    calc
      chartToOverlap k true G₁.g * (θ * (r₁ * d'.val)) =
          (θ * chartToOverlap k true G₁.g) * (r₁ * d'.val) := by ac_rfl
      _ = chartToOverlap k true G₁.g * (r₀ * n'.val) := by
        simpa only [r₀, r₁, d', n', Subring.coe_mul, Subring.coe_pow, ← chartToOverlap_pinched, mul_assoc] using H
  have Hz : e₀ θ * (e₀ r₁ * e₀ d'.val) = e₀ r₀ * e₀ n'.val := by
    simpa only [map_mul] using congrArg e₀ H'
  have Ho : e₁ θ * (e₁ r₁ * e₀ d'.val) = e₁ r₀ * e₀ n'.val := by
    have hd' : e₀ d'.val = e₁ d'.val := d'.property
    have hn' : e₀ n'.val = e₁ n'.val := n'.property
    simpa only [map_mul, ← hd', ← hn'] using congrArg e₁ H'
  have Hd := compare_scaled_branch_values Hz Ho h₀ h₁ (mul_ne_zero hnr₁ hnd')
  let c := c₀ / c₁
  have hc : IsUnit c := isUnit_iff_ne_zero.mpr (div_ne_zero hc₀.ne_zero hc₁.ne_zero)
  refine ⟨c, hc, ?_⟩
  change e₀ θ = m (Polynomial.C c) * e₁ θ
  apply mul_right_cancel₀ (hc₁.map (m.comp Polynomial.C)).ne_zero
  calc
    e₀ θ * m (Polynomial.C c₁) = m (Polynomial.C c₀) * e₁ θ := Hd
    _ = (m (Polynomial.C c) * m (Polynomial.C c₁)) * e₁ θ := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hc₁.ne_zero]
    _ = (m (Polynomial.C c) * e₁ θ) * m (Polynomial.C c₁) := by ac_rfl

end Cartier430454

open AlgebraicGeometry CategoryTheory OMA.S_mo_430454

namespace Cartier430454



variable (k : Type u) [Field k] [CharZero k]

local instance : IsIntegral (pinchedScheme k) := pinchedScheme_integral k

variable {E : CartierDivisor (pinchedScheme k)}
variable {P₀ : PinchedPatches k false E} {P₁ : PinchedPatches k true E}

theorem normalized_generators_are_units (G₀ : NormalizedPatches k P₀) (G₁ : NormalizedPatches k P₁) :
    IsUnit G₀.g ∧ IsUnit G₁.g := by
  obtain ⟨θ,hunit,hθ⟩ := normalized_overlap_unit k G₀ G₁
  obtain ⟨γ,hγ,he⟩ := overlap_unit_branch_scalar k G₀ G₁ θ hθ
  obtain ⟨c,hc,hc'⟩ := chartAway_unit_of_branch_scalar k θ hunit γ hγ he
  let F := algebraMap (Chart k) (ChartAway k)
  have H : F G₀.g = flipChart k (F (MvPolynomial.C c * G₁.g)) := by
    rw [hc'] at hθ
    change F G₀.g = F (MvPolynomial.C c) * flipChart k (F G₁.g) at hθ
    rw [map_mul, map_mul, flipChart_C]
    exact hθ
  obtain ⟨d,h₀,h₁⟩ := commonChartSections k _ _ H
  have hd : d ≠ 0 := by
    intro hz
    exact G₀.nz (by rw [h₀, hz, map_zero])
  have hunitd : IsUnit (MvPolynomial.C d : Chart k) := (isUnit_iff_ne_zero.mpr hd).map MvPolynomial.C
  exact ⟨h₀.symm ▸ hunitd, isUnit_of_mul_isUnit_right (h₁.symm ▸ hunitd)⟩

theorem normalized_prime_over (p : PrimeSpectrum (pinchedChart k)) :
    ∃ q : PrimeSpectrum (Chart k), PrimeSpectrum.comap (chartSubtype k) q = p := by
  letI : Module.Finite (pinchedChart k) (Chart k) := finitePinchedChart k
  letI : p.asIdeal.IsPrime := p.isPrime
  have hker : (⊥ : Ideal (Chart k)).comap (algebraMap (pinchedChart k) (Chart k)) ≤ p.asIdeal := by
    intro r hr
    change (r : Chart k) ∈ (⊥ : Ideal (Chart k)) at hr
    rw [Ideal.mem_bot] at hr
    exact (Subtype.ext hr : r = 0) ▸ p.asIdeal.zero_mem
  obtain ⟨Q, _, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal ⊥ hker
  exact ⟨⟨Q,hQ⟩, PrimeSpectrum.ext hQP⟩

theorem chart_effective_trivial {i : Bool} (P : PinchedPatches k i E) (G : NormalizedPatches k P)
    (hg : IsUnit G.g) (p : PrimeSpectrum (pinchedChart k)) : E.val (pinchedInclusion k i p) = 1 := by
  obtain ⟨j,hj⟩ := P.covers p
  obtain ⟨q,hq⟩ := normalized_prime_over k p
  have hs : (P.s j).val ∉ q.asIdeal := by
    change P.s j ∉ (PrimeSpectrum.comap (chartSubtype k) q).asIdeal
    rw [hq]
    exact hj
  have ha : P.a j ∉ p.asIdeal := by
    rw [← hq]
    change (P.a j).val ∉ q.asIdeal
    intro hm
    have H := q.asIdeal.mul_mem_right (G.ratio j).numerator hm
    rw [← (G.ratio j).equation] at H
    exact (q.isPrime.mem_or_mem H).elim (q.asIdeal.notMem_of_isUnit hg)
      (fun he => hs (q.isPrime.mem_of_pow_mem _ he))
  rw [P.equations j p hj, ← map_one (stalkClass _ _)]
  apply affine_stalkClass_div_eq (pinchedInclusion k i) p (regularUnit (pinchedInclusion k i) (P.a j) (P.nz j))
    1 (P.a j) 1 1 (P.a j) p.isPrime.one_notMem ha (by simp)
  simp [regularUnit]

theorem effective_trivial (E : CartierDivisor (pinchedScheme k))
    (hE : IsEffective (pinchedScheme k) E) (x : pinchedScheme k) : E.val x = 1 := by
  let P₀ := finiteEffectivePatches (pinchedInclusion k false) E hE
  let P₁ := finiteEffectivePatches (pinchedInclusion k true) E hE
  let G₀ := makeNormalizedPatches k P₀
  let G₁ := makeNormalizedPatches k P₁
  obtain ⟨hg₀,hg₁⟩ := normalized_generators_are_units k G₀ G₁
  obtain ⟨i,p,rfl⟩ := chartInclusion_covers (pinchMap k) x
  cases i
  · exact chart_effective_trivial k P₀ G₀ hg₀ p
  · exact chart_effective_trivial k P₁ G₁ hg₁ p

instance liftedRatCharZero : CharZero (ULift.{u} ℚ) := by
  let e : ℚ ≃+* ULift.{u} ℚ := ULift.ringEquiv.symm
  exact charZero_of_injective_ringHom (f := e.toRingHom) e.injective

end Cartier430454

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_430454.main :=
  Cartier430454.exact_of_effective_trivial (ULift ℚ) (Cartier430454.effective_trivial (ULift ℚ))
