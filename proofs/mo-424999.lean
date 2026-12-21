import OMAStatements.S_mo_424999

/-
Crux. Let K be the Hahn series field over ℂ with exponents in the
lexicographically ordered group ℤ × ℤ. For every nontrivial commutative
ring B with ℂ- and K-algebra structures satisfying IsScalarTower ℂ K B,
if B is an étale K-algebra and a finite K-module, then for every m : ℕ
and all f, g : Fin m → B,
  ∑ i, (E₀ (f i) * E₁ (g i) - E₁ (f i) * E₀ (g i)) ≠ 1,
where E₀ and E₁ are the unique derivations on B extending the two
ℂ-derivations on K that multiply each coefficient by the first and
second coordinates of its exponent, respectively. The constant term of
the K-linear trace kills each determinant in the sum, while the trace
of 1 is the positive K-dimension of B.
-/

namespace OMA.Mo424999

noncomputable section

open scoped HahnSeries
open HahnSeries Finset

abbrev G := ℤ ×ₗ ℤ
abbrev K := HahnSeries G ℂ

def eulerSeries (w : G →+ ℤ) (x : K) : K where
  coeff a := (w a : ℂ) * x.coeff a
  isPWO_support' := x.isPWO_support.mono (by
    intro a ha
    simp only [Function.mem_support] at ha ⊢
    exact fun h => ha (by simp [h]))

lemma eulerSupport (w : G →+ ℤ) (x : K) : (eulerSeries w x).support ⊆ x.support := by
  intro a ha
  rw [HahnSeries.mem_support] at ha ⊢
  exact fun h => ha (by simp [eulerSeries, h])

def euler (w : G →+ ℤ) : Derivation ℂ K K where
  toFun := eulerSeries w
  map_add' x y := by
    ext a
    simp [eulerSeries, mul_add]
  map_smul' c x := by
    ext a
    simp [eulerSeries]
    ring
  map_one_eq_zero' := by
    ext a
    by_cases h : a = 0 <;> simp [eulerSeries, HahnSeries.coeff_one, h]
  leibniz' x y := by
    ext a
    change (w a : ℂ) * (x * y).coeff a =
      (x * eulerSeries w y + y * eulerSeries w x).coeff a
    rw [mul_comm y (eulerSeries w x), HahnSeries.coeff_add,
      HahnSeries.coeff_mul_right' y.isPWO_support (eulerSupport w y),
      HahnSeries.coeff_mul_left' x.isPWO_support (eulerSupport w x),
      HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have h := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← h, map_add, Int.cast_add]
    change _ = x.coeff ij.1 * ((w ij.2 : ℂ) * y.coeff ij.2) +
      ((w ij.1 : ℂ) * x.coeff ij.1) * y.coeff ij.2
    ring

def wt (i : Fin 2) : G →+ ℤ where
  toFun a := if i = 0 then (ofLex a).1 else (ofLex a).2
  map_zero' := by fin_cases i <;> decide
  map_add' a b := by fin_cases i <;> rfl

def exponent (i : Fin 2) : G :=
  if i = 0 then toLex (1, 0) else toLex (0, 1)

def coord (i : Fin 2) : K := HahnSeries.single (exponent i) 1

lemma euler_coord (i j : Fin 2) :
    euler (wt i) (coord j) = if i = j then coord j else 0 := by
  ext a
  by_cases h : a = exponent j
  · subst a
    fin_cases i <;> fin_cases j <;> simp [euler, eulerSeries, wt, coord, exponent]
  · by_cases hij : i = j <;> simp [hij, euler, eulerSeries, coord, HahnSeries.coeff_single_of_ne h]

lemma coord_ne_zero (i : Fin 2) : coord i ≠ 0 := by
  intro h
  have := congrArg (fun a : K => a.coeff (exponent i)) h
  simpa [coord] using this

lemma euler_comm (i j : Fin 2) (x : K) :
    euler (wt i) (euler (wt j) x) = euler (wt j) (euler (wt i) x) := by
  ext a
  change (wt i a : ℂ) * ((wt j a : ℂ) * x.coeff a) =
    (wt j a : ℂ) * ((wt i a : ℂ) * x.coeff a)
  ring

lemma euler_residue (w : G →+ ℤ) (x : K) : (euler w x).coeff 0 = 0 := by
  change (w 0 : ℂ) * x.coeff 0 = 0
  simp

open scoped KaehlerDifferential
open KaehlerDifferential TensorProduct

section Extension
variable {C K B : Type*} [CommRing C] [CommRing K] [CommRing B]
variable [Algebra C K] [Algebra C B] [Algebra K B] [IsScalarTower C K B]
variable [Algebra.FormallyEtale K B]

def extendDer (d : Derivation C K K) : Derivation C B B :=
  ((LinearMap.liftBaseChange B ((Algebra.linearMap K B).comp d.liftKaehlerDifferential)).comp
    (tensorKaehlerEquivOfFormallyEtale C K B).symm.toLinearMap).compDer (D C B)

lemma extendDer_algebraMap (d : Derivation C K K) (x : K) :
    extendDer (B := B) d (algebraMap K B x) = algebraMap K B (d x) := by
  simp [extendDer, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

lemma deriv_ext {d e : Derivation C B B}
    (h : ∀ x : K, d (algebraMap K B x) = e (algebraMap K B x)) : d = e := by
  have hh : (d.liftKaehlerDifferential.restrictScalars K).comp (map C C K B) =
      (e.liftKaehlerDifferential.restrictScalars K).comp (map C C K B) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simpa using h x
  have heq := (isBaseChange_of_formallyEtale C K B).algHom_ext' _ _ hh
  ext x
  simpa using DFunLike.congr_fun heq (D C B x)
end Extension

section Trace
variable {C K B : Type*} [CommRing C] [Field K] [CommRing B]
variable [Algebra C K] [Algebra C B] [Algebra K B] [IsScalarTower C K B] [Module.Finite K B]

lemma trace_der (d : Derivation C K K) (e : Derivation C B B)
    (he : ∀ x, e (algebraMap K B x) = algebraMap K B (d x)) (x : B) :
    Algebra.trace K B (e x) = d (Algebra.trace K B x) := by
  classical
  let b := Module.Free.chooseBasis K B
  let m := Algebra.leftMulMatrix b x
  let n : Matrix _ _ K := fun i j => b.repr (e (b j)) i
  have hr (y : B) (i) : b.repr (e y) i =
      d (b.repr y i) + ∑ j, b.repr y j * n i j := by
    change b.coord i (e y) = _
    conv_lhs => rw [← b.sum_repr y]
    have hsmul (a : K) (v : B) : e (a • v) = a • e v + d a • v := by
      rw [Algebra.smul_def, Derivation.leibniz, he, smul_eq_mul, smul_eq_mul,
        mul_comm v, ← Algebra.smul_def, ← Algebra.smul_def]
    simp only [map_sum, hsmul, map_add, map_smul]
    simp only [Finset.sum_add_distrib, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, n]
    rw [add_comm]
  have hmul (i j) : Algebra.leftMulMatrix b (e x) i j =
      d (m i j) + (n * m) i j - (m * n) i j := by
    have hy := hr (x * b j) i
    have hh : b.repr (x * e (b j)) i = (m * n) i j := by
      exact congrFun (Algebra.leftMulMatrix_mulVec_repr b x (e (b j))).symm i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.add_apply, hh,
      mul_comm (b j) (e x), ← Algebra.leftMulMatrix_eq_repr_mul,
      ← Algebra.leftMulMatrix_eq_repr_mul] at hy
    have hy' : (m * n) i j + Algebra.leftMulMatrix b (e x) i j =
        d (m i j) + (n * m) i j := by
      rw [show (n * m) i j = (∑ k, n i k * m k j) from Matrix.mul_apply]
      simpa only [m, Algebra.leftMulMatrix_eq_repr_mul, mul_comm] using hy
    linear_combination hy'
  simp only [Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.diag, map_sum, hmul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (∑ i, d (m i i)) + Matrix.trace (n * m) - Matrix.trace (m * n) =
    ∑ i, d (m i i)
  rw [Matrix.trace_mul_comm n m, add_sub_cancel_right]

end Trace

section Obstruction

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    [Algebra.Etale K B] [Module.Finite K B] [Nontrivial B]

def E (i : Fin 2) : Derivation ℂ B B := extendDer (euler (wt i))

lemma E_comm (a : B) : E (B := B) 0 (E 1 a) = E 1 (E 0 a) := by
  have h : ⁅E (B := B) 0, E (B := B) 1⁆ = 0 := by
    apply deriv_ext (K := K)
    intro x
    simp [E, Derivation.commutator_apply, extendDer_algebraMap, euler_comm]
  have hh := DFunLike.congr_fun h a
  simpa [Derivation.commutator_apply, sub_eq_zero] using hh

def resTrace : B →+ ℂ :=
  ({ toFun := fun x : K => x.coeff 0
     map_zero' := HahnSeries.coeff_zero
     map_add' := fun _ _ => HahnSeries.coeff_add } : K →+ ℂ).comp
    (Algebra.trace K B).toAddMonoidHom

lemma resTrace_E (i : Fin 2) (x : B) : resTrace (E i x) = 0 := by
  change (Algebra.trace K B (E i x)).coeff 0 = _
  rw [trace_der (euler (wt i)) (E i) (extendDer_algebraMap _) _]
  apply euler_residue

lemma resTrace_one : resTrace (1 : B) ≠ 0 := by
  change (Algebra.trace K B 1).coeff 0 ≠ _
  rw [← map_one (algebraMap K B), Algebra.trace_algebraMap]
  rw [nsmul_one, ← map_natCast (algebraMap ℂ K), HahnSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_same]
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

lemma obstruction (m : ℕ) (f g : Fin m → B) :
    (∑ i, (E 0 (f i) * E 1 (g i) - E 1 (f i) * E 0 (g i))) ≠ 1 := by
  intro h
  apply resTrace_one (B := B)
  rw [← h, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : E 0 (f i) * E 1 (g i) - E 1 (f i) * E 0 (g i) =
      E 0 (f i * E 1 (g i)) - E 1 (f i * E 0 (g i)) := by
    simp only [Derivation.leibniz, smul_eq_mul, E_comm]
    ring
  rw [hi, map_sub, resTrace_E, resTrace_E, sub_zero]

end Obstruction

open OMA.S_mo_424999
open scoped BigOperators KaehlerDifferential
open KaehlerDifferential Module

def logForm {A : Type*} [CommRing A] [Algebra ℂ A] (x y : Aˣ) : AffineForm A 2 :=
  (↑((x * y)⁻¹) : A) • wedgeDifferentials ![(x : A), (y : A)]

lemma pull_wedge {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    {n : ℕ} (g : Fin n → A) :
    pullAffineForm (B := B) (wedgeDifferentials g) =
      wedgeDifferentials (algebraMap A B ∘ g) := by
  unfold pullAffineForm wedgeDifferentials
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [Function.comp_def, map_D]
  rfl

lemma pull_log {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    (x y : Aˣ) :
    pullAffineForm (B := B) (logForm x y) =
      logForm (Units.map (algebraMap A B) x) (Units.map (algebraMap A B) y) := by
  have h (z : A) (ω : AffineForm A 2) :
      pullAffineForm (B := B) (z • ω) = algebraMap A B z • pullAffineForm ω := by
    unfold pullAffineForm
    rw [map_smul]
    rfl
  rw [logForm, h, pull_wedge, logForm]
  congr 1
  simp

lemma log_closed {A : Type*} [CommRing A] [Algebra ℂ A] (x y : Aˣ)
    (b : Basis (Fin 2) A Ω[A⁄ℂ]) :
    HasExteriorDerivative (logForm x y) 0 := by
  classical
  refine ⟨1, fun _ => (↑((x * y)⁻¹) : A), fun _ => ![(x : A), (y : A)], by simp [logForm], ?_⟩
  apply (b.exteriorPower 3).repr.injective
  ext i
  have hi := i.2
  have hb := Finset.card_le_univ i.1
  simp_all

lemma log_nondeg {A : Type*} [CommRing A] [Algebra ℂ A] (x y : Aˣ)
    (b : Basis (Fin 2) A Ω[A⁄ℂ])
    (hb : ∀ i, b i = D ℂ A (![(x : A), (y : A)] i)) :
    IsNondegenerate (logForm x y) := by
  let u := (x * y)⁻¹
  let c := (b.reindex (Equiv.swap (0 : Fin 2) 1)).unitsSMul
    (fun i => if i = 0 then u else -u)
  let e := b.dualBasis.equiv c (Equiv.refl (Fin 2))
  refine ⟨e, fun v w => ?_⟩
  have ev : e v = ∑ i, v (b i) • c i := by
    rw [← b.dualBasis.sum_repr v]
    conv_rhs => rw [b.dualBasis.sum_repr v]
    simp only [map_sum, map_smul, e, Basis.equiv_apply, Basis.dualBasis_repr, Equiv.refl_apply]
  have hc0 : c 0 = (u : A) • b 1 := by
    simp [c, Basis.unitsSMul_apply, Basis.reindex_apply, Units.smul_def]
  have hc1 : c 1 = -(u : A) • b 0 := by
    simp [c, Basis.unitsSMul_apply, Basis.reindex_apply, Units.smul_def]
  have hw : wedgeDifferentials (![(x : A), (y : A)]) = exteriorPower.ιMulti A 2 b := by
    unfold wedgeDifferentials
    simp_rw [← hb]
  rw [ev, Fin.sum_univ_two, logForm, hw, map_smul,
    exteriorPower.alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two, hc0, hc1]
  simp only [map_add, map_smul, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, u]
  ring

lemma wedge_eval {A : Type*} [CommRing A] [Algebra ℂ A]
    (d e : Derivation ℂ A A) (x y : A) :
    exteriorPower.alternatingMapToDual A Ω[A⁄ℂ] 2
        ![d.liftKaehlerDifferential, e.liftKaehlerDifferential] (wedgeDifferentials ![x, y]) =
      d x * e y - e x * d y := by
  simp [wedgeDifferentials, Matrix.det_fin_two]

open OMA.S_mo_424999 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential

def specSections {R : Type} [CommRing R] {X : Scheme} (g : X ⟶ Spec (.of R))
    (V : X.Opens) : R →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V (by simp)).hom

lemma specSections_comp {R : Type} [CommRing R] {X Y : Scheme}
    (g : X ⟶ Spec (.of R)) (f : Y ⟶ X) (V : X.Opens) (W : Y.Opens)
    (h : W ≤ f ⁻¹ᵁ V) :
    specSections (f ≫ g) W = (f.appLE V W h).hom.comp (specSections g V) := by
  unfold specSections
  rw [← CommRingCat.hom_comp]
  apply congrArg CommRingCat.Hom.hom
  exact (congrArg (fun k ↦ (Scheme.ΓSpecIso (.of R)).inv ≫ k)
    (Scheme.Hom.appLE_comp_appLE f g ⊤ V W (by simp) h).symm).trans
      (Category.assoc _ _ _).symm

lemma specSections_specMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {X : Scheme} (g : X ⟶ Spec (.of S)) (V : X.Opens) :
    specSections (g ≫ Spec.map (CommRingCat.ofHom φ)) V =
      (specSections g V).comp φ := by
  rw [specSections_comp _ _ ⊤ _ (by simp)]
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) ≫
    g.appLE ⊤ V (by simp)).hom =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ V (by simp)).hom
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

lemma specSections_etale {R : Type} [CommRing R] {X : Scheme}
    (g : X ⟶ Spec (.of R)) [Etale g] (V : X.Opens) (hV : IsAffineOpen V) :
    (specSections g V).Etale := by
  have h := HasRingHomProperty.appLE (P := @Etale) g (show Etale g from inferInstance)
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  unfold specSections
  rw [CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective
    ((Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective)) h

abbrev P := MvPolynomial (Fin 2) ℂ
abbrev prodX : P := MvPolynomial.X 0 * MvPolynomial.X 1
abbrev A := Localization.Away prodX
abbrev Torus : Scheme := Spec (.of A)
def p : Torus ⟶ Spec (.of P) := Spec.map (CommRingCat.ofHom (algebraMap P A))
def s0 : Spec (.of P) ⟶ ComplexPoint := Spec.map (CommRingCat.ofHom (algebraMap ℂ P))
def s : Torus ⟶ ComplexPoint := p ≫ s0

instance : Etale p := by
  rw [p, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway prodX)

instance : Smooth s0 := by
  rw [s0, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℂ P).Smooth
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

instance : Smooth s := by unfold s; infer_instance
instance : IsSeparated s := by
  unfold s p s0
  infer_instance
instance : QuasiCompact s := by
  unfold s p s0
  infer_instance

def unitCoord (i : Fin 2) : Aˣ := (IsLocalization.Away.isUnit_of_dvd
    (S := A) (x := prodX) (r := MvPolynomial.X i) (by
  fin_cases i
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _)).unit

lemma unitCoord_val (i : Fin 2) : (unitCoord i : A) = algebraMap P A (MvPolynomial.X i) :=
  IsUnit.unit_spec _

abbrev tMap (V : Torus.Opens) : A →+* Γ(Torus, V) := specSections (𝟙 Torus) V

def atOpen (V : Torus.Opens) (i : Fin 2) : Γ(Torus, V)ˣ := Units.map (tMap V) (unitCoord i)

lemma polySections (V : Torus.Opens) :
    specSections p V = (tMap V).comp (algebraMap P A) := by
  simpa only [Category.id_comp, p] using
    (specSections_specMap (algebraMap P A) (𝟙 Torus) V)

lemma polySections_alg (V : Torus.Opens) :
    letI := sectionsAlgebra s V
    letI := (specSections p V).toAlgebra
    IsScalarTower ℂ P Γ(Torus, V) := by
  letI := sectionsAlgebra s V
  letI := (specSections p V).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (specSections_specMap (algebraMap ℂ P) p V)

def cotBasis (V : Torus.Opens) (hV : IsAffineOpen V) :
    letI := sectionsAlgebra s V
    Module.Basis (Fin 2) Γ(Torus, V) Ω[Γ(Torus, V)⁄ℂ] := by
  letI := sectionsAlgebra s V
  letI := (specSections p V).toAlgebra
  letI : IsScalarTower ℂ P Γ(Torus, V) := polySections_alg V
  letI : Algebra.Etale P Γ(Torus, V) := specSections_etale p V hV
  exact ((KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2)).baseChange Γ(Torus, V)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ P Γ(Torus, V))

lemma cotBasis_apply (V : Torus.Opens) (hV : IsAffineOpen V) (i : Fin 2) :
    letI := sectionsAlgebra s V
    cotBasis V hV i = KaehlerDifferential.D ℂ Γ(Torus, V) (atOpen V i : Γ(Torus, V)) := by
  letI := sectionsAlgebra s V
  letI := (specSections p V).toAlgebra
  letI : IsScalarTower ℂ P Γ(Torus, V) := polySections_alg V
  letI : Algebra.Etale P Γ(Torus, V) := specSections_etale p V hV
  simp only [cotBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  congr 1
  change specSections p V (MvPolynomial.X i) = tMap V (unitCoord i : A)
  rw [polySections, RingHom.comp_apply, unitCoord_val]

lemma sectionsTower {X Y : Scheme} (sX : X ⟶ ComplexPoint) (f : Y ⟶ X)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) :
    letI := sectionsAlgebra sX V
    letI := sectionsAlgebra (f ≫ sX) W
    letI := (f.appLE V W h).hom.toAlgebra
    IsScalarTower ℂ Γ(X, V) Γ(Y, W) := by
  letI := sectionsAlgebra sX V
  letI := sectionsAlgebra (f ≫ sX) W
  letI := (f.appLE V W h).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (specSections_comp sX f V W h)

lemma pullToOpen_log {X Y : Scheme} {sX : X ⟶ ComplexPoint}
    {sY : Y ⟶ ComplexPoint} (f : Y ⟶ X) (hf : f ≫ sX = sY)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (x y : Γ(X, V)ˣ) :
    letI := sectionsAlgebra sX V
    letI := sectionsAlgebra sY W
    pullToOpen f hf h (logForm x y) =
      logForm (Units.map (f.appLE V W h).hom x) (Units.map (f.appLE V W h).hom y) := by
  subst sY
  unfold pullToOpen
  letI := sectionsAlgebra sX V
  letI := sectionsAlgebra (f ≫ sX) W
  letI := (f.appLE V W h).hom.toAlgebra
  letI := sectionsTower sX f h
  exact pull_log x y

lemma pull_sum {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    {m n : ℕ} (g : Fin m → Fin n → A) :
    pullAffineForm (B := B) (∑ i, wedgeDifferentials (g i)) =
      ∑ i, wedgeDifferentials (algebraMap A B ∘ g i) := by
  rw [show pullAffineForm (B := B) (∑ i, wedgeDifferentials (g i)) =
      ∑ i, pullAffineForm (B := B) (wedgeDifferentials (g i)) by
      unfold pullAffineForm
      exact map_sum _ _ _]
  apply Finset.sum_congr rfl
  intro i _
  exact pull_wedge (g i)

lemma pullToOpen_sum {X Y : Scheme} {sX : X ⟶ ComplexPoint}
    {sY : Y ⟶ ComplexPoint} (f : Y ⟶ X) (hf : f ≫ sX = sY)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    {m n : ℕ} (g : Fin m → Fin n → Γ(X, V)) :
    letI := sectionsAlgebra sX V
    letI := sectionsAlgebra sY W
    pullToOpen f hf h (∑ i, wedgeDifferentials (g i)) =
      ∑ i, wedgeDifferentials ((f.appLE V W h).hom ∘ g i) := by
  subst sY
  unfold pullToOpen
  letI := sectionsAlgebra sX V
  letI := sectionsAlgebra (f ≫ sX) W
  letI := (f.appLE V W h).hom.toAlgebra
  letI := sectionsTower sX f h
  exact pull_sum g

lemma map_atOpen {U : Scheme} (f : U ⟶ Torus) {V : Torus.Opens} {W : U.Opens}
    (h : W ≤ f ⁻¹ᵁ V) (i : Fin 2) :
    Units.map (f.appLE V W h).hom (atOpen V i) = Units.map (specSections f W).toMonoidHom (unitCoord i) := by
  have he := specSections_comp (𝟙 Torus) f V W h
  rw [Category.comp_id] at he
  apply Units.ext
  exact (DFunLike.congr_fun he (unitCoord i : A)).symm

def omega : RegularForm s 2 where
  onAffine V _ := @logForm Γ(Torus, V) _ (sectionsAlgebra s V) (atOpen V 0) (atOpen V 1)
  restrict hV hW h := by
    erw [pullToOpen_log]
    rw [map_atOpen, map_atOpen]
    rfl

lemma omega_symplectic : IsSymplectic omega := by
  intro V hV
  letI := sectionsAlgebra s V
  change HasExteriorDerivative (logForm (atOpen V 0) (atOpen V 1)) 0 ∧
    IsNondegenerate (logForm (atOpen V 0) (atOpen V 1))
  refine ⟨log_closed _ _ (cotBasis V hV), log_nondeg _ _ (cotBasis V hV) ?_⟩
  intro i
  rw [cotBasis_apply]
  fin_cases i <;> rfl

def toK : A →ₐ[ℂ] K :=
  IsLocalization.Away.liftAlgHom prodX (f := MvPolynomial.aeval coord) (by
    simp only [prodX, map_mul, MvPolynomial.aeval_X]
    exact (isUnit_iff_ne_zero.mpr (coord_ne_zero 0)).mul
      (isUnit_iff_ne_zero.mpr (coord_ne_zero 1)))

lemma toK_unitCoord (i : Fin 2) : toK (unitCoord i : A) = coord i := by
  rw [unitCoord_val]
  simp [toK]

def r : Spec (.of K) ⟶ Torus := Spec.map (CommRingCat.ofHom toK.toRingHom)

lemma r_s : r ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
  unfold r s p s0
  rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change toK ((algebraMap P A) ((algebraMap ℂ P) c)) = algebraMap ℂ K c
  rw [← IsScalarTower.algebraMap_apply]
  exact toK.commutes c

lemma impossible_cover (U : Scheme) (f : U ⟶ Torus) [Etale f] [Surjective f]
    (α : RegularForm (f ≫ s) 1)
    (hα : ∀ (V : Torus.Opens) (hV : IsAffineOpen V) (W : U.Opens) (hW : IsAffineOpen W)
          (h : W ≤ f ⁻¹ᵁ V),
          letI := sectionsAlgebra (f ≫ s) W
          HasExteriorDerivative (α.onAffine W hW) (pullToOpen f rfl h (omega.onAffine V hV))) :
    False := by
  let T := pullback f r
  let q : T ⟶ U := pullback.fst f r
  let g : T ⟶ Spec (.of K) := pullback.snd f r
  have heq : q ≫ f = g ≫ r := pullback.condition
  letI : Surjective g := by dsimp [g]; infer_instance
  letI : Etale g := by dsimp [g]; infer_instance
  obtain ⟨x, _⟩ := g.surjective (⊥ : PrimeSpectrum K)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, _⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (show q x ∈ (⊤ : U.Opens) by simp)
      (⊤ : U.Opens).2
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hz⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ q ⁻¹ᵁ W from hxW)
      (q ⁻¹ᵁ W).2
  letI : Nonempty Z := ⟨⟨x, hxZ⟩⟩
  letI := sectionsAlgebra (f ≫ s) W
  letI := sectionsAlgebra (q ≫ f ≫ s) Z
  let B := Γ(T, Z)
  letI : Algebra K B := (specSections g Z).toAlgebra
  letI : IsScalarTower ℂ K B := IsScalarTower.of_algebraMap_eq' (by
    change specSections (q ≫ f ≫ s) Z = (specSections g Z).comp (algebraMap ℂ K)
    rw [← Category.assoc, heq, Category.assoc, r_s, specSections_specMap])
  letI : Algebra.Etale K B := specSections_etale g Z hZ
  letI : Module.Finite K B := Module.Finite.of_quasiFinite
  letI : Nontrivial B := inferInstanceAs (Nontrivial Γ(T, Z))
  have htop : W ≤ f ⁻¹ᵁ (⊤ : Torus.Opens) := by simp
  obtain ⟨m, a, b, _, hη⟩ := hα ⊤ (isAffineOpen_top _) W hW htop
  let u (i : Fin 2) : Bˣ :=
    Units.map (algebraMap K B) (isUnit_iff_ne_zero.mpr (coord_ne_zero i)).unit
  have hu (i : Fin 2) : (u i : B) = specSections g Z (coord i) := by
    change specSections g Z (↑(isUnit_iff_ne_zero.mpr (coord_ne_zero i)).unit : K) = _
    rw [IsUnit.unit_spec]
  have htarget :
      pullToOpen q rfl hz (pullToOpen f rfl htop (omega.onAffine ⊤ (isAffineOpen_top _))) =
        logForm (u 0) (u 1) := by
    change pullToOpen q rfl hz (pullToOpen f rfl htop
      (@logForm Γ(Torus, ⊤) _ (sectionsAlgebra s ⊤) (atOpen ⊤ 0) (atOpen ⊤ 1))) = _
    erw [pullToOpen_log, pullToOpen_log]
    simp only [map_atOpen]
    have hh : (q.appLE W Z hz).hom.comp (specSections f W) =
        (specSections g Z).comp toK.toRingHom := by
      calc
        _ = specSections (q ≫ f) Z := (specSections_comp f q W Z hz).symm
        _ = specSections (g ≫ r) Z := congrArg (fun k => specSections k Z) heq
        _ = _ := specSections_specMap toK.toRingHom g Z
    have hunit (i : Fin 2) : Units.map (q.appLE W Z hz).hom
        (Units.map (specSections f W).toMonoidHom (unitCoord i)) = u i := by
      apply Units.ext
      change ((q.appLE W Z hz).hom.comp (specSections f W)) (unitCoord i : A) = (u i : B)
      rw [hu i]
      exact (DFunLike.congr_fun hh (unitCoord i : A)).trans
        (congrArg (specSections g Z) (toK_unitCoord i))
    rw [hunit 0, hunit 1]
  have hder := congrArg (pullToOpen q rfl hz) hη
  change pullToOpen q rfl hz (pullToOpen f rfl htop (omega.onAffine ⊤ (isAffineOpen_top _))) =
    pullToOpen q rfl hz (∑ i, wedgeDifferentials (Fin.cons (a i) (b i))) at hder
  have hpull := pullToOpen_sum q (sX := f ≫ s) rfl hz (fun i => Fin.cons (a i) (b i))
  have hder' := htarget.symm.trans (hder.trans hpull)
  let eval := exteriorPower.alternatingMapToDual B Ω[B⁄ℂ] 2
    ![(E (B := B) 0).liftKaehlerDifferential, (E (B := B) 1).liftKaehlerDifferential]
  have heval := congrArg (fun x => eval x) hder'
  have hecoord (i j : Fin 2) : E (B := B) i (u j : B) =
      if i = j then ↑(u j) else 0 := by
    have huv : (u j : B) = algebraMap K B (coord j) := hu j
    rw [huv, E, extendDer_algebraMap, euler_coord]
    split_ifs <;> simp
  have hleft : eval (logForm (u 0) (u 1)) = 1 := by
    simp only [eval, logForm, map_smul, wedge_eval, hecoord, Fin.zero_eta, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, sub_zero, smul_eq_mul]
    exact Units.inv_mul (u 0 * u 1)
  have hright (i : Fin m) :
      eval (wedgeDifferentials ((q.appLE W Z hz).hom ∘ Fin.cons (a i) (b i))) =
        E 0 ((q.appLE W Z hz).hom (a i)) * E 1 ((q.appLE W Z hz).hom (b i 0)) -
        E 1 ((q.appLE W Z hz).hom (a i)) * E 0 ((q.appLE W Z hz).hom (b i 0)) := by
    have he : (q.appLE W Z hz).hom ∘ Fin.cons (a i) (b i) =
        ![(q.appLE W Z hz).hom (a i), (q.appLE W Z hz).hom (b i 0)] := by
      funext j
      fin_cases j <;> rfl
    rw [he]
    exact wedge_eval _ _ _ _
  apply obstruction m (fun i => (q.appLE W Z hz).hom (a i))
    (fun i => (q.appLE W Z hz).hom (b i 0))
  simpa only [map_sum, hleft, hright] using heval.symm

end

end OMA.Mo424999

open OMA.Mo424999 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424999.main) := by
  intro h
  obtain ⟨U, f, hf, hs, α, hα⟩ := h Torus s omega omega_symplectic
  exact impossible_cover U f α hα
