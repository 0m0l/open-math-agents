import OMAStatements.S_mo_485497

open OMA.S_mo_485497
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct CategoryTheory.MonObj

noncomputable section

namespace OMA.P_mo_485497

/- The coordinate ring consists of polynomials with zero linear coefficient.
The line module consists of polynomials whose linear and constant coefficients agree.
The cusp modules and the projective class monoid adapt OMA mo-56368, by evnsnclr. -/

namespace Cusp

open Polynomial

universe u
variable (k : Type u) [Field k]

private theorem coeff_mul_one (p q : Polynomial k) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} by decide]
  simp

def base : Subring (Polynomial k) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    change (a + b).coeff 1 = 0
    simp [coeff_add, ha, hb]
  neg_mem' := by intro a ha; exact (coeff_neg ..).trans (by rw [ha, neg_zero])
  mul_mem' := by intro a b ha hb; change a.coeff 1 = 0 at ha; change b.coeff 1 = 0 at hb
                 rw [Set.mem_setOf_eq, coeff_mul_one, ha, hb]; simp

abbrev R := ↥(base k)

instance : Algebra (R k) (Polynomial k) := (base k).subtype.toAlgebra

@[simp] theorem scalar (r : R k) (p : Polynomial k) : r • p = r.val * p := rfl

instance (priority := 2000) : Module (R k) (Polynomial k) := Algebra.toModule

def line : Submodule (R k) (Polynomial k) where
  carrier := {p | p.coeff 1 = p.coeff 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change p.coeff 1 = p.coeff 0 at hp
    change q.coeff 1 = q.coeff 0 at hq
    simp [coeff_add, hp, hq]
  smul_mem' := by
    intro r p hp
    change p.coeff 1 = p.coeff 0 at hp
    have hr : r.val.coeff 1 = 0 := r.property
    simp [scalar, coeff_mul_one, mul_coeff_zero, hr, hp]

def uLine : line k := ⟨1 + X, by change (1 + X : Polynomial k).coeff 1 = (1 + X : Polynomial k).coeff 0; simp [coeff_add, coeff_one]⟩

def sqLine : line k := ⟨X ^ 2, by change (X ^ 2 : Polynomial k).coeff 1 = (X ^ 2 : Polynomial k).coeff 0; simp [coeff_X_pow]⟩

def baseAlg : Subalgebra k (Polynomial k) where
  __ := base k
  algebraMap_mem' a := by change (C a).coeff 1 = 0; simp

theorem adjoin_eq : Algebra.adjoin k ({X ^ 2, X ^ 3} : Set (Polynomial k)) = baseAlg k := by
  let T : Set (Polynomial k) := {X ^ 2, X ^ 3}
  have htwo : (X : Polynomial k) ^ 2 ∈ Algebra.adjoin k T :=
    Algebra.subset_adjoin (by simp [T])
  have hthree : (X : Polynomial k) ^ 3 ∈ Algebra.adjoin k T :=
    Algebra.subset_adjoin (by simp [T])
  change Algebra.adjoin k T = baseAlg k
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro p hp
    rcases (show p = X ^ 2 ∨ p = X ^ 3 by simpa [T] using hp) with rfl | rfl
    · change (X ^ 2 : Polynomial k).coeff 1 = 0
      simp [coeff_X_pow]
    · change (X ^ 3 : Polynomial k).coeff 1 = 0
      simp [coeff_X_pow]
  · intro p hp
    have h : p - C (p.coeff 1) * X ∈ Algebra.adjoin k T := by
      clear hp
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simpa only [coeff_add, map_add, add_mul, add_sub_add_comm] using
          (Algebra.adjoin k T).add_mem ihp ihq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, coeff_C_mul, coeff_X_pow]
        by_cases hn : n = 1
        · subst n
          simp
        · simp only [if_neg (Ne.symm hn), mul_zero, map_zero, zero_mul, sub_zero]
          apply (Algebra.adjoin k T).mul_mem (Subalgebra.algebraMap_mem _ a)
          rcases Nat.eq_zero_or_pos n with rfl | hnpos
          · simp
          have hn' : ∃ i j : ℕ, n = 2 * i + 3 * j := by
            by_cases h : n % 2 = 0
            · exact ⟨n / 2, 0, by omega⟩
            · exact ⟨(n - 3) / 2, 1, by omega⟩
          obtain ⟨i, j, rfl⟩ := hn'
          rw [pow_add, pow_mul, pow_mul]
          exact (Algebra.adjoin k T).mul_mem
            ((Algebra.adjoin k T).pow_mem htwo _) ((Algebra.adjoin k T).pow_mem hthree _)
    change p.coeff 1 = 0 at hp
    simpa [hp] using h
instance finiteType : Algebra.FiniteType k (baseAlg k) := by
  rw [← adjoin_eq]
  exact Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton _).insert _)

instance noeth : IsNoetherianRing (R k) :=
  Algebra.FiniteType.isNoetherianRing k (baseAlg k)

def ontoPolynomial : (R k × R k) →ₗ[R k] Polynomial k :=
  (Algebra.linearMap (R k) _).coprod ((LinearMap.toSpanSingleton (R k) (Polynomial k) X))

instance finitePolynomial : Module.Finite (R k) (Polynomial k) := by
  apply Module.Finite.of_surjective (ontoPolynomial k)
  intro p
  let a : R k := ⟨p - C (p.coeff 1) * X, by
    change (p - C (p.coeff 1) * X).coeff 1 = 0
    simp [coeff_C_mul, coeff_sub]⟩
  let b : R k := ⟨C (p.coeff 1), by change (C (p.coeff 1)).coeff 1 = 0; simp⟩
  refine ⟨(a, b), ?_⟩
  change p - C (p.coeff 1) * X + C (p.coeff 1) * X = p
  exact sub_add_cancel _ _

instance finiteLine : Module.Finite (R k) (line k) :=
  Module.Finite.of_injective (line k).subtype Subtype.val_injective

def minusLine : Polynomial k := (1 - X) * (1 + X ^ 2)

private theorem mul_minusLine (p : line k) : p.val * minusLine k ∈ base k := by
  have hp : p.val.coeff 1 = p.val.coeff 0 := p.property
  change (p.val * minusLine k).coeff 1 = 0
  simp [minusLine, coeff_mul_one, mul_coeff_zero, coeff_sub, coeff_add,
    coeff_X_pow, coeff_one, hp]

private theorem mul_sqLine (p : line k) : p.val * (X : Polynomial k) ^ 2 ∈ base k := by
  change (p.val * (X : Polynomial k) ^ 2).coeff 1 = 0
  rw [coeff_mul_X_pow' p.val 2 1]
  simp

def sectionLine : line k →ₗ[R k] R k × R k where
  toFun p := (⟨p.val * minusLine k, mul_minusLine k p⟩,
    ⟨p.val * X ^ 2, mul_sqLine k p⟩)
  map_add' p q := by
    apply Prod.ext <;> apply Subtype.ext <;> change (_ + _) * _ = _ + _ <;> exact add_mul ..
  map_smul' a p := by
    apply Prod.ext <;> apply Subtype.ext <;> change (_ * _) * _ = _ * (_ * _) <;>
      exact mul_assoc ..

def retractionLine : (R k × R k) →ₗ[R k] line k :=
  (LinearMap.toSpanSingleton (R k) (line k) (uLine k)).coprod
    (LinearMap.toSpanSingleton (R k) (line k) (sqLine k))

instance projectiveLine : Module.Projective (R k) (line k) := by
  apply Module.Projective.of_split (sectionLine k) (retractionLine k)
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change (p.val * minusLine k) * (1 + X) + (p.val * X ^ 2) * X ^ 2 = p.val
  unfold minusLine
  ring

def residueHom : R k →+* k where
  toFun r := r.val.coeff 0
  map_zero' := coeff_zero _
  map_one' := coeff_one_zero
  map_add' _ _ := coeff_add ..
  map_mul' _ _ := mul_coeff_zero ..


end Cusp

section Projectives

universe u
variable (r : Type u) [CommRing r]

private def FGProj := {M : ModuleCat.{u} r // Module.Finite r M ∧ Module.Projective r M}

private def fgSetoid : Setoid (FGProj r) where
  r M N := Nonempty (M.val ≃ₗ[r] N.val)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl ..⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

private abbrev ProjClass := Quotient (fgSetoid r)

private def projProd (M N : FGProj r) : FGProj r := by
  haveI := M.property.1
  haveI := M.property.2
  haveI := N.property.1
  haveI := N.property.2
  exact ⟨ModuleCat.of r (M.val × N.val), inferInstanceAs (Module.Finite r (M.val × N.val)),
    inferInstanceAs (Module.Projective r (M.val × N.val))⟩

private def projZero : FGProj r :=
  ⟨ModuleCat.of r (PUnit.{u + 1}), inferInstanceAs (Module.Finite r PUnit.{u + 1}),
    inferInstanceAs (Module.Projective r PUnit.{u + 1})⟩

private instance : Add (ProjClass r) where
  add := Quotient.map₂ (projProd r) fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨e.prodCongr f⟩

private instance : Zero (ProjClass r) := ⟨Quotient.mk _ (projZero r)⟩

private instance : AddCommMonoid (ProjClass r) where
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    induction c using Quotient.inductionOn with | _ C =>
    exact Quotient.sound ⟨LinearEquiv.prodAssoc r A.val B.val C.val⟩
  zero_add := by
    intro a
    induction a using Quotient.inductionOn with | _ A =>
    exact Quotient.sound ⟨(LinearEquiv.prodComm r (PUnit.{u + 1}) A.val).trans LinearEquiv.prodUnique⟩
  add_zero := by
    intro a
    induction a using Quotient.inductionOn with | _ A =>
    exact Quotient.sound ⟨(LinearEquiv.prodUnique :
      (A.val × PUnit.{u + 1}) ≃ₗ[r] A.val)⟩
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    exact Quotient.sound ⟨LinearEquiv.prodComm r A.val B.val⟩
  nsmul := nsmulRec

private theorem proj_stable {M N : FGProj r}
    (h : (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass r))).toAddMonoidHom (Quotient.mk (fgSetoid r) M) =
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass r))).toAddMonoidHom (Quotient.mk (fgSetoid r) N)) :
    ∃ F : FGProj r, Nonempty ((M.val × F.val) ≃ₗ[r] (N.val × F.val)) := by
  change (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass r))) (Quotient.mk _ M) =
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass r))) (Quotient.mk _ N) at h
  rw [← AddLocalization.mk_zero_eq_addMonoidOf_mk, ← AddLocalization.mk_zero_eq_addMonoidOf_mk,
    AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨F, hF⟩ := Quotient.exists_rep c.val
  simp only [AddSubmonoid.coe_zero, zero_add] at hc
  rw [← hF] at hc
  have hh : (Quotient.mk (fgSetoid r) M : ProjClass r) + Quotient.mk _ F =
      Quotient.mk _ N + Quotient.mk _ F := by
    simpa only [add_comm (Quotient.mk _ F)] using hc
  exact ⟨F, Quotient.exact hh⟩

private theorem proj_finite_complement (F : FGProj r) :
    ∃ (iota : Type u) (_ : Fintype iota) (G : Type u) (_ : AddCommGroup G) (_ : Module r G),
      Nonempty ((F.val × G) ≃ₗ[r] (iota → r)) := by
  haveI := F.property.1
  haveI := F.property.2
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := r) (M := F.val)
  let f : (s → r) →ₗ[r] F.val :=
    (Finsupp.linearCombination r ((↑) : s → F.val)).comp
      (Finsupp.linearEquivFunOnFinite r r s).symm.toLinearMap
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Finsupp.range_linearCombination, Subtype.range_coe]
    exact hs
  obtain ⟨i, hi⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, inferInstance, f.ker, inferInstance, inferInstance,
    ⟨(LinearEquiv.prodComm r F.val f.ker).trans
      (lequivProdOfRightSplitExact (f := i) Subtype.val_injective
        (Submodule.range_subtype f.ker) hi)⟩⟩


end Projectives


namespace Cusp

open Polynomial

instance complexAlgebra : Algebra ℂ (R ℂ) :=
  inferInstanceAs (Algebra ℂ ↥(baseAlg ℂ))

private instance : Algebra.FiniteType ℂ (R ℂ) := finiteType ℂ

abbrev ring : Test := CommAlgCat.of ℂ (R ℂ)

def gen (d : ℕ) (hd : d ≠ 1) : R ℂ :=
  ⟨X ^ d, by change (X ^ d : Polynomial ℂ).coeff 1 = 0; simp [coeff_X_pow, Ne.symm hd]⟩

theorem hom_ext {B : Test} {x y : XPoints ring B}
    (h₂ : x (gen 2 (by decide)) = y (gen 2 (by decide)))
    (h₃ : x (gen 3 (by decide)) = y (gen 3 (by decide))) : x = y := by
  let T : Subalgebra ℂ (Polynomial ℂ) :=
    (AlgHom.equalizer x y).map (baseAlg ℂ).val
  have hincl : baseAlg ℂ ≤ T := by
    rw [← adjoin_eq]
    apply Algebra.adjoin_le
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨gen 2 (by decide), h₂, rfl⟩
    · exact ⟨gen 3 (by decide), h₃, rfl⟩
  ext z
  obtain ⟨w, hw, hwz⟩ := hincl z.property
  have he : w = z := Subtype.ext hwz
  exact he ▸ hw

def mapInclusion : Polynomial (R ℂ) →ₐ[ℂ] Polynomial (Polynomial ℂ) where
  __ := Polynomial.mapRingHom (base ℂ).subtype
  commutes' c := by
    change Polynomial.map (base ℂ).subtype (C (algebraMap ℂ (R ℂ) c)) =
      C (C c)
    rw [map_C]
    rfl

def diagonal : Polynomial ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  Polynomial.aeval (C (X : Polynomial ℂ) * X)

theorem diagonal_gen (d : ℕ) (hd : d ≠ 1) :
    diagonal ((gen d hd).val) = mapInclusion (C (gen d hd) * X ^ d) := by
  change diagonal (X ^ d) = Polynomial.map (base ℂ).subtype (C (gen d hd) * X ^ d)
  rw [map_pow, show diagonal X = C (X : Polynomial ℂ) * X by simp [diagonal]]
  simp only [mul_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [← map_pow]
  rfl

def scaleHom : R ℂ →ₐ[ℂ] Polynomial (R ℂ) := by
  have h : baseAlg ℂ ≤ mapInclusion.range.comap diagonal := by
    rw [← adjoin_eq]
    apply Algebra.adjoin_le
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, (diagonal_gen 2 (by decide)).symm⟩
    · exact ⟨_, (diagonal_gen 3 (by decide)).symm⟩
  exact (AlgEquiv.ofInjective mapInclusion (Polynomial.map_injective _ Subtype.val_injective)).symm.toAlgHom.comp
    ((diagonal.comp (baseAlg ℂ).val).codRestrict _ fun p => h p.property)

theorem scaleHom_gen (d : ℕ) (hd : d ≠ 1) :
    scaleHom (gen d hd) = C (gen d hd) * X ^ d := by
  apply Polynomial.map_injective (base ℂ).subtype Subtype.val_injective
  change mapInclusion (scaleHom (gen d hd)) = mapInclusion (C (gen d hd) * X ^ d)
  calc
    _ = diagonal ((gen d hd).val) :=
      congrArg Subtype.val (AlgEquiv.apply_symm_apply
        (AlgEquiv.ofInjective mapInclusion (Polynomial.map_injective _ Subtype.val_injective)) _)
    _ = _ := diagonal_gen d hd

def center : XPoints ring (CommAlgCat.of ℂ ℂ) where
  __ := residueHom ℂ
  commutes' c := by change (C c).coeff 0 = c; simp

@[simp] theorem center_gen (d : ℕ) (hd : d ≠ 1) (hp : d ≠ 0) :
    center (gen d hd) = 0 := by
  change (X ^ d : Polynomial ℂ).coeff 0 = 0
  simp [coeff_X_pow, Ne.symm hp]

def scale {B : Test} (t : B) (x : XPoints ring B) : XPoints ring B where
  __ := (Polynomial.eval₂RingHom x.toRingHom t).comp scaleHom.toRingHom
  commutes' c := by
    change Polynomial.eval₂ x.toRingHom t (scaleHom (algebraMap ℂ (R ℂ) c)) = _
    rw [AlgHom.commutes]
    change Polynomial.eval₂ x.toRingHom t (C (algebraMap ℂ (R ℂ) c)) = _
    rw [eval₂_C]
    exact x.commutes c

@[simp] theorem scale_gen {B : Test} (t : B) (x : XPoints ring B) (d : ℕ)
    (hd : d ≠ 1) : scale t x (gen d hd) = x (gen d hd) * t ^ d := by
  change Polynomial.eval₂ x.toRingHom t (scaleHom (gen d hd)) = _
  rw [scaleHom_gen]
  simp

abbrev trivial : Grp Base := Grp.trivial Base

def action : Action ring trivial where
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  natural _ _ _ := rfl

def contraction : Contraction action where
  center := center
  scale := scale
  one_scale {B} x := hom_ext
    ((scale_gen (1 : B) x 2 (by decide)).trans (by simp))
    ((scale_gen (1 : B) x 3 (by decide)).trans (by simp))
  mul_scale {B} s t x := by
    have step (d : ℕ) (hd : d ≠ 1) :
        scale (s * t) x (gen d hd) = scale s (scale t x) (gen d hd) := by
      calc
        _ = x (gen d hd) * (s * t) ^ d := scale_gen (s * t) x d hd
        _ = (x (gen d hd) * t ^ d) * s ^ d := by rw [mul_pow]; ac_rfl
        _ = scale t x (gen d hd) * s ^ d :=
          congrArg (· * s ^ d) (scale_gen t x d hd).symm
        _ = _ := (scale_gen s (scale t x) d hd).symm
    exact hom_ext (step 2 (by decide)) (step 3 (by decide))
  natural f t x := by
    have step (d : ℕ) (hd : d ≠ 1) :
        f.hom (scale t x (gen d hd)) =
          scale (f.hom t) (f.hom.comp x) (gen d hd) := by
      calc
        _ = f.hom (x (gen d hd) * t ^ d) := congrArg f.hom (scale_gen t x d hd)
        _ = f.hom (x (gen d hd)) * (f.hom t) ^ d := by rw [map_mul, map_pow]
        _ = _ := (scale_gen (f.hom t) (f.hom.comp x) d hd).symm
    exact hom_ext (step 2 (by decide)) (step 3 (by decide))
  zero_scale {B} x := by
    have step (d : ℕ) (hd : d ≠ 1) (hp : d ≠ 0) :
        scale (0 : B) x (gen d hd) = (Algebra.ofId ℂ B) (center (gen d hd)) := by
      calc
        _ = x (gen d hd) * (0 : B) ^ d := scale_gen 0 x d hd
        _ = 0 := by rw [zero_pow hp, mul_zero]
        _ = _ := by rw [center_gen d hd hp, map_zero]
    exact hom_ext (step 2 (by decide) (by decide)) (step 3 (by decide) (by decide))
  commutes _ _ _ := rfl

end Cusp


namespace Cusp

open Polynomial

private def coord {n : ℕ} {iota : Type} (i : Fin n ⊕ iota) :
    ((Fin n → line ℂ) × (iota → R ℂ)) →ₗ[R ℂ] Polynomial ℂ :=
  match i with
  | .inl j => (line ℂ).subtype.comp ((LinearMap.proj j).comp (LinearMap.fst ..))
  | .inr j => (Algebra.linearMap (R ℂ) _).comp ((LinearMap.proj j).comp (LinearMap.snd ..))

private theorem coord_injective {n : ℕ} {iota : Type} :
    Function.Injective (fun x : (Fin n → line ℂ) × (iota → R ℂ) => fun i => coord i x) := by
  intro a b h
  apply Prod.ext
  · funext j
    exact Subtype.ext (congrFun h (.inl j))
  · funext j
    exact Subtype.ext (congrFun h (.inr j))

private theorem coeff_prod {α : Type} (s : Finset α) (p : α → Polynomial ℂ) (d : α → ℂ)
    (h : ∀ i ∈ s, (p i).coeff 1 = d i * (p i).coeff 0) :
    (∏ i ∈ s, p i).coeff 1 = (∑ i ∈ s, d i) * (∏ i ∈ s, p i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, coeff_mul_one, mul_coeff_zero,
      h i (Finset.mem_insert_self _ _), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    ring

private theorem det_slope {n : ℕ} {iota : Type} [Fintype iota] [DecidableEq iota]
    (M : Matrix (Fin n ⊕ iota) (Fin n ⊕ iota) (Polynomial ℂ))
    (hin : ∀ i j, (M (.inl i) j).coeff 1 = (M (.inl i) j).coeff 0)
    (hout : ∀ i j, (M (.inr i) j).coeff 1 = 0) :
    M.det.coeff 1 = (n : ℂ) * M.det.coeff 0 := by
  rw [← Matrix.det_transpose M, Matrix.det_apply, finsetSum_coeff, finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let d : Fin n ⊕ iota → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hp := coeff_prod Finset.univ (fun i => M i (σ i)) d (by
    intro i _
    cases i with
    | inl i => simp [d, hin]
    | inr i => simp [d, hout])
  have hd : (∑ i, d i) = (n : ℂ) := by simp [d, Fintype.sum_sum_type]
  rw [hd] at hp
  simp only [Units.smul_def, Matrix.transpose_apply, coeff_smul, hp]
  simp [zsmul_eq_mul, mul_left_comm]

/- After extending the matrix to the normalization, it has to be invertible.
Its line-module rows force a nonzero linear coefficient in any unit determinant. -/
private theorem no_free_mixed {n : ℕ} (hn : 0 < n) {iota κ : Type} [Fintype iota] [Fintype κ] :
    ¬ Nonempty ((κ → R ℂ) ≃ₗ[R ℂ] ((Fin n → line ℂ) × (iota → R ℂ))) := by
  classical
  rintro ⟨e⟩
  let M : Matrix (Fin n ⊕ iota) κ (Polynomial ℂ) :=
    fun i j => coord i (e (Pi.single j 1))
  have coord_map (v : κ → R ℂ) :
      M.mulVec (fun j => (v j).val) = fun i => coord i (e v) := by
    funext i
    have hv : (∑ j, v j • Pi.single j (1 : R ℂ)) = v := by
      ext j
      simp [Pi.single_apply, Finset.sum_ite_eq', Pi.smul_apply]
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, scalar, Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl (fun j _ => mul_comm ..)
  let F := M.mulVecLin
  have inRange (x : (Fin n → line ℂ) × (iota → R ℂ)) :
      (fun i => coord i x) ∈ LinearMap.range F := by
    exact ⟨fun j => (e.symm x j).val, by rw [Matrix.mulVecLin_apply, coord_map, e.apply_symm_apply]⟩
  have hsingle (i : Fin n ⊕ iota) :
      Pi.single i (1 : Polynomial ℂ) ∈ LinearMap.range F := by
    cases i with
    | inl i =>
      have hu : Pi.single (Sum.inl i : Fin n ⊕ iota) (1 + X : Polynomial ℂ) ∈ LinearMap.range F := by
        convert inRange (Pi.single i (uLine ℂ), 0) using 1
        funext j
        cases j with
        | inl j => by_cases h : j = i <;> simp [coord, uLine, Pi.single_apply, h]
        | inr j => simp [coord, Pi.single_apply]
      have hs : Pi.single (Sum.inl i : Fin n ⊕ iota) (X ^ 2 : Polynomial ℂ) ∈ LinearMap.range F := by
        convert inRange (Pi.single i (sqLine ℂ), 0) using 1
        funext j
        cases j with
        | inl j => by_cases h : j = i <;> simp [coord, sqLine, Pi.single_apply, h]
        | inr j => simp [coord, Pi.single_apply]
      convert (LinearMap.range F).add_mem ((LinearMap.range F).smul_mem (1 - X) hu) hs using 1
      funext j
      cases j with
      | inl j => by_cases h : j = i <;> simp [Pi.single_apply, h] <;> ring
      | inr j => simp [Pi.single_apply]
    | inr i =>
      convert inRange (0, Pi.single i 1) using 1
      funext j
      cases j with
      | inl j => simp [coord, Pi.single_apply]
      | inr j => by_cases h : j = i <;> simp [coord, Pi.single_apply, h, Algebra.linearMap_apply]
  have hsurj : Function.Surjective F := by
    intro w
    have hw : w ∈ LinearMap.range F := by
      have hsum : (∑ j, w j • Pi.single j (1 : Polynomial ℂ)) = w := by
        ext j
        simp [Pi.single_apply, Finset.sum_ite_eq', Pi.smul_apply]
      rw [← hsum]
      exact Submodule.sum_mem _ fun j _ => (LinearMap.range F).smul_mem (w j) (hsingle j)
    exact hw
  have hinj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hw0 : F w = 0 := hw
    let z : κ → R ℂ := fun j => ⟨w j * X ^ 2, by
      change (w j * X ^ 2).coeff 1 = 0
      rw [coeff_mul_X_pow' (w j) 2 1]
      simp⟩
    have hscale : (fun j => (z j).val) = (X ^ 2 : Polynomial ℂ) • w := by
      funext j
      exact mul_comm _ _
    have hz : (fun j => coord j (e z)) = 0 := by
      rw [← coord_map, hscale]
      change F ((X ^ 2 : Polynomial ℂ) • w) = 0
      rw [map_smul, hw0, smul_zero]
    have hz0 : z = 0 := e.injective (coord_injective (by
      calc
        (fun j => coord j (e z)) = 0 := hz
        _ = (fun j => coord j (e 0)) := by funext j; simp))
    funext j
    have hj : w j * (X : Polynomial ℂ) ^ 2 = 0 :=
      congrArg Subtype.val (congrFun hz0 j)
    exact (mul_eq_zero.mp hj).resolve_right (pow_ne_zero _ X_ne_zero)
  let E := LinearEquiv.ofBijective F ⟨hinj, hsurj⟩
  have hc : Fintype.card κ = Fintype.card (Fin n ⊕ iota) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using E.finrank_eq
  let f : (Fin n ⊕ iota) ≃ κ := (Fintype.equivOfCardEq hc).symm
  let N : Matrix (Fin n ⊕ iota) (Fin n ⊕ iota) (Polynomial ℂ) := M.submatrix id f
  have hN : Function.Surjective N.mulVec := by
    intro w
    obtain ⟨v, hv⟩ := hsurj w
    refine ⟨v ∘ f, ?_⟩
    rw [show N = M.submatrix id f from rfl, Matrix.submatrix_mulVec_equiv]
    simpa [Function.comp_def, F] using hv
  have hunit : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hN)
  have hd := det_slope N
    (fun i j => ((e (Pi.single (f j) 1)).1 i).property)
    (fun i j => ((e (Pi.single (f j) 1)).2 i).property)
  have hcst := Polynomial.eq_C_of_degree_eq_zero (Polynomial.isUnit_iff_degree_eq_zero.mp hunit)
  have hzero : (N.det).coeff 1 = 0 := by rw [hcst]; simp
  rw [hzero, zero_eq_mul] at hd
  exact hunit.ne_zero (by
    rw [hcst, hd.resolve_left (by exact_mod_cast hn.ne')]
    simp)

end Cusp


section Classes

universe u
variable (r : Type u) [CommRing r]

private def projectiveOf (M : Type u) [AddCommGroup M] [Module r M]
    [Module.Finite r M] [Module.Projective r M] : FGProj r :=
  ⟨ModuleCat.of r M, inferInstance, inferInstance⟩

private abbrev ProjectiveGroup :=
  AddLocalization (⊤ : AddSubmonoid (ProjClass r))

private def projClass (M : FGProj r) : ProjectiveGroup r :=
  (AddLocalization.addMonoidOf ⊤).toAddMonoidHom (Quotient.mk (fgSetoid r) M)

private theorem projClass_congr {M N : FGProj r} (e : M.val ≃ₗ[r] N.val) :
    projClass r M = projClass r N :=
  congrArg (AddLocalization.addMonoidOf ⊤).toAddMonoidHom (Quotient.sound ⟨e⟩)

private theorem projClass_add (M N : FGProj r) :
    projClass r (projProd r M N) = projClass r M + projClass r N :=
  map_add (AddLocalization.addMonoidOf ⊤).toAddMonoidHom
    (Quotient.mk (fgSetoid r) M) (Quotient.mk (fgSetoid r) N)

private theorem projClass_zero : projClass r (projZero r) = 0 :=
  map_zero (AddLocalization.addMonoidOf ⊤).toAddMonoidHom

private def finSplit (M : Type u) [AddCommGroup M] [Module r M] (n : ℕ) :
    (Fin (n + 1) → M) ≃ₗ[r] M × (Fin n → M) :=
  (LinearEquiv.piCongrLeft r (fun _ => M) (finSuccEquiv n)).trans
    (LinearEquiv.piOptionEquivProd r)

private theorem piProjective (M : Type u) [AddCommGroup M] [Module r M]
    [Module.Projective r M] (n : ℕ) : Module.Projective r (Fin n → M) := by
  induction n with
  | zero =>
    exact Module.Projective.of_equiv'
      (LinearEquiv.ofSubsingleton (R := r) (M := PUnit.{u + 1}) (M₂ := Fin 0 → M))
  | succ n ih =>
    letI := ih
    exact Module.Projective.of_equiv' (finSplit r M n).symm

private def projPower (M : Type u) [AddCommGroup M] [Module r M]
    [Module.Finite r M] [Module.Projective r M] (n : ℕ) : FGProj r :=
  letI := piProjective r M n
  projectiveOf r (Fin n → M)

private theorem projPower_class (M : Type u) [AddCommGroup M] [Module r M]
    [Module.Finite r M] [Module.Projective r M] (n : ℕ) :
    projClass r (projPower r M n) = n • projClass r (projectiveOf r M) := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← projClass_zero r]
    exact projClass_congr r (M := projPower r M 0) (N := projZero r)
      (show (Fin 0 → M) ≃ₗ[r] PUnit.{u + 1} from LinearEquiv.ofSubsingleton _ _)
  | succ n ih =>
    have h : projClass r (projPower r M (n + 1)) =
        projClass r (projProd r (projectiveOf r M) (projPower r M n)) :=
      projClass_congr r (finSplit r M n)
    rw [h, projClass_add, ih, succ_nsmul, add_comm]

private abbrev freeClass := projClass r (projectiveOf r r)
private abbrev ReducedGroup := ProjectiveGroup r ⧸ AddSubgroup.zmultiples (freeClass r)

private def reduceClass : ProjectiveGroup r →+ ReducedGroup r :=
  QuotientAddGroup.mk' _

private theorem freeClass_killed (n : ℕ) : reduceClass r (n • freeClass r) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(n : ℤ), by simp⟩

end Classes

section Forget

variable {A : Test} {H : Grp Base} {a : Action A H}

private theorem section_id {E : Bundle a} (x : E.sections) :
    E.idem.mulVec x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  simp [Matrix.mulVec_mulVec, E.idem_sq]

private instance (E : Bundle a) : Module.Projective A E.sections := by
  apply Module.Projective.of_split E.sections.subtype E.idem.mulVecLin.rangeRestrict
  apply LinearMap.ext
  intro x
  exact Subtype.ext (section_id x)

private instance (E : Bundle a) : Module.Finite A E.sections :=
  Module.Finite.of_surjective E.idem.mulVecLin.rangeRestrict
    (LinearMap.surjective_rangeRestrict _)

private def underlyingClass (E : Bundle a) : ProjectiveGroup A :=
  projClass A (projectiveOf A E.sections)

private theorem underlyingClass_exact {E F G : Bundle a} (f : BundleHom E F) (g : BundleHom F G)
    (hf : Function.Injective f.sections) (hfg : Function.Exact f.sections g.sections)
    (hg : Function.Surjective g.sections) :
    underlyingClass F = underlyingClass E + underlyingClass G := by
  obtain ⟨i, hi⟩ := Module.projective_lifting_property g.sections LinearMap.id hg
  have hker : LinearMap.range f.sections = LinearMap.ker g.sections := by
    ext y
    exact (hfg y).symm
  let e := lequivProdOfRightSplitExact hf hker hi
  exact (projClass_congr A e.symm).trans (projClass_add A _ _)

private def forget (a : Action A H) : K a →+ ProjectiveGroup A :=
  QuotientAddGroup.lift (relation a) (FreeAbelianGroup.lift underlyingClass) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro r ⟨E, F, G, f, g, hf, hfg, hg, rfl⟩
    change (FreeAbelianGroup.lift underlyingClass) _ = 0
    simp [underlyingClass_exact f g hf hfg hg])

@[simp] private theorem forget_cls (E : Bundle a) : forget a (cls E) = underlyingClass E := by
  change (FreeAbelianGroup.lift underlyingClass) (FreeAbelianGroup.of E) = _
  exact FreeAbelianGroup.lift_apply_of _ _

private theorem free_sections (E : Bundle a) (h : E.idem = 1) :
    Nonempty (E.sections ≃ₗ[A] (Fin E.n → A)) := by
  have hr : E.idem.mulVecLin.range = ⊤ := by
    rw [h, Matrix.mulVecLin_one, LinearMap.range_id]
  exact ⟨(LinearEquiv.ofEq _ _ hr).trans Submodule.topEquiv⟩

private theorem reduced_forget_fromPoint (E : Bundle a) (h : FromPoint E) :
    reduceClass A (forget a (cls E)) = 0 := by
  obtain ⟨e⟩ := free_sections E h.1
  rw [forget_cls, underlyingClass, projClass_congr A (N := projPower A A E.n) e,
    projPower_class]
  exact freeClass_killed A E.n

end Forget

namespace Cusp

open Polynomial

private abbrev bundleOfIdem {n : ℕ} (m : Matrix (Fin n) (Fin n) (R ℂ)) (hm : m * m = m) :
    Bundle action where
  n := n
  idem := m
  idem_sq := hm
  lin _ x := m.map x
  lin_source _ x := by rw [← Matrix.map_mul, hm]
  lin_target _ x := by
    change m.map x * m.map x = m.map x
    rw [← Matrix.map_mul, hm]
  lin_one _ := rfl
  lin_mul _ _ x := by
    change m.map x = m.map x * m.map x
    rw [← Matrix.map_mul, hm]
  lin_natural _ _ _ := rfl

private def inclusion : line ℂ →ₗ[R ℂ] (Fin 2 → R ℂ) :=
  (LinearEquiv.finTwoArrow (R ℂ) (R ℂ)).symm.toLinearMap.comp (sectionLine ℂ)

private def retraction : (Fin 2 → R ℂ) →ₗ[R ℂ] line ℂ :=
  (retractionLine ℂ).comp (LinearEquiv.finTwoArrow (R ℂ) (R ℂ)).toLinearMap

private theorem retract (p : line ℂ) : retraction (inclusion p) = p := by
  change retractionLine ℂ ((LinearEquiv.finTwoArrow (R ℂ) (R ℂ))
    ((LinearEquiv.finTwoArrow (R ℂ) (R ℂ)).symm (sectionLine ℂ p))) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change (p.val * minusLine ℂ) * (1 + X) + (p.val * X ^ 2) * X ^ 2 = p.val
  unfold minusLine
  ring

private def lineMatrix := LinearMap.toMatrix' (inclusion.comp retraction)

private abbrev lineBundle : Bundle action := bundleOfIdem lineMatrix (by
  unfold lineMatrix
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro x
  change inclusion (retraction (inclusion (retraction x))) = inclusion (retraction x)
  rw [retract])

private theorem lineVec : lineBundle.idem.mulVecLin = inclusion.comp retraction := by
  exact Matrix.toLin'_toMatrix' _

private def sectionEquiv : lineBundle.sections ≃ₗ[R ℂ] line ℂ :=
  LinearEquiv.ofLinearMap
    (retraction.comp lineBundle.sections.subtype)
    (inclusion.codRestrict lineBundle.sections (by
      intro p
      refine ⟨inclusion p, ?_⟩
      rw [lineVec, LinearMap.comp_apply, retract]))
    (by
      apply LinearMap.ext
      exact retract)
    (by
      apply LinearMap.ext
      intro p
      apply Subtype.ext
      change inclusion (retraction p.val) = p.val
      exact (LinearMap.congr_fun lineVec p.val).symm.trans (section_id p))

private abbrev lineClass := projClass (R ℂ) (projectiveOf (R ℂ) (line ℂ))

private theorem forget_lineBundle : forget action (cls lineBundle) = lineClass := by
  rw [forget_cls]
  exact projClass_congr (R ℂ) sectionEquiv

end Cusp

namespace Cusp

private theorem mixed_class_ne (n j k : ℕ) (hn : 0 < n) :
    n • lineClass + j • freeClass (R ℂ) ≠ k • freeClass (R ℂ) := by
  intro h
  rw [← projPower_class (R ℂ) (line ℂ), ← projPower_class (R ℂ) (R ℂ),
    ← projPower_class (R ℂ) (R ℂ), ← projClass_add] at h
  obtain ⟨F, ⟨e⟩⟩ := proj_stable (R ℂ) h
  obtain ⟨iota, hiota, G, hG, hRG, ⟨eg⟩⟩ := proj_finite_complement (R ℂ) F
  let pack (m : ℕ) : ((Fin m → R ℂ) × (F.val × G)) ≃ₗ[R ℂ]
      ((Fin m ⊕ iota) → R ℂ) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ..) eg).trans
      (LinearEquiv.sumPiEquivProdPi (R ℂ) (Fin m) iota (fun _ => R ℂ)).symm
  let le : ((((Fin n → line ℂ) × (Fin j → R ℂ)) × F.val) × G) ≃ₗ[R ℂ]
      ((Fin n → line ℂ) × ((Fin j ⊕ iota) → R ℂ)) :=
    (LinearEquiv.prodAssoc ..).trans <|
      (LinearEquiv.prodAssoc ..).trans (LinearEquiv.prodCongr (LinearEquiv.refl ..) (pack j))
  let re : (((Fin k → R ℂ) × F.val) × G) ≃ₗ[R ℂ] ((Fin k ⊕ iota) → R ℂ) :=
    (LinearEquiv.prodAssoc ..).trans (pack k)
  exact no_free_mixed hn ⟨re.symm.trans ((e.symm.prodCongr (LinearEquiv.refl ..)).trans le)⟩

private abbrev reducedLine := reduceClass (R ℂ) lineClass

private theorem nsmul_reducedLine_ne_zero (n : ℕ) (hn : 0 < n) :
    n • reducedLine ≠ 0 := by
  intro hz
  have hm : n • lineClass ∈ AddSubgroup.zmultiples (freeClass (R ℂ)) :=
    (QuotientAddGroup.eq_zero_iff _).mp (by
      change reduceClass (R ℂ) (n • lineClass) = 0
      rw [map_nsmul]
      exact hz)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  cases m with
  | ofNat m =>
    exact mixed_class_ne n 0 m hn (by simpa using hm.symm)
  | negSucc m =>
    apply mixed_class_ne n (m + 1) 0 hn
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega, neg_zsmul, natCast_zsmul] at hm
    rw [← hm, neg_add_cancel, zero_nsmul]

private def lineHom : ℤ →ₗ[ℤ] ReducedGroup (R ℂ) :=
  (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight reducedLine

private theorem lineHom_injective : Function.Injective lineHom := by
  apply (LinearMap.ker_eq_bot).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  change z • reducedLine = 0 at hz
  cases z with
  | ofNat n =>
    by_cases h : n = 0
    · simp [h]
    · exfalso
      exact nsmul_reducedLine_ne_zero n (Nat.pos_of_ne_zero h) (by simpa using hz)
  | negSucc n =>
    exfalso
    apply nsmul_reducedLine_ne_zero (n + 1) (Nat.succ_pos _)
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, neg_zsmul, natCast_zsmul, neg_eq_zero] at hz
    exact hz

private theorem line_tensor_ne_zero :
    (1 : ℂ) ⊗ₜ[ℤ] reducedLine ≠ 0 := by
  haveI : Module.Flat ℤ ℂ := IsDedekindDomain.flat_iff_torsion_eq_bot.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) lineHom lineHom_injective
  intro h
  have h0 : (1 : ℂ) ⊗ₜ[ℤ] (1 : ℤ) = 0 :=
    hi (by simpa [lineHom] using h)
  have hn := congrArg (TensorProduct.rid ℤ ℂ) h0
  simpa using hn

private def obstruction : (ℂ ⊗[ℤ] K action) →ₗ[ℂ] ℂ ⊗[ℤ] ReducedGroup (R ℂ) :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id ((reduceClass (R ℂ)).comp (forget action)).toIntLinearMap

private theorem range_proper : pullbackRange action ≠ ⊤ := by
  have hker : pullbackRange action ≤ obstruction.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨E, hE, rfl⟩
    change obstruction _ = 0
    simp only [obstruction, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, reduced_forget_fromPoint E hE, TensorProduct.tmul_zero]
  intro h
  have hw : ((1 : ℂ) ⊗ₜ[ℤ] cls lineBundle) ∈ pullbackRange action := by simp [h]
  have hk := hker hw
  apply line_tensor_ne_zero
  have hz := LinearMap.mem_ker.mp hk
  change (1 : ℂ) ⊗ₜ[ℤ] reduceClass (R ℂ) (forget action (cls lineBundle)) = 0 at hz
  exact (congrArg (fun x => (1 : ℂ) ⊗ₜ[ℤ] reduceClass (R ℂ) x) forget_lineBundle).symm.trans hz

theorem disprove : ¬ (∀ (A : Test) [Algebra.FiniteType ℂ A] [IsReduced A] [Nontrivial A]
    (H : Grp Base), LocallyOfFiniteType H.X.hom → QuasiCompact H.X.hom →
    IsSeparated H.X.hom → ∀ (a : Action A H), Contraction a → pullbackRange a = ⊤) := by
  intro h
  apply range_proper
  apply h ring trivial _ _ _ action contraction
  · change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance
  · change QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance
  · change IsSeparated (𝟙 (Spec (CommRingCat.of ℂ)))
    infer_instance

end Cusp

end OMA.P_mo_485497

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485497.main) :=
  OMA.P_mo_485497.Cusp.disprove
