import OMAStatements.S_mo_56368
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/- The crux is that for every field k and every finite set I, if R is the
subring of k[t] consisting of polynomials whose coefficient of t is zero
and L is the R-submodule of k[t] consisting of polynomials whose coefficient
of t equals their constant coefficient, then there exists no R-linear
isomorphism from (Option I → R) to L × (I → R). -/

open Polynomial
open scoped BigOperators

noncomputable section
namespace OMA.Cusp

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

theorem line_not_unit {p : Polynomial k} (hp : p ∈ line k) : ¬ IsUnit p := by
  intro hu
  have hdeg := Polynomial.isUnit_iff_degree_eq_zero.mp hu
  have hc := Polynomial.eq_C_of_degree_eq_zero hdeg
  change p.coeff 1 = p.coeff 0 at hp
  have hz : p.coeff 0 = 0 := hp.symm.trans (by rw [hc]; simp)
  exact hu.ne_zero (by rw [hc, hz, map_zero])

private def coordinate {ι : Type u} (i : Option ι) :
    (line k × (ι → R k)) →ₗ[R k] Polynomial k :=
  match i with
  | none => (line k).subtype.comp (LinearMap.fst ..)
  | some j => (Algebra.linearMap (R k) _).comp ((LinearMap.proj j).comp (LinearMap.snd ..))

theorem not_stably_free {ι : Type u} [Fintype ι] :
    ¬ Nonempty ((Option ι → R k) ≃ₗ[R k] (line k × (ι → R k))) := by
  classical
  rintro ⟨e⟩
  let A : Matrix (Option ι) (Option ι) (Polynomial k) :=
    fun i j => coordinate k i (e (Pi.single j 1))
  have coord (v : Option ι → R k) :
      A.mulVec (fun j => (v j).val) = fun i => coordinate k i (e v) := by
    funext i
    have hv : (∑ j, v j • Pi.single j (1 : R k)) = v := by
      ext j
      simp [Pi.single_apply, Finset.sum_ite_eq', Pi.smul_apply]
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, scalar, Matrix.mulVec, dotProduct, A]
    exact Finset.sum_congr rfl (fun j _ => mul_comm ..)
  let F := A.mulVecLin
  have inRange (x : line k × (ι → R k)) :
      (fun i => coordinate k i x) ∈ LinearMap.range F := by
    refine ⟨fun j => (e.symm x j).val, ?_⟩
    rw [Matrix.mulVecLin_apply, coord, e.apply_symm_apply]
  have hsingle (j : Option ι) :
      Pi.single j (1 : Polynomial k) ∈ LinearMap.range F := by
    cases j with
    | none =>
      have hu : Pi.single (none : Option ι) (1 + X : Polynomial k) ∈ LinearMap.range F := by
        convert inRange (uLine k, 0) using 1
        funext i
        cases i <;> simp [coordinate, uLine, Pi.single_apply, Algebra.linearMap_apply]
      have hs : Pi.single (none : Option ι) (X ^ 2 : Polynomial k) ∈ LinearMap.range F := by
        convert inRange (sqLine k, 0) using 1
        funext i
        cases i <;> simp [coordinate, sqLine, Pi.single_apply, Algebra.linearMap_apply]
      convert (LinearMap.range F).add_mem ((LinearMap.range F).smul_mem (1 - X) hu) hs using 1
      funext i
      cases i <;> simp [Pi.single_apply] <;> ring
    | some j =>
      convert inRange (0, Pi.single j 1) using 1
      funext i
      cases i with
      | none => simp [coordinate, Pi.single_apply]
      | some i => by_cases hij : i = j <;> simp [coordinate, Pi.single_apply, hij]
  have hsurj : Function.Surjective A.mulVec := by
    intro w
    have hw : w ∈ LinearMap.range F := by
      have hsum : (∑ j, w j • Pi.single j (1 : Polynomial k)) = w := by
        ext j
        simp [Pi.single_apply, Finset.sum_ite_eq', Pi.smul_apply]
      rw [← hsum]
      exact Submodule.sum_mem _ fun j _ => (LinearMap.range F).smul_mem (w j) (hsingle j)
    exact hw
  apply line_not_unit k (p := A.det) _ ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hsurj))
  rw [← Matrix.det_transpose A, Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  apply (line k).toAddSubgroup.zsmul_mem
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (none : Option ι)), mul_comm]
  have hr : (∏ j ∈ Finset.univ.erase none, A j (σ j)) ∈ base k := by
    apply Subring.prod_mem
    intro j hj
    cases j with
    | none => simp at hj
    | some j => exact ((e (Pi.single (σ (some j)) 1)).2 j).property
  exact (line k).smul_mem (⟨_, hr⟩ : R k) (e (Pi.single (σ none) 1)).1.property

def baseAlg : Subalgebra k (Polynomial k) where
  __ := base k
  algebraMap_mem' a := by change (C a).coeff 1 = 0; simp

instance noeth : IsNoetherianRing (R k) := by
  let T : Set (Polynomial k) := {X ^ 2, X ^ 3}
  have hT : T.Finite := (Set.finite_singleton _).insert _
  have htwo : (X : Polynomial k) ^ 2 ∈ Algebra.adjoin k T :=
    Algebra.subset_adjoin (by simp [T])
  have hthree : (X : Polynomial k) ^ 3 ∈ Algebra.adjoin k T :=
    Algebra.subset_adjoin (by simp [T])
  have heq : Algebra.adjoin k T = baseAlg k := by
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
  haveI hft : Algebra.FiniteType k (Algebra.adjoin k T) := Algebra.FiniteType.adjoin_of_finite hT
  rw [heq] at hft
  exact Algebra.FiniteType.isNoetherianRing k (baseAlg k)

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

instance : Algebra (R k) k := (residueHom k).toAlgebra

instance finiteResidue : Module.Finite (R k) k := by
  apply Module.Finite.of_surjective (Algebra.linearMap (R k) k)
  intro a
  refine ⟨⟨C a, by change (C a).coeff 1 = 0; simp⟩, ?_⟩
  change (C a).coeff 0 = a
  simp

def residueMap (b : k) : Polynomial k →ₗ[R k] k where
  toFun p := p.coeff 1 - b * p.coeff 0
  map_add' p q := by simp only [coeff_add]; ring
  map_smul' r p := by
    have hr : r.val.coeff 1 = 0 := r.property
    simp only [RingHom.id_apply, scalar]
    rw [Algebra.smul_def (R := R k) (A := k)]
    change (r.val * p).coeff 1 - b * (r.val * p).coeff 0 =
      r.val.coeff 0 * (p.coeff 1 - b * p.coeff 0)
    simp only [coeff_mul_one, mul_coeff_zero, hr, zero_mul, add_zero]
    ring

theorem residueMap_surj (b : k) : Function.Surjective (residueMap k b) := by
  intro a
  refine ⟨C a * X, ?_⟩
  change (C a * X).coeff 1 - b * (C a * X).coeff 0 = a
  simp [coeff_C_mul]

open CategoryTheory

def inclBase : R k →ₗ[R k] Polynomial k where
  toFun r := r.val
  map_add' _ _ := rfl
  map_smul' r p := by change (r * p).val = r.val * p.val; rfl

def seqBase : ShortComplex (ModuleCat.{u} (R k)) :=
  ShortComplex.moduleCatMk (R := R k) (X₂ := Polynomial k) (inclBase k) (residueMap k 0) (by
    apply LinearMap.ext
    intro r
    change r.val.coeff 1 - 0 * r.val.coeff 0 = 0
    rw [zero_mul, sub_zero]
    exact r.property)

def seqLine : ShortComplex (ModuleCat.{u} (R k)) :=
  ShortComplex.moduleCatMk (R := R k) (X₂ := Polynomial k) (line k).subtype (residueMap k 1) (by
    apply LinearMap.ext
    intro r
    change r.val.coeff 1 - 1 * r.val.coeff 0 = 0
    rw [one_mul, sub_eq_zero]
    exact r.property)

theorem seqBase_shortExact : (seqBase k).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact (_ : _ → Polynomial k) (_ : Polynomial k → k)
    intro p
    change p.coeff 1 - 0 * p.coeff 0 = 0 ↔ ∃ r : R k, r.val = p
    simp only [zero_mul, sub_zero]
    exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.property⟩
  · exact Subtype.val_injective
  · exact residueMap_surj k 0

theorem seqLine_shortExact : (seqLine k).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact (_ : _ → Polynomial k) (_ : Polynomial k → k)
    intro p
    change p.coeff 1 - 1 * p.coeff 0 = 0 ↔ ∃ r : line k, r.val = p
    simp only [one_mul, sub_eq_zero]
    exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.property⟩
  · exact Subtype.val_injective
  · exact residueMap_surj k 1

end OMA.Cusp


section
open AlgebraicGeometry CategoryTheory OMA.S_mo_56368

namespace OMA.Cusp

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

private theorem exact_prod {S : ShortComplex (ModuleCat.{u} r)} (hS : S.ShortExact)
    [Module.Projective r S.X₃] : Nonempty (S.X₂ ≃ₗ[r] S.X₁ × S.X₃) := by
  obtain ⟨i, hi⟩ := Module.projective_lifting_property S.g.hom LinearMap.id hS.moduleCat_surjective_g
  exact ⟨(lequivProdOfRightSplitExact hS.moduleCat_injective_f
    hS.exact.moduleCat_range_eq_ker hi).symm⟩

private theorem proj_finite_complement (F : FGProj r) :
    ∃ (ι : Type u) (_ : Fintype ι) (G : Type u) (_ : AddCommGroup G) (_ : Module r G),
      Nonempty ((F.val × G) ≃ₗ[r] (ι → r)) := by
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

end OMA.Cusp

end

section
open AlgebraicGeometry CategoryTheory Limits Opposite OMA.S_mo_56368

namespace OMA.Cusp

universe u
variable (r : CommRingCat.{u})

private instance gammaPreservesZero : (moduleSpecΓFunctor (R := r)).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext x
    rfl

private theorem tilde_coherent [IsNoetherianRing r] (M : ModuleCat.{u} r) [Module.Finite r M] :
    IsCoherent (tilde (R := r) M) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := r) (M := M)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian
    (LinearMap.ker (Finsupp.linearCombination r ((↑) : ↥(s : Set M) → M)))
  let P := presentationTilde (R := r) M (s : Set M) hs (t : Set (↥(s : Set M) →₀ r)) ht
  constructor
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro i
  constructor
  · constructor
    change Finite (s : Set M)
    infer_instance
  · constructor
    change Finite (t : Set (↥(s : Set M) →₀ r))
    infer_instance

private theorem tilde_mono {M N : ModuleCat.{u} r} (f : M ⟶ N) [Mono f] :
    Mono (tilde.map (R := r) f) := by
  apply (modulesSpecToSheaf (R := r)).mono_of_mono_map
  apply (TopCat.Sheaf.forget _ _).mono_of_mono_map
  let F := TopCat.Sheaf.forget (ModuleCat r) (Spec r)
  let g := F.map ((modulesSpecToSheaf (R := r)).map (tilde.map f))
  suffices ∀ U, Mono (g.app U) from NatTrans.mono_of_mono_app g
  intro U
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  apply Subtype.ext
  funext z
  let p : PrimeSpectrum r := z.val
  letI : p.asIdeal.IsPrime := p.isPrime
  exact IsLocalizedModule.map_injective p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N)
    f.hom ((ModuleCat.mono_iff_injective f).mp ‹Mono f›)
    (congrArg (fun p => p.val z) h)

private theorem tilde_shortExact (S : ShortComplex (ModuleCat.{u} r)) (h : S.ShortExact) :
    (S.map (tilde.functor (r))).ShortExact := by
  have h' := (S.map (tilde.functor (r))).exact_and_epi_g_iff_g_is_cokernel.mpr
    ⟨CokernelCofork.mapIsColimit _ h.gIsCokernel (tilde.functor (r))⟩
  haveI := h.mono_f
  exact ShortComplex.ShortExact.mk' h'.1 (tilde_mono r S.f) h'.2

private def coherentTildeGammaIso (M : (Spec r).Modules) (hc : IsCoherent M) :
    tilde ((moduleSpecΓFunctor (R := r)).obj M) ≅ M := by
  have hqc : SheafOfModules.IsQuasicoherent.{u, u, u} M := by
    obtain ⟨q, _⟩ := hc.1
    exact SheafOfModules.QuasicoherentData.isQuasicoherent.{u, u, u, u} q
  exact @asIso (Spec r).Modules _ _ M (Scheme.Modules.fromTildeΓ (R := r) M)
    (@Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent r M hqc)

private def gammaComplex (S : ShortComplex (Spec r).Modules) : ShortComplex (ModuleCat.{u} r) :=
  @ShortComplex.map _ _ _ _ _ _ S (moduleSpecΓFunctor (R := r)) (gammaPreservesZero r)

private theorem gamma_shortExact (S : ShortComplex (Spec (r)).Modules)
    (h : S.ShortExact) (h₁ : IsCoherent S.X₁) (h₂ : IsCoherent S.X₂) (h₃ : IsCoherent S.X₃) :
    (gammaComplex r S).ShortExact := by
  apply ShortExact.reflects_shortExact_of_faithful (tilde.functor r)
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (coherentTildeGammaIso r S.X₁ h₁) (coherentTildeGammaIso r S.X₂ h₂)
      (coherentTildeGammaIso r S.X₃ h₃)
      (Scheme.Modules.fromTildeΓNatTrans.naturality S.f).symm
      (Scheme.Modules.fromTildeΓNatTrans.naturality S.g).symm).symm h

end OMA.Cusp

end

section
open AlgebraicGeometry CategoryTheory Limits Opposite OMA.S_mo_56368

namespace OMA.Cusp

universe u
variable (r : CommRingCat.{u})

private abbrev gamma := moduleSpecΓFunctor (R := r)

private abbrev awayMap (f : r) :=
  Spec.map (CommRingCat.ofHom (algebraMap r (Localization.Away f)))

private def gammaAway (M : ModuleCat.{u} r) (f : r) :
    LocalizedModule.Away f M ≃ₗ[Localization.Away f]
      (gamma (.of (Localization.Away f))).obj ((tilde M).restrict (awayMap r f)) := by
  let N := (gamma (.of (Localization.Away f))).obj ((tilde M).restrict (awayMap r f))
  letI : Module r N := Module.compHom N (algebraMap r (Localization.Away f))
  letI : IsScalarTower r (Localization.Away f) N := IsScalarTower.of_compHom ..
  have hU : awayMap r f ''ᵁ ⊤ = PrimeSpectrum.basicOpen f := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_localizationAway]
  let i := (tilde M).restrictAppIso (awayMap r f) ⊤
  let j := ((modulesSpecToSheaf (R := r)).obj (tilde M)).presheaf.mapIso
    (eqToIso (congrArg Opposite.op hU))
  let e₀ : Γ((tilde M).restrict (awayMap r f), ⊤) ≃+ Γ(tilde M, awayMap r f ''ᵁ ⊤) :=
    i.addCommGroupIsoToAddEquiv
  let i' : N ≃ₗ[r] Γ(tilde M, awayMap r f ''ᵁ ⊤) :=
    { __ := e₀
      map_smul' := fun a x => Scheme.Modules.restrictAppIso_smul_Spec _ a x }
  let e := i'.trans j.toLinearEquiv
  exact ((IsLocalizedModule.linearEquiv (.powers f) (LocalizedModule.mkLinearMap _ M)
    (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom).trans e.symm).extendScalarsOfIsLocalization
      (.powers f) (Localization.Away f)

private def restrict_free {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ X}
    [IsOpenImmersion g] [IsOpenImmersion h] (hle : g.opensRange ≤ h.opensRange)
    {M : X.Modules} {I : Type u} (e : M.restrict h ≅ SheafOfModules.free I) :
    M.restrict g ≅ SheafOfModules.free I := by
  let a := IsOpenImmersion.lift h g hle
  have ha : a ≫ h = g := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (a ≫ h) := ha ▸ ‹IsOpenImmersion g›
  haveI : IsOpenImmersion a := IsOpenImmersion.of_comp a h
  let F : SheafOfModules.{u} Z.ringCatSheaf ⥤ SheafOfModules.{u} Y.ringCatSheaf :=
    Scheme.Modules.restrictFunctor a
  letI : PreservesColimitsOfShape (Discrete I) F :=
    (Scheme.Modules.restrictAdjunction a).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let j : F.obj (SheafOfModules.free (R := Z.ringCatSheaf) I) ≅
      SheafOfModules.free (R := Y.ringCatSheaf) I :=
    (SheafOfModules.mapFreeIso F I (Scheme.Modules.restrictUnitIso a).symm).symm
  exact (Scheme.Modules.restrictFunctorCongr ha).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp a h).app M ≪≫ F.mapIso e ≪≫ j

private theorem tilde_locallyFree [IsNoetherianRing r] (M : ModuleCat.{u} r)
    [Module.Finite r M] [Module.Projective r M] : IsFiniteLocallyFree (tilde M) := by
  letI : Module.FinitePresentation r M := Module.finitePresentation_of_finite r M
  intro x
  let p : PrimeSpectrum r := x
  letI : p.asIdeal.IsPrime := p.isPrime
  haveI : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (Localization.AtPrime p.asIdeal)
  let A := Localization.Away f
  let V := LocalizedModule.Away f M
  haveI : Module.Free A V := hfree
  haveI : Module.Finite A V := Module.Finite.of_isLocalizedModule (.powers f)
    (Rₚ := A) (LocalizedModule.mkLinearMap _ M)
  let I := Module.Free.ChooseBasisIndex A V
  let n := Fintype.card I
  let b := (Module.Free.chooseBasis A V).reindex ((Fintype.equivFin I).trans Equiv.ulift.symm)
  let N := (tilde M).restrict (awayMap r f)
  let e := (gammaAway r M f).symm.trans b.repr
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := .of A) N) := by
    haveI : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor (awayMap r f) (tilde M)
    exact Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have i : N ≅ SheafOfModules.free (ULift.{u} (Fin n)) :=
    (asIso (Scheme.Modules.fromTildeΓ (R := .of A) N)).symm ≪≫ (tilde.functor (.of A)).mapIso e.toModuleIso ≪≫
      tildeFinsupp _
  let U : (Spec r).Opens := PrimeSpectrum.basicOpen f
  refine ⟨U, n, hf, ⟨restrict_free (g := U.ι) (h := awayMap r f) ?_ i⟩⟩
  rw [Scheme.Opens.opensRange_ι, Scheme.Hom.opensRange_localizationAway]

private theorem gamma_finite_projective [IsNoetherianRing r]
    (M : (Spec r).Modules) (hc : IsCoherent M) (hf : IsFiniteLocallyFree M) :
    Module.Finite r ((gamma r).obj M) ∧ Module.Projective r ((gamma r).obj M) := by
  let N := (gamma r).obj M
  let s : Set r := {f | Module.Finite (Localization.Away f) (LocalizedModule.Away f N) ∧
    Module.Free (Localization.Away f) (LocalizedModule.Away f N)}
  have hcover (x : PrimeSpectrum r) : ∃ f : s, x ∈ PrimeSpectrum.basicOpen f.val := by
    obtain ⟨U, n, hx, ⟨i⟩⟩ := hf x
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
    have he : (tilde N).restrict (awayMap r f) ≅ SheafOfModules.free (ULift.{u} (Fin n)) :=
      (Scheme.Modules.restrictFunctor (awayMap r f)).mapIso (coherentTildeGammaIso r M hc) ≪≫
        restrict_free (by
          rw [Scheme.Opens.opensRange_ι, Scheme.Hom.opensRange_localizationAway]
          exact hle) i
    let A := CommRingCat.of (Localization.Away f)
    let I := ULift.{u} (Fin n)
    let e : LocalizedModule.Away f N ≃ₗ[A] (I →₀ A) := (gammaAway r N f).trans
      (((gamma A).mapIso (he ≪≫ (tildeFinsupp I).symm)) ≪≫
        ((tilde.toTildeΓNatIso (R := A)).app (ModuleCat.of A (I →₀ A))).symm).toLinearEquiv
    exact ⟨⟨f, Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
      Module.Free.of_equiv e.symm⟩, hxf⟩
  have hspan : Ideal.span s = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro x _
    obtain ⟨f, hf⟩ := hcover x
    exact SetLike.le_def.mp (le_iSup_of_le f.val (le_iSup (fun _ : f.val ∈ s => PrimeSpectrum.basicOpen f.val) f.property)) hf
  haveI : Module.Finite r N := Module.Finite.of_localizationSpan s hspan fun f => f.property.1
  letI : Module.FinitePresentation r N := Module.finitePresentation_of_finite r N
  refine ⟨inferInstance, (Module.freeLocus_eq_univ_iff (R := r) (M := N)).mp ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨f, hxf⟩ := hcover x
  letI := f.property.2
  exact (Module.basicOpen_subset_freeLocus_iff (R := r) (M := N)).mpr
    (Module.Projective.of_free) hxf

end OMA.Cusp

end

namespace OMA.Cusp

open AlgebraicGeometry CategoryTheory OMA.S_mo_56368

universe u

private def cls {X : Scheme.{u}} (P : X.Modules → Prop) (M : X.Modules) (h : P M) :
    GrothendieckGroup P :=
  QuotientAddGroup.mk' (exactRelations P) (FreeAbelianGroup.of ⟨M, h⟩)

private theorem cls_exact {X : Scheme.{u}} {P : X.Modules → Prop}
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (a : P S.X₁) (b : P S.X₂) (c : P S.X₃) :
    cls P S.X₁ a - cls P S.X₂ b + cls P S.X₃ c = 0 := by
  unfold cls
  rw [← map_sub, ← map_add]
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact AddSubgroup.subset_closure ⟨S, hS, a, b, c, rfl⟩

private theorem inclusion_cls {X : Scheme.{u}} {P Q : X.Modules → Prop}
    (h : ∀ M, P M → Q M) (M : X.Modules) (hM : P M) :
    grothendieckInclusion h (cls P M hM) = cls Q M (h M hM) := by
  change QuotientAddGroup.mk' (exactRelations Q)
    (FreeAbelianGroup.map (fun M : {M // P M} => (⟨M.val, h M.val M.property⟩ : {M // Q M}))
      (FreeAbelianGroup.of ⟨M, hM⟩)) = cls Q M (h M hM)
  rw [FreeAbelianGroup.map_of_apply]
  rfl

private abbrev bundle {X : Scheme.{u}} (M : X.Modules) :=
  IsCoherent M ∧ IsFiniteLocallyFree M

section
variable (r : CommRingCat.{u}) [IsNoetherianRing r]

private def gammaProj {M : (Spec r).Modules} (h : bundle M) : FGProj r :=
  ⟨(gamma r).obj M, gamma_finite_projective r M h.1 h.2⟩

private abbrev projOf : ProjClass r →+ AddLocalization (⊤ : AddSubmonoid (ProjClass r)) :=
  (AddLocalization.addMonoidOf ⊤).toAddMonoidHom

private def gammaGroup : GrothendieckGroup (X := Spec r) bundle →+
    AddLocalization (⊤ : AddSubmonoid (ProjClass r)) := by
  let g := FreeAbelianGroup.lift fun M : {M : (Spec r).Modules // bundle M} =>
    projOf r (Quotient.mk (fgSetoid r) (gammaProj r M.property))
  refine QuotientAddGroup.lift _ g ((AddSubgroup.closure_le _).mpr ?_)
  rintro _ ⟨S, hS, a, b, c, rfl⟩
  obtain ⟨e⟩ := @exact_prod r _ (gammaComplex r S)
    (gamma_shortExact r S hS a.1 b.1 c.1) (gammaProj r c).property.2
  have he : Quotient.mk (fgSetoid r) (gammaProj r b) =
      Quotient.mk (fgSetoid r) (gammaProj r a) + Quotient.mk (fgSetoid r) (gammaProj r c) :=
    Quotient.sound ⟨e⟩
  change g _ = 0
  simp only [map_add, map_sub, g, FreeAbelianGroup.lift_apply_of]
  rw [he, map_add]
  abel

private theorem stable_of_cls_eq {M N : ModuleCat.{u} r}
    (hm : bundle (tilde M)) (hn : bundle (tilde N))
    (h : cls bundle (tilde M) hm = cls bundle (tilde N) hn) :
    ∃ (I : Type u) (_ : Fintype I), Nonempty ((M × (I → r)) ≃ₗ[r] (N × (I → r))) := by
  have onGenerator (T : (Spec r).Modules) (hT : bundle T) :
      gammaGroup r (cls bundle T hT) = projOf r (Quotient.mk (fgSetoid r) (gammaProj r hT)) := by
    let g : FreeAbelianGroup {T : (Spec r).Modules // bundle T} →+
        AddLocalization (⊤ : AddSubmonoid (ProjClass r)) :=
      FreeAbelianGroup.lift fun T => projOf r (Quotient.mk (fgSetoid r) (gammaProj r T.property))
    calc
      gammaGroup r (cls bundle T hT) = g (FreeAbelianGroup.of ⟨T, hT⟩) := rfl
      _ = _ := FreeAbelianGroup.lift_apply_of _ _
  have hh := (onGenerator (tilde M) hm).symm.trans
    ((congrArg (gammaGroup r) h).trans (onGenerator (tilde N) hn))
  obtain ⟨F, ⟨e⟩⟩ := proj_stable r (M := gammaProj r hm) (N := gammaProj r hn) hh
  let iM := ((tilde.toTildeΓNatIso (R := r)).app M).toLinearEquiv
  let iN := ((tilde.toTildeΓNatIso (R := r)).app N).toLinearEquiv
  let e' : (M × F.val) ≃ₗ[r] (N × F.val) :=
    (iM.prodCongr (LinearEquiv.refl ..)).trans
      (e.trans (iN.symm.prodCongr (LinearEquiv.refl ..)))
  obtain ⟨I, hI, G, hG, hRG, ⟨f⟩⟩ := proj_finite_complement r F
  letI := hG
  letI := hRG
  exact ⟨I, hI, ⟨(LinearEquiv.prodCongr (LinearEquiv.refl r M) f.symm).trans <|
    (LinearEquiv.prodAssoc r M F.val G).symm.trans <|
      (e'.prodCongr (LinearEquiv.refl r G)).trans <|
        (LinearEquiv.prodAssoc r N F.val G).trans <|
          LinearEquiv.prodCongr (LinearEquiv.refl r N) f⟩⟩

end

private theorem cusp_counterexample (k : Type u) [Field k] :
    ¬ Function.Injective
      (grothendieckInclusion (X := Spec (CommRingCat.of (R k))) (P := bundle)
        (Q := IsCoherent) fun _ h => h.1) := by
  intro h
  let r := CommRingCat.of (R k)
  let B := ModuleCat.of r (R k)
  let L := ModuleCat.of r (line k)
  let S := ModuleCat.of r (Polynomial k)
  let K := ModuleCat.of r k
  have hB : bundle (tilde B) := ⟨tilde_coherent r B, tilde_locallyFree r B⟩
  have hL : bundle (tilde L) := ⟨tilde_coherent r L, tilde_locallyFree r L⟩
  have hS : IsCoherent (tilde S) := tilde_coherent r S
  have hK : IsCoherent (tilde K) := tilde_coherent r K
  have h₁ := cls_exact _
    (tilde_shortExact r (seqBase k) (seqBase_shortExact k)) hB.1 hS hK
  have h₂ := cls_exact _
    (tilde_shortExact r (seqLine k) (seqLine_shortExact k)) hL.1 hS hK
  change cls IsCoherent (tilde B) hB.1 - cls IsCoherent (tilde S) hS +
    cls IsCoherent (tilde K) hK = 0 at h₁
  change cls IsCoherent (tilde L) hL.1 - cls IsCoherent (tilde S) hS +
    cls IsCoherent (tilde K) hK = 0 at h₂
  have hG : cls IsCoherent (tilde B) hB.1 = cls IsCoherent (tilde L) hL.1 := by
    have hh := h₁.trans h₂.symm
    exact sub_left_inj.mp (add_right_cancel hh)
  have hK₀ : cls bundle (tilde B) hB = cls bundle (tilde L) hL := by
    apply h
    rw [inclusion_cls, inclusion_cls]
    exact hG
  obtain ⟨I, hI, ⟨e⟩⟩ := stable_of_cls_eq r hB hL hK₀
  letI := hI
  exact not_stably_free k ⟨(LinearEquiv.piOptionEquivProd (R k)).trans e⟩

end OMA.Cusp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56368.main) := by
  intro h
  exact OMA.Cusp.cusp_counterexample (ULift (ZMod 2))
    (h (AlgebraicGeometry.Spec (CommRingCat.of (OMA.Cusp.R (ULift (ZMod 2))))))
