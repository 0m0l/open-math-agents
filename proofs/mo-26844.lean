import OMAStatements.S_mo_26844
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-
Crux.
For every finite field k, every nonempty smooth projective curve X over k
with structure map s, every coherent module sheaf F on X ×ₖ Spec (AlgebraicClosure k),
every isomorphism e from the pullback of F along coefficient Frobenius to F,
every finite affine open cover U of X with all pairwise intersections principal
in each chart, every index i of U, and every section v of F over the inverse
image of U i, there is a positive integer n such that the nth iterate of the
section automorphism induced by e and coefficient Frobenius sends v to v.
-/

namespace OMA

open Function Polynomial
open scoped Polynomial BigOperators TensorProduct
noncomputable section

universe u v
variable {k : Type u} [Field k] [Fintype k]
variable {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure k) V]

private abbrev K (k : Type u) [Field k] := AlgebraicClosure k
private abbrev sigma (k : Type u) [Field k] [Fintype k] :=
  (FiniteField.frobeniusAlgHom k (K k)).toRingHom

private theorem fixed_root_count [DecidableEq (K k)] (n : ℕ) (hn : 0 < n) :
    let Q : (K k)[X] := X ^ (Fintype.card k ^ n) - X
    Q.roots.toFinset.card = Fintype.card k ^ n := by
  dsimp only
  obtain ⟨p, hc, _, _, _⟩ := FiniteField.card' k
  letI : CharP k p := hc
  letI : CharP (K k) p := charP_of_injective_algebraMap' k p
  have hpd : p ∣ Fintype.card k := by
    exact (CharP.cast_eq_zero_iff k p _).mp (FiniteField.cast_card_eq_zero k)
  have hsep : (X ^ (Fintype.card k ^ n) - X : (K k)[X]).Separable :=
    galois_poly_separable p _ (dvd_pow hpd hn.ne')
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree,
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hn.ne' Fintype.one_lt_card]

private theorem iterate_smul
    (T : V →ₛₗ[sigma k] V) (n : ℕ) (a : K k) (v : V) :
    T^[n] (a • v) = a ^ (Fintype.card k ^ n) • T^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T.map_smulₛₗ]
    change (a ^ (Fintype.card k ^ n)) ^ Fintype.card k • T (T^[n] v) = _
    rw [← pow_mul, ← pow_succ]

set_option maxRecDepth 1024 in
private theorem span_fixed_of_periodic
    (T : V →ₛₗ[sigma k] V) (hT : ∀ v : V, ∃ n > 0, T^[n] v = v) :
    Submodule.span (K k) {v : V | T v = v} = ⊤ := by
  classical
  -- A functional annihilating the fixed vectors must annihilate every periodic vector.
  let S := Submodule.span (K k) {v : V | T v = v}
  change S = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro v
  by_contra hv
  obtain ⟨l, hlv, hsl⟩ := S.exists_dual_map_eq_bot_of_notMem hv inferInstance
  obtain ⟨n, hn, ht⟩ := hT v
  let q := Fintype.card k
  let Q : (K k)[X] := X ^ (q ^ n) - X
  let P : (K k)[X] := ∑ j ∈ Finset.range n, C (l (T^[j] v)) * X ^ (q ^ j)
  have hq : 1 < q := Fintype.one_lt_card
  have hQ : Q ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn.ne' hq
  have hcoeff : P.coeff 1 = l v := by
    dsimp [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hpow : 1 < q ^ j := Nat.one_lt_pow hj0 hq
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hpow.ne]
    · exact fun h => (h (Finset.mem_range.mpr hn)).elim
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hlv hcoeff.symm
  have hdegree : P.natDegree ≤ q ^ (n - 1) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.pow_le_pow_right (by omega) (by simpa using Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
  -- The sums over the orbit give fixed vectors for all roots of Q.
  have hroot : Q.roots.toFinset ⊆ P.roots.toFinset := by
    intro a ha
    have ha' : a ^ (q ^ n) = a := by
      have h := (Polynomial.mem_roots hQ).mp (Multiset.mem_toFinset.mp ha)
      simpa [Q, Polynomial.IsRoot, sub_eq_zero] using h
    let w := ∑ j ∈ Finset.range n, T^[j] (a • v)
    have hw : T w = w := by
      calc
        T w = ∑ j ∈ Finset.range n, T (T^[j] (a • v)) := map_sum T _ _
        _ = w := by
          simp only [w, ← Function.iterate_succ_apply']
          have hlast : T^[n] (a • v) = a • v := by
            rw [iterate_smul, ha', ht]
          have heq := (Finset.sum_range_succ' (fun j => T^[j] (a • v)) n).symm.trans
            (Finset.sum_range_succ (fun j => T^[j] (a • v)) n)
          rw [hlast] at heq
          exact add_right_cancel heq
    have hmem : w ∈ S := Submodule.subset_span hw
    have hwzero : l w = 0 := by
      have : l w ∈ S.map l := Submodule.mem_map_of_mem hmem
      rw [hsl] at this
      simpa only [Submodule.mem_bot] using this
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    have he : P.eval a = l w := by
      simp only [P, w, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum,
        iterate_smul, map_smul, smul_eq_mul, mul_comm, q]
    exact he.trans hwzero
  have hcard := Finset.card_le_card hroot
  rw [fixed_root_count n hn] at hcard
  have hbound := (Multiset.toFinset_card_le (m := P.roots)).trans (Polynomial.card_roots' P)
  have hlt : q ^ (n - 1) < q ^ n := Nat.pow_lt_pow_right hq (by omega)
  exact (not_le_of_gt hlt) (hcard.trans (hbound.trans hdegree))

private theorem periodic_semilinear [Module.Finite (K k) V]
    (T : V →ₛₗ[sigma k] V) (hT : Injective T) (v : V) :
    ∃ n > 0, T^[n] v = v := by
  classical
  let I := Fin (Module.finrank (K k) V)
  let b : Module.Basis I (K k) V := Module.finBasis (K k) V
  -- The coordinates of v and the matrix of T generate a finite field.
  let S : Set (K k) :=
    Set.range (fun ij : I × I => b.repr (T (b ij.1)) ij.2) ∪
    Set.range (fun i : I => b.repr v i)
  let L := IntermediateField.adjoin k S
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Finite S := hS.to_subtype
  letI : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Finite L := Module.finite_of_finite k
  let W := {x : V // ∀ i : I, b.repr x i ∈ L}
  let coordinates : W → (I → L) :=
    fun x i => ⟨b.repr x.1 i, x.2 i⟩
  have hcoord : Injective coordinates := by
    intro x y h
    apply Subtype.ext
    apply b.repr.injective
    ext i
    exact congrArg Subtype.val (congrFun h i)
  letI : Finite W := Finite.of_injective coordinates hcoord
  have step (x : W) (i : I) : b.repr (T x.1) i ∈ L := by
    have hTx : T x.1 = ∑ j : I, sigma k (b.repr x.1 j) • T (b j) := by
      conv_lhs => rw [← b.sum_repr x.1]
      rw [map_sum]
      simp_rw [T.map_smulₛₗ]
    rw [hTx, map_sum, Finsupp.finsetSum_apply]
    apply L.sum_mem
    intro j _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change (b.repr x.1 j) ^ Fintype.card k * b.repr (T (b j)) i ∈ L
    exact L.mul_mem (pow_mem (x.2 j) (Fintype.card k)) <|
      IntermediateField.subset_adjoin k S (Or.inl ⟨(j, i), rfl⟩)
  let T' : W → W := fun x => ⟨T x.1, step x⟩
  have hT' : Injective T' := fun _ _ h => Subtype.ext (hT (congrArg Subtype.val h))
  let v' : W := ⟨v, fun i => IntermediateField.subset_adjoin k S (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨n, hn, heq⟩ := Function.mem_periodicPts.mp (hT'.mem_periodicPts v')
  have hcomm : Function.Semiconj (fun x : W => x.1) T' (T : V → V) := fun _ => rfl
  exact ⟨n, hn, (heq.map hcomm).isFixedPt⟩

private theorem exists_basis_fixed_of_periodic
    (T : V →ₛₗ[sigma k] V) (hT : ∀ v : V, ∃ n > 0, T^[n] v = v) :
    ∃ (I : Type v) (b : Module.Basis I (K k) V), ∀ i : I, T (b i) = b i := by
  classical
  let S : Set V := {v | T v = v}
  have h0 : LinearIndepOn (K k) id (∅ : Set V) := linearIndepOn_empty _ _
  let s := h0.extend (Set.empty_subset S)
  have hs : s ⊆ S := h0.extend_subset _
  have hi : LinearIndependent (K k) (fun x : s => (x : V)) :=
    (h0.linearIndepOn_extend _).linearIndependent
  have hspan : Submodule.span (K k) (Set.range fun x : s => (x : V)) = ⊤ := by
    rw [Subtype.range_coe, h0.span_extend_eq_span (Set.empty_subset S)]
    exact span_fixed_of_periodic T hT
  exact ⟨s, Module.Basis.mk hi hspan.ge, fun i => by simpa only [Module.Basis.mk_apply] using (show T (i : V) = i from hs i.2)⟩

private theorem exists_basis_fixed [Module.Finite (K k) V]
    (T : V →ₛₗ[sigma k] V) (hT : Injective T) :
    ∃ (I : Type v) (b : Module.Basis I (K k) V), ∀ i : I, T (b i) = b i :=
  exists_basis_fixed_of_periodic T (periodic_semilinear T hT)

private theorem frobenius_fixed_iff (a : K k) :
    sigma k a = a ↔ ∃ z : k, algebraMap k (K k) z = a := by
  classical
  let Q : k[X] := X ^ Fintype.card k - X
  have hdeg : Q.natDegree = Fintype.card k :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card
  have hroots : Q.roots.card = Q.natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, hdeg]
    exact Finset.card_univ
  have heq := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (algebraMap k (K k)).injective hroots
  constructor
  · intro h
    have ha : a ∈ (Q.map (algebraMap k (K k))).roots := by
      rw [show Q.map (algebraMap k (K k)) = X ^ Fintype.card k - X by simp [Q]]
      apply (Polynomial.mem_roots
        (FiniteField.X_pow_card_sub_X_ne_zero (K k) Fintype.one_lt_card)).mpr
      change a ^ Fintype.card k = a at h
      simpa only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] using h
    rw [← heq] at ha
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp ha
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact (FiniteField.frobeniusAlgHom k (K k)).commutes z

private theorem repr_frobenius {I : Type*}
    (T : V →ₛₗ[sigma k] V) (b : Module.Basis I (K k) V)
    (hb : ∀ i, T (b i) = b i) (x : V) (i : I) :
    b.repr (T x) i = sigma k (b.repr x i) := by
  classical
  let phi : K k →ₛₗ[sigma k] K k :=
    { toFun := sigma k
      map_add' := map_add _
      map_smul' := fun a c => map_mul _ a c }
  let left : V →ₛₗ[sigma k] (I →₀ K k) := b.repr.toLinearMap.comp T
  let right : V →ₛₗ[sigma k] (I →₀ K k) :=
    (Finsupp.mapRange.linearMap phi).comp b.repr.toLinearMap
  have h : left = right := by
    apply b.ext
    intro j
    simp only [left, right, LinearMap.comp_apply, LinearEquiv.coe_coe, hb, Module.Basis.repr_self]
    ext l
    change Finsupp.single j (1 : K k) l = (sigma k) (Finsupp.single j (1 : K k) l)
    by_cases h : j = l <;> simp [Finsupp.single_apply, h]
  exact congrArg (fun f : V →ₛₗ[sigma k] (I →₀ K k) => f x i) h

section ScalarRestriction

variable [Module k V] [IsScalarTower k (K k) V]

private def fixedVectors (T : V →ₛₗ[sigma k] V) : Submodule k V where
  carrier := {v | T v = v}
  zero_mem' := map_zero T
  add_mem' := by
    intro x y hx hy
    change T x = x at hx
    change T y = y at hy
    change T (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' := by
    intro a x hx
    change T x = x at hx
    change T (a • x) = a • x
    rw [← algebraMap_smul (K k) a, T.map_smulₛₗ]
    change (FiniteField.frobeniusAlgHom k (K k)) (algebraMap k (K k) a) • T x = _
    rw [AlgHom.commutes, hx]

private def fixedVectorsComparison (T : V →ₛₗ[sigma k] V) :
    (K k ⊗[k] fixedVectors T) →ₗ[K k] V :=
  (fixedVectors T).subtype.liftBaseChange (K k)

private theorem fixed_vectors_base_change
    (T : V →ₛₗ[sigma k] V) (hT : ∀ v : V, ∃ n > 0, T^[n] v = v) :
    Bijective (fixedVectorsComparison T) := by
  classical
  obtain ⟨I, b, hb⟩ := exists_basis_fixed_of_periodic T hT
  let S := fixedVectors T
  let bs : I → S := fun i => ⟨b i, hb i⟩
  have hind : LinearIndependent k bs :=
    (b.linearIndependent.restrict_scalars' k).of_comp S.subtype
  have hspan : Submodule.span k (Set.range bs) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    let liftScalar (a : K k) : k :=
      if h : ∃ z : k, algebraMap k (K k) z = a then h.choose else 0
    have hlift (a : K k) (h : ∃ z : k, algebraMap k (K k) z = a) :
        algebraMap k (K k) (liftScalar a) = a := by
      simpa only [liftScalar, dif_pos h] using h.choose_spec
    have hzero : liftScalar 0 = 0 :=
      (algebraMap k (K k)).injective ((hlift 0 ⟨0, map_zero _⟩).trans (map_zero _).symm)
    let coeff := Finsupp.mapRange liftScalar hzero (b.repr (w : V))
    have hcoeff (i : I) : algebraMap k (K k) (coeff i) = b.repr (w : V) i := by
      apply hlift
      apply (frobenius_fixed_iff _).mp
      rw [← repr_frobenius T b hb, show T (w : V) = w from w.2]
    rw [← Finsupp.range_linearCombination k]
    refine ⟨coeff, Subtype.ext ?_⟩
    apply b.ext_elem_iff.mpr
    have aux (f : I →₀ k) (i : I) :
        b.repr ((Finsupp.linearCombination k bs f : S) : V) i = algebraMap k (K k) (f i) := by
      refine Finsupp.induction_linear f (by simp) ?_ ?_
      · intro a c ha hc
        simp [ha, hc]
      · intro j a
        rw [Finsupp.linearCombination_single]
        change b.repr (a • b j) i = _
        rw [← algebraMap_smul (K k) a, map_smul, Finsupp.smul_apply, b.repr_self]
        by_cases h : j = i <;> simp [Finsupp.single_apply, h]
    exact fun i => (aux coeff i).trans (hcoeff i)
  let baseBasis : Module.Basis I k S := Module.Basis.mk hind hspan.ge
  let e : (K k ⊗[k] S) ≃ₗ[K k] V := (baseBasis.baseChange (K k)).repr.trans b.repr.symm
  have he : fixedVectorsComparison T = e.toLinearMap := by
    apply (baseBasis.baseChange (K k)).ext
    intro i
    rw [Module.Basis.baseChange_apply]
    have hbase : baseBasis i = bs i := by simp [baseBasis]
    rw [hbase]
    have he' : e ((1 : K k) ⊗ₜ[k] bs i) = b i := by
      rw [← hbase, ← Module.Basis.baseChange_apply]
      change b.repr.symm ((baseBasis.baseChange (K k)).repr ((baseBasis.baseChange (K k)) i)) = b i
      rw [Module.Basis.repr_self, Module.Basis.repr_symm_single, one_smul]
    change _ = e ((1 : K k) ⊗ₜ[k] bs i)
    rw [he']
    rw [fixedVectorsComparison, LinearMap.liftBaseChange_one_tmul]
    rfl
  rw [he]
  exact e.bijective

end ScalarRestriction

section AffineKernel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

private abbrev evalSpec (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (Spec R).Modules ⥤ ModuleCat R :=
  SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U) ⋙
    ModuleCat.restrictScalars (algebraMap R Γ(Spec R,U))

private instance (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    PreservesFiniteLimits (evalSpec R U) := by
  let F : (Spec R).Modules ⥤ ModuleCat.{u} Γ(Spec R,U) :=
    SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)
  let G : ModuleCat.{u} Γ(Spec R,U) ⥤ ModuleCat.{u} R :=
    ModuleCat.restrictScalars (algebraMap R Γ(Spec R,U))
  have hF : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)))
  letI : PreservesLimitsOfSize.{0,0} G :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R Γ(Spec R,U))).rightAdjoint_preservesLimits
  have hG : PreservesFiniteLimits G := PreservesLimitsOfSize0.preservesFiniteLimits G
  change PreservesFiniteLimits (F ⋙ G)
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ F G hF hG

private instance (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (evalSpec R U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private def evaluatedKernel {D : Type*} [Category D] [HasZeroMorphisms D] {R : Type*} [Ring R]
    {M N : D} (E : D ⥤ ModuleCat R) (f : M ⟶ N)
    [HasKernel f] [PreservesLimit (parallelPair f 0) E] [E.PreservesZeroMorphisms] :
    E.obj (kernel f) ≃ₗ[R] (E.map f).hom.ker :=
  ((PreservesKernel.iso E f) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

private theorem evaluatedKernel_apply {D : Type*} [Category D] [HasZeroMorphisms D]
    {R : Type*} [Ring R] {M N : D} (E : D ⥤ ModuleCat R) (f : M ⟶ N)
    [HasKernel f] [PreservesLimit (parallelPair f 0) E] [E.PreservesZeroMorphisms]
    (v : E.obj (kernel f)) :
    (evaluatedKernel E f v).val = E.map (kernel.ι f) v := by
  have h : (PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer _).hom ≫
      ModuleCat.ofHom ((E.map f).hom.ker.subtype) = E.map (kernel.ι f) := by
    change ((PreservesKernel.iso E f).hom ≫ (ModuleCat.kernelIsoKer _).hom) ≫ _ = _
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom,
      kernelComparison_comp_ι]
  exact congrArg (fun g : E.obj (kernel f) ⟶ E.obj M => g v) h

set_option maxHeartbeats 1000000 in
private theorem isLocalizing_kernel {R : CommRingCat.{u}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (hM : IsLocalizing (modulesSpecToSheaf.obj M))
    (hN : IsLocalizing (modulesSpecToSheaf.obj N)) :
    IsLocalizing (modulesSpecToSheaf.obj (kernel f)) := by
  intro r
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let i : Opposite.op (⊤ : (Spec R).Opens) ⟶ Opposite.op U := U.leTop.op
  let a := ((modulesSpecToSheaf.obj M).obj.map i).hom
  let b := ((modulesSpecToSheaf.obj N).obj.map i).hom
  let c := ((modulesSpecToSheaf.obj (kernel f)).obj.map i).hom
  let f₀ := ((modulesSpecToSheaf.map f).hom.app (.op ⊤)).hom
  let f₁ := ((modulesSpecToSheaf.map f).hom.app (.op U)).hom
  let S := Submonoid.powers r
  letI : IsLocalizedModule S a := hM r
  letI : IsLocalizedModule S b := hN r
  have hn : f₁.comp a = b.comp f₀ := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun g : (evalSpec R ⊤).obj M ⟶ (evalSpec R U).obj N => g x)
      ((modulesSpecToSheaf.map f).hom.naturality i)
  have hm : IsLocalizedModule.map S a b f₀ = f₁ := by
    apply IsLocalizedModule.linearMap_ext S a b
    exact (IsLocalizedModule.map_comp S a b f₀).trans hn.symm
  let e := evaluatedKernel (evalSpec R ⊤) f
  let e' := evaluatedKernel (evalSpec R U) f
  let K := a.restrict (show ∀ x ∈ f₀.ker, a x ∈ f₁.ker by
    intro x hx
    change f₁ (a x) = 0
    rw [show f₁ (a x) = b (f₀ x) from LinearMap.congr_fun hn x,
      LinearMap.mem_ker.mp hx, b.map_zero])
  let L := LinearMap.toKerIsLocalized S a b f₀
  letI : Module Γ(Spec R,U) ↑((modulesSpecToSheaf.obj M).obj.obj (.op U)) :=
    inferInstanceAs (Module Γ(Spec R,U) Γ(M,U))
  letI : Module Γ(Spec R,U) ↑((modulesSpecToSheaf.obj N).obj.obj (.op U)) :=
    inferInstanceAs (Module Γ(Spec R,U) Γ(N,U))
  letI : IsScalarTower R Γ(Spec R,U) ↑((modulesSpecToSheaf.obj M).obj.obj (.op U)) :=
    inferInstanceAs (IsScalarTower R Γ(Spec R,U) Γ(M,U))
  letI : IsScalarTower R Γ(Spec R,U) ↑((modulesSpecToSheaf.obj N).obj.obj (.op U)) :=
    inferInstanceAs (IsScalarTower R Γ(Spec R,U) Γ(N,U))
  letI : IsLocalizedModule S L :=
    LinearMap.toKerLocalized_isLocalizedModule (S := Γ(Spec R,U)) S a b f₀
  let e₀ := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hm)
  have hK : K = e₀.toLinearMap.comp L := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  letI : IsLocalizedModule S K := hK.symm ▸ IsLocalizedModule.of_linearEquiv S L e₀
  have hc : e'.toLinearMap.comp c = K.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (e' (c x)).val = a (e x).val
    erw [evaluatedKernel_apply (evalSpec R U) f, evaluatedKernel_apply (evalSpec R ⊤) f]
    exact congrArg (fun g : (evalSpec R ⊤).obj (kernel f) ⟶ (evalSpec R U).obj M => g x)
      ((modulesSpecToSheaf.map (kernel.ι f)).hom.naturality i)
  change IsLocalizedModule S c
  apply (IsLocalizedModule.comp_iff_of_bijective_left S (f := c)
    e'.toLinearMap e'.bijective).1
  have hloc : IsLocalizedModule S (K.comp e.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right S K e
  exact hc.symm ▸ hloc

private theorem isQuasicoherent_kernel_on_spec {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (kernel f).IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
  rw [isIso_fromTildeΓ_iff_isLocalizing]
  exact isLocalizing_kernel f
    ((isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance)
    ((isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance)

end AffineKernel

section SpecPullbackComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry ChangeOfRings

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

private def specPushforwardGammaIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom := by
  refine NatIso.ofComponents (fun M => ?_) (fun f => ?_)
  · refine LinearEquiv.toModuleIso
      ({ AddEquiv.refl Γ(M, (⊤ : (Spec B).Opens)) with map_smul' := ?_ } :
        ((Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor).obj M) ≃ₗ[A]
          ((moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom).obj M))
    intro r x
    let y : Γ(M, (⊤ : (Spec B).Opens)) := x
    change (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv r) • y =
      (Scheme.ΓSpecIso B).inv (φ r) • y
    have h := congrArg (fun f : A ⟶ Γ(Spec B,⊤) => f r)
      (Scheme.ΓSpecIso_inv_naturality φ)
    exact congrArg (fun b : Γ(Spec B,⊤) => b • y) h.symm
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def specPullbackEquivalence (N : (Spec A).Modules) (M : (Spec B).Modules) :
    ((Scheme.Modules.pullback (Spec.map φ)).obj
        ((tilde.functor A).obj (moduleSpecΓFunctor.obj N)) ⟶ M) ≃
      (((ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj N)) ⟶
        moduleSpecΓFunctor.obj M) :=
  (((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (specPushforwardGammaIso φ)).homEquiv _ _ |>.trans
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm

private theorem specPullbackEquivalence_apply_one_tmul
    {N : (Spec A).Modules} {M : (Spec B).Modules}
    (i : N ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj M)
    (x : moduleSpecΓFunctor.obj N) :
    (specPullbackEquivalence φ N M
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).symm
        (N.fromTildeΓ ≫ i))) ((1 : B) ⊗ₜ[A,φ.hom] x) = i.app ⊤ x := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let til := tilde.adjunction (R := A)
  let h := (adj.homEquiv _ _).symm (N.fromTildeΓ ≫ i)
  let l := specPullbackEquivalence φ N M h
  change l ((1 : B) ⊗ₜ[A,φ.hom] x) = _
  refine (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := φ.hom) l x).symm.trans ?_
  change ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
    (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm _)) x = _
  rw [Equiv.apply_symm_apply]
  let Q := moduleSpecΓFunctor.obj N
  let I := specPushforwardGammaIso φ
  let P := (Scheme.Modules.pushforward (Spec.map φ)).obj M
  have h₁ : adj.homEquiv ((tilde.functor A).obj Q) M h = N.fromTildeΓ ≫ i :=
    Equiv.apply_symm_apply _ _
  have h₂ : (til.comp adj).homEquiv Q M h =
      til.homEquiv Q P (N.fromTildeΓ ≫ i) := by
    rw [Adjunction.comp_homEquiv]
    exact congrArg (til.homEquiv Q P) h₁
  have h₃ : til.homEquiv Q N N.fromTildeΓ = 𝟙 Q := by
    change til.homEquiv Q N (til.counit.app N) = 𝟙 Q
    rw [← til.homEquiv_symm_id N]
    exact Equiv.apply_symm_apply _ _
  have hh : ((til.comp adj).ofNatIsoRight I).homEquiv Q M h =
      moduleSpecΓFunctor.map i ≫ I.hom.app M := calc
    _ = (til.comp adj).homEquiv Q M h ≫ I.hom.app M :=
      Adjunction.homEquiv_ofNatIsoRight_apply _ _ _
    _ = til.homEquiv Q P (N.fromTildeΓ ≫ i) ≫ I.hom.app M :=
      congrArg (· ≫ I.hom.app M) h₂
    _ = _ := by
      have hh₃ := til.homEquiv_naturality_right (X := Q) N.fromTildeΓ i
      rw [h₃, Category.id_comp] at hh₃
      exact congrArg (· ≫ I.hom.app M) hh₃
  exact congrArg (fun z : Q ⟶ (moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom).obj M =>
    z x) hh


private theorem isIso_of_specPullbackEquivalence_isIso
    {N : (Spec A).Modules} {M : (Spec B).Modules} [N.IsQuasicoherent] [M.IsQuasicoherent]
    (i : N ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj M)
    [hl : IsIso (specPullbackEquivalence φ N M
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).symm
        (N.fromTildeΓ ≫ i)))] :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).symm i) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let adj₁ := ((tilde.adjunction (R := A)).comp adj).ofNatIsoRight
    (specPushforwardGammaIso φ)
  let adj₂ := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := B))
  let h := (adj.homEquiv _ _).symm (N.fromTildeΓ ≫ i)
  let l := specPullbackEquivalence φ N M h
  let x := moduleSpecΓFunctor.obj N
  let α := adj₁.leftAdjointUniq adj₂
  let β := (tilde.adjunction (R := B)).counit.app M
  have he : h = α.hom.app x ≫ (tilde.functor B).map l ≫ β := by
    let d := (tilde.functor B).map l ≫ β
    have h₁ : adj₁.homEquiv x M (α.hom.app x ≫ d) = adj₂.homEquiv x M d := calc
      _ = adj₁.homEquiv x _ (α.hom.app x) ≫ _ :=
        adj₁.homEquiv_naturality_right (α.hom.app x) d
      _ = adj₂.unit.app x ≫ _ := by
        rw [adj₁.homEquiv_leftAdjointUniq_hom_app adj₂ x]
      _ = _ := (adj₂.homEquiv_unit x M d).symm
    have h₂ : (tilde.adjunction (R := B)).homEquiv _ M d = l := calc
      _ = l ≫ (tilde.adjunction (R := B)).homEquiv _ M β :=
        (tilde.adjunction (R := B)).homEquiv_naturality_left l β
      _ = _ := by
        have hβ : (tilde.adjunction (R := B)).homEquiv _ M β = 𝟙 _ := by
          change (tilde.adjunction (R := B)).homEquiv _ M
            ((tilde.adjunction (R := B)).counit.app M) = 𝟙 _
          rw [← (tilde.adjunction (R := B)).homEquiv_symm_id M]
          exact Equiv.apply_symm_apply _ _
        rw [hβ, Category.comp_id]
    have h₃ : adj₂.homEquiv x M d = adj₁.homEquiv x M h := by
      change (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
        ((tilde.adjunction (R := B)).homEquiv _ M d) = _
      rw [h₂]
      exact ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).apply_symm_apply _
    exact (adj₁.homEquiv x M).injective (h₁.trans h₃).symm
  letI : IsIso l := hl
  letI : IsIso β := show IsIso M.fromTildeΓ from inferInstance
  haveI : IsIso (α.hom.app x) := (α.app x).isIso_hom
  haveI : IsIso ((tilde.functor B).map l) := Functor.map_isIso _ _
  have hl' : IsIso (α.hom.app x ≫ (tilde.functor B).map l ≫ β) :=
    IsIso.comp_isIso' (show IsIso (α.hom.app x) from inferInstance)
      (IsIso.comp_isIso' (show IsIso ((tilde.functor B).map l) from inferInstance)
        (show IsIso β from inferInstance))
  haveI : IsIso h := he.symm ▸ hl'
  haveI : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ _).1 inferInstance
  haveI : IsIso ((Scheme.Modules.pullback (Spec.map φ)).map N.fromTildeΓ) :=
    Functor.map_isIso _ _
  have hc : (Scheme.Modules.pullback (Spec.map φ)).map N.fromTildeΓ ≫
      (adj.homEquiv _ _).symm i = h :=
    (adj.homEquiv_naturality_left_symm N.fromTildeΓ i).symm
  apply (isIso_comp_left_iff ((Scheme.Modules.pullback (Spec.map φ)).map N.fromTildeΓ) _).mp
  rw [hc]
  infer_instance

end SpecPullbackComparison

section ProjectiveGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open S_mo_26844
open scoped AlgebraicGeometry

private theorem proper_of_projective {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} (h : IsProjectiveOverField s) : IsProper s := by
  obtain ⟨n, i, hi, rfl⟩ := h
  letI := hi
  let A := MvPolynomial (Fin (n + 1)) k
  let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing G := MvPolynomial.gradedAlgebra
  have hsurj : Function.Surjective (algebraMap k (G 0)) := by
    intro x
    have hx := x.property
    change x.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0 at hx
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, Subtype.ext hc⟩
  letI : IsIso (CommRingCat.ofHom (algebraMap k (G 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y hxy => MvPolynomial.C_injective _ _ (congrArg Subtype.val hxy), hsurj⟩
  letI : IsScalarTower k (G 0) A := IsScalarTower.of_algebraMap_eq (R := k) (S := G 0) fun _ => rfl
  letI : Algebra.FiniteType (G 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (G 0) A
  letI : IsProper (Proj.toSpecZero G) := inferInstance
  unfold projectiveSpaceStructure
  change IsProper (i ≫ Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap k (G 0))))
  infer_instance

private theorem projective_coordinates_adjoin (k : Type u) [Field k] (n : ℕ) :
    let D := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    letI : GradedRing D := MvPolynomial.gradedAlgebra
    Algebra.adjoin (D 0) (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial _ k)) = ⊤ := by
  let A := MvPolynomial (Fin (n + 1)) k
  let D := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing D := MvPolynomial.gradedAlgebra
  letI : IsScalarTower k (D 0) A :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := D 0) fun _ => rfl
  let S : Subalgebra (D 0) A :=
    Algebra.adjoin (D 0) (Set.range (MvPolynomial.X : Fin (n + 1) → A))
  have h : Algebra.adjoin k (Set.range (MvPolynomial.X : Fin (n + 1) → A)) ≤ S.restrictScalars k :=
    Algebra.adjoin_le (fun x hx => by
      change x ∈ S
      exact Algebra.subset_adjoin (R := D 0) hx)
  rw [MvPolynomial.adjoin_range_X] at h
  change S = ⊤
  exact top_unique (fun x _ => h (by trivial))

private theorem projective_coordinate_cover (k : Type u) [Field k] (n : ℕ) :
    let D := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    letI : GradedRing D := MvPolynomial.gradedAlgebra
    (∀ j, IsAffineOpen (Proj.basicOpen D (MvPolynomial.X j))) ∧
      (⨆ j, Proj.basicOpen D (MvPolynomial.X j)) = ⊤ := by
  let D := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing D := MvPolynomial.gradedAlgebra
  let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k := MvPolynomial.X
  have hx (j : Fin (n + 1)) : x j ∈ D 1 := MvPolynomial.isHomogeneous_X k j
  change (∀ j, IsAffineOpen (Proj.basicOpen D (x j))) ∧ (⨆ j, Proj.basicOpen D (x j)) = ⊤
  exact ⟨fun j => Proj.isAffineOpen_basicOpen D _ (hx j) Nat.one_pos,
    Proj.iSup_basicOpen_eq_top' D x (fun j => ⟨1, hx j⟩) (projective_coordinates_adjoin k n)⟩

private theorem projective_affine_cover {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} (h : IsProjectiveOverField s) :
    ∃ (n : ℕ) (U : Fin (n + 1) → X.Opens),
      (∀ j, IsAffineOpen (U j)) ∧ iSup U = ⊤ := by
  obtain ⟨n, i, hi, _⟩ := h
  letI := hi
  let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing G := MvPolynomial.gradedAlgebra
  obtain ⟨hAff, hCover⟩ := projective_coordinate_cover k n
  exact ⟨n, fun j => i ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X j),
    fun j => (hAff j).preimage i, i.iSup_preimage_eq_top hCover⟩

private theorem proj_chart_overlap {σ : Type*} {A : Type u} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (D : ℕ → σ) [GradedRing D]
    {f g : A} (hf : f ∈ D 1) (hg : g ∈ D 1) :
    ∃ t : Γ(Proj D, Proj.basicOpen D f),
      (Proj D).basicOpen t = Proj.basicOpen D f ⊓ Proj.basicOpen D g := by
  let a := Proj.awayι D f hf Nat.one_pos
  have ha : a.opensRange = Proj.basicOpen D f := Proj.opensRange_awayι D f hf Nat.one_pos
  let r := HomogeneousLocalization.Away.isLocalizationElem hf hg
  let c := (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away D f))).inv r
  have hh : a ''ᵁ (⊤ : (Spec (.of (HomogeneousLocalization.Away D f))).Opens) =
      Proj.basicOpen D f := a.image_top_eq_opensRange.trans ha
  let t : Γ(Proj D, Proj.basicOpen D f) :=
    ((a.appIso ⊤).inv ≫ (Proj D).presheaf.map (eqToHom hh.symm).op) c
  have htop : (⊤ : (Spec (.of (HomogeneousLocalization.Away D f))).Opens) ≤
      a ⁻¹ᵁ Proj.basicOpen D f := by
    rw [← ha, a.preimage_opensRange]
  have ht : a.appLE (Proj.basicOpen D f) ⊤ htop t = c := by
    have hi : (a.appIso ⊤).inv ≫
        (Proj D).presheaf.map (eqToHom hh.symm).op ≫
          a.appLE (Proj.basicOpen D f) ⊤ htop = 𝟙 _ := by
      rw [a.map_appLE htop (eqToHom hh.symm).op, a.appIso_inv_appLE]
      rfl
    exact congrArg (fun q : Γ(Spec (.of (HomogeneousLocalization.Away D f)),⊤) ⟶ _ =>
      q c) hi
  refine ⟨t, ?_⟩
  have hp : a ⁻¹ᵁ (Proj D).basicOpen t = a ⁻¹ᵁ Proj.basicOpen D g := by
    rw [← inf_top_eq (a ⁻¹ᵁ (Proj D).basicOpen t), inf_comm,
      ← Scheme.basicOpen_appLE a ⊤ (Proj.basicOpen D f) htop t, ht]
    change (Spec (.of (HomogeneousLocalization.Away D f))).basicOpen
      ((Scheme.ΓSpecIso _).inv r) = _
    rw [basicOpen_eq_of_affine (R := CommRingCat.of (HomogeneousLocalization.Away D f)) r]
    exact (Proj.awayι_preimage_basicOpen D hf Nat.one_pos hg Nat.one_pos).symm
  have hh' := congrArg (fun U => a ''ᵁ U) hp
  rw [a.image_preimage_eq_opensRange_inf, a.image_preimage_eq_opensRange_inf, ha,
    inf_eq_right.mpr ((Proj D).basicOpen_le t)] at hh'
  exact hh'

private theorem projective_cover_with_principal_intersections
    {k : Type u} [Field k] {X : Scheme.{u}} {s : X ⟶ Spec (.of k)}
    (h : IsProjectiveOverField s) :
    ∃ (n : ℕ) (U : Fin (n + 1) → X.Opens),
      (∀ j, IsAffineOpen (U j)) ∧ iSup U = ⊤ ∧
        ∀ i j, ∃ f : Γ(X,U i), X.basicOpen f = U i ⊓ U j := by
  obtain ⟨n, a, ha, _⟩ := h
  letI := ha
  let D := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing D := MvPolynomial.gradedAlgebra
  let V (j : Fin (n + 1)) := Proj.basicOpen D (MvPolynomial.X j)
  obtain ⟨hAff, hCover⟩ := projective_coordinate_cover k n
  refine ⟨n, fun j => a ⁻¹ᵁ V j, fun j => (hAff j).preimage a,
    a.iSup_preimage_eq_top hCover, fun i j => ?_⟩
  obtain ⟨f, hf⟩ := proj_chart_overlap D (MvPolynomial.isHomogeneous_X k i)
    (MvPolynomial.isHomogeneous_X k j)
  refine ⟨a.app (V i) f, ?_⟩
  rw [← Scheme.preimage_basicOpen, hf, a.preimage_inf]

end ProjectiveGeometry

section SheafDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open S_mo_26844
open scoped AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private theorem coefficient_frobenius_iso : IsIso (coefficientFrobenius s) := by
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  haveI : IsIso (CommRingCat.ofHom
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom) :=
    e.toRingEquiv.toCommRingCatIso.isIso_hom
  letI : IsIso (Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom)) := inferInstance
  unfold coefficientFrobenius
  apply pullback.map_isIso

private theorem coefficient_frobenius_over_curve :
    coefficientFrobenius s ≫ pullback.fst s (closureProjection k) =
      pullback.fst s (closureProjection k) := by
  have h : coefficientFrobenius s ≫ pullback.fst s (closureProjection k) =
      pullback.fst s (closureProjection k) ≫ 𝟙 X := pullback.lift_fst _ _ _
  exact h.trans (Category.comp_id _)

private theorem coefficient_frobenius_over_closure :
    coefficientFrobenius s ≫ pullback.snd s (closureProjection k) =
      pullback.snd s (closureProjection k) ≫ Spec.map (CommRingCat.ofHom
        (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom) := by
  exact pullback.lift_snd _ _ _

private def pullbackEquivalenceOfIso {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsIso f] :
    Z.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback f) (Scheme.Modules.pullback (inv f))
    (Scheme.Modules.pullbackComp (inv f) f ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f) ≪≫ Scheme.Modules.pullbackId Z).symm
    (Scheme.Modules.pullbackComp f (inv f) ≪≫
      Scheme.Modules.pullbackCongr (IsIso.hom_inv_id f) ≪≫ Scheme.Modules.pullbackId Y)

private def frobeniusPushforwardIso (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) :
    F ≅ (Scheme.Modules.pushforward (coefficientFrobenius s)).obj F := by
  letI := coefficient_frobenius_iso s
  letI : (Scheme.Modules.pullback (coefficientFrobenius s)).IsEquivalence :=
    (pullbackEquivalenceOfIso (coefficientFrobenius s)).isEquivalence_functor
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (coefficientFrobenius s)
  exact asIso (adj.unit.app F) ≪≫ (Scheme.Modules.pushforward (coefficientFrobenius s)).mapIso e

private def frobeniusOnPushforward (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) :
    (Scheme.Modules.pushforward (pullback.fst s (closureProjection k))).obj F ≅
      (Scheme.Modules.pushforward (pullback.fst s (closureProjection k))).obj F := by
  let p := pullback.fst s (closureProjection k)
  let phi := coefficientFrobenius s
  exact (Scheme.Modules.pushforward p).mapIso (frobeniusPushforwardIso s F e) ≪≫
    (Scheme.Modules.pushforwardComp phi p).app F ≪≫
    (Scheme.Modules.pushforwardCongr (coefficient_frobenius_over_curve s)).app F

private def frobeniusFixedSheaf (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) : X.Modules :=
  kernel ((frobeniusOnPushforward s F e).hom - 𝟙 _)

private def frobeniusFixedSheafComparison (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) :
    (Scheme.Modules.pullback (pullback.fst s (closureProjection k))).obj
      (frobeniusFixedSheaf s F e) ⟶ F :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst s (closureProjection k))).homEquiv
    _ _).symm (kernel.ι _)

private def extensionProjection : curveBaseChange s ⟶ X :=
  pullback.fst s (closureProjection k)

private def coefficientProjection : curveBaseChange s ⟶ Spec (.of (K k)) :=
  pullback.snd s (closureProjection k)

private def sectionCoefficients (W : (curveBaseChange s).Opens) :
    CommRingCat.of (K k) ⟶ Γ(curveBaseChange s, W) :=
  (Scheme.ΓSpecIso _).inv ≫ (coefficientProjection s).appLE ⊤ W (by simp <;> exact le_top)

private theorem sectionCoefficients_frobenius (W W' : (curveBaseChange s).Opens)
    (h : W' ≤ coefficientFrobenius s ⁻¹ᵁ W) :
    sectionCoefficients s W ≫ (coefficientFrobenius s).appLE W W' h =
    CommRingCat.ofHom (sigma k) ≫ sectionCoefficients s W' := by
  unfold sectionCoefficients
  rw [Category.assoc]
  have hc := Scheme.Hom.appLE_comp_appLE (coefficientFrobenius s)
    (coefficientProjection s) ⊤ W W' (by simp <;> exact le_top) h
  rw [hc]
  have hcomp := congrArg (fun f : curveBaseChange s ⟶ Spec (.of (K k)) =>
    f.appLE ⊤ W' (by simp <;> exact le_top))
    (show coefficientFrobenius s ≫ coefficientProjection s =
      coefficientProjection s ≫ Spec.map (CommRingCat.ofHom (sigma k)) from
      coefficient_frobenius_over_closure s)
  have hcomp' := Scheme.Hom.comp_appLE (coefficientProjection s)
    (Spec.map (CommRingCat.ofHom (sigma k))) ⊤ W' (by simp <;> exact le_top)
  rw [hcomp, hcomp']
  let f := CommRingCat.ofHom (sigma k)
  let a := (coefficientProjection s).appLE ⊤ W' (by simp <;> exact le_top)
  change (Scheme.ΓSpecIso _).inv ≫ (Spec.map f).appTop ≫ a =
    f ≫ (Scheme.ΓSpecIso _).inv ≫ a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (Scheme.ΓSpecIso_inv_naturality f).symm).trans
      (Category.assoc _ _ _))

private theorem frobeniusPushforwardIso_app_smul (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (W : (curveBaseChange s).Opens) (a : K k) (v : Γ(F,W)) :
    (frobeniusPushforwardIso s F e).hom.app W (sectionCoefficients s W a • v) =
      sectionCoefficients s (coefficientFrobenius s ⁻¹ᵁ W) (sigma k a) •
        (show Γ(F, coefficientFrobenius s ⁻¹ᵁ W) from
          (frobeniusPushforwardIso s F e).hom.app W v) := by
  rw [Scheme.Modules.Hom.app_smul]
  change (coefficientFrobenius s).app W (sectionCoefficients s W a) •
    (show Γ(F, coefficientFrobenius s ⁻¹ᵁ W) from (frobeniusPushforwardIso s F e).hom.app W v) = _
  rw [(coefficientFrobenius s).app_eq_appLE, ← CommRingCat.comp_apply, sectionCoefficients_frobenius]
  rfl

private theorem frobeniusOnPushforward_app_smul (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (a : K k) (v : Γ(F, extensionProjection s ⁻¹ᵁ U)) :
    (show Γ(F,extensionProjection s ⁻¹ᵁ U) from
      (frobeniusOnPushforward s F e).hom.app U
        (sectionCoefficients s (extensionProjection s ⁻¹ᵁ U) a • v)) =
    sectionCoefficients s (extensionProjection s ⁻¹ᵁ U) (sigma k a) •
      (show Γ(F,extensionProjection s ⁻¹ᵁ U) from
        (frobeniusOnPushforward s F e).hom.app U v) := by
  let W := extensionProjection s ⁻¹ᵁ U
  let W' := coefficientFrobenius s ⁻¹ᵁ W
  let i : W ⟶ W' :=
    eqToHom (congrArg (fun f : curveBaseChange s ⟶ X => f ⁻¹ᵁ U)
      (show extensionProjection s = coefficientFrobenius s ≫ extensionProjection s from
        (coefficient_frobenius_over_curve s).symm))
  have happ : (frobeniusOnPushforward s F e).hom.app U =
      (frobeniusPushforwardIso s F e).hom.app W ≫ F.presheaf.map i.op := by
    simp only [frobeniusOnPushforward, Iso.trans_hom, Functor.mapIso_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
      Category.comp_id]
    rfl
  have hcoeff : sectionCoefficients s W' ≫ (curveBaseChange s).presheaf.map i.op =
      sectionCoefficients s W := by
    unfold sectionCoefficients
    rw [Category.assoc]
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of (K k))).inv ≫ ·)
      (Scheme.Hom.appLE_map _ _ _)
  rw [happ]
  change F.presheaf.map i.op
      ((frobeniusPushforwardIso s F e).hom.app W (sectionCoefficients s W a • v)) =
    sectionCoefficients s W (sigma k a) •
      F.presheaf.map i.op ((frobeniusPushforwardIso s F e).hom.app W v)
  rw [frobeniusPushforwardIso_app_smul, Scheme.Modules.map_smul,
    ← CommRingCat.comp_apply, hcoeff]

private def schemeEval (U : X.Opens) : X.Modules ⥤ ModuleCat Γ(X,U) :=
  SheafOfModules.evaluation X.ringCatSheaf (.op U)

private instance (U : X.Opens) : PreservesLimits (schemeEval U) :=
  inferInstanceAs (PreservesLimits (SheafOfModules.evaluation X.ringCatSheaf (.op U)))

private instance (U : X.Opens) : (schemeEval U).Additive where
  map_add := rfl

private def sectionsKernelEquiv {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) :
    Γ((kernel f : X.Modules), U) ≃ₗ[Γ(X,U)] ((schemeEval U).map f).hom.ker :=
  ((PreservesKernel.iso (schemeEval U) f) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

private theorem sectionsKernelEquiv_apply {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (v : Γ((kernel f : X.Modules), U)) :
    (sectionsKernelEquiv f U v).val = (kernel.ι f).app U v := by
  have h : (PreservesKernel.iso (schemeEval U) f ≪≫ ModuleCat.kernelIsoKer _).hom ≫
      ModuleCat.ofHom (((schemeEval U).map f).hom.ker.subtype) =
        (schemeEval U).map (kernel.ι f) := by
    change ((PreservesKernel.iso (schemeEval U) f).hom ≫ (ModuleCat.kernelIsoKer _).hom) ≫ _ = _
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact congrArg (fun g : (schemeEval U).obj (kernel f) ⟶ (schemeEval U).obj M => g v) h

private theorem fixedSections_iff (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (v : Γ((Scheme.Modules.pushforward
      (pullback.fst s (closureProjection k))).obj F, U)) :
    (frobeniusOnPushforward s F e).hom.app U v = v ↔
    ∃ w : Γ(frobeniusFixedSheaf s F e, U),
      Scheme.Modules.Hom.app (X := X)
        (kernel.ι ((frobeniusOnPushforward s F e).hom - 𝟙 _)) U w = v := by
  let F₀ := (Scheme.Modules.pushforward (pullback.fst s (closureProjection k))).obj F
  let a := (frobeniusOnPushforward s F e).hom
  let f : F₀ ⟶ F₀ := a - 𝟙 _
  have hv (v : Γ(F₀,U)) : v ∈ ((schemeEval U).map f).hom.ker ↔ a.app U v = v := by
    change (a.app U v - v = 0) ↔ _
    exact sub_eq_zero
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (sectionsKernelEquiv f U).surjective ⟨v, (hv v).mpr h⟩
    exact ⟨w, (sectionsKernelEquiv_apply f U w).symm.trans (congrArg Subtype.val hw)⟩
  · rintro ⟨w, rfl⟩
    rw [← sectionsKernelEquiv_apply f U w]
    exact (hv _).mp (sectionsKernelEquiv f U w).property

private def sectionModule (W : (curveBaseChange s).Opens) (F : (curveBaseChange s).Modules) :
    Module (K k) Γ(F,W) :=
  Module.compHom Γ(F,W) (sectionCoefficients s W).hom

private def frobeniusSections (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
    Γ(F,extensionProjection s ⁻¹ᵁ U) →ₛₗ[sigma k]
      Γ(F,extensionProjection s ⁻¹ᵁ U) := by
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  change Γ(F,extensionProjection s ⁻¹ᵁ U) →ₛₗ[sigma k]
      Γ(F,extensionProjection s ⁻¹ᵁ U)
  refine { ((frobeniusOnPushforward s F e).hom.app U).hom with map_smul' := ?_ }
  exact frobeniusOnPushforward_app_smul s F e U

private theorem frobeniusSections_injective (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    Function.Injective (frobeniusSections s F e U) :=
  (ConcreteCategory.bijective_of_isIso ((frobeniusOnPushforward s F e).hom.app U)).1


private def baseSectionCoefficients (U : X.Opens) : CommRingCat.of k ⟶ Γ(X,U) :=
  (Scheme.ΓSpecIso _).inv ≫ s.appLE ⊤ U (by simp)

private theorem sectionCoefficients_algebraMap (U : X.Opens) :
    baseSectionCoefficients s U ≫ (extensionProjection s).app U =
      CommRingCat.ofHom (algebraMap k (K k)) ≫
        sectionCoefficients s (extensionProjection s ⁻¹ᵁ U) := by
  let p := extensionProjection s
  let q := coefficientProjection s
  let W : (curveBaseChange s).Opens := p ⁻¹ᵁ U
  have hcomp := congrArg (fun f : curveBaseChange s ⟶ Spec (.of k) =>
    f.appLE ⊤ W (by simp))
    (show p ≫ s = q ≫ closureProjection k from pullback.condition)
  unfold baseSectionCoefficients sectionCoefficients
  rw [Category.assoc, p.app_eq_appLE]
  have hc := Scheme.Hom.appLE_comp_appLE p s ⊤ U W (by simp) (by exact le_rfl)
  have hcomp' := Scheme.Hom.comp_appLE q (closureProjection k) ⊤ W (by simp)
  rw [hc, hcomp, hcomp']
  let f := CommRingCat.ofHom (algebraMap k (K k))
  let a := (q).appLE ⊤ W (by simp)
  change (Scheme.ΓSpecIso _).inv ≫ (Spec.map f).appTop ≫ a =
    f ≫ (Scheme.ΓSpecIso _).inv ≫ a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (Scheme.ΓSpecIso_inv_naturality f).symm).trans
      (Category.assoc _ _ _))

private theorem sectionCoefficients_isPushout (U : X.Opens) (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (algebraMap k (K k))) (baseSectionCoefficients s U)
      (sectionCoefficients s (extensionProjection s ⁻¹ᵁ U))
      ((extensionProjection s).app U) := by
  let p := extensionProjection s
  let q := coefficientProjection s
  let W : (curveBaseChange s).Opens := p ⁻¹ᵁ U
  have hsq : IsPullback p q s (closureProjection k) := IsPullback.of_hasPullback _ _
  have heq : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp [W]
  have h := isIso_pushoutSection_of_isAffineOpen hsq (by simp) (by simp) heq
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have h' := ((isIso_pushoutSection_iff hsq _ _ heq).mp h).flip
  refine h'.of_iso' (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso _).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Scheme.ΓSpecIso_inv_naturality _).symm
  · simp [baseSectionCoefficients]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (Scheme.Hom.appLE_eq_app p)

private abbrev FixedSections (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :=
  Γ(frobeniusFixedSheaf s F e,U)

private abbrev ExtendedSections (F : (curveBaseChange s).Modules) (U : X.Opens) :=
  Γ(F,extensionProjection s ⁻¹ᵁ U)

private def fixedSectionInclusion (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    FixedSections s F e U →+ ExtendedSections s F U :=
  (Scheme.Modules.Hom.app (X := X) (kernel.ι ((frobeniusOnPushforward s F e).hom - 𝟙 _)) U).hom

private theorem fixedSectionInclusion_injective (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    Injective (fixedSectionInclusion s F e U) := by
  intro x y hxy
  let f := (frobeniusOnPushforward s F e).hom - 𝟙 _
  apply (sectionsKernelEquiv f U).injective
  apply Subtype.ext
  exact (sectionsKernelEquiv_apply f U x).trans
    (hxy.trans (sectionsKernelEquiv_apply f U y).symm)

private def fixedSectionsModule (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    Module k (FixedSections s F e U) :=
  Module.compHom Γ(frobeniusFixedSheaf s F e,U) (baseSectionCoefficients s U).hom

private def extendedSectionsModule (F : (curveBaseChange s).Modules) (U : X.Opens) :
    Module k (ExtendedSections s F U) := by
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  exact Module.compHom (ExtendedSections s F U) (algebraMap k (K k))

private def fixedSectionInclusionLinear (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    letI := fixedSectionsModule s F e U
    letI := extendedSectionsModule s F U
    FixedSections s F e U →ₗ[k] ExtendedSections s F U := by
  letI := fixedSectionsModule s F e U
  letI := extendedSectionsModule s F U
  refine { fixedSectionInclusion s F e U with map_smul' := fun a v => ?_ }
  change Scheme.Modules.Hom.app (X := X)
      (kernel.ι ((frobeniusOnPushforward s F e).hom - 𝟙 _)) U
      (baseSectionCoefficients s U a • v) = _
  erw [Scheme.Modules.Hom.app_smul]
  change (extensionProjection s).app U (baseSectionCoefficients s U a) •
      fixedSectionInclusion s F e U v =
    sectionCoefficients s (extensionProjection s ⁻¹ᵁ U)
      (algebraMap k (K k) a) • fixedSectionInclusion s F e U v
  rw [← CommRingCat.comp_apply, sectionCoefficients_algebraMap, CommRingCat.comp_apply]
  rfl

private theorem fixedSection_tensorComparison (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens)
    (h : ∀ v : ExtendedSections s F U, ∃ n > 0, (frobeniusSections s F e U)^[n] v = v) :
    letI := fixedSectionsModule s F e U
    letI := extendedSectionsModule s F U
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
    letI : IsScalarTower k (K k) (ExtendedSections s F U) :=
      IsScalarTower.of_compHom k (K k) (ExtendedSections s F U)
    Function.Bijective ((fixedSectionInclusionLinear s F e U).liftBaseChange (K k)) := by
  letI := fixedSectionsModule s F e U
  letI := extendedSectionsModule s F U
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  letI : IsScalarTower k (K k) (ExtendedSections s F U) :=
    IsScalarTower.of_compHom k (K k) (ExtendedSections s F U)
  let T := frobeniusSections s F e U
  let i := fixedSectionInclusionLinear s F e U
  have hi (v : FixedSections s F e U) : i v = fixedSectionInclusion s F e U v := rfl
  let j : FixedSections s F e U →ₗ[k] fixedVectors T := i.codRestrict (fixedVectors T) (by
    intro v
    change T (i v) = i v
    rw [hi]
    exact (fixedSections_iff s F e U _).mpr ⟨v, rfl⟩)
  have hj : Bijective j := by
    refine ⟨fun x y he => fixedSectionInclusion_injective s F e U ?_, ?_⟩
    · rw [← hi, ← hi]
      exact congrArg Subtype.val he
    intro v
    obtain ⟨w, hw⟩ := (fixedSections_iff s F e U v.1).mp v.2
    refine ⟨w, Subtype.ext ?_⟩
    change i w = v.val
    rw [hi]
    exact hw
  let l := LinearEquiv.ofBijective j hj
  have hcomp : i.liftBaseChange (K k) =
      (fixedVectorsComparison T).comp (l.baseChange k (K k)).toLinearMap := by
    ext a v
    simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.baseChange_tmul, fixedVectorsComparison]
    rfl
  change Bijective (i.liftBaseChange (K k))
  rw [hcomp]
  exact (fixed_vectors_base_change T h).comp (l.baseChange k (K k)).bijective

private theorem periodic_of_stable_subspace
    {E : Type v} [AddCommGroup E] [Module (K k) E]
    (T : E →ₛₗ[sigma k] E) (hT : Injective T) (S : Submodule (K k) E)
    [Module.Finite (K k) S] (hS : ∀ x ∈ S, T x ∈ S) {v : E} (hv : v ∈ S) :
    ∃ n > 0, T^[n] v = v := by
  let T' : S →ₛₗ[sigma k] S := (T.domRestrict S).codRestrict S fun x => hS x x.property
  have hT' : Injective T' := fun x y h => Subtype.ext (hT (congrArg Subtype.val h))
  obtain ⟨n, hn, h⟩ := periodic_semilinear T' hT' ⟨v, hv⟩
  have hcomm : Semiconj (Subtype.val : S → E) T' T := fun _ => rfl
  exact ⟨n, hn, ((hcomm.iterate_right n) ⟨v, hv⟩).symm.trans (congrArg Subtype.val h)⟩

private def extendedSectionsRestrict (F : (curveBaseChange s).Modules)
    {U V : X.Opens} (i : U ⟶ V) :
    ExtendedSections s F V →+ ExtendedSections s F U :=
  (((Scheme.Modules.pushforward (extensionProjection s)).obj F).presheaf.map i.op).hom

private theorem frobeniusSections_semiconj_restrict (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U V : X.Opens} (i : U ⟶ V) :
    Semiconj (extendedSectionsRestrict s F i) (frobeniusSections s F e V)
      (frobeniusSections s F e U) := by
  intro v
  let P := (Scheme.Modules.pushforward (extensionProjection s)).obj F
  let f : P ⟶ P := (frobeniusOnPushforward s F e).hom
  exact congrArg (fun g : P.presheaf.obj (.op V) ⟶ P.presheaf.obj (.op U) => g v)
    (f.mapPresheaf.naturality i.op).symm

private theorem frobeniusSections_periodic_of_finite_cover (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U : X.Opens} {ι : Type u} [Fintype ι] (V : ι → X.Opens)
    (i : ∀ j, V j ⟶ U) (hcover : U ≤ iSup V) (v : ExtendedSections s F U)
    (h : ∀ j, ∃ n > 0, (frobeniusSections s F e (V j))^[n]
      (extendedSectionsRestrict s F (i j) v) = extendedSectionsRestrict s F (i j) v) :
    ∃ n > 0, (frobeniusSections s F e U)^[n] v = v := by
  classical
  choose n hn he using h
  let N := ∏ j, n j
  refine ⟨N, Finset.prod_pos (fun j _ => hn j), ?_⟩
  let P := (Scheme.Modules.pushforward (extensionProjection s)).obj F
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨P.presheaf, P.isSheaf⟩ V U i hcover
  intro j
  change extendedSectionsRestrict s F (i j) ((frobeniusSections s F e U)^[N] v) =
    extendedSectionsRestrict s F (i j) v
  rw [(frobeniusSections_semiconj_restrict s F e (i j)).iterate_right N v]
  exact (show IsPeriodicPt _ (n j) _ from he j).trans_dvd
    (Finset.dvd_prod_of_mem n (Finset.mem_univ j))

private def extendedSectionsRestrictLinear (F : (curveBaseChange s).Modules)
    {U V : X.Opens} (i : U ⟶ V) :
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ V) F
    ExtendedSections s F V →ₗ[K k] ExtendedSections s F U := by
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ V) F
  refine { extendedSectionsRestrict s F i with map_smul' := ?_ }
  intro r v
  let W := extensionProjection s ⁻¹ᵁ U
  let W' := extensionProjection s ⁻¹ᵁ V
  let j : W ⟶ W' := homOfLE ((extensionProjection s).preimage_mono i.le)
  change F.presheaf.map j.op ((sectionCoefficients s W' r) • v) =
    (sectionCoefficients s W r) • F.presheaf.map j.op v
  have hc : sectionCoefficients s W' ≫ (curveBaseChange s).presheaf.map j.op =
      sectionCoefficients s W := by
    unfold sectionCoefficients
    rw [Category.assoc]
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of (K k))).inv ≫ ·)
      (Scheme.Hom.appLE_map _ _ _)
  rw [Scheme.Modules.map_smul, ← CommRingCat.comp_apply, hc]

private def extendedSectionsBaseSMul (F : (curveBaseChange s).Modules)
    {U : X.Opens} (f : Γ(X,U)) :
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
    ExtendedSections s F U →ₗ[K k] ExtendedSections s F U := by
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  refine ⟨⟨fun v => (extensionProjection s).app U f • v, fun x y => smul_add _ x y⟩, ?_⟩
  intro a v
  let W := extensionProjection s ⁻¹ᵁ U
  change (extensionProjection s).app U f • (sectionCoefficients s W a • v) =
    sectionCoefficients s W a • ((extensionProjection s).app U f • v)
  exact smul_comm _ _ _

private theorem frobeniusSections_commute_baseSMul (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U : X.Opens} (f : Γ(X,U)) :
    Function.Commute (extendedSectionsBaseSMul s F f) (frobeniusSections s F e U) := by
  intro v
  let P := (Scheme.Modules.pushforward (extensionProjection s)).obj F
  let a := (frobeniusOnPushforward s F e).hom
  change f • a.app U (show Γ(P,U) from v) = a.app U (f • (show Γ(P,U) from v))
  exact (Scheme.Modules.Hom.app_smul a f (show Γ(P,U) from v)).symm

private def sectionsWithLift (F : (curveBaseChange s).Modules)
    {U V W : X.Opens} (i : W ⟶ U) (j : W ⟶ V) (f : Γ(X,W)) :
    letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
    Submodule (K k) (ExtendedSections s F U) := by
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ V) F
  letI := sectionModule s (extensionProjection s ⁻¹ᵁ W) F
  exact (LinearMap.range (extendedSectionsRestrictLinear s F j)).comap
    ((extendedSectionsBaseSMul s F f).comp (extendedSectionsRestrictLinear s F i))

private theorem sectionsWithLift_stable (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U V W : X.Opens} (i : W ⟶ U) (j : W ⟶ V) (f : Γ(X,W)) :
    ∀ v ∈ sectionsWithLift s F i j f, frobeniusSections s F e U v ∈
      sectionsWithLift s F i j f := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  change extendedSectionsRestrict s F j w =
    extendedSectionsBaseSMul s F f (extendedSectionsRestrict s F i v) at hw
  refine ⟨frobeniusSections s F e V w, ?_⟩
  change extendedSectionsRestrict s F j (frobeniusSections s F e V w) =
    extendedSectionsBaseSMul s F f (extendedSectionsRestrict s F i (frobeniusSections s F e U v))
  rw [frobeniusSections_semiconj_restrict s F e j, frobeniusSections_semiconj_restrict s F e i,
    hw, frobeniusSections_commute_baseSMul s F e f]

private abbrev SectionRing (U : X.Opens) := Γ(curveBaseChange s, extensionProjection s ⁻¹ᵁ U)

private def baseToExtensionAlgebra (U : X.Opens) : Algebra Γ(X,U) (SectionRing s U) :=
  ((extensionProjection s).app U).hom.toAlgebra

private def extensionScalars (F : (curveBaseChange s).Modules) (U : X.Opens) :
    Module Γ(X,U) (ExtendedSections s F U) :=
  Module.compHom (ExtendedSections s F U) ((extensionProjection s).app U).hom

private def fixedSectionInclusionAffine (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    letI := extensionScalars s F U
    FixedSections s F e U →ₗ[Γ(X,U)] ExtendedSections s F U := by
  letI := extensionScalars s F U
  refine { fixedSectionInclusion s F e U with map_smul' := fun r v => ?_ }
  let f := (frobeniusOnPushforward s F e).hom - 𝟙 _
  exact Scheme.Modules.Hom.app_smul (X := X) (kernel.ι f) r v

private def fixedSectionAffineComparison (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F) (U : X.Opens) :
    letI := baseToExtensionAlgebra s U
    SectionRing s U ⊗[Γ(X,U)] FixedSections s F e U →ₗ[SectionRing s U]
      ExtendedSections s F U := by
  letI := baseToExtensionAlgebra s U
  letI := extensionScalars s F U
  letI : IsScalarTower Γ(X,U) (SectionRing s U) (ExtendedSections s F U) :=
    IsScalarTower.of_compHom Γ(X,U) (SectionRing s U) (ExtendedSections s F U)
  exact (fixedSectionInclusionAffine s F e U).liftBaseChange _

private theorem fixedSectionAffineComparison_bijective_and_finite
    (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (hU : IsAffineOpen U)
    (h : ∀ v : ExtendedSections s F U, ∃ n > 0, (frobeniusSections s F e U)^[n] v = v) :
    Function.Bijective (fixedSectionAffineComparison s F e U) ∧
      (Module.Finite (SectionRing s U) (ExtendedSections s F U) →
        Module.Finite Γ(X,U) (FixedSections s F e U)) := by
  let A : Type u := Γ(X,U)
  let B : Type u := SectionRing s U
  let G : Type u := FixedSections s F e U
  let M : Type u := ExtendedSections s F U
  letI : Algebra A B := baseToExtensionAlgebra s U
  letI : Algebra k A := (baseSectionCoefficients s U).hom.toAlgebra
  letI : Algebra (K k) B := (sectionCoefficients s (extensionProjection s ⁻¹ᵁ U)).hom.toAlgebra
  letI : Algebra k B := ((algebraMap (K k) B).comp (algebraMap k (K k))).toAlgebra
  letI : IsScalarTower k (K k) B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (sectionCoefficients_algebraMap s U)).symm
  letI : Algebra.IsPushout k (K k) A B := CommRingCat.isPushout_iff_isPushout.mp
    (sectionCoefficients_isPushout s U hU)
  letI : Module k G := fixedSectionsModule s F e U
  letI : IsScalarTower k A G := IsScalarTower.of_compHom k A G
  letI : Module (K k) M := sectionModule s (extensionProjection s ⁻¹ᵁ U) F
  letI : IsScalarTower (K k) B M := IsScalarTower.of_compHom (K k) B M
  letI : Module k M := extendedSectionsModule s F U
  letI : IsScalarTower k (K k) M := IsScalarTower.of_compHom k (K k) M
  let b := (Algebra.IsPushout.cancelBaseChange k (K k) A B G).symm
  let f := fixedSectionAffineComparison s F e U
  let g := (fixedSectionInclusionLinear s F e U).liftBaseChange (K k)
  have hcomp : (f.restrictScalars (K k)).comp b.toLinearMap = g := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      change f (b (a ⊗ₜ[k] v)) = g (a ⊗ₜ[k] v)
      rw [show b (a ⊗ₜ[k] v) = algebraMap (K k) B a ⊗ₜ[A] v from
        Algebra.IsPushout.cancelBaseChange_symm_tmul ..]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hf : Bijective f := by
    have hg : Bijective g := fixedSection_tensorComparison s F e U h
    have hfb : Bijective (f ∘ b) := by
      rw [← hcomp] at hg
      exact hg
    have hfb' : (f ∘ b) ∘ b.symm = f := by
      funext y
      exact congrArg f (b.apply_symm_apply y)
    rw [← hfb']
    exact hfb.comp b.symm.bijective
  refine ⟨hf, fun hM => ?_⟩
  letI : Module.Finite B M := hM
  letI : Module.Finite B (B ⊗[A] G) :=
    Module.Finite.of_surjective (LinearEquiv.ofBijective f hf).symm.toLinearMap
      (LinearEquiv.ofBijective f hf).symm.surjective
  letI : Algebra.IsPushout k A (K k) B := Algebra.IsPushout.symm inferInstance
  letI : Module.FaithfullyFlat A B :=
    Module.FaithfullyFlat.of_linearEquiv A (A ⊗[k] K k)
      (Algebra.IsPushout.equiv k A (K k) B).symm.toLinearEquiv
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B

end SheafDescent

section

universe w

section ChartDescentHelpers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace S_mo_26844
open scoped AlgebraicGeometry


private def restrictSections {X Y : Scheme.{u}} (a : Y ⟶ X) [IsOpenImmersion a]
    (M : X.Modules) (V : Y.Opens) (U : X.Opens) (h : a ''ᵁ V = U) :
    Γ(M.restrict a,V) ≅ Γ(M,U) :=
  M.restrictAppIso a V ≪≫ M.presheaf.mapIso (eqToIso h.symm).op

private def specChartSections {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) :
    (moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) ≃ₗ[Γ(X,U)] Γ(M,U) := by
  let a := hU.fromSpec
  let h : a ''ᵁ (⊤ : (Spec Γ(X,U)).Opens) = U :=
    a.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let e := restrictSections a M ⊤ U h
  refine { e.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro r x
  change e.hom (r • (x : Γ(M.restrict a, (⊤ : (Spec Γ(X,U)).Opens)))) = r • e.hom x
  erw [Scheme.Modules.smul_Spec_def]
  have hi : (⊤ : (Spec Γ(X,U)).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
  have hid : (Spec Γ(X,U)).presheaf.map (⊤ : (Spec Γ(X,U)).Opens).leTop.op =
      𝟙 _ := by simpa only [hi, op_id] using (Spec Γ(X,U)).presheaf.map_id (.op ⊤)
  rw [hid]
  let x' : Γ(M.restrict a, (⊤ : (Spec Γ(X,U)).Opens)) := x
  change e.hom (((Scheme.ΓSpecIso Γ(X,U)).inv r) • x') = _
  have he : (a.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X,U)).inv r) =
      X.presheaf.map (eqToHom h).op r := by
    have hle : (⊤ : (Spec Γ(X,U)).Opens) ≤ a ⁻¹ᵁ U := by
      exact hU.fromSpec_preimage_self.ge
    have hh : a.appLE U ⊤ hle = (Scheme.ΓSpecIso Γ(X,U)).inv := by
      change hU.fromSpec.app U ≫ (Spec Γ(X,U)).presheaf.map (homOfLE hle).op = _
      rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      simp
    rw [← hh, ← CommRingCat.comp_apply, a.appLE_appIso_inv]
    congr 2
  change M.presheaf.map (eqToHom h.symm).op
      ((M.restrictAppIso a ⊤).hom (((Scheme.ΓSpecIso Γ(X,U)).inv r) • x')) =
    r • M.presheaf.map (eqToHom h.symm).op ((M.restrictAppIso a ⊤).hom x')
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply a M ⊤ _ x', he, Scheme.Modules.map_smul]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  simp

private theorem isIso_of_specCharts {X : Scheme.{u}}
    {M N : X.Modules} (f : M ⟶ N) {I : Type u} (U : I → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hCov : iSup U = ⊤)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (hU i).fromSpec).map f)) :
    IsIso f := by
  let B := {W : X.Opens // ∃ i, W ≤ U i}
  have hb : Opens.IsBasis (Set.range (Subtype.val : B → X.Opens)) := by
    apply Opens.isBasis_iff_cover.mpr
    intro W
    refine ⟨Set.range (fun i => W ⊓ U i), ?_, ?_⟩
    · rintro V ⟨i, rfl⟩
      exact ⟨⟨W ⊓ U i, i, inf_le_right⟩, rfl⟩
    · rw [sSup_range, ← inf_iSup_eq, hCov, inf_top_eq]
  let φ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) ⟶
      ⟨N.presheaf, N.isSheaf⟩ := ⟨f.mapPresheaf⟩
  letI : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hb (fun W => by
    obtain ⟨i, hi⟩ := (W : B).property
    let a := (hU i).fromSpec
    let V := a ⁻¹ᵁ W.val
    have he : a ''ᵁ V = W.val :=
      (a.image_preimage_eq_opensRange_inf _).trans
        ((congrArg (· ⊓ W.val) (hU i).opensRange_fromSpec).trans (inf_eq_right.mpr hi))
    let r := (Scheme.Modules.restrictFunctor a).map f
    letI : IsIso r := h i
    letI : IsIso (r.app V) := inferInstanceAs (IsIso (((Scheme.Modules.restrictFunctor a).map f).app V))
    have hn : (restrictSections a M V W.val he).hom ≫ f.app W.val =
        r.app V ≫ (restrictSections a N V W.val he).hom := by
      change M.presheaf.map (eqToHom he.symm).op ≫ f.mapPresheaf.app (.op W.val) =
        f.mapPresheaf.app (.op (a ''ᵁ V)) ≫ N.presheaf.map (eqToHom he.symm).op
      exact f.mapPresheaf.naturality (eqToHom he.symm).op
    change IsIso (f.app W.val)
    apply (isIso_comp_left_iff (restrictSections a M V W.val he).hom _).mp
    rw [hn]
    infer_instance)
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  letI : IsIso φ.hom := (sheafToPresheaf _ _).map_isIso φ
  exact NatIso.isIso_app_of_isIso φ.hom (.op V)
private theorem transport_finite_presentation {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) (hf : IsIso f) (P : M.Presentation) (hP : P.IsFinite) :
    ∃ Q : N.Presentation, Q.IsFinite := by
  let Q := @SheafOfModules.Presentation.ofIsIso.{u, w, v} _ _ _ _ _ _ M N f hf P
  exact ⟨Q, ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

private theorem finite_presentation_of_affine_sections {R : CommRingCat.{u}} [IsNoetherianRing R]
    (N : (Spec R).Modules) [N.IsQuasicoherent] [Module.Finite R (moduleSpecΓFunctor.obj N)] :
    ∃ P : N.Presentation, P.IsFinite := by
  let M := moduleSpecΓFunctor.obj N
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
  letI : Finite s := hs.to_subtype
  let f := Finsupp.linearCombination R ((↑) : s → M)
  have hfg : f.ker.FG := IsNoetherian.noetherian _
  obtain ⟨t, ht, ht'⟩ := Submodule.fg_def.mp hfg
  letI : Finite t := ht.to_subtype
  let P := presentationTilde M s hs' t ht'
  let hP : P.IsFinite := ⟨⟨inferInstanceAs (Finite s)⟩, ⟨inferInstanceAs (Finite t)⟩⟩
  let hN : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp inferInstance
  let f := N.fromTildeΓ
  exact transport_finite_presentation f hN P hP

private theorem finite_of_presentation {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (P : N.Presentation) [hP : P.IsFinite] : Module.Finite R (moduleSpecΓFunctor.obj N) := by
  let e := tildeFinsupp (R := R) P.generators.I
  let g := e.hom ≫ P.generators.π
  let f := N.fromTildeΓ
  let hf : IsIso f := isIso_fromTildeΓ_of_presentation N P
  letI : IsIso f := hf
  let q := (tilde.functor R).preimage (g ≫ @inv _ _ _ _ f hf)
  have hq : Epi ((tilde.functor R).map q) := by
    rw [Functor.map_preimage]
    letI : Epi P.generators.π := P.generators.epi
    let he : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)
    let hp : Epi P.generators.π := P.generators.epi
    let hg : Epi g := epi_comp' he hp
    let hi : Epi (@inv _ _ _ _ f hf) := by
      let h := (⟨f, @inv _ _ _ _ f hf, @IsIso.hom_inv_id _ _ _ _ f hf,
        @IsIso.inv_hom_id _ _ _ _ f hf⟩ : _ ≅ _)
      exact (by infer_instance : Epi h.inv)
    exact epi_comp' hg hi
  letI := hq
  letI : Epi q := Functor.epi_of_epi_map (tilde.functor R) hq
  letI : Finite P.generators.I := hP.isFiniteType_generators.finite
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).mp inferInstance)

private theorem finite_local_presentation {X : Scheme.{u}} (M : X.Modules)
    (hM : IsCoherent M) :
    ∃ (ι : Type u) (W : ι → X.Opens),
      (Opens.grothendieckTopology X).CoversTop W ∧
      ∀ i, ∃ P : (M.restrict (W i).ι).Presentation, P.IsFinite := by
  obtain ⟨Q, hQ⟩ := hM.exists_quasicoherentData
  letI := hQ
  refine ⟨Q.I, Q.X, Q.coversTop, fun i => ?_⟩
  let F := (Scheme.Modules.overEquiv (Q.X i)).functor
  let hF : PreservesColimitsOfSize.{u, u} F :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv (Q.X i)).functor)
  let P := @SheafOfModules.Presentation.map.{u,u,u,u,u} _ _ _ _ _ _ _ _ _ _ _ _ _
    (Q.presentation i) F hF (by rfl)
  let e := (Scheme.Modules.overFunctorEquiv (Q.X i)).app M
  letI : P.IsFinite := by
    constructor
    · constructor
      change Finite ((Q.presentation i).generators.I)
      exact (hQ.isFinite_presentation i).isFiniteType_generators.finite
    · constructor
      change Finite ((Q.presentation i).relations.I)
      exact (hQ.isFinite_presentation i).isFiniteType_relations.finite
  letI : IsIso e.hom := Iso.isIso_hom e
  exact transport_finite_presentation e.hom (Iso.isIso_hom e) P inferInstance

private theorem coherent_of_open_finite_presentations {X : Scheme.{u}} (M : X.Modules)
    {ι : Type u} (W : ι → X.Opens) (hW : (Opens.grothendieckTopology X).CoversTop W)
    (h : ∀ i, ∃ P : (M.restrict (W i).ι).Presentation, P.IsFinite) :
    IsCoherent M := by
  classical
  choose P hP using h
  let F i := (Scheme.Modules.overEquiv (W i)).inverse
  let hF (i : ι) : PreservesColimitsOfSize.{u, u} (F i) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv (W i)).inverse)
  let Q (i : ι) := @SheafOfModules.Presentation.map.{u,u,u,u,u} _ _ _ _ _ _ _ _ _ _ _ _ _
    (P i) (F i) (hF i)
    ((W i).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  let e (i : ι) := (F i).mapIso ((Scheme.Modules.overFunctorEquiv (W i)).app M).symm ≪≫
    (Scheme.Modules.overEquiv (W i)).unitIso.symm.app _
  have hQ (i : ι) : (Q i).IsFinite := by
    constructor
    · constructor
      change Finite ((P i).generators.I)
      exact (hP i).isFiniteType_generators.finite
    · constructor
      change Finite ((P i).relations.I)
      exact (hP i).isFiniteType_relations.finite
  choose P' hP' using fun i => transport_finite_presentation (e i).hom (Iso.isIso_hom (e i))
    (Q i) (hQ i)
  change SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M
  let Q' := @SheafOfModules.QuasicoherentData.mk.{u,u,u,u} _ _ _ X.ringCatSheaf _ _ M
    ι W hW P'
  have hh : Q'.IsFinitePresentation := by
    constructor
    change ∀ i, (P' i).IsFinite
    exact hP'
  exact @SheafOfModules.IsFinitePresentation.mk.{u,u,u} _ _ _ X.ringCatSheaf _ _ M
    (Exists.intro Q' hh)

private theorem coherent_restrict {X Y : Scheme.{u}} (a : Y ⟶ X) [IsOpenImmersion a]
    (M : X.Modules) (hM : IsCoherent M) : IsCoherent (M.restrict a) := by
  obtain ⟨ι, W, hW, hP⟩ := finite_local_presentation M hM
  refine coherent_of_open_finite_presentations (M.restrict a) (fun i => a ⁻¹ᵁ W i) ?_ ?_
  · simp only [Opens.coversTop_iff, TopologicalSpace.IsOpenCover] at hW ⊢
    exact a.iSup_preimage_eq_top hW
  · intro i
    obtain ⟨P, hP⟩ := hP i
    letI := hP
    let b := a ∣_ (W i)
    let e := (Scheme.Modules.restrictFunctorComp b (W i).ι).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι a (W i)) ≪≫
      Scheme.Modules.restrictFunctorComp (a ⁻¹ᵁ W i).ι a
    let Q := Scheme.Modules.presentationRestrict b P
    letI : Q.IsFinite := by
      constructor
      · constructor
        exact hP.isFiniteType_generators.finite
      · constructor
        exact hP.isFiniteType_relations.finite
    exact transport_finite_presentation (e.app M).hom (Iso.isIso_hom (e.app M)) Q inferInstance

section Square

variable {X Y A B : Scheme.{u}} (p : Y ⟶ X) (a : A ⟶ X) (b : B ⟶ Y)
  (q : B ⟶ A) [IsOpenImmersion a] [IsOpenImmersion b] (w : q ≫ a = b ≫ p)

private abbrev adjSquare1 := (Scheme.Modules.pullbackPushforwardAdjunction p).comp
  (Scheme.Modules.restrictAdjunction b)

private abbrev adjSquare2 := (Scheme.Modules.restrictAdjunction a).comp
  (Scheme.Modules.pullbackPushforwardAdjunction q)

private def pushforwardSquare :
    Scheme.Modules.pushforward b ⋙ Scheme.Modules.pushforward p ≅
      Scheme.Modules.pushforward q ⋙ Scheme.Modules.pushforward a :=
  Scheme.Modules.pushforwardComp b p ≪≫ Scheme.Modules.pushforwardCongr w.symm ≪≫
    (Scheme.Modules.pushforwardComp q a).symm

private abbrev pullbackSquare :=
  (conjugateEquiv (adjSquare1 p b) (adjSquare2 a q)).symm
    (pushforwardSquare p a b q w).hom

private def pushforwardChartMorphism (F : Y.Modules) :
    ((Scheme.Modules.pushforward p).obj F).restrict a ⟶
      (Scheme.Modules.pushforward q).obj (F.restrict b) :=
  ((Scheme.Modules.restrictAdjunction a).homEquiv _ _).symm
    ((Scheme.Modules.pushforward p).map ((Scheme.Modules.restrictAdjunction b).unit.app F) ≫
      (pushforwardSquare p a b q w).hom.app (F.restrict b))

set_option maxHeartbeats 1200000 in
private theorem pushforwardChartMorphism_app (F : Y.Modules) (V : A.Opens)
    (h : b ''ᵁ (q ⁻¹ᵁ V) = p ⁻¹ᵁ (a ''ᵁ V)) :
    (pushforwardChartMorphism p a b q w F).app V = F.presheaf.map (eqToHom h).op := by
  unfold pushforwardChartMorphism
  rw [Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app]
  change (((Scheme.Modules.pushforward p).map ((Scheme.Modules.restrictAdjunction b).unit.app F) ≫
      (pushforwardSquare p a b q w).hom.app (F.restrict b)).app (a ''ᵁ V)) ≫ _ = _
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app, pushforwardSquare,
    Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrictAdjunction_counit_app_app,
    Category.id_comp, Category.comp_id]
  change F.presheaf.map _ ≫ F.presheaf.map _ ≫ F.presheaf.map _ = _
  erw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
  congr 1

private theorem pushforwardChartMorphism_isIso (F : Y.Modules)
    (H : IsPullback q b a p) : IsIso (pushforwardChartMorphism p a b q w F) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H V
  rw [pushforwardChartMorphism_app p a b q w F V h]
  change IsIso (F.presheaf.map ((eqToIso h).op.hom))
  infer_instance

private theorem pullbackSquare_adjoint {G : X.Modules} {F : Y.Modules}
    (i : G ⟶ (Scheme.Modules.pushforward p).obj F) :
    ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm
      ((Scheme.Modules.restrictFunctor a).map i ≫ pushforwardChartMorphism p a b q w F) =
    (pullbackSquare p a b q w).app G ≫
      (Scheme.Modules.restrictFunctor b).map
        (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm i) := by
  let adj₁ := adjSquare1 p b
  let adj₂ := adjSquare2 a q
  let η := (pushforwardSquare p a b q w).hom
  let α := pullbackSquare p a b q w
  let f := ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm i
  apply (adj₂.homEquiv G (F.restrict b)).injective
  have hα (g : (Scheme.Modules.pullback p ⋙ Scheme.Modules.restrictFunctor b).obj G ⟶ F.restrict b) :
      adj₂.homEquiv G _ (α.app G ≫ g) = adj₁.homEquiv G _ g ≫ η.app _ := by
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    change adj₂.unit.app G ≫ (Scheme.Modules.pushforward q ⋙ Scheme.Modules.pushforward a).map (α.app G) ≫ (Scheme.Modules.pushforward q ⋙ Scheme.Modules.pushforward a).map g =
      adj₁.unit.app G ≫ (Scheme.Modules.pushforward b ⋙ Scheme.Modules.pushforward p).map g ≫ η.app _
    rw [← Category.assoc, ← unit_conjugateEquiv_symm adj₁ adj₂ η G,
      Category.assoc, ← η.naturality]
  rw [hα]
  change (Scheme.Modules.restrictAdjunction a).homEquiv G _
      ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
        (((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm
          ((Scheme.Modules.restrictFunctor a).map i ≫ pushforwardChartMorphism p a b q w F))) =
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv G _
      ((Scheme.Modules.restrictAdjunction b).homEquiv _ _
        ((Scheme.Modules.restrictFunctor b).map f)) ≫ η.app _
  rw [Equiv.apply_symm_apply,
    (Scheme.Modules.restrictAdjunction a).homEquiv_naturality_left]
  dsimp only [pushforwardChartMorphism]
  rw [Equiv.apply_symm_apply]
  have hf : (Scheme.Modules.restrictAdjunction b).homEquiv _ _
      ((Scheme.Modules.restrictFunctor b).map f) =
      f ≫ (Scheme.Modules.restrictAdjunction b).unit.app F := by
    rw [Adjunction.homEquiv_unit]
    exact ((Scheme.Modules.restrictAdjunction b).unit.naturality f).symm
  rw [hf, (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv_naturality_right]
  dsimp only [f, η]
  rw [Equiv.apply_symm_apply, Category.assoc]

end Square

private theorem finite_sections_inside_presentation {X : Scheme.{u}} (N : X.Modules)
    {U V : X.Opens} (hV : IsAffineOpen V) (hi : V ≤ U)
    (P : (N.restrict U.ι).Presentation) [hP : P.IsFinite] :
    Module.Finite Γ(X,V) Γ(N,V) := by
  let a := X.homOfLE hi
  let b := hV.isoSpec.inv ≫ a
  let Q := Scheme.Modules.presentationRestrict b P
  letI : Q.IsFinite :=
    ⟨⟨hP.isFiniteType_generators.finite⟩,
      ⟨hP.isFiniteType_relations.finite⟩⟩
  have hb : b ≫ U.ι = hV.fromSpec := by
    change (hV.isoSpec.inv ≫ X.homOfLE hi) ≫ U.ι = hV.isoSpec.inv ≫ V.ι
    rw [Category.assoc, Scheme.homOfLE_ι]
  let e := (Scheme.Modules.restrictFunctorComp b U.ι).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hb
  obtain ⟨Q', hQ'⟩ := transport_finite_presentation (e.app N).hom (Iso.isIso_hom (e.app N)) Q inferInstance
  letI : Module.Finite Γ(X,V) (moduleSpecΓFunctor.obj (N.restrict hV.fromSpec)) :=
    @finite_of_presentation _ _ Q' hQ'
  exact Module.Finite.of_surjective (specChartSections hV N).toLinearMap
    (specChartSections hV N).surjective

set_option maxHeartbeats 1600000 in
private theorem finite_coherent_on_spec {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (hN : IsCoherent N) : Module.Finite R (moduleSpecΓFunctor.obj N) := by
  letI : N.IsFinitePresentation := hN
  letI : N.IsQuasicoherent := (hN.exists_quasicoherentData.choose).isQuasicoherent
  obtain ⟨ι, W, hW, hP⟩ := finite_local_presentation N hN
  rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover] at hW
  let S : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ W i}
  have hS : Ideal.span S = ⊤ := by
    rw [← Subtype.range_coe (s := S)]
    apply (PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := (Subtype.val : S → R))).mp
    apply top_unique
    intro x hx
    have hx' : x ∈ iSup W := hW.symm ▸ hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
    obtain ⟨V, ⟨W', ⟨r, rfl⟩, hEq⟩, hr, hr'⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hi (W i).isOpen
    subst V
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr'⟩, hr⟩
  let V (r : S) : (Spec R).Opens := PrimeSpectrum.basicOpen r.val
  let A (r : S) : Type u := Γ(Spec R,V r)
  let M (r : S) : Type u := Γ(N,V r)
  let M₀ : Type u := moduleSpecΓFunctor.obj N
  let l (r : S) : M₀ →ₗ[R] M r :=
    ((modulesSpecToSheaf.obj N).obj.map (V r).leTop.op).hom
  letI (r : S) : IsLocalizedModule.Away r.val (l r) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance r.val
  have hM (r : S) : Module.Finite (A r) (M r) := by
    obtain ⟨i, hi⟩ := r.property
    obtain ⟨P, hP⟩ := hP i
    letI := hP
    exact finite_sections_inside_presentation N (IsAffineOpen.Spec_basicOpen r.val) hi P
  exact Module.Finite.of_localizationSpan' (Rₚ := A) (Mₚ := M) S hS l hM

private theorem finite_coherent_on_affine_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (F : X.Modules) (hF : IsCoherent F) :
    Module.Finite Γ(X,U) Γ(F,U) := by
  letI := finite_coherent_on_spec (F.restrict hU.fromSpec) (coherent_restrict _ _ hF)
  exact Module.Finite.of_surjective (specChartSections hU F).toLinearMap
    (specChartSections hU F).surjective

private theorem preservesKernel_pushforward
    {C : Type v} {D : Type w} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {a : C ⥤ D} [Functor.IsContinuous a J K]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (φ : S ⟶ (a.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (SheafOfModules.pushforward φ) := by
  let Q := SheafOfModules.pushforward.{u} φ
  let P := SheafOfModules.forget.{u} S ⋙ PresheafOfModules.toPresheaf S.obj
  let P' := SheafOfModules.forget.{u} R ⋙ PresheafOfModules.toPresheaf R.obj
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj a.op
  haveI : ReflectsLimit ((parallelPair f 0) ⋙ Q) P := by
    dsimp only [P]
    exact reflectsLimit_of_reflectsIsomorphisms _ _
  haveI : PreservesLimit (parallelPair f 0) (Q ⋙ P) := by
    change PreservesLimit (parallelPair f 0) (P' ⋙ W)
    dsimp only [P', W]
    infer_instance
  exact preservesLimit_of_reflects_of_preserves Q P

private theorem preservesKernel_restrictFunctor {X Y : Scheme.{u}} (a : Y ⟶ X)
    [IsOpenImmersion a] {M N : X.Modules} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (Scheme.Modules.restrictFunctor a) := by
  dsimp only [Scheme.Modules.restrictFunctor]
  exact preservesKernel_pushforward _ f


end ChartDescentHelpers



end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844
open scoped AlgebraicGeometry
variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private def frobeniusOpenInclusion (U : X.Opens) :
    extensionProjection s ⁻¹ᵁ U ⟶ coefficientFrobenius s ⁻¹ᵁ (extensionProjection s ⁻¹ᵁ U) :=
  eqToHom (congrArg (fun f : curveBaseChange s ⟶ X => f ⁻¹ᵁ U)
    (show extensionProjection s = coefficientFrobenius s ≫ extensionProjection s from
      (coefficient_frobenius_over_curve s).symm))

private def sectionFrobeniusHom (U : X.Opens) : SectionRing s U →+* SectionRing s U :=
  ((coefficientFrobenius s).appLE _ _ (frobeniusOpenInclusion s U).le).hom

private theorem sectionFrobeniusHom_base (U : X.Opens) (a : Γ(X,U)) :
    sectionFrobeniusHom s U ((extensionProjection s).app U a) =
      (extensionProjection s).app U a := by
  let W := extensionProjection s ⁻¹ᵁ U
  let i := frobeniusOpenInclusion s U
  change (coefficientFrobenius s).appLE W W i.le ((extensionProjection s).app U a) = _
  rw [← CommRingCat.comp_apply, (extensionProjection s).app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]
  have congrApp (f g : curveBaseChange s ⟶ X) (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U)
      (hfg : f = g) : f.appLE U W hf a = g.appLE U W hg a := by
    subst g
    rfl
  exact congrApp _ _ _ _ (coefficient_frobenius_over_curve s)

private theorem sectionFrobeniusHom_coeff (U : X.Opens) (c : K k) :
    sectionFrobeniusHom s U (sectionCoefficients s (extensionProjection s ⁻¹ᵁ U) c) =
      sectionCoefficients s (extensionProjection s ⁻¹ᵁ U) (sigma k c) := by
  let W := extensionProjection s ⁻¹ᵁ U
  change (coefficientFrobenius s).appLE W W (frobeniusOpenInclusion s U).le
    (sectionCoefficients s W c) = _
  rw [← CommRingCat.comp_apply, sectionCoefficients_frobenius, CommRingCat.comp_apply]
  rfl

private def sectionFrobeniusAlgHom (U : X.Opens) :
    letI := baseToExtensionAlgebra s U
    SectionRing s U →ₐ[Γ(X,U)] SectionRing s U := by
  letI := baseToExtensionAlgebra s U
  exact ⟨sectionFrobeniusHom s U, sectionFrobeniusHom_base s U⟩

private theorem frobeniusSections_smul (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (r : SectionRing s U) (v : ExtendedSections s F U) :
    frobeniusSections s F e U (r • v) =
      sectionFrobeniusHom s U r • frobeniusSections s F e U v := by
  let W := extensionProjection s ⁻¹ᵁ U
  let i := frobeniusOpenInclusion s U
  have happ : (frobeniusOnPushforward s F e).hom.app U =
      (frobeniusPushforwardIso s F e).hom.app W ≫ F.presheaf.map i.op := by
    simp only [frobeniusOnPushforward, Iso.trans_hom, Functor.mapIso_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
      Category.comp_id]
    rfl
  change (frobeniusOnPushforward s F e).hom.app U (r • v) =
    (sectionFrobeniusHom s U r : Γ(curveBaseChange s,W)) •
      (show Γ(F,W) from (frobeniusOnPushforward s F e).hom.app U v)
  rw [happ]
  change F.presheaf.map i.op ((frobeniusPushforwardIso s F e).hom.app W (r • v)) =
    sectionFrobeniusHom s U r • F.presheaf.map i.op ((frobeniusPushforwardIso s F e).hom.app W v)
  rw [Scheme.Modules.Hom.app_smul]
  change F.presheaf.map i.op ((coefficientFrobenius s).app W r •
    (show Γ(F,coefficientFrobenius s ⁻¹ᵁ W) from (frobeniusPushforwardIso s F e).hom.app W v)) = _
  rw [Scheme.Modules.map_smul]
  rfl

private def frobeniusSectionsSemilinear (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) :
    ExtendedSections s F U →ₛₗ[sectionFrobeniusHom s U] ExtendedSections s F U :=
  { (frobeniusSections s F e U).toAddMonoidHom with
    map_smul' := frobeniusSections_smul s F e U }

end

section

open scoped BigOperators

private theorem tensor_mem_adjoin_finite_coefficients
    {k K A B : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [Algebra K B] [IsScalarTower k A B] [IsScalarTower k K B]
    [Algebra.IsPushout k A K B] (b : B) :
    ∃ S : Finset K, b ∈ Algebra.adjoin A ((algebraMap K B) '' (S : Set K)) := by
  classical
  let e := Algebra.IsPushout.equiv k A K B
  obtain ⟨t, rfl⟩ := e.surjective b
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, by rw [map_zero]; exact (Algebra.adjoin A _).zero_mem⟩
  | tmul a c =>
    refine ⟨{c}, ?_⟩
    rw [Algebra.IsPushout.equiv_tmul]
    exact (Algebra.adjoin A _).mul_mem ((Algebra.adjoin A _).algebraMap_mem a)
      (Algebra.subset_adjoin ⟨c, by simp, rfl⟩)
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, ?_⟩
    rw [map_add]
    exact (Algebra.adjoin A _).add_mem
      (Algebra.adjoin_mono (Set.image_mono (by simp)) hS)
      (Algebra.adjoin_mono (Set.image_mono (by simp)) hT)

private theorem exists_finite_coefficient_field
    {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    {I : Type v} [Finite I] (A B : I → Type u)
    [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra k (B i)] [∀ i, Algebra (A i) (B i)] [∀ i, Algebra K (B i)]
    [∀ i, IsScalarTower k (A i) (B i)] [∀ i, IsScalarTower k K (B i)]
    [∀ i, Algebra.IsPushout k (A i) K (B i)] (b : ∀ i, B i) :
    ∃ L : IntermediateField k K, Finite L ∧
      ∀ i, b i ∈ Algebra.adjoin (A i) ((algebraMap K (B i)) '' (L : Set K)) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  choose S hS using fun i => tensor_mem_adjoin_finite_coefficients (k := k) (K := K) (A := A i) (b i)
  let T := Finset.univ.biUnion S
  let L := IntermediateField.adjoin k (T : Set K)
  haveI : Finite (↑(T : Set K)) := T.finite_toSet.to_subtype
  haveI : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨L, Module.finite_of_finite k, fun i => ?_⟩
  apply Algebra.adjoin_mono (Set.image_mono ?_) (hS i)
  intro a ha
  exact IntermediateField.subset_adjoin k _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)

private theorem finite_coefficient_subalgebra
    {k K A B : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [Algebra K B] [IsScalarTower k A B] [IsScalarTower k K B]
    (L : IntermediateField k K) [Finite L] :
    Module.Finite A (Algebra.adjoin A ((algebraMap K B) '' (L : Set K))) := by
  apply Algebra.finite_adjoin_of_finite_of_isIntegral
  · exact (Set.toFinite (L : Set K)).image _
  · rintro _ ⟨a, _, rfl⟩
    have ha : IsIntegral k (algebraMap K B a) :=
      (Algebra.IsIntegral.isIntegral (R := k) a).map (IsScalarTower.toAlgHom k K B)
    exact ha.tower_top


end

section

open scoped BigOperators

private theorem mem_span_over_subalgebra {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (D : Subalgebra A B) {I : Type*} [Fintype I]
    (g : I → M) (c : I → B) (hc : ∀ i, c i ∈ D) :
    (∑ i, c i • g i) ∈ Submodule.span D (Set.range g) := by
  apply Submodule.sum_mem
  intro i hi
  exact (Submodule.span D (Set.range g)).smul_mem ⟨c i, hc i⟩
    (Submodule.subset_span ⟨i, rfl⟩)

private theorem frobenius_preserves_coefficient_subalgebra
    {k K A B : Type*} [Field k] [Fintype k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [Algebra A B] [Algebra K B]
    (L : IntermediateField k K) (τ : B →ₐ[A] B)
    (hτ : ∀ x : K, τ (algebraMap K B x) =
      algebraMap K B (FiniteField.frobeniusAlgHom k K x))
    {b : B} (hb : b ∈ Algebra.adjoin A ((algebraMap K B) '' (L : Set K))) :
    τ b ∈ Algebra.adjoin A ((algebraMap K B) '' (L : Set K)) := by
  let D := Algebra.adjoin A ((algebraMap K B) '' (L : Set K))
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hτ]
    apply Algebra.subset_adjoin
    refine ⟨_, ?_, rfl⟩
    change y ^ Fintype.card k ∈ L
    exact L.toSubfield.toSubring.pow_mem hy (Fintype.card k)
  | algebraMap a => rw [τ.commutes]; exact D.algebraMap_mem a
  | add x y _ _ hx hy => rw [map_add]; exact D.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact D.mul_mem hx hy

private theorem map_span_of_maps_generators
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (D : Subalgebra A B) (τ : B →ₐ[A] B)
    (hτ : ∀ a ∈ D, τ a ∈ D) (T : M →ₛₗ[τ.toRingHom] M)
    {I : Type*} (g : I → M) (hg : ∀ i, T (g i) ∈ Submodule.span D (Set.range g)) :
    ∀ x ∈ Submodule.span D (Set.range g), T x ∈ Submodule.span D (Set.range g) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    change T (a.val • x) ∈ Submodule.span D (Set.range g)
    rw [T.map_smulₛₗ]
    exact (Submodule.span D (Set.range g)).smul_mem ⟨τ a, hτ a a.property⟩ hx

private theorem periodic_of_integral_endomorphism
    {k M : Type*} [Field k] [Fintype k] [AddCommGroup M] [Module k M]
    (T : Module.End k M) (hT : Injective T) (h : IsIntegral k T) (x : M) :
    ∃ n > 0, T^[n] x = x := by
  let D := Algebra.adjoin k ({T} : Set (Module.End k M))
  let a : D := ⟨T, Algebra.subset_adjoin (Set.mem_singleton T)⟩
  letI : Module.Finite k D := Algebra.finite_adjoin_simple_of_isIntegral h
  letI : Finite D := Module.finite_of_finite k
  have ha (n : ℕ) : ((a ^ n : D) : Module.End k M) = T ^ n := map_pow D.val a n
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  wlog hh : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (le_of_not_gt hh) hij.symm)
  have heq : T ^ i = T ^ j := (ha i).symm.trans ((congrArg Subtype.val h).trans (ha j))
  have hxy : T^[i] x = T^[j] x := by
    rw [← Module.End.pow_apply, ← Module.End.pow_apply, heq]
  refine ⟨j - i, Nat.sub_pos_of_lt hh, (hT.iterate i) ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hh.le]
  exact hxy.symm

end

section

open scoped BigOperators

open scoped BigOperators

private theorem exists_finite_stable_span
    {k K A B M : Type u} [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra.IsIntegral k K] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra A B] [Algebra K B]
    [IsScalarTower k A B] [IsScalarTower k K B] [Algebra.IsPushout k A K B]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    (τ : B →ₐ[A] B)
    (hτ : ∀ a : K, τ (algebraMap K B a) = algebraMap K B (FiniteField.frobeniusAlgHom k K a))
    (T : M →ₛₗ[τ.toRingHom] M) {I : Type u} [Fintype I]
    (g : I → M) (hg : ∀ i, ∃ c : I → B, T (g i) = ∑ j, c j • g j) :
    ∃ L : IntermediateField k K, Finite L ∧
    let D := Algebra.adjoin A ((algebraMap K B) '' (L : Set K))
    let H := (Submodule.span D (Set.range g)).restrictScalars A
    Module.Finite A H ∧ ∀ x ∈ H, T x ∈ H := by
  classical
  choose c hc using hg
  let Δ := I × I
  letI (i : Δ) : CommRing ((fun _ : Δ => A) i) := inferInstanceAs (CommRing A)
  letI (i : Δ) : CommRing ((fun _ : Δ => B) i) := inferInstanceAs (CommRing B)
  obtain ⟨L, hL, hmem⟩ := exists_finite_coefficient_field
    (k := k) (K := K) (A := fun _ : Δ => A) (B := fun _ : Δ => B)
    (fun ij => c ij.1 ij.2)
  let D := Algebra.adjoin A ((algebraMap K B) '' (L : Set K))
  letI : Finite L := hL
  letI : Module.Finite A D := finite_coefficient_subalgebra L
  let H := Submodule.span D (Set.range g)
  have hg' (i : I) : T (g i) ∈ H := hc i ▸
    mem_span_over_subalgebra D g (c i) (fun j => hmem (i, j))
  refine ⟨L, hL, ?_, ?_⟩
  · have hfg : H.FG := Submodule.fg_span (Set.finite_range g)
    have hfg' : (H.restrictScalars A).FG := hfg.restrictScalars
    exact Module.Finite.of_fg hfg'
  · exact map_span_of_maps_generators D τ
      (fun _ hb => frobenius_preserves_coefficient_subalgebra L τ hτ hb) T g hg'


end

section

open scoped BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

private theorem ideal_comap_iInf {T Z : Scheme.{u}} (f : T ⟶ Z) [IsOpenImmersion f]
    {I : Type v} [Finite I] (J : I → Z.IdealSheafData) :
    (iInf J).comap f = ⨅ i, (J i).comap f := by
  apply Scheme.IdealSheafData.ext
  funext W
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.comap_iInf]

private theorem ideal_comap_ker_open {T Z P Q : Scheme.{u}} (f : P ⟶ Z) [QuasiCompact f]
    (a : T ⟶ Z) [IsOpenImmersion a] (g : Q ⟶ T) (b : Q ⟶ P)
    (h : IsPullback g b a f) : f.ker.comap a = g.ker := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g b a h]

set_option maxHeartbeats 1200000 in
private theorem glue_ideal_of_open_charts {Z : Scheme.{u}} {I : Type v} [Finite I]
    (T : I → Scheme.{u}) (a : ∀ i, T i ⟶ Z) [∀ i, IsOpenImmersion (a i)]
    [∀ i, QuasiCompact (a i)] (J : ∀ i, (T i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (a i) (a j)) =
      (J j).comap (pullback.snd (a i) (a j))) :
    ∃ K : Z.IdealSheafData, ∀ i, K.comap (a i) = J i := by
  let K : Z.IdealSheafData := ⨅ i, (J i).map (a i)
  refine ⟨K, ?_⟩
  intro j
  have hK : K ≤ (J j).map (a j) := iInf_le (fun i => (J i).map (a i)) j
  apply le_antisymm
  · exact Scheme.IdealSheafData.le_map_iff_comap_le.mp hK
  rw [show K = iInf (fun i => (J i).map (a i)) from rfl, ideal_comap_iInf]
  refine le_iInf (f := fun i => ((J i).map (a i)).comap (a j)) ?_
  intro i
  let P := pullback (a j) (a i)
  let f : P ⟶ T j := pullback.fst _ _
  let g : P ⟶ T i := pullback.snd _ _
  let Z' := pullback g (J i).subschemeι
  let b : Z' ⟶ P := pullback.fst _ _
  let c : Z' ⟶ (J i).subscheme := pullback.snd _ _
  have h : IsPullback (b ≫ f) c (a j) ((J i).subschemeι ≫ a i) :=
    (IsPullback.of_hasPullback g (J i).subschemeι).paste_horiz
      (IsPullback.of_hasPullback (a j) (a i))
  have he : ((J i).map (a i)).comap (a j) = ((J i).comap g).map f := by
    change (((J i).subschemeι ≫ a i).ker).comap (a j) = _
    rw [ideal_comap_ker_open _ _ _ _ h, ← Scheme.IdealSheafData.map_ker]
    rfl
  rw [he, ← hJ j i]
  exact Scheme.IdealSheafData.le_map_comap (J j) f


end

end

section

open Function AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace S_mo_26844
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
private theorem extensionProjection_affine : IsAffineHom (extensionProjection s) := by
  change IsAffineHom (pullback.fst s (closureProjection k))
  exact @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ (@IsAffineHom)
    isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback s (closureProjection k)).flip
    (inferInstance : IsAffineHom (closureProjection k))


private theorem affineChartSquare {X Y : Scheme.{u}} (p : Y ⟶ X)
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    IsPullback (Spec.map (p.app U)) hV.fromSpec hU.fromSpec p := by
  have hh := hU.SpecMap_appLE_fromSpec p hV le_rfl
  rw [p.appLE_eq_app] at hh
  refine IsOpenImmersion.isPullback _ _ _ _ hh.symm ?_
  rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]

private theorem isQuasicoherent_restricted_fixedSheaf
    (F : (curveBaseChange s).Modules) [F.IsQuasicoherent]
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ((frobeniusFixedSheaf s F e).restrict hU.fromSpec).IsQuasicoherent := by
  let p := extensionProjection s
  letI : IsAffineHom p := extensionProjection_affine s
  have hV : IsAffineOpen (p ⁻¹ᵁ U) := hU.preimage p
  let Q := (Scheme.Modules.pushforward p).obj F
  let a := hU.fromSpec
  let R := Scheme.Modules.restrictFunctor a
  have H := affineChartSquare p U hU hV
  let m := pushforwardChartMorphism p a hV.fromSpec (Spec.map (p.app U)) H.w F
  letI : IsIso m := pushforwardChartMorphism_isIso p a hV.fromSpec _ H.w F H
  let hQ : (R.obj Q).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X,U)).ringCatSheaf).prop_of_iso
      (asIso m).symm (by
        letI : (F.restrict hV.fromSpec).IsQuasicoherent :=
          inferInstanceAs (((Scheme.Modules.restrictFunctor hV.fromSpec).obj F).IsQuasicoherent)
        apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
        letI : IsIso (F.restrict hV.fromSpec).fromTildeΓ :=
          (isQuasicoherent_iff_isIso_fromTildeΓ _).mp inferInstance
        exact isIso_fromTildeΓ_pushforward (p.app U) (F.restrict hV.fromSpec))
  let f := (frobeniusOnPushforward s F e).hom - 𝟙 _
  letI : PreservesLimit (parallelPair f 0) R := preservesKernel_restrictFunctor a f
  letI : R.PreservesZeroMorphisms := by
    constructor
    intro M N
    rfl
  have hk := @isQuasicoherent_kernel_on_spec _ _ _ (R.map f) hQ hQ
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X,U)).ringCatSheaf).prop_of_iso
    (PreservesKernel.iso R f).symm hk

private theorem chart_comparison_isIso_of_sections
    (F : (curveBaseChange s).Modules) [F.IsQuasicoherent]
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (hU : IsAffineOpen U)
    (hg : Function.Bijective (fixedSectionAffineComparison s F e U)) :
    let p := extensionProjection s
    letI : IsAffineHom p := extensionProjection_affine s
    IsIso ((Scheme.Modules.restrictFunctor (hU.preimage p).fromSpec).map
      (frobeniusFixedSheafComparison s F e)) := by
  let p := extensionProjection s
  letI : IsAffineHom p := extensionProjection_affine s
  let hV : IsAffineOpen (p ⁻¹ᵁ U) := hU.preimage p
  let a := hU.fromSpec
  let b := hV.fromSpec
  let q := Spec.map (p.app U)
  let H := affineChartSquare p U hU hV
  let G := frobeniusFixedSheaf s F e
  let i : G ⟶ (Scheme.Modules.pushforward p).obj F := kernel.ι _
  let i' := (Scheme.Modules.restrictFunctor a).map i ≫
    pushforwardChartMorphism p a b q H.w F
  let N := G.restrict a
  let M := F.restrict b
  letI : N.IsQuasicoherent := isQuasicoherent_restricted_fixedSheaf s F e U hU
  letI : M.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.restrictFunctor b).obj F).IsQuasicoherent)
  let α := pullbackSquare p a b q H.w
  letI : IsIso α := conjugateEquiv_symm_iso _ _ _
  let adj := Scheme.Modules.pullbackPushforwardAdjunction q
  let l := specPullbackEquivalence (p.app U) N M
    ((adj.homEquiv _ _).symm (N.fromTildeΓ ≫ i'))
  letI : Algebra Γ(X,U) (SectionRing s U) := baseToExtensionAlgebra s U
  let e₁ := specChartSections hU G
  let e₂ := specChartSections hV F
  let l' := fixedSectionAffineComparison s F e U
  let t := e₁.baseChange Γ(X,U) (SectionRing s U)
  let L := e₂.toLinearMap.comp l.hom
  let L' := l'.comp t.toLinearMap
  have hm : ModuleCat.ofHom L = ModuleCat.ofHom L' := by
    apply ModuleCat.ExtendScalars.hom_ext (f := (p.app U).hom) (M := moduleSpecΓFunctor.obj N)
    intro v
    change e₂ (l ((1 : SectionRing s U) ⊗ₜ[Γ(X,U),(p.app U).hom] v)) =
      l' (t ((1 : SectionRing s U) ⊗ₜ[Γ(X,U),(p.app U).hom] v))
    have h₁ : l ((1 : SectionRing s U) ⊗ₜ[Γ(X,U),(p.app U).hom] v) = i'.app ⊤ v :=
      specPullbackEquivalence_apply_one_tmul (p.app U) i' v
    rw [h₁]
    have h₂ : t ((1 : SectionRing s U) ⊗ₜ[Γ(X,U),(p.app U).hom] v) =
        (1 : SectionRing s U) ⊗ₜ[Γ(X,U)] e₁ v :=
      rfl
    rw [h₂]
    have h₃ (w : FixedSections s F e U) :
        l' ((1 : SectionRing s U) ⊗ₜ[Γ(X,U)] w) = i.app U w := by
      change (1 : SectionRing s U) • fixedSectionInclusionAffine s F e U w = _
      rw [one_smul]
      rfl
    rw [h₃]
    let hₐ : a ''ᵁ (⊤ : (Spec Γ(X,U)).Opens) = U :=
      a.image_top_eq_opensRange.trans hU.opensRange_fromSpec
    let hᵦ : b ''ᵁ (⊤ : (Spec (SectionRing s U)).Opens) = p ⁻¹ᵁ U :=
      b.image_top_eq_opensRange.trans hV.opensRange_fromSpec
    let hₚ := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H ⊤
    change F.presheaf.map (eqToHom hᵦ.symm).op (i'.app ⊤ v) =
      i.app U (G.presheaf.map (eqToHom hₐ.symm).op v)
    dsimp only [i']
    rw [Scheme.Modules.Hom.comp_app, pushforwardChartMorphism_app p a b q H.w F ⊤ hₚ]
    let Q := (Scheme.Modules.pushforward p).obj F
    have hh : F.presheaf.map (eqToHom hₚ).op ≫ F.presheaf.map (eqToHom hᵦ.symm).op =
        Q.presheaf.map (eqToHom hₐ.symm).op := by
      erw [← F.presheaf.map_comp]
      change F.presheaf.map _ = F.presheaf.map _
      congr 1
    have hn : i.app (a ''ᵁ ⊤) ≫ Q.presheaf.map (eqToHom hₐ.symm).op =
        G.presheaf.map (eqToHom hₐ.symm).op ≫ i.app U :=
      (i.mapPresheaf.naturality (eqToHom hₐ.symm).op).symm
    have heq := congrArg (fun f : Γ(F, p ⁻¹ᵁ (a ''ᵁ ⊤)) ⟶ Γ(F, p ⁻¹ᵁ U) =>
      f (i.app (a ''ᵁ ⊤) v)) hh
    have heq' := congrArg (fun f : Γ(G, a ''ᵁ ⊤) ⟶ Γ(F, p ⁻¹ᵁ U) => f v) hn
    exact heq.trans heq'
  have hcomp : e₂.toLinearMap.comp l.hom = l'.comp t.toLinearMap :=
    congrArg ModuleCat.Hom.hom hm
  have hl : Function.Bijective (e₂ ∘ l) := by
    rw [show e₂ ∘ l = (e₂.toLinearMap.comp l.hom : _ → _) from rfl, hcomp]
    exact hg.comp t.bijective
  letI : IsIso l := (ConcreteCategory.isIso_iff_bijective _).mpr
    ((Function.Bijective.of_comp_iff' e₂.bijective l).mp hl)
  letI : IsIso ((adj.homEquiv _ _).symm i') :=
    isIso_of_specPullbackEquivalence_isIso (p.app U) i'
  have hh := pullbackSquare_adjoint p a b q H.w i
  apply (isIso_comp_left_iff (α.app G) _).mp
  change IsIso (α.app G ≫ (Scheme.Modules.restrictFunctor b).map
    (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm i))
  exact hh ▸ (inferInstance : IsIso ((adj.homEquiv _ _).symm i'))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem descent_using_periodic_sections
    [SmoothOfRelativeDimension 1 s] (hp : IsProjectiveOverField s)
    (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {n : ℕ} (U₀ : Fin (n + 1) → X.Opens) (hU₀ : ∀ j, IsAffineOpen (U₀ j))
    (hCov₀ : iSup U₀ = ⊤)
    (periodic : ∀ i (v : ExtendedSections s F (U₀ i)),
      ∃ n > 0, (frobeniusSections s F e (U₀ i))^[n] v = v) :
    ∃ G : X.Modules, IsCoherent G ∧
      Nonempty ((Scheme.Modules.pullback (extensionProjection s)).obj G ≅ F) := by
  letI : IsProper s := proper_of_projective hp
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : F.IsFinitePresentation := hF
  letI : F.IsQuasicoherent := hF.exists_quasicoherentData.choose.isQuasicoherent
  let G := frobeniusFixedSheaf s F e
  let I := ULift.{u} (Fin (n + 1))
  let U (i : I) := U₀ i.down
  have hU (i : I) := hU₀ i.down
  have hCov : iSup U = ⊤ := by
    rw [show iSup U = iSup U₀ from
      (ULift.down_surjective.iSup_comp U₀)]
    exact hCov₀
  let p := extensionProjection s
  letI : IsAffineHom p :=
    extensionProjection_affine s
  let V (i : I) := p ⁻¹ᵁ U i
  have hV i : IsAffineOpen (V i) := (hU i).preimage p
  have hComp i := fixedSectionAffineComparison_bijective_and_finite s F e
    (U i) (hU i) (periodic i.down)
  have hG : IsCoherent G := by
    apply coherent_of_open_finite_presentations G U
      ((Opens.coversTop_iff _ U).mpr hCov)
    intro i
    letI : IsNoetherianRing Γ(X,U i) :=
      IsLocallyNoetherian.component_noetherian ⟨U i, hU i⟩
    letI : (G.restrict (hU i).fromSpec).IsQuasicoherent :=
      isQuasicoherent_restricted_fixedSheaf s F e (U i) (hU i)
    letI : Module.Finite Γ(X,U i) (FixedSections s F e (U i)) :=
      (hComp i).2 (finite_coherent_on_affine_open (hV i) F hF)
    let eqv := specChartSections (hU i) G
    letI : Module.Finite Γ(X,U i) (moduleSpecΓFunctor.obj (G.restrict (hU i).fromSpec)) :=
      Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective
    obtain ⟨P, hP⟩ := finite_presentation_of_affine_sections (G.restrict (hU i).fromSpec)
    letI := hP
    let a := (hU i).isoSpec.hom
    let P' := Scheme.Modules.presentationRestrict a P
    let α := (Scheme.Modules.restrictFunctorComp a (hU i).fromSpec).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (show a ≫ (hU i).fromSpec = (U i).ι by
        exact (hU i).isoSpec_hom_fromSpec)
    letI : P'.IsFinite :=
      ⟨⟨hP.isFiniteType_generators.finite⟩,
        ⟨hP.isFiniteType_relations.finite⟩⟩
    letI : IsIso (α.app G).hom := Iso.isIso_hom (α.app G)
    exact transport_finite_presentation (α.app G).hom (Iso.isIso_hom (α.app G)) P' inferInstance
  have hi : IsIso (frobeniusFixedSheafComparison s F e) := by
    apply isIso_of_specCharts _ V hV (p.iSup_preimage_eq_top hCov)
    intro i
    exact chart_comparison_isIso_of_sections s F e (U i) (hU i) (hComp i).1
  exact ⟨G, hG, ⟨@asIso _ _ _ _ (frobeniusFixedSheafComparison s F e) hi⟩⟩

private theorem affine_frobenius_finite_submodule
    (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (hU : IsAffineOpen U) (v : ExtendedSections s F U) :
    letI := extensionScalars s F U
    ∃ H : Submodule Γ(X,U) (ExtendedSections s F U),
      Module.Finite Γ(X,U) H ∧ v ∈ H ∧ ∀ w ∈ H, frobeniusSections s F e U w ∈ H := by
  classical
  let A : Type u := Γ(X,U)
  let B : Type u := SectionRing s U
  let M : Type u := ExtendedSections s F U
  letI : Algebra A B := baseToExtensionAlgebra s U
  letI : Algebra k A := (baseSectionCoefficients s U).hom.toAlgebra
  letI : Algebra (K k) B := (sectionCoefficients s (extensionProjection s ⁻¹ᵁ U)).hom.toAlgebra
  letI : Algebra k B := ((algebraMap (K k) B).comp (algebraMap k (K k))).toAlgebra
  letI : IsScalarTower k (K k) B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (sectionCoefficients_algebraMap s U)).symm
  letI : Algebra.IsPushout k (K k) A B := CommRingCat.isPushout_iff_isPushout.mp
    (sectionCoefficients_isPushout s U hU)
  letI : Algebra.IsPushout k A (K k) B := Algebra.IsPushout.symm inferInstance
  letI : Module A M := extensionScalars s F U
  letI : IsScalarTower A B M := IsScalarTower.of_compHom A B M
  let p := extensionProjection s
  letI : IsAffineHom p :=
    show IsAffineHom (pullback.fst s (closureProjection k)) from
      @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ (@IsAffineHom)
        isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _
        (IsPullback.of_hasPullback s (closureProjection k)).flip
        (inferInstance : IsAffineHom (closureProjection k))
  letI : Module.Finite B M := finite_coherent_on_affine_open (hU.preimage p) F hF
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := B) (M := M))
  let G : Set M := insert v S
  letI : Finite G := (hS.insert v).to_subtype
  letI : Fintype G := Fintype.ofFinite G
  let g : G → M := Subtype.val
  have hG : Submodule.span B (Set.range g) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_mono
    intro x hx
    exact ⟨⟨x, Set.mem_insert_of_mem v hx⟩, rfl⟩
  let τ := sectionFrobeniusAlgHom s U
  let T := frobeniusSectionsSemilinear s F e U
  have hT (i : G) : ∃ c : G → B, T (g i) = ∑ j, c j • g j := by
    have hm : T (g i) ∈ Submodule.span B (Set.range g) := by rw [hG]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm
    exact ⟨c, hc.symm⟩
  obtain ⟨L, _, hf, hstable⟩ := exists_finite_stable_span (k := k) (K := K k)
    (A := A) (B := B) (M := M) τ (sectionFrobeniusHom_coeff s U) T g hT
  let D := Algebra.adjoin A ((algebraMap (K k) B) '' (L : Set (K k)))
  refine ⟨(Submodule.span D (Set.range g)).restrictScalars A, hf, ?_, hstable⟩
  exact Submodule.subset_span ⟨⟨v, Set.mem_insert v S⟩, rfl⟩

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844
open scoped AlgebraicGeometry Polynomial

set_option maxHeartbeats 1500000 in
private theorem affineBasicModuleLifts {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (M : X.Modules) [M.IsQuasicoherent] (f : Γ(X,U)) :
    let W := X.basicOpen f
    let i : W ⟶ U := homOfLE (X.basicOpen_le f)
    (∀ v : Γ(M,W), ∃ n : ℕ, ∃ w : Γ(M,U),
      M.presheaf.map i.op w = (X.presheaf.map i.op f)^n • v) ∧
    (∀ w : Γ(M,U), M.presheaf.map i.op w = 0 → ∃ n : ℕ, f^n • w = 0) := by
  let W := X.basicOpen f
  let i : W ⟶ U := homOfLE (X.basicOpen_le f)
  let a : Spec Γ(X,U) ⟶ X := hU.fromSpec
  let V : (Spec Γ(X,U)).Opens := PrimeSpectrum.basicOpen f
  let P : (Spec Γ(X,U)).Modules := M.restrict a
  let r : V ⟶ (⊤ : (Spec Γ(X,U)).Opens) := homOfLE le_top
  let h : a ''ᵁ ⊤ = U := a.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let hV : a ''ᵁ V = W := hU.fromSpec_image_basicOpen f
  let e := restrictSections a M V W hV
  let e₀ := restrictSections a M ⊤ U h
  let l := ((modulesSpecToSheaf.obj P).obj.map r.op).hom
  have hloc : IsLocalizedModule.Away f l :=
    (isIso_fromTildeΓ_iff_isLocalizing P).mp inferInstance f
  have hr : (M.restrict a).presheaf.map r.op ≫ e.hom = e₀.hom ≫ M.presheaf.map i.op := by
    dsimp only [e, e₀, restrictSections, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    rw [Scheme.Modules.map_restrictAppIso_hom_assoc, Category.assoc]
    rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
    congr 1
  have hrel (w : Γ(P,(⊤ : (Spec Γ(X,U)).Opens))) :
      e.hom (l w) = M.presheaf.map i.op (e₀.hom w) :=
    congrArg (fun g : Γ(P,(⊤ : (Spec Γ(X,U)).Opens)) ⟶ Γ(M,W) => g w) hr
  have hs (c : Γ(X,U)) (x : Γ(P,V)) :
      e.hom (c • x) = X.presheaf.map i.op c • e.hom x := by
    erw [Scheme.Modules.smul_Spec_def]
    let c' := (Spec Γ(X,U)).presheaf.map V.leTop.op ((Scheme.ΓSpecIso Γ(X,U)).inv c)
    have hh' := Scheme.Modules.smul_restrictAppIso_hom_apply a M V c'
      (show Γ(M.restrict a,V) from x)
    change M.presheaf.map (eqToHom hV.symm).op
        ((M.restrictAppIso a V).hom (c' • (show Γ(M.restrict a,V) from x))) =
      _ • M.presheaf.map (eqToHom hV.symm).op ((M.restrictAppIso a V).hom x)
    rw [hh', Scheme.Modules.map_smul]
    congr 1
    have hh : hU.fromSpec.appLE U V (by rw [hU.fromSpec_preimage_self]; exact le_top) =
        (Scheme.ΓSpecIso Γ(X,U)).inv ≫ (Spec Γ(X,U)).presheaf.map V.leTop.op := by
      change hU.fromSpec.app U ≫ (Spec Γ(X,U)).presheaf.map _ = _
      rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      rfl
    have hring : (((Scheme.ΓSpecIso Γ(X,U)).inv ≫
        (Spec Γ(X,U)).presheaf.map V.leTop.op) ≫ (a.appIso V).inv) ≫
        X.presheaf.map (eqToHom hV.symm).op = X.presheaf.map i.op := by
      rw [Category.assoc, ← hh, a.appLE_appIso_inv_assoc, ← Functor.map_comp]
      congr 1
    exact congrArg (fun g : Γ(X,U) ⟶ Γ(X,W) => g c) hring
  refine ⟨?_, ?_⟩
  · intro v
    obtain ⟨n, w, hw⟩ := hloc.surj _ _ (e.inv v)
    let w' : Γ(P,(⊤ : (Spec Γ(X,U)).Opens)) := w
    refine ⟨n, e₀.hom w', ?_⟩
    change M.presheaf.map i.op (e₀.hom w') = (X.presheaf.map i.op f)^n • v
    have hw' : f ^ n • (e.inv v : Γ(P,V)) = l w' := hw
    calc
      _ = e.hom (l w') := (hrel w').symm
      _ = e.hom (f ^ n • (e.inv v : Γ(P,V))) := congrArg e.hom hw'.symm
      _ = _ := by rw [hs, map_pow, Iso.inv_hom_id_apply]
  · intro w hw
    let w' := e₀.inv w
    have H : l w' = 0 := by
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      rw [hrel, show e₀.hom w' = w from Iso.inv_hom_id_apply e₀ w]
      change M.presheaf.map i.op w = e.hom 0
      rw [show M.presheaf.map i.op w = 0 from hw]
      exact (e.hom.hom.map_zero).symm
    have h' : l w' = l 0 := H.trans l.map_zero.symm
    letI : IsLocalizedModule.Away f l := hloc
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (f := l) f h'
    have hcn : f^n • (w' : Γ(P,(⊤ : (Spec Γ(X,U)).Opens))) = 0 := by
      change f^n • (w' : Γ(P,(⊤ : (Spec Γ(X,U)).Opens))) =
        f^n • (0 : Γ(P,(⊤ : (Spec Γ(X,U)).Opens))) at hn
      exact hn.trans (smul_zero _)
    let E := specChartSections hU M
    have hE : E w' = w := Iso.inv_hom_id_apply e₀ w
    refine ⟨n, ?_⟩
    have hh := congrArg E hcn
    calc
      f ^ n • w = f ^ n • E w' := congrArg (fun t : Γ(M,U) => f^n • t) hE.symm
      _ = E (f ^ n • w') := (E.map_smul (f^n) w').symm
      _ = E 0 := hh
      _ = 0 := E.map_zero

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844 Function
open scoped AlgebraicGeometry Polynomial

private theorem aeval_end_natural {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (f : A →+* B) (r : M →+ N) (hr : ∀ a v, r (a • v) = f a • r v)
    (T : Module.End A M) (S : Module.End B N) (h : Semiconj r T S)
    (v : M) (P : A[X]) :
    r (Polynomial.aeval T P v) = Polynomial.aeval S (P.map f) (r v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.End.pow_apply, hr]
    rw [(h.iterate_right n) v]

private def orbitIdeal {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (T : Module.End A M) (v : M) : Ideal A[X] where
  carrier := {P | Polynomial.aeval T P v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change Polynomial.aeval T p v = 0 at hp
    change Polynomial.aeval T q v = 0 at hq
    change Polynomial.aeval T (p + q) v = 0
    simp [hp,hq]
  smul_mem' := by
    intro p q hq
    change Polynomial.aeval T q v = 0 at hq
    change Polynomial.aeval T (p * q) v = 0
    simp [Module.End.mul_apply,hq]

private theorem periodic_of_orbit_monic
    {k A M : Type*} [Field k] [Fintype k] [CommRing A] [AddCommGroup M] [Module A M]
    (f : k →+* A) (T : Module.End A M) (v : M) (hT : Injective T)
    (P : k[X]) (hP : P.Monic) (hz : P.map f ∈ orbitIdeal T v) :
    ∃ n > 0, T^[n] v = v := by
  let I := orbitIdeal T v
  let J := Ideal.span ({P} : Set k[X])
  let φ := (Ideal.Quotient.mk I).comp (Polynomial.mapRingHom f)
  have hJ : J ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  let a : k[X] ⧸ J := Ideal.Quotient.mk J Polynomial.X
  let ψ := Ideal.Quotient.lift J φ hJ
  letI : Module.Finite k (k[X] ⧸ J) := hP.finite_quotient
  letI : Finite (k[X] ⧸ J) := Module.finite_of_finite k
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  wlog hh : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (le_of_not_gt hh) hij.symm)
  have h' : Ideal.Quotient.mk I (Polynomial.X ^ i) =
      Ideal.Quotient.mk I (Polynomial.X ^ j) := by
    have H := congrArg ψ h
    have ha : ψ a = Ideal.Quotient.mk I (Polynomial.X : A[X]) := by
      change φ Polynomial.X = _
      change Ideal.Quotient.mk I (Polynomial.map f Polynomial.X) = _
      rw [Polynomial.map_X]
    simpa only [map_pow, ha] using H
  have hmem : Polynomial.X ^ i - Polynomial.X ^ j ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, h', sub_self]
  change Polynomial.aeval T (Polynomial.X ^ i - Polynomial.X ^ j) v = 0 at hmem
  rw [map_sub, map_pow, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, sub_eq_zero,
    Module.End.pow_apply, Module.End.pow_apply] at hmem
  refine ⟨j - i, Nat.sub_pos_of_lt hh, (hT.iterate i) ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hh.le]
  exact hmem.symm

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private def chartFrobenius (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) :
    letI := extensionScalars s F U
    Module.End Γ(X,U) (ExtendedSections s F U) := by
  letI := extensionScalars s F U
  refine { (frobeniusSections s F e U).toAddMonoidHom with map_smul' := ?_ }
  intro a v
  change frobeniusSections s F e U ((extensionProjection s).app U a • v) =
    (extensionProjection s).app U a • frobeniusSections s F e U v
  rw [frobeniusSections_smul, sectionFrobeniusHom_base]

private theorem chartFrobenius_monic (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    (U : X.Opens) (hU : IsAffineOpen U) (v : ExtendedSections s F U) :
    letI := extensionScalars s F U
    ∃ P : Γ(X,U)[X], P.Monic ∧ Polynomial.aeval (chartFrobenius s F e U) P v = 0 := by
  letI := extensionScalars s F U
  obtain ⟨H,hfin,hv,hh⟩ := affine_frobenius_finite_submodule s F hF e U hU v
  let T := chartFrobenius s F e U
  let S := T.restrict (p := H) hh
  obtain ⟨P, hP, hzero⟩ := (Algebra.IsIntegral.isIntegral (R := Γ(X,U)) S)
  refine ⟨P, hP, ?_⟩
  have h := aeval_end_natural (RingHom.id Γ(X,U)) H.subtype.toAddMonoidHom
    (fun _ _ => rfl) S T (fun _ => rfl) ⟨v,hv⟩ P
  change Polynomial.aeval S P = 0 at hzero
  rw [Polynomial.map_id, hzero, LinearMap.zero_apply, map_zero] at h
  exact h.symm

private theorem chartRestrict_smul (F : (curveBaseChange s).Modules) {U V : X.Opens}
    (a : V ⟶ U) (f : Γ(X,U)) (v : ExtendedSections s F U) :
    letI := extensionScalars s F U
    letI := extensionScalars s F V
    extendedSectionsRestrict s F a (f • v) =
      X.presheaf.map a.op f • extendedSectionsRestrict s F a v := by
  let p := extensionProjection s
  let b : p ⁻¹ᵁ V ⟶ p ⁻¹ᵁ U := homOfLE (p.preimage_mono a.le)
  change F.presheaf.map b.op (p.app U f • v) =
    p.app V (X.presheaf.map a.op f) • F.presheaf.map b.op v
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun g : Γ(X,U) ⟶ Γ(curveBaseChange s,p ⁻¹ᵁ V) =>
    g f • F.presheaf.map b.op v) (p.naturality a.op).symm

private theorem chartFrobenius_aeval_restrict (F : (curveBaseChange s).Modules)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U V : X.Opens} (a : V ⟶ U) (v : ExtendedSections s F U) (P : Γ(X,U)[X]) :
    letI := extensionScalars s F U
    letI := extensionScalars s F V
    extendedSectionsRestrict s F a (Polynomial.aeval (chartFrobenius s F e U) P v) =
      Polynomial.aeval (chartFrobenius s F e V) (P.map (X.presheaf.map a.op).hom)
        (extendedSectionsRestrict s F a v) := by
  letI := extensionScalars s F U
  letI := extensionScalars s F V
  exact aeval_end_natural (X.presheaf.map a.op).hom (extendedSectionsRestrict s F a)
    (chartRestrict_smul s F a) (chartFrobenius s F e U) (chartFrobenius s F e V)
    (frobeniusSections_semiconj_restrict s F e a) v P

end

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial

private theorem integral_coefficient_of_proper {k : Type u} [Field k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) [UniversallyClosed f] :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844
open scoped AlgebraicGeometry Polynomial

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private abbrev lineBase (k : Type u) [Field k] : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private abbrev lineOver := pullback s (lineBase k)
private abbrev lineProjection : lineOver s ⟶ X := pullback.fst s (lineBase k)
private abbrev lineCoordinate : lineOver s ⟶ Spec (.of k[X]) := pullback.snd s (lineBase k)

private abbrev lineRing (U : X.Opens) := Γ(lineOver s, lineProjection s ⁻¹ᵁ U)

private def lineCoefficients (U : X.Opens) : CommRingCat.of k[X] ⟶ lineRing s U :=
  (Scheme.ΓSpecIso _).inv ≫ (lineCoordinate s).appLE ⊤ _ (by simp)

private def lineVariable (U : X.Opens) : lineRing s U := lineCoefficients s U Polynomial.X

private def linePoly (U : X.Opens) : Γ(X,U)[X] →+* lineRing s U :=
  Polynomial.eval₂RingHom ((lineProjection s).app U).hom (lineVariable s U)

private theorem lineCoefficients_isPushout (U : X.Opens) (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) (baseSectionCoefficients s U)
      (lineCoefficients s U) ((lineProjection s).app U) := by
  let p := lineProjection s
  let q := lineCoordinate s
  let W : (lineOver s).Opens := p ⁻¹ᵁ U
  have hsq : IsPullback p q s (lineBase k) := IsPullback.of_hasPullback _ _
  have heq : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp [W]
  have h := isIso_pushoutSection_of_isAffineOpen hsq (by simp) (by simp) heq
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have h' := ((isIso_pushoutSection_iff hsq _ _ heq).mp h).flip
  refine h'.of_iso' (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso _).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Scheme.ΓSpecIso_inv_naturality _).symm
  · simp [baseSectionCoefficients]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (Scheme.Hom.appLE_eq_app p)

private theorem linePoly_bijective (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (linePoly s U) := by
  let A : Type u := Γ(X,U)
  algebraize [(baseSectionCoefficients s U).hom, Polynomial.mapRingHom (baseSectionCoefficients s U).hom]
  have h := (CommRingCat.isPushout_of_isPushout k A k[X] A[X]).flip
  have h' := lineCoefficients_isPushout s U hU
  let e := h.isoPushout ≪≫ h'.isoPushout.symm
  have hC : CommRingCat.ofHom (Polynomial.C : A →+* A[X]) ≫ e.hom =
      (lineProjection s).app U := by simp [e]
  have hX : e.hom (Polynomial.X : A[X]) = lineVariable s U := by
    have hx : CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A)) ≫ e.hom =
        lineCoefficients s U := by
      change CommRingCat.ofHom (algebraMap k[X] A[X]) ≫ e.hom = _
      simp [e]
    have hx' := congrArg (fun f : CommRingCat.of k[X] ⟶ lineRing s U => f Polynomial.X) hx
    change e.hom (Polynomial.map (algebraMap k A) Polynomial.X) = _ at hx'
    rw [Polynomial.map_X] at hx'
    exact hx'
  have he : e.hom.hom = linePoly s U := by
    apply Polynomial.ringHom_ext
    · intro a
      change e.hom (Polynomial.C a) = (Polynomial.C a).eval₂ _ _
      rw [Polynomial.eval₂_C]
      exact congrArg (fun f : CommRingCat.of A ⟶ lineRing s U => f a) hC
    · exact hX.trans (Polynomial.eval₂_X _ _).symm
  rw [← he]
  exact ConcreteCategory.bijective_of_isIso e.hom

private theorem lineProjection_affine : IsAffineHom (lineProjection s) := by
  exact @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ (@IsAffineHom)
    isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback s (lineBase k)).flip
    (inferInstance : IsAffineHom (lineBase k))

private theorem lineVariable_restrict {V U : X.Opens} (a : V ⟶ U) :
    (lineOver s).presheaf.map (homOfLE ((lineProjection s).preimage_mono a.le)).op
      (lineVariable s U) = lineVariable s V := by
  let b : (lineProjection s ⁻¹ᵁ V) ⟶ (lineProjection s ⁻¹ᵁ U) :=
    homOfLE ((lineProjection s).preimage_mono a.le)
  have h : lineCoefficients s U ≫ (lineOver s).presheaf.map b.op = lineCoefficients s V := by
    unfold lineCoefficients
    rw [Category.assoc]
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv ≫ ·)
      (Scheme.Hom.appLE_map (lineCoordinate s)
        (show lineProjection s ⁻¹ᵁ U ≤ lineCoordinate s ⁻¹ᵁ ⊤ from by simp) b.op)
  exact congrArg (fun f : CommRingCat.of k[X] ⟶ lineRing s V => f Polynomial.X) h

private theorem linePoly_restrict {V U : X.Opens} (a : V ⟶ U) :
    ((lineOver s).presheaf.map (homOfLE ((lineProjection s).preimage_mono a.le)).op).hom.comp
      (linePoly s U) = (linePoly s V).comp (Polynomial.mapRingHom (X.presheaf.map a.op).hom) := by
  apply Polynomial.ringHom_ext
  · intro x
    change ((lineOver s).presheaf.map _).hom ((Polynomial.C x).eval₂ _ _) =
      (Polynomial.map _ (Polynomial.C x)).eval₂ _ _
    rw [Polynomial.map_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
    change ((lineOver s).presheaf.map _).hom ((lineProjection s).app U x) =
      (lineProjection s).app V (X.presheaf.map a.op x)
    exact congrArg (fun f : Γ(X,U) ⟶ lineRing s V => f x) ((lineProjection s).naturality a.op).symm
  · change ((lineOver s).presheaf.map _).hom ((Polynomial.X : Γ(X,U)[X]).eval₂ _ _) =
      (Polynomial.map _ Polynomial.X).eval₂ _ _
    rw [Polynomial.map_X, Polynomial.eval₂_X, Polynomial.eval₂_X]
    exact lineVariable_restrict s a


private theorem lineImage_local_finite {S : Scheme.{u}} (g : S ⟶ lineOver s) [QuasiCompact g]
    (U : X.Opens) (hU : IsAffineOpen U) (P : Γ(X,U)[X]) (hP : P.Monic)
    (hz : g.app (lineProjection s ⁻¹ᵁ U) (linePoly s U P) = 0) :
    ((g.imageι ≫ lineProjection s).app U).hom.Finite := by
  let W := lineProjection s ⁻¹ᵁ U
  letI : IsAffineHom (lineProjection s) := lineProjection_affine s
  have hW : IsAffineOpen W := hU.preimage _
  let R : Type u := Γ(X,U)
  let B : Type u := Γ(g.image,g.imageι ⁻¹ᵁ W)
  let f : R →+* B := ((g.imageι ≫ lineProjection s).app U).hom
  letI : Algebra R B := f.toAlgebra
  let x : B := g.imageι.app W (lineVariable s U)
  let a : R[X] →ₐ[R] B := Polynomial.aeval x
  have ha : a.toRingHom = (g.imageι.app W).hom.comp (linePoly s U) := by
    apply Polynomial.ringHom_ext
    · intro r
      change Polynomial.aeval x (Polynomial.C r) =
        g.imageι.app W ((Polynomial.C r).eval₂ _ _)
      rw [Polynomial.aeval_C, Polynomial.eval₂_C]
      rfl
    · change Polynomial.aeval x Polynomial.X =
        g.imageι.app W ((Polynomial.X : R[X]).eval₂ _ _)
      rw [Polynomial.aeval_X, Polynomial.eval₂_X]
  have hae (p : R[X]) : a p = g.imageι.app W (linePoly s U p) :=
    DFunLike.congr_fun ha p
  have hi : IsIntegral R x := by
    refine ⟨P, hP, ?_⟩
    apply g.toImage_app_injective ⟨W, hW⟩
    rw [map_zero]
    change g.toImage.app (g.imageι ⁻¹ᵁ W) (a P) = 0
    rw [hae]
    change (g.toImage ≫ g.imageι).app W (linePoly s U P) = 0
    rw [Scheme.Hom.congr_app g.toImage_imageι W, CommRingCat.comp_apply, hz, map_zero]
  have hsurj : Function.Surjective a := by
    rw [show (a : R[X] → B) = a.toRingHom from rfl, ha]
    exact (g.ker.subschemeι_app_surjective ⟨W,hW⟩).comp (linePoly_bijective s U hU).surjective
  let D := Algebra.adjoin R ({x} : Set B)
  letI : Module.Finite R D := Algebra.finite_adjoin_simple_of_isIntegral hi
  change (algebraMap R B).Finite
  apply RingHom.finite_algebraMap.mpr
  apply Module.Finite.of_surjective D.val.toLinearMap
  intro b
  have hb : b ∈ D := by
    change b ∈ Algebra.adjoin R ({x} : Set B)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact hsurj b
  exact ⟨⟨b, hb⟩, rfl⟩

private theorem lineImage_global_monic [IsProper s] {S : Scheme.{u}} (g : S ⟶ lineOver s)
    [QuasiCompact g] {I : Type u} (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hCov : iSup U = ⊤)
    (h : ∀ i, ∃ P : Γ(X,U i)[X], P.Monic ∧
      g.app (lineProjection s ⁻¹ᵁ U i) (linePoly s (U i) P) = 0) :
    ∃ P : k[X], P.Monic ∧ ((Scheme.ΓSpecIso _).inv ≫
      (g ≫ lineCoordinate s).appTop) P = 0 := by
  -- The image is finite on every affine chart, so its global coordinate is integral over k.
  let Z := g.image
  let p := lineProjection s
  let z := g.imageι ≫ p
  letI : IsAffineHom p := lineProjection_affine s
  letI : IsAffineHom z := inferInstanceAs (IsAffineHom (g.imageι ≫ p))
  letI : IsFinite z := by
    let P : MorphismProperty Scheme.{u} := fun _ _ f => IsFinite f
    let Q : AffineTargetMorphismProperty.{u} := affineAnd RingHom.Finite
    have hfin : HasAffineProperty P Q :=
      (HasAffineProperty.affineAnd_iff P RingHom.finite_respectsIso
        RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan).mpr
        (fun f => isFinite_iff f)
    exact (@HasAffineProperty.iff_of_iSup_eq_top P Q hfin _ _ z _
      (fun i => (⟨U i, hU i⟩ : X.affineOpens)) hCov).mpr (fun i => by
    change IsAffine _ ∧ ((z ∣_ U i).appTop).hom.Finite
    refine ⟨(hU i).preimage z, ?_⟩
    let f := z.app ((U i).ι ''ᵁ ⊤)
    let b := Z.presheaf.map (eqToHom (image_morphismRestrict_preimage z (U i) ⊤)).op
    have eq : ((z ∣_ U i).appTop).hom = b.hom.comp f.hom :=
      congrArg (fun q : Γ(X,(U i).ι ''ᵁ ⊤) ⟶
        Γ(Z,(z ⁻¹ᵁ U i).ι ''ᵁ (z ∣_ U i) ⁻¹ᵁ ⊤) => q.hom)
        (morphismRestrict_appTop z (U i))
    rw [eq]
    change (b.hom.comp f.hom).Finite
    apply (RingHom.finite_respectsIso.cancel_right_isIso f b).mpr
    change (z.app ((U i).ι ''ᵁ ⊤)).hom.Finite
    rw [Scheme.Opens.ι_image_top]
    obtain ⟨P, hP, hz⟩ := h i
    exact lineImage_local_finite s g (U i) (hU i) P hP hz)
  letI : IsProper (z ≫ s) := inferInstance
  let x : Γ(Z, ⊤) := ((Scheme.ΓSpecIso _).inv ≫
    (g.imageι ≫ lineCoordinate s).appTop) (Polynomial.X : k[X])
  have hx := integral_coefficient_of_proper (z ≫ s) x
  obtain ⟨P, hP, hzero⟩ := hx
  refine ⟨P, hP, ?_⟩
  let a : CommRingCat.of k[X] ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso _).inv ≫
    (g.imageι ≫ lineCoordinate s).appTop
  have hc : a.hom.comp Polynomial.C = ((Scheme.ΓSpecIso _).inv ≫ (z ≫ s).appTop).hom := by
    change (CommRingCat.ofHom Polynomial.C ≫ a).hom = _
    have he : (g.imageι ≫ lineCoordinate s) ≫ lineBase k = z ≫ s := by
      simp only [z, p, lineProjection, lineCoordinate, Category.assoc]
      rw [pullback.condition]
    unfold a
    rw [← Category.assoc,
      Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C : k →+* k[X])),
      Category.assoc, ← Scheme.Hom.comp_appTop]
    change (_ ≫ ((g.imageι ≫ lineCoordinate s) ≫ lineBase k).appTop).hom = _
    rw [he]
  have hpoly : Polynomial.eval₂RingHom ((Scheme.ΓSpecIso _).inv ≫ (z ≫ s).appTop).hom x =
      a.hom := by
    apply Polynomial.ringHom_ext
    · intro r
      change (Polynomial.C r).eval₂ _ _ = a (Polynomial.C r)
      rw [Polynomial.eval₂_C]
      exact (DFunLike.congr_fun hc r).symm
    · exact Polynomial.eval₂_X _ _
  have hz : a P = 0 := (DFunLike.congr_fun hpoly P).symm.trans hzero
  have hcomp : a ≫ g.toImage.appTop = (Scheme.ΓSpecIso _).inv ≫
      (g ≫ lineCoordinate s).appTop := by
    unfold a
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc, g.toImage_imageι]
  rw [← hcomp, CommRingCat.comp_apply, hz, map_zero]

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844
open scoped AlgebraicGeometry Polynomial

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private theorem lineCoefficients_poly (U : X.Opens) (hU : IsAffineOpen U) (P : k[X]) :
    lineCoefficients s U P = linePoly s U (P.map (baseSectionCoefficients s U).hom) := by
  have H : (lineCoefficients s U).hom =
      (linePoly s U).comp (Polynomial.mapRingHom (baseSectionCoefficients s U).hom) := by
    apply Polynomial.ringHom_ext
    · intro r
      change lineCoefficients s U (Polynomial.C r) =
        (Polynomial.map _ (Polynomial.C r)).eval₂ _ _
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact congrArg (fun f : CommRingCat.of k ⟶ lineRing s U => f r)
        (lineCoefficients_isPushout s U hU).w
    · change lineVariable s U = (Polynomial.map _ Polynomial.X).eval₂ _ _
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  exact DFunLike.congr_fun H P

private theorem fromSpec_appLE_top {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec.appLE U ⊤ (le_of_eq hU.fromSpec_preimage_self.symm) =
      (Scheme.ΓSpecIso Γ(Y,U)).inv := by
  unfold Scheme.Hom.appLE
  rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  simp

private def lineChartEquiv (U : X.Opens) (hU : IsAffineOpen U) : Γ(X,U)[X] ≃+* lineRing s U :=
  RingEquiv.ofBijective (linePoly s U) (linePoly_bijective s U hU)

private theorem lineChartIsAffine (U : X.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (lineProjection s ⁻¹ᵁ U) :=
  letI : IsAffineHom (lineProjection s) := lineProjection_affine s
  hU.preimage _

private def lineQuotientHom (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X]) :
    lineRing s U ⟶ CommRingCat.of (Γ(X,U)[X] ⧸ I) :=
  CommRingCat.ofHom ((Ideal.Quotient.mk I).comp (lineChartEquiv s U hU).symm.toRingHom)

private def lineQuotient (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X]) :
    Spec (.of (Γ(X,U)[X] ⧸ I)) ⟶ lineOver s :=
  Spec.map (lineQuotientHom s U hU I) ≫ (lineChartIsAffine s U hU).fromSpec

private theorem lineQuotient_preimage (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X]) :
    lineQuotient s U hU I ⁻¹ᵁ (lineProjection s ⁻¹ᵁ U) = ⊤ := by
  change Spec.map (lineQuotientHom s U hU I) ⁻¹ᵁ
    ((lineChartIsAffine s U hU).fromSpec ⁻¹ᵁ (lineProjection s ⁻¹ᵁ U)) = ⊤
  rw [(lineChartIsAffine s U hU).fromSpec_preimage_self, TopologicalSpace.Opens.map_top]

private theorem lineQuotient_appLE (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X]) :
    (lineQuotient s U hU I).appLE (lineProjection s ⁻¹ᵁ U) ⊤
        (le_of_eq (lineQuotient_preimage s U hU I).symm) =
      lineQuotientHom s U hU I ≫ (Scheme.ΓSpecIso _).inv := by
  let W := lineProjection s ⁻¹ᵁ U
  let h := lineChartIsAffine s U hU
  let φ := lineQuotientHom s U hU I
  change (Spec.map φ ≫ h.fromSpec).appLE W ⊤ _ = _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) h.fromSpec W ⊤ ⊤
    (le_of_eq h.fromSpec_preimage_self.symm)
    (show ⊤ ≤ Spec.map φ ⁻¹ᵁ ⊤ from by simp),
    fromSpec_appLE_top]
  exact (Scheme.ΓSpecIso_inv_naturality φ).symm

private theorem lineQuotient_zero_iff (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X])
    (P : Γ(X,U)[X]) :
    (lineQuotient s U hU I).app (lineProjection s ⁻¹ᵁ U) (linePoly s U P) = 0 ↔ P ∈ I := by
  let g := lineQuotient s U hU I
  let W := lineProjection s ⁻¹ᵁ U
  let ep := lineQuotient_preimage s U hU I
  let f : Γ(Spec (.of (Γ(X,U)[X] ⧸ I)), g ⁻¹ᵁ W) ⟶
      Γ(Spec (.of (Γ(X,U)[X] ⧸ I)), ⊤) :=
    (Spec (.of (Γ(X,U)[X] ⧸ I))).presheaf.map (eqToHom ep.symm).op
  have h : g.appLE W ⊤ (le_of_eq ep.symm) = g.app W ≫ f := rfl
  have he : (g.appLE W ⊤ (le_of_eq ep.symm)) (linePoly s U P) = 0 ↔
      g.app W (linePoly s U P) = 0 := by
    rw [h, CommRingCat.comp_apply, ← map_zero f.hom,
      (ConcreteCategory.bijective_of_isIso f).injective.eq_iff]
  rw [← he, lineQuotient_appLE, CommRingCat.comp_apply]
  let j := (Scheme.ΓSpecIso (CommRingCat.of (Γ(X,U)[X] ⧸ I))).inv
  change j.hom _ = 0 ↔ P ∈ I
  rw [← map_zero j.hom, (ConcreteCategory.bijective_of_isIso j).injective.eq_iff]
  change Ideal.Quotient.mk I ((lineChartEquiv s U hU).symm (lineChartEquiv s U hU P)) = 0 ↔ P ∈ I
  rw [RingEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]

private theorem lineQuotient_global_zero (U : X.Opens) (hU : IsAffineOpen U) (I : Ideal Γ(X,U)[X])
    (P : k[X]) (hz : ((Scheme.ΓSpecIso _).inv ≫
      (lineQuotient s U hU I ≫ lineCoordinate s).appTop) P = 0) :
    P.map (baseSectionCoefficients s U).hom ∈ I := by
  let g := lineQuotient s U hU I
  let W := lineProjection s ⁻¹ᵁ U
  let ep := lineQuotient_preimage s U hU I
  apply (lineQuotient_zero_iff s U hU I _).mp
  rw [← lineCoefficients_poly s U hU]
  have h : lineCoefficients s U ≫ g.appLE W ⊤ (le_of_eq ep.symm) =
      (Scheme.ΓSpecIso _).inv ≫ (g ≫ lineCoordinate s).appTop := by
    calc
      _ = (Scheme.ΓSpecIso _).inv ≫
          ((lineCoordinate s).appLE ⊤ W (by simp) ≫ g.appLE W ⊤ (le_of_eq ep.symm)) :=
        Category.assoc _ _ _
      _ = _ := congrArg ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv ≫ ·)
        (Scheme.Hom.appLE_comp_appLE g (lineCoordinate s) ⊤ W ⊤
          (by simp) (le_of_eq ep.symm))
  let f : Γ(Spec (.of (Γ(X,U)[X] ⧸ I)), g ⁻¹ᵁ W) ⟶
      Γ(Spec (.of (Γ(X,U)[X] ⧸ I)), ⊤) :=
    (Spec (.of (Γ(X,U)[X] ⧸ I))).presheaf.map (eqToHom ep.symm).op
  have h' : g.appLE W ⊤ (le_of_eq ep.symm) = g.app W ≫ f := rfl
  rw [h'] at h
  have hh := congrArg (fun t : CommRingCat.of k[X] ⟶ Γ(Spec (.of (Γ(X,U)[X] ⧸ I)),⊤) => t P) h
  change f.hom _ = _ at hh
  rw [hz, ← map_zero f.hom] at hh
  exact (ConcreteCategory.bijective_of_isIso f).injective hh

private theorem lineQuotient_zero_on_intersection (U V : X.Opens) (hU : IsAffineOpen U)
    (I : Ideal Γ(X,U)[X]) (P : Γ(X,V)[X])
    (h : (lineQuotient s U hU I).app (lineProjection s ⁻¹ᵁ (U ⊓ V))
      (linePoly s (U ⊓ V) (P.map (X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op).hom)) = 0) :
    (lineQuotient s U hU I).app (lineProjection s ⁻¹ᵁ V) (linePoly s V P) = 0 := by
  let g := lineQuotient s U hU I
  let p := lineProjection s
  let a : U ⊓ V ⟶ V := homOfLE inf_le_right
  let b : p ⁻¹ᵁ (U ⊓ V) ⟶ p ⁻¹ᵁ V := homOfLE (p.preimage_mono a.le)
  let c : g ⁻¹ᵁ (p ⁻¹ᵁ (U ⊓ V)) ⟶ g ⁻¹ᵁ (p ⁻¹ᵁ V) := homOfLE (g.preimage_mono b.le)
  have hc : g ⁻¹ᵁ (p ⁻¹ᵁ (U ⊓ V)) = g ⁻¹ᵁ (p ⁻¹ᵁ V) := by
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf,
      lineQuotient_preimage s U hU I, top_inf_eq]
  have ec : c = eqToHom hc := Subsingleton.elim _ _
  haveI : IsIso ((Spec (.of (Γ(X,U)[X] ⧸ I))).presheaf.map c.op) := by
    rw [ec]
    infer_instance
  let f := (Spec (.of (Γ(X,U)[X] ⧸ I))).presheaf.map c.op
  apply (ConcreteCategory.bijective_of_isIso f).injective
  rw [map_zero]
  have hr : (lineOver s).presheaf.map b.op (linePoly s V P) =
      linePoly s (U ⊓ V) (P.map (X.presheaf.map a.op).hom) :=
    DFunLike.congr_fun (linePoly_restrict s a) P
  exact (congrArg (fun q : lineRing s V ⟶
      Γ(Spec (.of (Γ(X,U)[X] ⧸ I)),g ⁻¹ᵁ (p ⁻¹ᵁ (U ⊓ V))) => q (linePoly s V P))
    (g.naturality b.op).symm).trans (by rw [CommRingCat.comp_apply, hr]; exact h)

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844 Function
open scoped AlgebraicGeometry Polynomial

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private theorem chartBasicLifts (F : (curveBaseChange s).Modules) [F.IsQuasicoherent]
    {U W : X.Opens} (hU : IsAffineOpen U) (a : W ⟶ U)
    (f : Γ(X,U)) (hW : X.basicOpen f = W) :
    letI := extensionScalars s F U
    letI := extensionScalars s F W
    (∀ v : ExtendedSections s F W, ∃ n : ℕ, ∃ w : ExtendedSections s F U,
      extendedSectionsRestrict s F a w = (X.presheaf.map a.op f)^n • v) ∧
    (∀ w : ExtendedSections s F U, extendedSectionsRestrict s F a w = 0 →
      ∃ n : ℕ, f^n • w = 0) := by
  letI := extensionScalars s F U
  letI := extensionScalars s F W
  let p := extensionProjection s
  letI : IsAffineHom p :=
    @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ (@IsAffineHom)
      isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _
      (IsPullback.of_hasPullback s (closureProjection k)).flip
      (inferInstance : IsAffineHom (closureProjection k))
  let f' := p.app U f
  let b : p ⁻¹ᵁ W ⟶ p ⁻¹ᵁ U := homOfLE (p.preimage_mono a.le)
  have hp : (curveBaseChange s).basicOpen f' = p ⁻¹ᵁ W := by
    rw [← Scheme.preimage_basicOpen p, hW]
  have H (D : (curveBaseChange s).Opens) (j : D ⟶ p ⁻¹ᵁ U)
      (hd : (curveBaseChange s).basicOpen f' = D) :
      (∀ v : Γ(F,D), ∃ n : ℕ, ∃ w : Γ(F,p ⁻¹ᵁ U),
        F.presheaf.map j.op w = ((curveBaseChange s).presheaf.map j.op f')^n • v) ∧
      (∀ w : Γ(F,p ⁻¹ᵁ U), F.presheaf.map j.op w = 0 → ∃ n : ℕ, f'^n • w = 0) := by
    subst D
    rw [show j = homOfLE ((curveBaseChange s).basicOpen_le f') from Subsingleton.elim _ _]
    exact affineBasicModuleLifts (hU.preimage p) F f'
  obtain ⟨h₁,h₂⟩ := H _ b hp
  refine ⟨?_,?_⟩
  · intro v
    obtain ⟨n,w,hw⟩ := h₁ v
    refine ⟨n,w,?_⟩
    have hr : (curveBaseChange s).presheaf.map b.op f' = p.app W (X.presheaf.map a.op f) :=
      congrArg (fun q : Γ(X,U) ⟶ Γ(curveBaseChange s,p ⁻¹ᵁ W) => q f) (p.naturality a.op).symm
    change F.presheaf.map b.op w = p.app W ((X.presheaf.map a.op f)^n) • v
    rw [map_pow, ← hr]
    exact hw
  · intro w hw
    obtain ⟨n,hn⟩ := h₂ w hw
    refine ⟨n, ?_⟩
    change p.app U (f^n) • w = 0
    rw [map_pow]
    exact hn

private theorem chartOverlap_monic (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {V W : X.Opens} (hV : IsAffineOpen V) (a : W ⟶ V) (f : Γ(X,V))
    (hW : X.basicOpen f = W) (v : ExtendedSections s F W) :
    letI := extensionScalars s F W
    ∃ P : Γ(X,V)[X], P.Monic ∧
      Polynomial.aeval (chartFrobenius s F e W) (P.map (X.presheaf.map a.op).hom) v = 0 := by
  letI := extensionScalars s F V
  letI := extensionScalars s F W
  letI : F.IsQuasicoherent := hF.exists_quasicoherentData.choose.isQuasicoherent
  obtain ⟨n,w,hw⟩ := (chartBasicLifts s F hV a f hW).1 v
  obtain ⟨P,hP,h0⟩ := chartFrobenius_monic s F hF e V hV w
  refine ⟨P,hP,?_⟩
  have hr := chartFrobenius_aeval_restrict s F e a w P
  rw [h0, map_zero, hw, map_smul] at hr
  letI : Algebra Γ(X,V) Γ(X,W) := (X.presheaf.map a.op).hom.toAlgebra
  letI : IsLocalization.Away f Γ(X,W) := hV.isLocalization_of_eq_basicOpen f a hW.symm
  have hu : IsUnit (X.presheaf.map a.op f) :=
    IsLocalization.Away.algebraMap_isUnit f
  exact ((hu.pow n).smul_eq_zero.mp hr.symm)

private theorem lineApp_restrict {S : Scheme.{u}} (g : S ⟶ lineOver s) {U W : X.Opens}
    (a : W ⟶ U) (P : Γ(X,U)[X]) :
    let b : lineProjection s ⁻¹ᵁ W ⟶ lineProjection s ⁻¹ᵁ U :=
      homOfLE ((lineProjection s).preimage_mono a.le)
    S.presheaf.map (homOfLE (g.preimage_mono b.le)).op
      (g.app (lineProjection s ⁻¹ᵁ U) (linePoly s U P)) =
      g.app (lineProjection s ⁻¹ᵁ W) (linePoly s W (P.map (X.presheaf.map a.op).hom)) := by
  let b : lineProjection s ⁻¹ᵁ W ⟶ lineProjection s ⁻¹ᵁ U :=
    homOfLE ((lineProjection s).preimage_mono a.le)
  have hn := congrArg (fun q : lineRing s U ⟶ Γ(S,g ⁻¹ᵁ (lineProjection s ⁻¹ᵁ W)) =>
    q (linePoly s U P)) (g.naturality b.op).symm
  have hr : (lineOver s).presheaf.map b.op (linePoly s U P) =
      linePoly s W (P.map (X.presheaf.map a.op).hom) :=
    DFunLike.congr_fun (linePoly_restrict s a) P
  exact hn.trans (congrArg (g.app (lineProjection s ⁻¹ᵁ W)) hr)

private theorem aeval_end_mul_C_pow {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (T : Module.End A M) (v : M) (f : A) (n : ℕ) (Q : A[X]) :
    Polynomial.aeval T (Polynomial.C f ^ n * Q) v = f ^ n • Polynomial.aeval T Q v := by
  rw [← map_pow Polynomial.C, map_mul, Polynomial.aeval_C, Module.End.mul_apply,
    Module.algebraMap_end_apply]

private theorem lineQuotient_annihilator_on_basic
    (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {U W : X.Opens} (hU : IsAffineOpen U) (a : W ⟶ U) (f : Γ(X,U))
    (hW : X.basicOpen f = W) (v : ExtendedSections s F U) (Q : Γ(X,W)[X]) :
    letI := extensionScalars s F U
    letI := extensionScalars s F W
    let I := orbitIdeal (chartFrobenius s F e U) v
    Polynomial.aeval (chartFrobenius s F e W) Q (extendedSectionsRestrict s F a v) = 0 →
    (lineQuotient s U hU I).app (lineProjection s ⁻¹ᵁ W) (linePoly s W Q) = 0 := by
  letI := extensionScalars s F U
  letI := extensionScalars s F W
  letI : F.IsQuasicoherent := hF.exists_quasicoherentData.choose.isQuasicoherent
  let T := chartFrobenius s F e U
  let S := chartFrobenius s F e W
  let I := orbitIdeal T v
  let g := lineQuotient s U hU I
  let R : Type u := Γ(X,U)
  let B : Type u := Γ(X,W)
  let r : R →+* B := (X.presheaf.map a.op).hom
  letI : Algebra R B := r.toAlgebra
  letI : IsLocalization.Away f B := hU.isLocalization_of_eq_basicOpen f a hW.symm
  letI : Algebra R[X] B[X] := Polynomial.algebra R B
  have hloc : IsLocalization.Away (Polynomial.C f) B[X] := by
    change IsLocalization
      (Submonoid.powers ((Polynomial.C : R →+* R[X]).toMonoidHom f)) B[X]
    rw [← Submonoid.map_powers]
    exact Polynomial.isLocalization (Submonoid.powers f) B
  letI := hloc
  change Polynomial.aeval S Q (extendedSectionsRestrict s F a v) = 0 →
    g.app (lineProjection s ⁻¹ᵁ W) (linePoly s W Q) = 0
  intro hQ
  -- Clear denominators in the polynomial, then clear the kernel of section localization.
  obtain ⟨m,P,hP⟩ := IsLocalization.Away.surj (Polynomial.C f) Q
  change Q * (Polynomial.map r (Polynomial.C f))^m = Polynomial.map r P at hP
  rw [Polynomial.map_C] at hP
  have hw : extendedSectionsRestrict s F a (Polynomial.aeval T P v) = 0 := by
    rw [chartFrobenius_aeval_restrict, ← hP, mul_comm, aeval_end_mul_C_pow]
    change r f ^ m • Polynomial.aeval S Q (extendedSectionsRestrict s F a v) = 0
    rw [hQ, smul_zero]
  obtain ⟨n,hn⟩ := (chartBasicLifts s F hU a f hW).2 _ hw
  have hmem : Polynomial.C f ^ n * P ∈ I := by
    change Polynomial.aeval T (Polynomial.C f ^ n * P) v = 0
    exact (aeval_end_mul_C_pow T v f n P).trans hn
  have hg := (lineQuotient_zero_iff s U hU I _).mpr hmem
  have hh := lineApp_restrict s g a (Polynomial.C f ^ n * P)
  dsimp only at hh
  rw [hg, map_zero, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, ← hP] at hh
  let q : B[X] →+* Γ(Spec (.of (R[X] ⧸ I)),g ⁻¹ᵁ (lineProjection s ⁻¹ᵁ W)) :=
    (g.app (lineProjection s ⁻¹ᵁ W)).hom.comp (linePoly s W)
  have ht : q (Polynomial.C (r f) ^ n * (Q * Polynomial.C (r f) ^ m)) = 0 := hh.symm
  rw [map_mul, map_pow, map_mul, map_pow] at ht
  have hu : IsUnit (q (Polynomial.C (r f))) := by
    have hunit : IsUnit (r f) := IsLocalization.Away.algebraMap_isUnit f
    exact (hunit.map Polynomial.C).map q
  exact (hu.pow m).mul_left_eq_zero.mp ((hu.pow n).mul_right_eq_zero.mp ht)

end

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_26844 Function
open scoped AlgebraicGeometry Polynomial

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private theorem projective_chart_periodicity
    [SmoothOfRelativeDimension 1 s] (hp : IsProjectiveOverField s)
    (F : (curveBaseChange s).Modules) (hF : IsCoherent F)
    (e : (Scheme.Modules.pullback (coefficientFrobenius s)).obj F ≅ F)
    {n : ℕ} (U : Fin (n + 1) → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
    (hCov : iSup U = ⊤)
    (hInter : ∀ i j, ∃ f : Γ(X,U i), X.basicOpen f = U i ⊓ U j)
    (i : Fin (n + 1)) (v : ExtendedSections s F (U i)) :
    ∃ n > 0, (frobeniusSections s F e (U i))^[n] v = v := by
  letI : IsProper s := proper_of_projective hp
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  letI : IsAffineHom (lineProjection s) := lineProjection_affine s
  letI : QuasiSeparatedSpace (lineOver s) :=
    quasiSeparatedSpace_of_quasiSeparated (lineProjection s)
  letI := extensionScalars s F (U i)
  let T := chartFrobenius s F e (U i)
  -- Realize the cyclic orbit algebra as a subscheme of the affine line over the chart.
  let I := orbitIdeal T v
  let g := lineQuotient s (U i) (hU i) I
  letI : CompactSpace (Spec (.of (Γ(X,U i)[X] ⧸ I)) : Scheme.{u}) := inferInstance
  letI : QuasiCompact g := quasiCompact_of_compactSpace g
  have hl (j : Fin (n + 1)) : ∃ P : Γ(X,U j)[X], P.Monic ∧
      g.app (lineProjection s ⁻¹ᵁ U j) (linePoly s (U j) P) = 0 := by
    let W := U i ⊓ U j
    let a : W ⟶ U i := homOfLE inf_le_left
    let b : W ⟶ U j := homOfLE inf_le_right
    let w := extendedSectionsRestrict s F a v
    obtain ⟨f,hf⟩ := hInter i j
    obtain ⟨f',hf'⟩ := hInter j i
    have hf'W : X.basicOpen f' = W := hf'.trans (inf_comm _ _)
    obtain ⟨P,hP,hz⟩ := chartOverlap_monic s F hF e (hU j) b f' hf'W w
    refine ⟨P,hP,lineQuotient_zero_on_intersection s (U i) (U j) (hU i) I P ?_⟩
    exact lineQuotient_annihilator_on_basic s F hF e (hU i) a f hf v
      (P.map (X.presheaf.map b.op).hom) hz
  let U' : ULift.{u} (Fin (n + 1)) → X.Opens := fun j => U j.down
  have hCov' : iSup U' = ⊤ := by
    rw [← hCov]
    exact le_antisymm (iSup_le fun j => le_iSup U j.down)
      (iSup_le fun j => le_iSup U' (ULift.up j))
  obtain ⟨P,hP,hzero⟩ :=
    lineImage_global_monic s g U' (fun j => hU j.down) hCov' (fun j => hl j.down)
  have hmem : P.map (baseSectionCoefficients s (U i)).hom ∈ I :=
    lineQuotient_global_zero s (U i) (hU i) I P hzero
  exact periodic_of_orbit_monic (baseSectionCoefficients s (U i)).hom T v
    (frobeniusSections_injective s F e (U i)) P hP hmem

end



end OMA

theorem OMA.solution : type_of% @OMA.S_mo_26844.main := by
  intro k _ _ X _ s _ hp F hF he
  obtain ⟨e⟩ := he
  obtain ⟨n, U, hU, hCov, hInter⟩ := OMA.projective_cover_with_principal_intersections hp
  exact OMA.descent_using_periodic_sections s hp F hF e U hU hCov
    (OMA.projective_chart_periodicity s hp F hF e U hU hCov hInter)
