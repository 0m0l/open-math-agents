import OMAStatements.S_mo_138156
import Mathlib

open scoped TensorProduct Polynomial

namespace OMA.P_mo_138156

open OMA.S_mo_138156

variable {A B M N : Type*}
variable [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
variable [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
variable [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]

local instance tensorModule : Module (A ⊗[ℂ] B) (M ⊗[ℂ] N) := externalModule

private theorem pure_smul (a : A) (b : B) (m : M) (n : N) :
    (a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n) = (a • m) ⊗ₜ[ℂ] (b • n) := rfl

private theorem simple_left [IsSimpleModule A M] [IsSimpleModule B N]
    (h : ScalarEnd A M) : IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  classical
  haveI := IsSimpleModule.nontrivial A M
  haveI := IsSimpleModule.nontrivial B N
  refine (isSimpleModule_iff_toSpanSingleton_surjective).2 ⟨inferInstance, ?_⟩
  intro z hz
  have hzspan : Submodule.span (A ⊗[ℂ] B) {z} = ⊤ := by
    let W := Submodule.span (A ⊗[ℂ] B) {z}
    have hzW : z ∈ W := Submodule.subset_span (Set.mem_singleton z)
    let basis := Module.Free.chooseBasis ℂ M
    obtain ⟨v, hv⟩ := TensorProduct.eq_repr_basis_left basis z
    have hv0 : v ≠ 0 := by
      intro he
      subst v
      simp at hv
      exact hz hv.symm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv0
    have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    let P : M →ₗ[ℂ] M := (basis.coord i).smulRight m₀
    let P' : Module.End (Module.End A M) M :=
      { toFun := P
        map_add' := P.map_add
        map_smul' := fun f m => by
          obtain ⟨c, hc⟩ := h f
          change P (f m) = f (P m)
          rw [hc m, hc (P m), map_smul] }
    obtain ⟨a, ha⟩ := jacobson_density P' (v.support.image basis)
    have hExtract : (a ⊗ₜ[ℂ] (1 : B)) • z = m₀ ⊗ₜ[ℂ] v i := by
      rw [← hv]
      simp only [Finsupp.sum, Finset.smul_sum, pure_smul, one_smul]
      have hterm (j : _) (hj : j ∈ v.support) :
          (a • basis j) ⊗ₜ[ℂ] v j = if i = j then m₀ ⊗ₜ[ℂ] v i else 0 := by
        rw [← ha (basis j) (Finset.mem_image_of_mem _ hj)]
        change P (basis j) ⊗ₜ[ℂ] v j = _
        by_cases heq : i = j
        · subst j
          simp [P]
        · simp [P, heq]
      rw [Finset.sum_congr rfl hterm]
      simp [hi]
    have hPure : m₀ ⊗ₜ[ℂ] v i ∈ W := hExtract ▸ W.smul_mem _ hzW
    apply top_unique
    intro t ht
    clear ht
    change t ∈ W
    induction t using TensorProduct.induction_on with
    | zero => exact W.zero_mem
    | add x y hx hy => exact W.add_mem hx hy
    | tmul x y =>
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hm₀ x
      obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective B hvi y
      change a • m₀ = x at ha
      change b • v i = y at hb
      rw [← ha, ← hb, ← pure_smul]
      exact W.smul_mem _ hPure
  intro w
  have hw : w ∈ Submodule.span (A ⊗[ℂ] B) {z} := by simp [hzspan]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a, ha⟩

private theorem simple_right [IsSimpleModule A M] [IsSimpleModule B N]
    (h : ScalarEnd B N) : IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  let algebraSwap := (Algebra.TensorProduct.comm ℂ A B).toRingEquiv
  let swap : (M ⊗[ℂ] N) →ₛₗ[algebraSwap.toRingHom] (N ⊗[ℂ] M) :=
    { toFun := TensorProduct.comm ℂ M N
      map_add' := (TensorProduct.comm ℂ M N).map_add
      map_smul' := fun a x => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_smul, map_add, ha, hb]
        | tmul a b =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [smul_add, map_add, hx, hy]
          | tmul m n =>
            change (TensorProduct.comm ℂ M N) ((a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n)) =
              (b ⊗ₜ[ℂ] a) • (n ⊗ₜ[ℂ] m)
            simp [pure_smul] }
  letI : RingHomSurjective algebraSwap.toRingHom := ⟨algebraSwap.surjective⟩
  exact (swap.isSimpleModule_iff_of_bijective (TensorProduct.comm ℂ M N).bijective).2
    (simple_left h)

private abbrev RationalFunctions := FractionRing ℂ[X]

private theorem polynomial_nonzero [IsSimpleModule A M] (f : Module.End A M)
    (hf : ∀ c : ℂ, ¬ ∀ m : M, f m = c • m)
    (p : ℂ[X]) (hp : p ≠ 0) : Polynomial.aeval f p ≠ 0 := by
  classical
  have hscalar (c : ℂ) : f - algebraMap ℂ (Module.End A M) c ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    exact hf c fun m => by simp [e]
  have hlead : algebraMap ℂ (Module.End A M) p.leadingCoeff ≠ 0 :=
    (map_ne_zero (algebraMap ℂ (Module.End A M))).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hprod (s : Multiset ℂ) :
      Polynomial.aeval f (s.map fun c => Polynomial.X - Polynomial.C c).prod ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      exact mul_ne_zero (by simpa using hscalar c) ih
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C]
  exact mul_ne_zero hlead (hprod p.roots)

private theorem rational_action [IsSimpleModule A M] (f : Module.End A M)
    (hf : ∀ c : ℂ, ¬ ∀ m : M, f m = c • m) :
    ∃ φ : RationalFunctions →+* Module.End A M,
      φ (algebraMap ℂ[X] RationalFunctions Polynomial.X) = f ∧
      ∀ c : ℂ, φ (algebraMap ℂ RationalFunctions c) = algebraMap ℂ (Module.End A M) c := by
  classical
  have hunit (p : nonZeroDivisors ℂ[X]) :
      IsUnit ((Polynomial.aeval f : ℂ[X] →ₐ[ℂ] Module.End A M) p) :=
    isUnit_iff_ne_zero.mpr (polynomial_nonzero f hf p (nonZeroDivisors.coe_ne_zero p))
  let e : ℂ[X] →+* Module.End A M := (Polynomial.aeval f).toRingHom
  let numerators := e.toMonoidHom.domRestrict (nonZeroDivisors ℂ[X])
  let denominators := IsUnit.liftRight numerators hunit
  have hval (p : nonZeroDivisors ℂ[X]) : e p = (denominators p : Module.End A M) :=
    (IsUnit.coe_liftRight numerators hunit p).symm
  let φ : RationalFunctions →+* Module.End A M :=
    OreLocalization.universalHom e denominators hval
  have hφ (p : ℂ[X]) : φ (algebraMap ℂ[X] RationalFunctions p) = e p := by
    change φ (OreLocalization.numeratorHom p) = e p
    exact OreLocalization.universalHom_commutes e denominators hval
  refine ⟨φ, ?_, ?_⟩
  · rw [hφ]
    simp [e]
  · intro c
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] RationalFunctions, hφ]
    simp [e]

private theorem not_scalar_not_simple [IsSimpleModule A M] [IsSimpleModule B N]
    (hM : ¬ ScalarEnd A M) (hN : ¬ ScalarEnd B N) :
    ¬ IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  classical
  unfold ScalarEnd at hM hN
  obtain ⟨f, hf⟩ := not_forall.mp hM
  obtain ⟨g, hg⟩ := not_forall.mp hN
  have hfs := not_exists.mp hf
  have hgs := not_exists.mp hg
  obtain ⟨φ, hφX, hφ⟩ := rational_action f hfs
  obtain ⟨ψ, hψX, hψ⟩ := rational_action g hgs
  letI : Module RationalFunctions M := Module.compHom M φ
  letI : Module RationalFunctions N := Module.compHom N ψ
  letI : IsScalarTower ℂ RationalFunctions M := IsScalarTower.of_algebraMap_smul fun c m => by
    change φ (algebraMap ℂ RationalFunctions c) m = c • m
    rw [hφ, Module.algebraMap_end_apply]
  letI : IsScalarTower ℂ RationalFunctions N := IsScalarTower.of_algebraMap_smul fun c n => by
    change ψ (algebraMap ℂ RationalFunctions c) n = c • n
    rw [hψ, Module.algebraMap_end_apply]
  haveI := IsSimpleModule.nontrivial A M
  haveI := IsSimpleModule.nontrivial B N
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨n₀, hn₀⟩ := exists_ne (0 : N)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one RationalFunctions hm₀
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one RationalFunctions hn₀
  let balanced : M ⊗[ℂ] N →ₗ[ℂ] RationalFunctions :=
    (LinearMap.mul' ℂ RationalFunctions).comp
      (TensorProduct.map (l.restrictScalars ℂ) (r.restrictScalars ℂ))
  have balanced_pure (m : M) (n : N) :
      balanced (m ⊗ₜ[ℂ] n) = l m * r n := by simp [balanced]
  let fC := f.restrictScalars ℂ
  let gC := g.restrictScalars ℂ
  let diffC : Module.End ℂ (M ⊗[ℂ] N) :=
    fC.rTensor N - gC.lTensor M
  have diff_pure (m : M) (n : N) :
      diffC (m ⊗ₜ[ℂ] n) = f m ⊗ₜ[ℂ] n - m ⊗ₜ[ℂ] g n := by simp [diffC, fC, gC]
  let diff : Module.End (A ⊗[ℂ] B) (M ⊗[ℂ] N) :=
    { toFun := diffC
      map_add' := diffC.map_add
      map_smul' := fun a z => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_smul, map_add, ha, hb, RingHom.id_apply]
        | tmul a b =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply]
          | tmul m n =>
            simp only [RingHom.id_apply, pure_smul, diff_pure, smul_sub,
              map_smul] }
  have hvanish (z : M ⊗[ℂ] N) : balanced (diff z) = 0 := by
    change balanced (diffC z) = 0
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m n =>
      let t := algebraMap ℂ[X] RationalFunctions Polynomial.X
      have hfm : f m = t • m := by change f m = φ t m; rw [hφX]
      have hgn : g n = t • n := by change g n = ψ t n; rw [hψX]
      simp only [diff_pure, map_sub, balanced_pure, hfm, hgn, map_smul, smul_eq_mul]
      ring
  have hdiff : diff ≠ 0 := by
    intro he
    obtain ⟨q, hq⟩ := Module.Projective.exists_dual_eq_one ℂ hn₀
    let contraction : M ⊗[ℂ] N →ₗ[ℂ] M :=
      (TensorProduct.rid ℂ M).toLinearMap.comp (q.lTensor M)
    apply hfs (q (g n₀))
    intro m
    have hz : diffC (m ⊗ₜ[ℂ] n₀) = 0 :=
      DFunLike.congr_fun he (m ⊗ₜ[ℂ] n₀)
    rw [diff_pure, sub_eq_zero] at hz
    simpa [contraction, hq] using congrArg contraction hz
  intro hsimple
  letI := hsimple
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_ne_zero hdiff (m₀ ⊗ₜ[ℂ] n₀)
  have H := hvanish z
  rw [hz, balanced_pure, hl, hr, one_mul] at H
  exact one_ne_zero H

end OMA.P_mo_138156

open OMA.S_mo_138156 OMA.P_mo_138156

theorem OMA.solution : type_of% @OMA.S_mo_138156.main := by
  intro A B M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro h
    by_contra hn
    exact not_scalar_not_simple (fun h' => hn (Or.inl h')) (fun h' => hn (Or.inr h')) h
  · rintro (h | h)
    · exact simple_left h
    · exact simple_right h
